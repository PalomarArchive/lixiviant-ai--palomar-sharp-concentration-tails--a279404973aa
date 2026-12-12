module

public import SharpTails.Costs
public import SharpTails.Potential
public import SharpTails.Geometry
public import Mathlib.Tactic.LinearCombination
public import SharpTails.Stability

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing

open Finset Relation

abbrev Stock (d : ℕ) := Fin d → ℕ
abbrev Point (d : ℕ) := Stock d × ℝ × ℝ
abbrev Cpx (d : ℕ) := Stock d × ℕ

structure Graph (d : ℕ) (E : Type) where
  a : E → Stock d
  b : E → Stock d
  i : E → ℕ
  j : E → ℕ
  cycles : ∀ e, ReflTransGen
    (fun x y : Cpx d => ∃ u, (a u,i u) = x ∧ (b u,j u) = y)
    (b e,j e) (a e,i e)

variable {d : ℕ} {E : Type}

def dot (z : Fin d → ℝ) (x : Stock d) := ∑ i, (x i:ℝ)*z i

theorem dot_add (z : Fin d → ℝ) (x y : Stock d) : dot z (x+y) = dot z x + dot z y := by
  simp [dot,add_mul,sum_add_distrib]

def score (z : Fin d → ℝ) (α : ℝ) (c : Cpx d) := α*c.2 + dot z c.1

namespace Graph

variable (G : Graph d E) (z : Fin d → ℝ) (α : ℝ)

def src (e : E) : Cpx d := (G.a e,G.i e)
def dst (e : E) : Cpx d := (G.b e,G.j e)

def firing (x y : Stock d) (v h o : ℝ) :=
  ∃ e : E, ∃ r : Stock d, x = G.a e + r ∧ y = G.b e + r ∧
    v = score z α (G.src e) ∧ h = score z α (G.dst e) - v ∧
    o = (G.j e : ℝ) - G.i e

theorem lift (x y v h o) (e : G.firing z α x y v h o) (s : Stock d) :
    G.firing z α (x+s) (y+s) v h o := by
  obtain ⟨i,r,rfl,rfl,p⟩ := e
  exact ⟨i,r+s,add_assoc _ _ _,add_assoc _ _ _,p⟩

private theorem circuit {x y : Cpx d}
    (p : ReflTransGen (fun x y => ∃ e, G.src e = x ∧ G.dst e = y) x y) :
    ∃ n : ℕ, ∀ (r : Stock d) (z : Fin d → ℝ) (α w : ℝ),
      ReflTransGen (budgetStep (G.firing z α))
        (x.1+r,score z α x,(x.2:ℝ)-w) (y.1+r,score z α y,(y.2:ℝ)-w) ∧
      ReflTransGen (matchedLink (G.firing z α))
        (x.1+r,score z α x,0) (y.1+r,score z α y,n) := by
  induction p with
  | refl => exact ⟨0,fun _ _ _ _ => ⟨.refl,.refl⟩⟩
  | @tail a b _ e ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨i,hi,hj⟩ := e
    subst a b
    refine ⟨n+1,?_⟩
    intro r z α w
    obtain ⟨f,g⟩ := hn r z α w
    have h : G.firing z α (G.a i+r) (G.b i+r) (score z α (G.src i))
        (score z α (G.dst i)-score z α (G.src i)) ((G.j i:ℝ)-G.i i) :=
      ⟨i,r,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨f.tail ⟨_,_,_,h,le_rfl,by dsimp; ring,by dsimp [src,dst]; ring⟩,
      g.tail ⟨_,h,rfl⟩⟩

theorem back (x y v h o) (e : G.firing z α x y v h o) :
    ReflTransGen (budgetStep (G.firing z α)) (y,v+h,o) (x,v,0) := by
  obtain ⟨i,r,rfl,rfl,rfl,rfl,rfl⟩ := e
  obtain ⟨_,p⟩ := G.circuit (x := G.dst i) (y := G.src i) (G.cycles i)
  simpa [src,dst] using (p r z α (G.i i)).1

theorem matched [Fintype E] :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (z : Fin d → ℝ) (α : ℝ) x y v h o,
      G.firing z α x y v h o → ∃ n ≤ C, ReflTransGen (matchedLink (G.firing z α))
        (y,v+h,0) (x,v,n) := by
  choose n p using fun i => G.circuit (x := G.dst i) (y := G.src i) (G.cycles i)
  refine ⟨univ.sup n+1,Nat.succ_pos _,?_⟩
  rintro z α _ _ _ _ _ ⟨i,r,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨n i,(le_sup (f := n) (mem_univ i)).trans (Nat.le_succ _),?_⟩
  simpa [src,dst] using (p i r z α 0).2

theorem balance {x y : Point d} (p : ReflTransGen (budgetStep (G.firing z α)) x y) :
    y.2.1 - x.2.1 = dot z y.1 - dot z x.1 + α*(y.2.2-x.2.2) := by
  induction p with
  | refl => ring
  | @tail a b _ e ih =>
    obtain ⟨v,h,o,⟨i,r,ha,hb,rfl,rfl,rfl⟩,_,eq,eq'⟩ := e
    rw [ha,dot_add] at ih
    rw [hb,dot_add,eq,eq']
    simp only [score,src,dst]
    linear_combination ih

def values : Set ℝ := Set.range (fun e => score z α (G.src e))

theorem scores (x y v h o) (e : G.firing z α x y v h o) : v ∈ G.values z α := by
  obtain ⟨i,_,_,_,rfl,_⟩ := e
  exact ⟨i,rfl⟩

variable [Fintype E]

def edges (x : Stock d) : Finset E := univ.filter (fun e => G.a e ≤ x)

def active : Set (Stock d) := {x | ∃ v : ℝ, v < 0 ∧
    ReflTransGen (outputStep G.edges G.a G.b G.i G.j) (x,0) (x,v)}

end Graph
end SharpTailsProofs.Pricing

