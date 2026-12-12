module

public import SharpTails.FastHeight
public import SharpTails.FastList

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

variable {G} {H : G.Occ → Prop} {b : ↥G.active → ℝ}
  {x y z : ↥G.active} {n : ℕ} {o : ℝ} {w : Fin d → ℝ}

theorem Heights.edge (A : G.Heights H w) (e : G.Occ) (he : H e) :
    A.P (G.rows.r e) - A.P (G.rows.l e) =
      score w 1 (G.dst e.2.val) - score w 1 (G.src e.2.val) := by
  have p : G.FastPath H (G.rows.l e) (G.rows.r e) 1 (0+G.output e) :=
    FastPath.tail .refl e he rfl
  rw [A.exactPath p]
  let r := e.1.val - G.a e.2.val
  have l : (G.rows.l e).val = G.a e.2.val + r :=
    (funext fun i => Nat.add_sub_of_le ((G.enabled _ _).mp e.2.property i)).symm
  have h : (G.rows.r e).val = G.b e.2.val + r := add_comm _ _
  rw [l,h,dot_add,dot_add]
  simp only [score,dst,src,output]
  ring

theorem FastPath.array (p : G.FastPath H x y n o) (dflt : G.Occ) :
    ∃ (a : ℕ → ↥G.active) (e : ℕ → G.Occ), a 0 = x ∧ a n = y ∧
      ∀ j < n, G.rows.l (e j) = a j ∧ G.rows.r (e j) = a (j+1) ∧ H (e j) := by
  induction p with
  | refl => exact ⟨fun _ => x,fun _ => dflt,rfl,rfl,by simp⟩
  | @tail z n o q e he src ih =>
    obtain ⟨a,f,a0,an,h⟩ := ih
    refine ⟨fun i => if i ≤ n then a i else G.rows.r e,fun i => if i < n then f i else e,
      by simp [a0],by simp,?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
    · simpa [lt,lt.le,show j+1 ≤ n from lt] using h j lt
    · simp [an,src,he]

theorem FastPath.word (p : G.FastPath H x y n o) (A : G.Heights H w) (pos : n ≠ 0)
    {K : ℕ} (le : n ≤ K) {D : ℝ} (d0 : 0 ≤ D)
    (small : ∀ e : G.Occ, H e → K *
      |score w 1 (G.dst e.2.val) - score w 1 (G.src e.2.val)| ≤ D) :
    ∃ (a : ℕ → ↥G.active) (e : ℕ → G.Occ), a 0 = x ∧ a n = y ∧
      ∀ j < n, G.rows.l (e j) = a j ∧ G.rows.r (e j) = a (j+1) ∧ H (e j) ∧
        A.P (a j) - A.P x ≤ D := by
  have ne : Nonempty G.Occ := by
    cases p with
    | refl => contradiction
    | tail _ e _ _ => exact ⟨e⟩
  obtain ⟨a,e,a0,an,h⟩ := p.array (Classical.choice ne)
  refine ⟨a,e,a0,an,?_⟩
  have Kp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have aux : ∀ j ≤ n, (K:ℝ) * (A.P (a j) - A.P x) ≤ j * D := by
    intro j hj
    induction j with
    | zero => simp [a0]
    | succ j ih =>
      obtain ⟨l,r,hj'⟩ := h j hj
      have step := small _ hj'
      rw [← A.edge _ hj',l,r] at step
      have step' := (mul_le_mul_of_nonneg_left (le_abs_self _) Kp.le).trans step
      push_cast
      linarith [ih (by omega)]
  intro j hj
  obtain ⟨l,r,hj'⟩ := h j hj
  refine ⟨l,r,hj',le_of_mul_le_mul_left ?_ Kp⟩
  exact (aux j hj.le).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le.trans le) d0)

theorem flatArray {S : Type} {M : S → S → Prop} {P : S → ℝ} {a b : S}
    (p : ReflTransGen (fun x y => M x y ∧ P y = 0) a b) (ha : P a = 0) :
    ∃ (n : ℕ) (f : ℕ → S), f 0 = a ∧ f n = b ∧ (∀ j ≤ n, P (f j) = 0) ∧
      ∀ j < n, M (f j) (f (j+1)) := by
  induction p with
  | refl => exact ⟨0,fun _ => a,rfl,rfl,fun _ _ => ha,by simp⟩
  | @tail x y _ edge ih =>
    obtain ⟨n,f,f0,fn,h0,h⟩ := ih
    refine ⟨n+1,fun i => if i ≤ n then f i else y,by simp [f0],by simp,?_,?_⟩
    · intro j _
      dsimp only
      split
      · exact h0 _ ‹_›
      · exact edge.2
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
    · simpa [lt.le,show j+1 ≤ n from lt] using h j lt
    · simpa [fn] using edge.1

end SharpTailsProofs.Pricing.Graph
