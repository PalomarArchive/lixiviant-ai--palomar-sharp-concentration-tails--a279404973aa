module

public import SharpTails.PriceRows

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing
namespace Graph

open Real Finset

variable {d : ℕ} {E : Type} (G : Graph d E)

open Relation

private theorem extend_chain {X : Type} {R : X → X → Prop} (c : ℕ) (p : ℕ → X)
    (h : ∀ i < c, R (p i) (p (i+1))) {y : X} (r : ReflTransGen R (p c) y) :
    ∃ (n : ℕ) (q : ℕ → X), c ≤ n ∧ (∀ i ≤ c, q i = p i) ∧ q n = y ∧
      ∀ i < n, R (q i) (q (i+1)) := by
  induction r with
  | refl => exact ⟨c,p,le_rfl,fun _ _ => rfl,rfl,h⟩
  | @tail a b _ e ih =>
    obtain ⟨n,q,hn,hq,hz,hr⟩ := ih
    refine ⟨n+1,fun i => if i ≤ n then q i else b,by omega,fun i hi => ?_,by simp,?_⟩
    · simp [hi.trans hn,hq i hi]
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · simpa [h'.le,show i+1 ≤ n from h'] using hr i h'
    · simpa [hz] using e

private theorem counter_integral (u : Fin d → ℝ) {x y : Point d}
    (p : ReflTransGen (budgetStep (G.firing u 0)) x y) :
    ∃ k : ℤ, y.2.2 - x.2.2 = k := by
  induction p with
  | refl => exact ⟨0,by simp⟩
  | @tail a b _ e ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨v,h,o,⟨i,r,_,_,_,_,rfl⟩,_,_,eq⟩ := e
    refine ⟨k + G.j i - G.i i,?_⟩
    push_cast
    linarith only [hk,eq]

private theorem chain_of_escape (u : Fin d → ℝ) (x : Stock d) (b : ℝ)
    (h : escapeBudget (G.firing u 0) x b) :
    ∃ (n c : ℕ) (q : ℕ → Point d), c < n ∧ (q 0).1 = x ∧ (q 0).2.1 = b ∧
      (q n).1 = (q c).1 ∧ (q n).2.1 = (q c).2.1 ∧ (q n).2.2 ≤ (q c).2.2 - 1 ∧
      ∀ i < n, budgetStep (G.firing u 0) (q i) (q (i+1)) := by
  obtain ⟨w,y,z,pre,loop,hz,_,hlt⟩ := h
  obtain ⟨c,p,_,hp,hy,hp'⟩ := extend_chain 0 (fun _ => (x,b,w)) (by simp) pre
  have h : ReflTransGen (budgetStep (G.firing u 0)) (p c) z := hy.symm ▸ loop
  obtain ⟨n,q,hn,hq,hend,hstep⟩ := extend_chain c p hp' h
  have hstart : q 0 = (x,b,w) := (hq 0 (Nat.zero_le _)).trans (hp 0 le_rfl)
  have hc : q c = y := (hq c le_rfl).trans hy
  have hh := G.balance u 0 loop
  rw [hz] at hh
  obtain ⟨k,hk⟩ := G.counter_integral u loop
  have hk' : k < 0 := by exact_mod_cast (show (k:ℝ) < 0 by linarith only [hk,hlt])
  have hk'' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have hn' : c < n := hn.lt_of_ne (fun h' => by
    rw [h'] at hc
    rw [← hc,← hend] at hlt
    exact lt_irrefl _ hlt)
  refine ⟨n,c,q,hn',by rw [hstart],by rw [hstart],?_,?_,?_,hstep⟩
  · rw [hend,hc,hz]
  · rw [hend,hc]
    linarith only [hh]
  · rw [hend,hc]
    linarith only [hk,hk'']

structure Trace (u : Fin d → ℝ) (x : Stock d) (b : ℝ) where
  n : ℕ
  c : ℕ
  q : ℕ → Point d
  e : ℕ → E
  hc : c < n
  start : (q 0).1 = x
  initial : (q 0).2.1 = b
  closed : (q n).1 = (q c).1
  balanced : (q n).2.1 = (q c).2.1
  drop : (q n).2.2 ≤ (q c).2.2 - 1
  step : ∀ i < n, ∃ r, (q i).1 = G.a (e i) + r ∧ (q (i+1)).1 = G.b (e i) + r ∧
    (q i).2.1 ≤ dot u (G.a (e i)) ∧
    (q (i+1)).2.1 = (q i).2.1 + (dot u (G.b (e i)) - dot u (G.a (e i))) ∧
    (q (i+1)).2.2 = (q i).2.2 + ((G.j (e i):ℝ)-G.i (e i))

theorem trace_of_escape (u : Fin d → ℝ) (x : Stock d) (b : ℝ)
    (h : escapeBudget (G.firing u 0) x b) : Nonempty (G.Trace u x b) := by
  obtain ⟨n,c,q,hc,hs,hi,hz,hm,hd,hstep⟩ := G.chain_of_escape u x b h
  have fire : ∀ i : Fin n, ∃ e : E, ∃ r, (q i).1 = G.a e + r ∧
      (q (i.val+1)).1 = G.b e + r ∧ (q i).2.1 ≤ dot u (G.a e) ∧
      (q (i.val+1)).2.1 = (q i).2.1 + (dot u (G.b e) - dot u (G.a e)) ∧
      (q (i.val+1)).2.2 = (q i).2.2 + ((G.j e:ℝ)-G.i e) := by
    intro i
    obtain ⟨v,h,o,⟨e,r,ha,hb,rfl,rfl,rfl⟩,hv,he,hw⟩ := hstep i i.isLt
    simp only [score,src,dst,zero_mul,zero_add] at hv he
    exact ⟨e,r,ha,hb,hv,he,hw⟩
  choose e he using fire
  refine ⟨⟨n,c,q,fun i => e (if h : i < n then ⟨i,h⟩ else ⟨c,hc⟩),hc,hs,hi,hz,hm,hd,?_⟩⟩
  intro i h
  simpa only [dite_eq_left h] using he ⟨i,h⟩

end Graph
end SharpTailsProofs.Pricing
