module

public import SharpTails.Affine

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Families
open Finset Real

private theorem finiteChain (a b : ℝ) (ρ : ℝ → ℝ)
    (h : Relation.ReflTransGen (fun s t => ∃ q : ℝ,
      s < q ∧ q < t ∧ q - s < ρ s ∧ t - q < ρ t) a b) :
    ∃ (N : ℕ) (t q : ℕ → ℝ), t 0 = a ∧ t N = b ∧
      ∀ k < N, t k < q k ∧ q k < t (k+1) ∧ q k - t k < ρ (t k) ∧
        t (k+1) - q k < ρ (t (k+1)) := by
  induction h with
  | refl => exact ⟨0,fun _ => a,fun _ => a,rfl,rfl,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | @tail b c _ h ih =>
    obtain ⟨N,t,q,ha,hb,hk⟩ := ih
    obtain ⟨u,hu⟩ := h
    refine ⟨N+1,fun i => if i ≤ N then t i else c,fun i => if i < N then q i else u,
      by simp [ha], by simp, ?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|hl
    · subst i
      simpa [hb] using hu
    · simpa [hl,hl.le,show i+1 ≤ N by omega] using hk i hl

structure Plan (a : ℝ) (r : ℝ → ℝ) where
  N : ℕ
  hn : 0 < N
  u : ℕ → ℝ
  v : ℕ → ℝ
  start : u 0 = a
  stop : u N = a + 1
  step : ∀ k < N, u k < v k ∧ v k < u (k+1) ∧ v k - u k < r (u k) ∧
    u (k+1) - v k < r (u ((k+1)%N))

theorem planExists (a : ℝ) (r : ℝ → ℝ) (hr : ∀ b, 0 < r b) :
    Nonempty (Plan a r) := by
  classical
  let ρ := fun x => if x = a+1 then r a else r x
  have hpos (t) : 0 < ρ t := by dsimp only [ρ]; split <;> apply hr
  obtain ⟨N,t,q,ha,hb,hk⟩ := finiteChain a (a+1) ρ
    (center_chain a _ ρ (by linarith) (fun z _ => hpos z))
  have hN : 0 < N := by
    by_contra! h
    rw [show N = 0 by omega] at hb
    linarith
  have bound (k : ℕ) (hle : k ≤ N) : t k ≤ a+1 := by
    induction hle using Nat.decreasingInduction with
    | self => exact hb.le
    | of_succ i hi ih => exact ((hk i hi).1.trans (hk i hi).2.1).le.trans ih
  have reduce (k : ℕ) (hl : k < N) : ρ (t k) = r (t k) := by
    have hlt := ((hk k hl).1.trans (hk k hl).2.1).trans_le (bound _ hl)
    exact ite_eq_right hlt.ne
  refine ⟨N,hN,t,q,ha,hb,?_⟩
  intro k hl
  obtain ⟨h1,h2,h3,h4⟩ := hk k hl
  rw [reduce k hl] at h3
  refine ⟨h1,h2,h3,?_⟩
  rcases (show k+1 ≤ N by omega).eq_or_lt with he | hl'
  · rw [he,Nat.mod_self,ha,hb]
    simpa [ρ,he,hb] using h4
  · rw [Nat.mod_eq_of_lt hl', ← reduce _ hl']
    exact h4


namespace Plan
variable {a : ℝ} {r : ℝ → ℝ} (P : Plan a r)

def center (n j : ℕ) := P.u (j%P.N) + ((n + j/P.N : ℕ) : ℝ)
def cut (n j : ℕ) := P.v (j%P.N) + ((n + j/P.N : ℕ) : ℝ)

theorem initial (n : ℕ) : P.center n 0 = a + n := by simp [center,P.start]

theorem next (n j : ℕ) : P.center n (j+1) =
    P.u (j%P.N+1) + ((n + j/P.N : ℕ) : ℝ) := by
  have hp := P.hn
  have h : j+1 = (j%P.N+1) + P.N * (j/P.N) := by linarith [Nat.mod_add_div j P.N]
  unfold center
  rw [h, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp]
  rcases (show j%P.N+1 ≤ P.N from Nat.mod_lt j hp).eq_or_lt with he | hl
  · rw [he,Nat.mod_self,Nat.div_self hp,P.start,P.stop]
    push_cast
    ring
  · rw [Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl,zero_add]

theorem periodic (n j : ℕ) : P.cut n (j+P.N) = P.cut n j + 1 := by
  simp only [cut, Nat.add_mod_right, Nat.add_div_right _ P.hn]
  push_cast
  ring

theorem stepAll (n j : ℕ) :
    P.center n j < P.cut n j ∧ P.cut n j < P.center n (j+1) ∧
    P.cut n j - P.center n j < r (P.u (j%P.N)) ∧
    P.center n (j+1) - P.cut n j < r (P.u ((j+1)%P.N)) := by
  obtain ⟨h1,h2,h3,h4⟩ := P.step (j%P.N) (Nat.mod_lt j P.hn)
  rw [P.next]
  dsimp only [center,cut]
  rw [Nat.mod_add_mod] at h4
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem monoCut (n : ℕ) : Monotone (P.cut n) := by
  exact monotone_nat_of_le_succ fun j =>
    ((P.stepAll n j).2.1.trans (P.stepAll n (j+1)).1).le

theorem sep_le_one (n j : ℕ) : P.center n (j+1) - P.center n j ≤ 1 := by
  have hm : Monotone (P.center n) := monotone_nat_of_le_succ fun k =>
    ((P.stepAll n k).1.trans (P.stepAll n k).2.1).le
  have h := hm (show j+1 ≤ j+P.N by have := P.hn; omega)
  have h' : P.center n (j+P.N) = P.center n j + 1 := by
    simp only [center, Nat.add_mod_right, Nat.add_div_right _ P.hn]
    push_cast
    ring
  rw [h'] at h
  linarith

end Plan
end SharpTailsProofs.Families
