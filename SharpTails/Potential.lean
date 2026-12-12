module

public import SharpTails.Glue

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- One enabled reaction from a hidden stock with a signed output counter.
The label e must be listed and its source a(e) available. Its hidden product
is b(e) and its output increment is j(e) minus i(e), with no counter constraint.
The reflexive transitive closure represents all finite words, including the empty word. -/
def outputStep {d E : Type} (edges : (d → ℕ) → Finset E) (a b : E → d → ℕ)
    (i j : E → ℕ) (u v : (d → ℕ) × ℝ) : Prop :=
  ∃ e ∈ edges u.1, a e ≤ u.1 ∧ v.1 = u.1 - a e + b e ∧
    v.2 = u.2 + ((j e : ℝ) - i e)

private theorem shift_output {d E : Type} {edges : (d → ℕ) → Finset E}
    {a b : E → d → ℕ} {i j : E → ℕ} {u v : (d → ℕ) × ℝ}
    (path : Relation.ReflTransGen (outputStep edges a b i j) u v) (c : ℝ) :
    Relation.ReflTransGen (outputStep edges a b i j) (u.1, c + u.2) (v.1, c + v.2) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, he, ha, hb, hj⟩ := step
    refine .tail ih ⟨e, he, ha, hb, ?_⟩
    dsimp only
    rw [hj, add_assoc]

/-- **Theorem 3.1, zero closed output case in Section 5.** In a class S with
legal labels and no edges leaving S, suppose every stock can reach and be reached
from the anchor s. If every closed word from s has zero net output, there is a
potential P whose increment on every edge equals its output. For every log pressure
X and tilt w, exp(-w P) is then a positive test giving equality in (M) for all
coefficient rows. The potential depends on neither the coefficients nor the tilt. -/
theorem zero_output_test {d E : Type} [Fintype d] (edges : (d → ℕ) → Finset E)
    (a b : E → d → ℕ) (i j : E → ℕ) (S : Set (d → ℕ)) (s : d → ℕ)
    (hs : s ∈ S)
    (hclass : ∀ l ∈ S, ∀ e ∈ edges l, a e ≤ l ∧ l - a e + b e ∈ S)
    (hcomm : ∀ l ∈ S, ∃ p q : ℝ,
      Relation.ReflTransGen (outputStep edges a b i j) (s, 0) (l, p) ∧
      Relation.ReflTransGen (outputStep edges a b i j) (l, 0) (s, q))
    (hzero : ∀ r : ℝ, Relation.ReflTransGen (outputStep edges a b i j) (s, 0) (s, r) → r = 0) :
    ∃ P : (d → ℕ) → ℝ, P s = 0 ∧
      (∀ l ∈ S, ∀ e ∈ edges l, P (l - a e + b e) = P l + ((j e : ℝ) - i e)) ∧
      ∀ X w : ℝ, ∃ h : (d → ℕ) → ℝ, (∀ l, h l = exp (-w * P l)) ∧
        (∀ l ∈ S, 0 < h l) ∧ ∀ l ∈ S, ∀ k : E → ℝ, factorialRow edges a b i j X w k l h = 0 := by
  classical
  have choosePath : ∀ l : d → ℕ, ∃ p : ℝ, l ∈ S →
      Relation.ReflTransGen (outputStep edges a b i j) (s, 0) (l, p) := by
    intro l
    by_cases hl : l ∈ S
    · obtain ⟨p, _, hp, _⟩ := hcomm l hl
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => (hl h).elim⟩
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice choosePath
  have uniq (l : d → ℕ) (hl : l ∈ S) (r : ℝ)
      (hr : Relation.ReflTransGen (outputStep edges a b i j) (s, 0) (l, r)) : P l = r := by
    obtain ⟨_, q, _, hq⟩ := hcomm l hl
    have close (t : ℝ)
        (ht : Relation.ReflTransGen (outputStep edges a b i j) (s, 0) (l, t)) : t + q = 0 := by
      apply hzero
      apply ht.trans
      simpa only [add_zero] using shift_output hq t
    exact add_right_cancel ((close (P l) (hP l hl)).trans (close r hr).symm)
  have inc : ∀ l ∈ S, ∀ e ∈ edges l, P (l - a e + b e) = P l + ((j e : ℝ) - i e) := by
    intro l hl e he
    obtain ⟨hlegal, hnext⟩ := hclass l hl e he
    exact uniq _ hnext _ (.tail (hP l hl) ⟨e, he, hlegal, rfl, rfl⟩)
  refine ⟨P, hzero _ (hP s hs), inc, ?_⟩
  intro X w
  refine ⟨fun l => exp (-w * P l), fun _ => rfl, fun _ _ => exp_pos _, ?_⟩
  intro l hl k
  unfold factorialRow
  refine sum_eq_zero fun e he => ?_
  dsimp only
  rw [inc l hl e he, ← exp_add,
    show w * ((j e : ℝ) - i e) + -w * (P l + ((j e : ℝ) - i e)) = -w * P l by ring,
    sub_self, mul_zero]

end SharpTailsProofs
