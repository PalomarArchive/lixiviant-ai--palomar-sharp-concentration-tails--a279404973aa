module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.Minimal
public import Mathlib.Order.Antichain

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

theorem basis_below {S : Type} [PartialOrder S] [WellQuasiOrderedLE S] (P : S → Prop) :
    ∃ B : Set S, B.Finite ∧ (∀ x ∈ B, P x) ∧ ∀ x, P x → ∃ y ∈ B, y ≤ x := by
  refine ⟨{x | Minimal P x}, WellQuasiOrderedLE.finite_of_isAntichain
    (setOfPred_minimal_antichain P), fun x hx => hx.1, ?_⟩
  intro x hx
  obtain ⟨y, hy, hm⟩ := exists_minimal_le_of_wellFoundedLT P x hx
  exact ⟨y, hm, hy⟩

/-- A listed pair of communicating endpoints may be translated by any unused stock.
The same pair must also be enabled at the original stock y. -/
def listedStep {d : ℕ} (L : Set ((Fin d → ℕ) × (Fin d → ℕ))) (y u v : Fin d → ℕ) : Prop :=
  ∃ p ∈ L, p.1 ≤ y ∧ ∃ r, u = p.1 + r ∧ v = p.2 + r

/-- Section 5.2. For any communication equivalence stable under translation,
one finite list of communicating pairs generates a path between any two
communicating stocks. Every pair used along the path is separately available
at the initial stock. The list is independent of population and potential. -/
theorem finite_moves {d : ℕ} (R : (Fin d → ℕ) → (Fin d → ℕ) → Prop)
    (eqv : Equivalence R) (lift : ∀ x y r, R x y → R (x+r) (y+r)) :
    ∃ L : Set ((Fin d → ℕ) × (Fin d → ℕ)), L.Finite ∧ (∀ p ∈ L, R p.1 p.2) ∧
      ∀ y z, R y z → Relation.ReflTransGen (listedStep L y) y z := by
  let P := fun t : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) => t.2.1 ≠ t.2.2 ∧ R (t.1 + t.2.1) (t.1 + t.2.2)
  let f := fun t : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) => (t.1 + t.2.1, t.1 + t.2.2)
  obtain ⟨B, hB, valB, cov⟩ := basis_below P
  let L := f '' B
  refine ⟨L, hB.image f, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (valB t ht).2
  intro y z h
  suffices aux : ∀ ab : (Fin d → ℕ) × (Fin d → ℕ), ∀ C : Fin d → ℕ, C + ab.1 = y → R y (C + ab.2) →
      Relation.ReflTransGen (listedStep L y) y (C + ab.2) by
    simpa using aux (y,z) 0 (zero_add _) (by simpa)
  intro ab
  induction ab using (wellFounded_lt (α := (Fin d → ℕ) × (Fin d → ℕ))).induction with
  | h ab ih =>
    obtain ⟨a,b⟩ := ab
    intro C e hab
    change C + a = y at e
    change R y (C + b) at hab
    by_cases he : a = b
    · change Relation.ReflTransGen (listedStep L y) y (C+b)
      rw [← he, e]
    obtain ⟨⟨c,u,v⟩, hm, hle⟩ := cov (C,a,b) ⟨he,by simpa only [e] using hab⟩
    have hc : c ≤ C := hle.1
    have hu : u ≤ a := hle.2.1
    have hv : v ≤ b := hle.2.2
    have hne : u ≠ v := (valB _ hm).1
    have lt : (a-u,b-v) < (a,b) := by
      apply lt_of_le_not_ge
      · exact ⟨fun i => Nat.sub_le _ _,fun i => Nat.sub_le _ _⟩
      intro hg
      apply hne
      funext i
      have h1 : a i ≤ a i - u i := hg.1 i
      have h2 : b i ≤ b i - v i := hg.2 i
      have hu1 : u i ≤ a i := hu i
      have hv1 : v i ≤ b i := hv i
      omega
    let r := C-c+(b-v)
    have e1 : c+u+r = C+u+(b-v) := by
      funext i
      simp only [r, Pi.add_apply, Pi.sub_apply]
      have hc1 : c i ≤ C i := hc i
      omega
    have e2 : c+v+r = C+b := by
      funext i
      simp only [r, Pi.add_apply, Pi.sub_apply]
      have hc1 : c i ≤ C i := hc i
      have hv1 : v i ≤ b i := hv i
      omega
    have hstep : R (c+u+r) (c+v+r) := lift _ _ r (valB _ hm).2
    rw [e1,e2] at hstep
    have hy : C+u+(a-u) = y := by
      rw [← e]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      have hu1 : u i ≤ a i := hu i
      omega
    have en : c+u ≤ y := e ▸ add_le_add hc hu
    exact (ih (a-u,b-v) lt (C+u) hy (eqv.trans hab (eqv.symm hstep))).tail
      ⟨f (c,u,v), ⟨_,hm,rfl⟩, en, r, e1.symm, e2.symm⟩

/-- Section 5.2. A stock with no descending listed move minimizes every
translation-invariant increment potential on its class. Every other minimum
is reachable from it by listed moves of zero endpoint increment. -/
theorem descent_or_flat {d : ℕ} (R : (Fin d → ℕ) → (Fin d → ℕ) → Prop)
    (L : Set ((Fin d → ℕ) × (Fin d → ℕ))) (P : (Fin d → ℕ) → ℝ)
    (pairs : ∀ p ∈ L, R p.1 p.2)
    (paths : ∀ y z, R y z → Relation.ReflTransGen (listedStep L y) y z)
    (shift : ∀ a b r, R a b → P (b+r) - P (a+r) = P b - P a)
    (y : Fin d → ℕ) (test : ∀ p ∈ L, p.1 ≤ y → P y ≤ P (p.2 + (y - p.1))) :
    ∀ z, R y z → P y ≤ P z ∧ (P z = P y →
      Relation.ReflTransGen (fun u v => listedStep L y u v ∧ P v = P u) y z) := by
  intro z hz
  have path := paths y z hz
  clear hz
  induction path with
  | refl => exact ⟨le_rfl,fun _ => .refl⟩
  | @tail u v _ edge ih =>
    have step : P u ≤ P v := by
      obtain ⟨p,hp,he,r,rfl,rfl⟩ := edge
      have eq : p.1 + (y - p.1) = y := by
        funext i
        exact Nat.add_sub_of_le (he i)
      have ht := test p hp he
      have h0 := shift _ _ (y - p.1) (pairs p hp)
      rw [eq] at h0
      linarith [shift _ _ r (pairs p hp)]
    exact ⟨ih.1.trans step,fun e => (ih.2 (by linarith [ih.1])).tail
      ⟨edge,by linarith [ih.1]⟩⟩

end SharpTailsProofs

