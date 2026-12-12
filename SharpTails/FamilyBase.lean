module

public import SharpTails.Affine
public import Mathlib.Data.Fintype.Perm

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Families
open Finset Real

variable {d : Type} [Fintype d]

abbrev Labels (d : Type) := (d → ℝ) → ℝ → Prop

def typeOfSlope (r : d → ℝ) := fun i => Int.fract (r i)

structure Bounds where
  grid : Finset ℝ
  onset : ℝ
  margin : ℝ
  slack : ℝ
  decay : ℝ
  cap : ℝ
  margin_pos : 0 < margin
  slack_pos : 0 < slack
  decay_pos : 0 < decay
  cap_pos : 0 < cap

def Close (E : (d → ℝ) → ℝ) (p r : d → ℝ) : Prop :=
  ∀ i, |p i - r i| ≤ E (typeOfSlope r)

def Near (F : Labels d) (X : ℝ) (p r : d → ℝ) (c δ : ℝ) : Prop :=
  ∀ s b, F s b → affineCost univ X p r c ≤ affineCost univ X p s b + δ

def Fits (F : Labels d) (E : (d → ℝ) → ℝ) (B : Bounds) (X : ℝ)
    (valid : (d → ℝ) → Prop) : Prop :=
  ∀ r c, F r c → ∀ p δ, valid p → (∀ i, δ ≤ B.slack * exp (-X*p i)) →
    Near F X p r c δ → Close E p r

def Ready (a : ℝ) (E : (d → ℝ) → ℝ) (B : Bounds) : Prop :=
  ∀ (n : ℕ) (X : ℝ), B.onset ≤ X → ∃ F : Labels d,
    (∃ f, F (fun _ => a+n) f) ∧
    (∀ r c, F r c → (∀ i, a+n ≤ r i ∧ Int.fract (r i) ∈ B.grid) ∧
      0 ≤ c ∧ c ≤ B.cap * exp (-X*(a+n+B.decay))) ∧
    Fits F E B X (fun p => ∀ i, a+n-B.margin ≤ p i)

def Centered (a : ℝ) (E : (d → ℝ) → ℝ) (B : Bounds) : Prop :=
  ∀ (n : ℕ) (X : ℝ), B.onset ≤ X → ∃ F : Labels d,
    F (fun _ => a+n) 0 ∧
    (∀ r c, F r c → (∀ i, a+n ≤ r i ∧ Int.fract (r i) ∈ B.grid) ∧
      |c| ≤ B.cap * exp (-X*(a+n+B.decay))) ∧
    Fits F E B X (fun p => ∃ u, (∀ i, p u ≤ p i) ∧ |p u - (a+n)| ≤ B.margin)

theorem floorBound {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ f i := by
  by_cases h : Nonempty ι
  · obtain ⟨i, _, hi⟩ := exists_min_image univ f univ_nonempty
    exact ⟨_, hf i, fun j => hi j (mem_univ _)⟩
  · exact ⟨1, one_pos, fun j => (h ⟨j⟩).elim⟩

theorem upperBound {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∃ b : ℝ, ∀ i, f i ≤ b := by
  by_cases h : Nonempty ι
  · obtain ⟨i, _, hi⟩ := exists_max_image univ f univ_nonempty
    exact ⟨_, fun j => hi j (mem_univ _)⟩
  · exact ⟨1, fun j => (h ⟨j⟩).elim⟩

theorem gridTolerance (E : (d → ℝ) → ℝ) (he : ∀ v, 0 < E v) (G : Finset ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : d → ℝ, (∀ i, Int.fract (r i) ∈ G) → b ≤ E (typeOfSlope r) := by
  classical
  obtain ⟨b, hb, h⟩ := floorBound (fun r : d → G => E (fun i => r i)) (fun _ => he _)
  exact ⟨b, hb, fun r hr => h (fun i => ⟨_, hr i⟩)⟩

abbrev Rest (a : d) := {i : d // i ≠ a}

def insertAt [DecidableEq d] (a : d) (t : ℝ) (v : Rest a → ℝ) (π : Equiv.Perm d) :=
  fun i => if h : π i = a then t else v ⟨π i,h⟩

theorem childTolerance [DecidableEq d] (E : (d → ℝ) → ℝ) (he : ∀ v, 0 < E v)
    (a : d) (t : ℝ) :
    ∃ e : (Rest a → ℝ) → ℝ, (∀ v, 0 < e v) ∧
      ∀ (n : ℕ) v π, 2 * e (typeOfSlope v) ≤ E (typeOfSlope (insertAt a (t+n) v π)) := by
  have h (v : Rest a → ℝ) := floorBound
    (fun π : Equiv.Perm d => E (insertAt a (Int.fract t) v π)) (fun _ => he _)
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice h
  refine ⟨fun v => b v / 2, fun v => half_pos (hb v).1, ?_⟩
  intro n v π
  have heq : typeOfSlope (insertAt a (t+n) v π) =
      insertAt a (Int.fract t) (typeOfSlope v) π := by
    funext i
    dsimp only [typeOfSlope, insertAt]
    split <;> simp [Int.fract_add_natCast]
  rw [heq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (hb _).2 π

theorem projectedCost [DecidableEq d] (a : d) (t X c : ℝ)
    (p : d → ℝ) (v : Rest a → ℝ) (π : Equiv.Perm d) (u : d) (hu : π u = a) :
    affineCost (univ.erase u) X p (insertAt a t v π) c =
      affineCost univ X (fun i : Rest a => p (π.symm i)) v c := by
  unfold affineCost
  congr 1
  symm
  refine sum_bij' (fun (i : Rest a) _ => π.symm i)
    (fun j hj => (⟨π j, fun h => (mem_erase.mp hj).1 (π.injective (h.trans hu.symm))⟩ : Rest a)) ?_ ?_ ?_ ?_ ?_
  · intro i _
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h
    exact i.property ((π.apply_symm_apply i).symm.trans ((congrArg π h).trans hu))
  · exact fun _ _ => mem_univ _
  · intro i _
    exact Subtype.ext (π.apply_symm_apply i)
  · exact fun j _ => π.symm_apply_apply j
  · intro i _
    simp [insertAt, i.property]


theorem constructCenter [DecidableEq d] (a : d) (t : ℝ) (E : (d → ℝ) → ℝ)
    (he : ∀ v, 0 < E v)
    (ih : ∀ e : (Rest a → ℝ) → ℝ, (∀ v, 0 < e v) → ∃ B, Ready t e B) :
    ∃ B, Centered t E B := by
  classical
  obtain ⟨e, he', hsym⟩ := childTolerance E he a t
  obtain ⟨B, hB⟩ := ih e he'
  obtain ⟨ε, hε, tol⟩ := gridTolerance e he' B.grid
  let σ := min ε B.margin
  have hσ : 0 < σ := lt_min hε B.margin_pos
  let C : Bounds := ⟨insert (Int.fract t) B.grid, max B.onset (1/σ), σ,
    min B.slack σ, B.decay, B.cap, hσ, lt_min B.slack_pos hσ, B.decay_pos, B.cap_pos⟩
  refine ⟨C, ?_⟩
  intro n X hX
  obtain ⟨hx, hsep⟩ := max_le_iff.mp hX
  have hpos := (div_le_iff₀ hσ).mp hsep
  have hx' : 0 ≤ X := le_trans (by positivity : 0 ≤ 1/σ) hsep
  have hb : 2 ≤ exp (X*σ) := by linarith [add_one_le_exp (X*σ)]
  obtain ⟨F, ⟨f, hf⟩, size, fit⟩ := hB n X hx
  let G : Labels d := fun r b => ∃ v c π, F v c ∧ r = insertAt a (t+n) v π ∧ b = c - f
  have grid v c (hv : F v c) π i : t+n ≤ insertAt a (t+n) v π i ∧
      Int.fract (insertAt a (t+n) v π i) ∈ C.grid := by
    dsimp only [insertAt, C]
    split
    · rw [Int.fract_add_natCast]
      exact ⟨le_rfl, mem_insert_self _ _⟩
    · next h =>
      have hv' := (size v c hv).1 ⟨π i,h⟩
      exact ⟨hv'.1, mem_insert_of_mem hv'.2⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · refine ⟨_, f, Equiv.refl d, hf, ?_, (sub_self f).symm⟩
    funext i
    dsimp only [insertAt]
    split <;> rfl
  · rintro r b ⟨v,c,π,hv,rfl,rfl⟩
    refine ⟨grid v c hv π, ?_⟩
    dsimp only [C]
    obtain ⟨hf₁, hf₂⟩ := (size _ _ hf).2
    obtain ⟨hc₁, hc₂⟩ := (size _ _ hv).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rintro r b ⟨v,c,π,hv,rfl,rfl⟩ p δ ⟨u,hu,hclose⟩ hδ near
  let i := π.symm a
  let τ := (Equiv.swap i u).trans π
  have ht : τ u = a := by simp [τ,i]
  have hri : insertAt a (t+n) v π i = t+n := by simp [insertAt,i]
  obtain ⟨hlo, project, transfer⟩ := adjoin_center p (insertAt a (t+n) v π) u i G
    X σ δ (t+n) c f hx' hu hri (fun k => (grid v c hv π k).1) hclose hb
    ((hδ i).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le))
    ⟨v,c,τ,hv,rfl,rfl⟩ near
  have lower : σ ≤ e (typeOfSlope v) :=
    (min_le_left _ _).trans (tol v (fun k => ((size v c hv).1 k).2))
  let p' := fun j : Rest a => p (τ.symm j)
  have fit' : Close e p' v := by
    apply fit v c hv p' δ
    · exact fun j => le_trans (sub_le_sub le_rfl (min_le_right _ _)) (hlo _)
    · exact fun j => (hδ (τ.symm j)).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le)
    · intro y d' hy
      have h := project (insertAt a (t+n) y τ) d' (by simp [insertAt,ht]) ⟨y,d',τ,hy,rfl,rfl⟩
      change affineCost _ _ _ (insertAt a (t+n) v τ) _ ≤ _ at h
      rw [projectedCost a _ _ _ _ v τ u ht, projectedCost a _ _ _ _ y τ u ht] at h
      exact h
  have hfit (k : d) (hk : k ≠ u) : |p k - insertAt a (t+n) v τ k| ≤ e (typeOfSlope v) := by
    have hne : τ k ≠ a := fun h => hk (τ.injective (h.trans ht.symm))
    simpa only [insertAt, dite_eq_right hne, p', Equiv.symm_apply_apply] using fit' ⟨τ k,hne⟩
  intro k
  exact (transfer _ lower hfit k).trans (by linarith [hsym n v π])

end SharpTailsProofs.Families
