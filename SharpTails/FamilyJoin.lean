module

public import SharpTails.FamilyBase
public import SharpTails.FamilyPeriod

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Families
open Finset Real

variable {d : Type} [Fintype d]

def radius (B : ℝ → Bounds) (t : ℝ) :=
  min (B t).margin (B t).decay / 4

theorem radius_pos (B : ℝ → Bounds) (t : ℝ) : 0 < radius B t :=
  div_pos (lt_min (B t).margin_pos (B t).decay_pos) (by norm_num)

structure Scale {a : ℝ} (B : ℝ → Bounds) (P : Plan a (radius B)) where
  σ : ℝ
  pos : 0 < σ
  upper : σ ≤ 1
  onset : ℝ
  grid : Finset ℝ
  gap : ∀ j, σ ≤ P.u (j%P.N+1) - P.u (j%P.N)
  fit : ∀ j, σ ≤ radius B (P.u (j%P.N))
  residual : ∀ j, σ ≤ (B (P.u (j%P.N))).slack
  included : ∀ j, (B (P.u (j%P.N))).grid ⊆ grid
  bound : ∀ X ≥ onset, 1 ≤ X ∧ 4 ≤ σ * exp (X*σ) ∧
    ∀ j, (B (P.u (j%P.N))).onset ≤ X ∧ 4*(B (P.u (j%P.N))).cap ≤ exp (X*σ)

theorem chooseScale {a : ℝ} (B : ℝ → Bounds) (P : Plan a (radius B)) :
    Nonempty (Scale B P) := by
  classical
  let b (i : Fin P.N) := B (P.u i)
  obtain ⟨s, hs, hlo⟩ := floorBound (fun i : Fin P.N =>
    min 1 (min (P.u (i.val+1) - P.u i.val) (min (radius B (P.u i)) (b i).slack))) (by
      intro i
      have hg := P.step i i.isLt
      exact lt_min one_pos (lt_min (sub_pos.mpr (hg.1.trans hg.2.1))
        (lt_min (radius_pos B _) (b i).slack_pos)))
  obtain ⟨U, hu⟩ := upperBound (fun i => max (b i).onset (4*(b i).cap))
  let idx (j : ℕ) : Fin P.N := ⟨j%P.N, Nat.mod_lt j P.hn⟩
  have hm j := (le_min_iff.mp (hlo (idx j))).2
  refine ⟨s, hs, (le_min_iff.mp (hlo (idx 0))).1,
    max (max 1 U) (max (4/s) U / s), univ.biUnion (fun i => (b i).grid),
    fun j => (le_min_iff.mp (hm j)).1, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · exact (le_min_iff.mp (le_min_iff.mp (hm j)).2).1
  · exact (le_min_iff.mp (le_min_iff.mp (hm j)).2).2
  · intro j v hv
    exact mem_biUnion.mpr ⟨idx j,mem_univ _,hv⟩
  intro X hX
  obtain ⟨h1,h2⟩ := max_le_iff.mp hX
  obtain ⟨hx,hU⟩ := max_le_iff.mp h1
  have he : max (4/s) U ≤ exp (X*s) := by
    linarith [(div_le_iff₀ hs).mp h2, add_one_le_exp (X*s)]
  obtain ⟨he₁,he₂⟩ := max_le_iff.mp he
  refine ⟨hx, by rw [mul_comm]; exact (div_le_iff₀ hs).mp he₁, ?_⟩
  intro j
  obtain ⟨h,h'⟩ := max_le_iff.mp (hu (idx j))
  exact ⟨h.trans hU,h'.trans he₂⟩

private theorem smallOffset {x y Δ X σ C c : ℝ} (hX : 0 ≤ X) (hs : y + σ ≤ x + Δ)
    (hC : 4*C ≤ exp (X*σ)) (hc : |c| ≤ C * exp (-X*(x + Δ))) :
    -exp (-X*y)/4 ≤ c ∧ c ≤ exp (-X*y)/4 := by
  have hu : 4*|c| ≤ exp (-X*y) := by
    calc
      _ ≤ (4*C) * exp (-X*(x+Δ)) := by linarith
      _ ≤ exp (X*σ) * exp (-X*(x+Δ)) :=
        mul_le_mul_of_nonneg_right hC (exp_pos _).le
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; nlinarith
  exact ⟨by linarith [neg_le_abs c],by linarith [le_abs_self c]⟩

theorem joinCenters [Nonempty d] (E : (d → ℝ) → ℝ) (a : ℝ)
    (B : ℝ → Bounds) (H : ∀ t, Centered t E (B t)) :
    ∃ D, Ready a E D := by
  classical
  obtain ⟨P⟩ := planExists a _ (radius_pos B)
  obtain ⟨S⟩ := chooseScale B P
  have hS := S.pos
  let D : Bounds := ⟨S.grid, max S.onset (4*((Fintype.card d : ℝ)+1)/S.σ),
    S.σ, S.σ/2, P.v 0-P.u 0, 2*(P.N : ℝ)+2, hS, half_pos hS,
    sub_pos.mpr (P.step 0 P.hn).1, by positivity⟩
  refine ⟨D, ?_⟩
  intro n X hX
  obtain ⟨ho, hd⟩ := max_le_iff.mp hX
  obtain ⟨hx, hsep, hbound⟩ := S.bound X ho
  have hdim : 4*((Fintype.card d : ℝ)+1) ≤ exp (X*S.σ) := by
    linarith [(div_le_iff₀ hS).mp hd, add_one_le_exp (X*S.σ)]
  let t := P.center n
  let q := P.cut n
  let b (j) := P.u (j%P.N)
  let o (j : ℕ) := (∑ k ∈ range P.N, exp (-X*q (j+k))) / (1-exp (-X))
  obtain ⟨diff, _⟩ := periodic_offsets q P.N X P.hn hx (P.monoCut n) (P.periodic n)
  have hlower (j) : exp (-X*q j) ≤ o j := by
    have hp : 0 < 1-exp (-X) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    have hz : 0 ≤ o (j+1) := div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) hp.le
    exact le_trans (le_of_eq (diff j).symm) (sub_le_self _ hz)
  have hupp (j) : o j ≤ (2*(P.N : ℝ)+1) * exp (-X*q j) := by
    have g := (periodic_offsets q P.N X P.hn hx (P.monoCut n) (P.periodic n)).2
      j 0 0 0 le_rfl le_rfl le_rfl le_rfl (by rw [mul_zero]; exact (exp_pos _).le)
    simpa only [sub_zero,add_zero] using g.2.2
  have hmid j := H (b j) (n+j/P.N) X (hbound j).1
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice hmid
  let G : Labels d := fun r c => ∃ j e, F j r e ∧ c = o j + e
  have flat j : F j (fun _ => t j) 0 := (hF j).1
  have hcost j r c (hf : F j r c) :
      -exp (-X*q j)/4 ≤ c ∧ c ≤ exp (-X*q j)/4 := by
    have hc := ((hF j).2.1 r c hf).2
    have hg : q j + S.σ ≤ t j + (B (b j)).decay := by
      have h := (P.stepAll n j).2.2.1
      have hs := S.fit j
      change q j - t j < radius B (b j) at h
      change S.σ ≤ radius B (b j) at hs
      have hr : radius B (b j) ≤ (B (b j)).decay/4 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [(B (b j)).decay_pos]
    exact smallOffset (by linarith) hg (hbound j).2 hc
  have hstep j : S.σ ≤ t (j+1)-t j ∧ t (j+1)-t j ≤ 1 := by
    refine ⟨?_, P.sep_le_one n j⟩
    dsimp only [t]
    rw [P.next, Plan.center, add_sub_add_right_eq_sub]
    exact S.gap j
  refine ⟨G, ?_, ?_, ?_⟩
  · refine ⟨o 0+0,0,0,?_,rfl⟩
    simpa only [t,P.initial] using flat 0
  · rintro r c ⟨j,e,hf,rfl⟩
    obtain ⟨lo,hi⟩ := hcost _ _ _ hf
    constructor
    · intro i
      obtain ⟨ht,hg⟩ := ((hF j).2.1 r e hf).1 i
      have hmon : Monotone t := monotone_nat_of_le_succ fun k =>
        sub_nonneg.mp (hS.le.trans (hstep k).1)
      have h0 : t 0 = a+n := P.initial n
      exact ⟨(h0.ge.trans (hmon (Nat.zero_le j))).trans ht, S.included j hg⟩
    · have hup := hupp j
      have hzero : q 0 = a+n+D.decay := by
        dsimp only [q,Plan.cut,D]
        simp only [Nat.zero_mod,Nat.zero_div,Nat.add_zero,P.start]
        ring
      have he : exp (-X*q j) ≤ exp (-X*(a+n+D.decay)) := by
        rw [← hzero]
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (P.monoCut n (Nat.zero_le j)) (by linarith))
      refine ⟨by linarith [hlower j,exp_pos (-X*q j)],?_⟩
      exact le_trans (by dsimp only [D]; linarith [exp_pos (-X*q j)] :
        o j + e ≤ D.cap * exp (-X*q j)) (mul_le_mul_of_nonneg_left he D.cap_pos.le)
  rintro r c ⟨j,e,hf,rfl⟩ p δ hvalid hδ hnear
  obtain ⟨u,_,hmin⟩ := exists_min_image univ p univ_nonempty
  have ht : ∀ i, t j ≤ r i := fun i => (((hF j).2.1 r e hf).1 i).1
  have hcut k : t k ≤ q k ∧ q k ≤ t (k+1) :=
    ⟨(P.stepAll n k).1.le,(P.stepAll n k).2.1.le⟩
  obtain ⟨high,low,loc⟩ := periodic_band p r u j F t q o X S.σ δ S.σ e
    (by linarith) hS S.upper (fun i => hmin i (mem_univ _)) (hδ u) hsep hdim hstep
    hcut diff flat ht (hcost j r e hf).1 (fun k y c hy => hnear _ _ ⟨k,c,hy,rfl⟩)
  apply (hF j).2.2 r e hf p δ _ _ loc
  · refine ⟨u,fun i => hmin i (mem_univ _), ?_⟩
    change |p u - t j| ≤ (B (b j)).margin
    have hm : radius B (b j) ≤ (B (b j)).margin / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hs : S.σ ≤ radius B (b j) := S.fit j
    refine abs_le.mpr ⟨?_,?_⟩
    · cases j with
      | zero =>
        have ht0 : t 0 = a+n := P.initial n
        have hh : a+n-S.σ ≤ p u := hvalid u
        linarith
      | succ k =>
        have hprev : t (k+1) - q k < radius B (b (k+1)) := (P.stepAll n k).2.2.2
        linarith [low k rfl]
    · have hnext : q j - t j < radius B (b j) := (P.stepAll n j).2.2.1
      linarith
  · intro i
    exact (hδ i).trans (mul_le_mul_of_nonneg_right
      (le_trans (half_le_self hS.le) (S.residual j)) (exp_pos _).le)

end SharpTailsProofs.Families

