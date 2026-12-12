module

public import SharpTails.IterData

@[expose] public section

noncomputable section

namespace SharpTailsProofs
namespace Iter

open Real Finset

variable {S E : Type} {F : Rows S E} {z t : Price E} {b : S → ℝ} {L : Limits}

theorem Move.codes (D : Move F z t b L) (i : ℕ) (hi : i < D.m) (x : S) :
    ∃ c : Fin L.L → ℕ, D.P x i = ∑ j, (c j : ℝ) * D.size i j := by
  obtain ⟨n,hn⟩ := exists_nat_ge (D.P x i / L.ρ)
  replace hn := (div_le_iff₀ L.hρ).mp hn
  induction n generalizing x with
  | zero =>
    have hz : D.P x i = 0 := le_antisymm (by simpa using hn) (D.nonneg x i hi)
    exact ⟨fun _ => 0, by simp [hz]⟩
  | succ n ih =>
    rcases (D.nonneg x i hi).eq_or_lt with hz|hp
    · exact ⟨fun _ => 0, by simp [← hz]⟩
    obtain ⟨y,j,_,hj,_⟩ := D.down i hi x hp
    rw [Nat.cast_succ] at hn
    obtain ⟨c,hc⟩ := ih y (by linarith only [hn,hj,D.sizePos i hi j])
    refine ⟨fun k => c k + if k = j then 1 else 0, ?_⟩
    simp [add_mul, sum_add_distrib, ite_mul, ← hc]
    linarith

theorem scale_values (D : Move F z t b L) {g : S → ℝ} {C : ℝ}
    (hg : FiniteValues g (C*(1+t.size))) (a : ℝ) :
    FiniteValues (fun x => exp (a*b x)*g x) ((L.L+C)*(1+t.size)) := by
  classical
  obtain ⟨V,hV,hv⟩ := hg
  refine ⟨(D.values ×ˢ V).image (fun p => exp (a*p.1)*p.2), ?_,
    fun x => mem_image.mpr ⟨(b x,g x),mem_product.mpr ⟨D.cover x,hv x⟩,rfl⟩⟩
  apply le_trans (Nat.cast_le.mpr card_image_le)
  rw [card_product, Nat.cast_mul, add_mul,exp_add]
  refine mul_le_mul ?_ hV (by positivity) (exp_pos _).le
  apply le_trans (Nat.cast_le.mpr D.rangeBound)
  exact le_trans (by nlinarith [t.nonneg] : (L.L:ℝ) ≤ L.L*(1+t.size)+1) (add_one_le_exp _)

def cutMix (D : Move F z t b L) (X θ : ℝ) (f : S → ℝ) (x : S) :=
  let a := fun i => exp ((t.size*X-z.size*X)*D.h i)
  a D.m * f x + ∑ i ∈ range D.m, (a i - a (i+1)) *
    (if X*D.P x i ≤ 2 * (D.h D.m+2) * (z.size*X) then
      exp (-θ*(X*D.P x i)) * f (D.Y x i) else 0)

private theorem prod_cap {n m : ℕ} {C H s : ℝ}
    (hn : (n:ℝ) ≤ exp (C*(1+s))) (hm : (m:ℝ) ≤ exp (H*(1+s))) :
    ((n*m:ℕ):ℝ) ≤ exp ((C+H)*(1+s)) := by
  rw [Nat.cast_mul,add_mul,exp_add]
  exact mul_le_mul hn hm (by positivity) (exp_pos _).le

private theorem pow_cap {n m l : ℕ} {C s : ℝ}
    (hn : (n:ℝ) ≤ exp (C*(1+s))) (hm : m ≤ l) (hc : 0 ≤ C) (hs : 0 ≤ s) :
    ((n^m:ℕ):ℝ) ≤ exp ((l*C)*(1+s)) := by
  rw [Nat.cast_pow,mul_assoc,exp_nat_mul]
  exact (pow_le_pow_left₀ (by positivity) hn m).trans
    (pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) hm)

private theorem add_cap {n : ℕ} {C s : ℝ} (hn : (n:ℝ) ≤ exp (C*(1+s)))
    (hc : 0 ≤ C) (hs : 0 ≤ s) :
    ((n+1:ℕ):ℝ) ≤ exp ((1+C)*(1+s)) := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
  have h : (2:ℝ) ≤ exp (1+s) := le_trans (by linarith) (add_one_le_exp _)
  have h' : 1 ≤ exp (C*(1+s)) := one_le_exp_iff.mpr (by positivity)
  linarith only [hn,h',mul_le_mul_of_nonneg_right h (exp_pos (C*(1+s))).le]

def width (L : Limits) := 2*(L.J+2)/L.ρ+2

def nextCap (L : Limits) (C : ℝ) :=
  L.L + ((L.L+C)+L.L*(1+(L.L*width L+(L.L+C))))

theorem width_pos (L : Limits) : 0 < width L := by
  have := L.hJ
  have := L.hρ
  unfold width
  positivity

theorem nextCap_ge (L : Limits) (C : ℝ) (h : 0 ≤ C) : C ≤ nextCap L C := by
  have := width_pos L
  unfold nextCap
  linarith only [show (0:ℝ) ≤ L.L*(1+(L.L*width L+(L.L+C))) by positivity,
    Nat.cast_nonneg (α := ℝ) L.L]

theorem mix_values (D : Move F z t b L) {f : S → ℝ} {X C : ℝ} (hX : 0 < X)
    (hc : 0 ≤ C) (hf : FiniteValues f ((L.L+C)*(1+t.size))) (a θ : ℝ) :
    FiniteValues (fun x => exp (a*b x)*cutMix D X θ f x) (nextCap L C*(1+z.size)) := by
  classical
  obtain ⟨V,hV,hv⟩ := hf
  let A := D.values.image fun r => exp (a*r)
  let H := 2 * (L.J+2) / L.ρ
  let N := ⌈H * z.size⌉₊
  let w := fun i => exp ((t.size*X-z.size*X)*D.h i)
  have hρ := L.hρ
  have hJ := L.hJ
  have hs := z.nonneg
  have hH : 0 ≤ H := by unfold H; positivity
  have hB : 2*(D.h D.m+2)*(z.size*X) < ((N:ℝ)+1)*(X*L.ρ) := by
    have h := mul_lt_mul_of_pos_right
      (show H*z.size < (N:ℝ)+1 by linarith only [Nat.le_ceil (H*z.size)]) (mul_pos hX hρ)
    have heq : H*z.size*(X*L.ρ) = 2*(L.J+2)*(z.size*X) := by
      unfold H
      field_simp
    rw [heq] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [D.top]) (by positivity)) h
  obtain ⟨R,hR,hr⟩ := truncated_range D.m L.L N θ _ _ (w D.m)
    (fun i => w i.val - w (i.val+1)) A V (fun x => exp (a*b x)) f
    (fun x i => X*D.P x i.val) (fun x i => f (D.Y x i.val))
    (fun i j => X*D.size i.val j) (fun x => mem_image.mpr ⟨_,D.cover x,rfl⟩)
    hv (fun _ _ => hv _) (mul_pos hX hρ) hB
    (fun i j => mul_le_mul_of_nonneg_left (D.sizePos _ i.isLt j) hX.le) (by
      intro x i _
      obtain ⟨c,he⟩ := D.codes _ i.isLt x
      refine ⟨c,?_⟩
      rw [he,mul_sum]
      exact sum_congr rfl fun j _ => by ring)
  refine ⟨R, (Nat.cast_le.mpr hR).trans ?_, fun x => ?_⟩
  · have hA : (A.card:ℝ) ≤ exp (L.L*(1+z.size)) := by
      apply le_trans (Nat.cast_le.mpr (card_image_le.trans D.rangeBound))
      exact le_trans (by nlinarith : (L.L:ℝ) ≤ L.L*(1+z.size)+1) (add_one_le_exp _)
    have hn : ((N+1:ℕ):ℝ) ≤ exp (width L*(1+z.size)) := by
      rw [Nat.cast_add,Nat.cast_one]
      change _ ≤ exp ((H+2)*(1+z.size))
      apply le_trans _ (add_one_le_exp _)
      linarith only [hs,hH,show (N:ℝ) < H*z.size+1 from Nat.ceil_lt_add_one (by positivity)]
    have hv' := hV.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add_right D.shrink 1) (by positivity)))
    have hw := width_pos L
    exact prod_cap hA (prod_cap hv' (pow_cap (add_cap
      (prod_cap (pow_cap hn le_rfl hw.le hs) hv') (by positivity) hs) D.cuts (by positivity) hs))
  · unfold cutMix
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    exact hr x

end Iter
end SharpTailsProofs
