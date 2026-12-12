module

public import SharpTails.Truncate

/-!
# Restoring a component of a logarithmic price

All price coordinates in this file are multiplied by log pressure. The
telescoping estimate uses the total remaining coefficient at a cut, so no
factor proportional to the number of cuts appears in the error.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

private theorem mass_telescope (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (a i - a (i+1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

private theorem mix_telescopes (m k : ℕ) (a F : ℕ → ℝ) (z ε : ℝ)
    (hk : k ≤ m) (ha : ∀ i, 0 < a i) (hw : ∀ i < m, a (i+1) ≤ a i) (he : 0 ≤ ε)
    (hzero : ∀ i < k, F i = 0)
    (htail : ∀ i, k ≤ i → i < m → |a k * (F i - z)| ≤ ε) :
    |a m * z + ∑ i ∈ range m, (a i - a (i+1)) * F i - a k * z| ≤ ε := by
  let Δ := fun n => a n * z + ∑ i ∈ range n, (a i - a (i+1)) * F i - a k * z
  have bound : ∀ n, k ≤ n → n ≤ m → |a k * Δ n| ≤ (a k - a n) * ε := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      have hs : ∑ i ∈ range k, (a i - a (i+1)) * F i = 0 :=
        sum_eq_zero fun i hi => by rw [hzero i (mem_range.mp hi), mul_zero]
      simp [Δ, hs]
    | succ n hn ih =>
      intro hm
      have h : a k * Δ (n+1) =
          a k * Δ n + (a n - a (n+1)) * (a k * (F n - z)) := by
        dsimp [Δ]
        rw [sum_range_succ]
        ring
      rw [h]
      apply (abs_add_le _ _).trans
      have hw' := sub_nonneg.mpr (hw n hm)
      rw [abs_mul (a n - _), abs_of_nonneg hw']
      apply (add_le_add (ih (by omega))
        (mul_le_mul_of_nonneg_left (htail n hn hm) hw')).trans
      exact le_of_eq (by ring)
  have h := bound m hk le_rfl
  rw [abs_mul, abs_of_pos (ha k)] at h
  exact le_of_mul_le_mul_left
    (h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (ha m).le) he)) (ha k)

private theorem coord_error (T δ D h k U t f : ℝ) (hT : 0 ≤ T)
    (hD : D = δ * T) (hgap : k + δ ≤ h)
    (hU : U ≤ T * k + D / 1000)
    (hp : |t - f| ≤ exp (-T * h + D / 10)) :
    |exp U * (t - f)| ≤ exp (-(899 / 1000) * D) := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith only [hD, hU, mul_le_mul_of_nonneg_left hgap hT]

private theorem compare_slow (a b A B c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B) (hc : 0 ≤ c)
    (h : (a = A ∧ b = B) ∨ B ≤ c ∨ (b = B ∧ A ≤ c)) :
    a - b ≤ A - B + c ∧ |a - b| ≤ |A - B| + c := by
  have h₁ := le_abs_self (A - B)
  have h₂ := neg_le_abs (A - B)
  rcases h with ⟨rfl, rfl⟩ | h | ⟨rfl, h⟩
  · exact ⟨le_add_of_nonneg_right hc, le_add_of_nonneg_right hc⟩
  · rw [abs_le]
    constructor
    · linarith
    constructor <;> linarith [abs_nonneg (A-B)]
  · rw [abs_le]
    constructor
    · linarith
    constructor <;> linarith

private theorem exp_factor (a b c : ℝ) (hc : c ≤ 1 + (b-a)) :
    c * exp a ≤ exp b := by
  have h : c ≤ exp (b-a) := by linarith only [hc, add_one_le_exp (b-a)]
  rw [exp_sub] at h
  exact (le_div_iff₀ (exp_pos a)).mp h

private theorem bound_coord (u D f : ℝ) (hD : 0 ≤ D)
    (hu : u ≤ -D / 2 + D / 1000) (hf : f ≤ exp (D / 40)) :
    exp u * f ≤ exp (-D * (47/100)) := by
  apply (mul_le_mul_of_nonneg_left hf (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith only [hu, hD]

private theorem exp_scale (x y z : ℝ) : exp x * (exp y * z) = exp (x+y) * z := by
  rw [exp_add, mul_assoc]

private theorem compare_scaling (D T s δ H θ j j' M m f g : ℝ)
    (hs : T ≤ s) (hT : 0 ≤ T) (hD : D = δ*T) (hD0 : 0 ≤ D) (hδ : 0 ≤ δ)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 1)
    (hcase : (j = H ∧ j' = H) ∨
      (H = 0 ∧ (j = 0 ∨ j ≤ -δ) ∧ (j' = 0 ∨ j' ≤ -δ)))
    (hM : M ≤ D / 1000) (hm : m ≤ D / 1000)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hf' : f ≤ exp (D/40)) (hg' : g ≤ exp (D/40)) :
    let E := fun t => exp (M+t*((1-θ)*j+θ*j')) * g - exp (m+t*j) * f
    let A := exp ((T-s)*H) * E s
    A ≤ E T + exp (-D * (47/100)) ∧ |A| ≤ |E T| + exp (-D * (47/100)) := by
  intro E A
  rcases hcase with ⟨rfl, he⟩ | ⟨rfl, hj, hj'⟩
  · have h : A = E T := by
      dsimp [A, E]
      rw [mul_sub, exp_scale, exp_scale, he]
      ring_nf
    rw [h]
    exact ⟨le_add_of_nonneg_right (exp_pos _).le, le_add_of_nonneg_right (exp_pos _).le⟩
  · dsimp [A, E]
    rw [mul_zero, exp_zero, one_mul]
    have hj0 : j ≤ 0 := by rcases hj with h | h <;> linarith
    have hj0' : j' ≤ 0 := by rcases hj' with h | h <;> linarith
    have hL : (1-θ)*j + θ*j' ≤ 0 := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) hj0)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) hj0')
    refine compare_slow _ _ _ _ _ (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonpos_right hs hL])) hg)
      (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonpos_right hs hj0])) hf)
      (exp_pos _).le ?_
    rcases hj with rfl | h
    · rcases hj' with rfl | h
      · left
        simp
      · right; right
        refine ⟨by simp, bound_coord _ D _ hD0 ?_ hg'⟩
        have hh : θ*j' ≤ 1/2 * (-δ) :=
          (mul_le_mul_of_nonpos_right hθ hj0').trans (mul_le_mul_of_nonneg_left h (by norm_num))
        linarith only [hD, hM, mul_le_mul_of_nonneg_left hh hT]
    · right; left
      apply bound_coord _ D _ hD0 _ hf'
      linarith only [hD0, hD, hm, mul_le_mul_of_nonneg_left h hT]

private def blend (m : ℕ) (a : ℕ → ℝ) (f : ℝ) (p : ℕ → ℝ) :=
  a m * f + ∑ i ∈ range m, (a i - a (i+1)) * p i

private theorem mix_error (m k : ℕ) (T s δ D U V f g : ℝ) (h F G : ℕ → ℝ)
    (hk : k ≤ m) (hT : 0 ≤ T) (hs : T ≤ s) (hD : D = δ*T)
    (hmono : ∀ i < m, h i ≤ h (i+1))
    (hgap : ∀ i, k ≤ i → i < m → h k + δ ≤ h (i+1))
    (hU : U ≤ s * h k + D / 1000) (hV : V ≤ s * h k + D / 1000)
    (hkill : ∀ i < k, exp U * G i = exp V * F i)
    (hF : ∀ i < m, |F i - f| ≤ exp (-T * h (i+1) + D / 10))
    (hG : ∀ i < m, |G i - g| ≤ exp (-T * h (i+1) + D / 10)) :
    let a := fun i => exp ((T-s)*h i)
    |exp U * blend m a g G - exp V * blend m a f F -
      a k * (exp U * g - exp V * f)| ≤ 2 * exp (-(899 / 1000) * D) := by
  intro a
  have hw : ∀ i < m, a (i+1) ≤ a i := fun i hi =>
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hmono i hi) (by linarith))
  let R := fun i => exp U * G i - exp V * F i
  have hblend : exp U * blend m a g G - exp V * blend m a f F =
      blend m a (exp U * g - exp V * f) R := by
    dsimp [blend, R]
    rw [mul_add, mul_add, mul_sum, mul_sum, add_sub_add_comm, ← sum_sub_distrib]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  rw [hblend]
  refine mix_telescopes m k a R _ _ hk (fun _ => exp_pos _) hw (by positivity)
    (fun i hi => sub_eq_zero.mpr (hkill i hi)) ?_
  intro i hi him
  have hmul : a k * (R i - (exp U * g - exp V * f)) =
      exp ((T-s)*h k + U) * (G i - g) - exp ((T-s)*h k + V) * (F i - f) := by
    dsimp [R, a]
    rw [exp_add, exp_add]
    ring
  rw [hmul, two_mul (exp _)]
  exact (abs_sub _ _).trans (add_le_add
    (coord_error T δ D _ _ _ _ _ hT hD (hgap i hi him) (by linarith only [hU]) (hG i him))
    (coord_error T δ D _ _ _ _ _ hT hD (hgap i hi him) (by linarith only [hV]) (hF i him)))

private def proj (θ : ℝ) (p y : ℕ → ℝ) (i : ℕ) := exp (-θ * p i) * y i

private def clipped (B θ : ℝ) (p y : ℕ → ℝ) (i : ℕ) :=
  if p i ≤ B then proj θ p y i else 0

private theorem clip_mix_error (m : ℕ) (D s J θ U V f g : ℝ) (a p q y z : ℕ → ℝ)
    (hs : 0 ≤ s) (hd : D ≤ s) (hθ : 1/2 ≤ θ)
    (hu : U ≤ J * s + D / 1000) (hv : V ≤ J * s + D / 1000)
    (ha : a 0 = 1) (ham : 0 < a m) (hw : ∀ i < m, a (i+1) ≤ a i)
    (hp : ∀ i < m, 0 ≤ p i) (hq : ∀ i < m, 0 ≤ q i)
    (hy : ∀ i < m, |y i| ≤ exp (D/40)) (hz : ∀ i < m, |z i| ≤ exp (D/40)) :
    let B := 2 * (J+2) * s
    |(exp U * blend m a g (clipped B θ q z) - exp V * blend m a f (clipped B θ p y)) -
      (exp U * blend m a g (proj θ q z) - exp V * blend m a f (proj θ p y))| ≤
        2 * exp (-s) := by
  intro B
  let w := fun i => a i - a (i+1)
  have hsum : ∑ i : Fin m, w i ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range w]
    dsimp [w]
    rw [mass_telescope, ha]
    exact sub_le_self _ ham.le
  have hc := truncate_edge m 1 s D J θ U V (fun i => w i)
    (fun i => q i) (fun i => p i) (fun i => z i) (fun i => y i)
    zero_le_one hs hd hθ hu hv (fun i => sub_nonneg.mpr (hw i i.isLt)) hsum
    (fun i => hq i i.isLt) (fun i => hp i i.isLt)
    (fun i => by rw [mul_one]; exact hz i i.isLt)
    (fun i => by rw [mul_one]; exact hy i i.isLt)
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  have hb : ∀ (P Y : ℕ → ℝ) (r : ℝ), blend m a r (clipped B θ P Y) - blend m a r (proj θ P Y)
      = ∑ i : Fin m, w i * (clipped B θ P Y i - proj θ P Y i) := by
    intro P Y r
    dsimp [blend]
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  rw [hb, hb]
  simpa only [mul_one, clipped, B, proj] using hc

private theorem total_budget (old z v r D s : ℝ) (hD : 100 ≤ D) (hs : D ≤ s)
    (h₁ : z ≤ old + exp (-D * (47/100)))
    (h₂ : |z| ≤ |old| + exp (-D * (47/100)))
    (hv : |v - z| ≤ 2 * exp (-(899/1000)*D))
    (hr : |r - v| ≤ 2 * exp (-s)) :
    r ≤ old + exp (-D/4) ∧ |r| ≤ |old| + exp (-D/4) := by
  have cost : exp (-D * (47/100)) + 2 * exp (-(899/1000)*D) + 2 * exp (-s) ≤ exp (-D/4) := by
    linarith only [exp_factor (-D * (47/100)) (-D/4) 3 (by linarith),
      exp_factor (-(899/1000)*D) (-D/4) 6 (by linarith),
      exp_factor (-s) (-D/4) 6 (by linarith)]
  exact ⟨by linarith only [h₁, cost, (le_abs_self _).trans hv, (le_abs_self _).trans hr],
    by linarith only [h₂, cost, (abs_sub_abs_le_abs_sub _ _).trans hv,
      (abs_sub_abs_le_abs_sub _ _).trans hr]⟩

private theorem fast_zero (θ t j M N p q y z : ℝ)
    (hpot : q - p = N - M) (hy : z = y) :
    exp ((1-θ)*M+θ*N+t*j) * (exp (-θ*q) * z) =
    exp (M+t*j) * (exp (-θ*p) * y) := by
  rw [hy, exp_scale, exp_scale]
  congr 2
  linarith only [congrArg (fun x : ℝ => θ * x) hpot]

private theorem restore_one (m k : ℕ) (s T δ θ j j' M N f g : ℝ) (h p q y z : ℕ → ℝ)
    (hT : 0 ≤ T) (hs : T ≤ s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 100 ≤ δ*T)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 1) (hz0 : h 0 = 0)
    (hgap : ∀ i < m, h i + δ ≤ h (i+1))
    (hm : M ≤ δ*T / 1000) (hn : N ≤ δ*T / 1000) (hk : k ≤ m)
    (hcase : (j = h k ∧ j' = h k) ∨
      (k = 0 ∧ (j = 0 ∨ j ≤ -δ) ∧ (j' = 0 ∨ j' ≤ -δ)))
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hf' : f ≤ exp (δ*T/40)) (hg' : g ≤ exp (δ*T/40))
    (hp : ∀ i < m, 0 ≤ p i) (hq : ∀ i < m, 0 ≤ q i)
    (hy : ∀ i < m, |y i| ≤ exp (δ*T/40)) (hz : ∀ i < m, |z i| ≤ exp (δ*T/40))
    (hpot : ∀ i < k, q i - p i = N - M ∧ z i = y i)
    (hF : ∀ i < m, |exp (-θ*p i)*y i - f| ≤ exp (-T * h (i+1) + δ*T/10))
    (hG : ∀ i < m, |exp (-θ*q i)*z i - g| ≤ exp (-T * h (i+1) + δ*T/10)) :
    let a := fun i => exp ((T-s)*h i)
    let B := 2 * (h m+2) * s
    let E := fun t v w => exp ((1-θ)*M+θ*N+t*((1-θ)*j+θ*j')) * w - exp (M+t*j) * v
    let r := E s (blend m a f (clipped B θ p y)) (blend m a g (clipped B θ q z))
    r ≤ E T f g + exp (-(δ*T)/4) ∧ |r| ≤ |E T f g| + exp (-(δ*T)/4) := by
  intro a B E r
  have mono : ∀ i < m, h i ≤ h (i+1) := fun i hi => by linarith only [hδ, hgap i hi]
  have steps : ∀ i, k ≤ i → i ≤ m → h k ≤ h i := by
    intro i hk'
    induction i, hk' using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n _ ih =>
      intro hnm
      exact (ih (by omega)).trans (mono n hnm)
  have hw : ∀ i < m, a (i+1) ≤ a i := fun i hi =>
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mono i hi) (by linarith))
  have hcase' : (j = h k ∧ j' = h k) ∨
      (h k = 0 ∧ (j = 0 ∨ j ≤ -δ) ∧ (j' = 0 ∨ j' ≤ -δ)) := by
    rcases hcase with he | he
    · exact Or.inl he
    · exact Or.inr ⟨by rw [he.1, hz0], he.2⟩
  have hi : j ≤ h k ∧ j' ≤ h k := by
    rcases hcase' with ⟨rfl, rfl⟩ | ⟨h₀, hj, hj'⟩
    · exact ⟨le_rfl, le_rfl⟩
    · constructor
      · rcases hj with t | t <;> linarith only [t, h₀, hδ]
      · rcases hj' with t | t <;> linarith only [t, h₀, hδ]
  have bound : ∀ u v A, u ≤ A → v ≤ A → (1-θ)*u+θ*v ≤ A := by
    intro u v A hu hv
    linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1-θ),
      mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ θ)]
  have hM := bound _ _ _ hm hn
  have hS := hT.trans hs
  let U := (1-θ)*M+θ*N+s*((1-θ)*j+θ*j')
  let V := M+s*j
  have hU : U ≤ s*h k + δ*T/1000 := by
    dsimp [U]
    linarith only [hM, mul_le_mul_of_nonneg_left (bound _ _ _ hi.1 hi.2) hS]
  have hV : V ≤ s*h k + δ*T/1000 := by
    dsimp [V]
    linarith only [hm, mul_le_mul_of_nonneg_left hi.1 hS]
  have hD : δ*T ≤ s := (mul_le_of_le_one_left hT hδ').trans hs
  have hcmp := compare_scaling (δ*T) T s δ (h k) θ j j' ((1-θ)*M+θ*N) M f g hs hT
    rfl (by positivity) hδ.le hθ hθ' hcase' hM hm hf hg hf' hg'
  have hkill : ∀ i < k, exp U * proj θ q z i = exp V * proj θ p y i := by
    intro i hi'
    have he : j' = j := by
      rcases hcase with hh | hh
      · exact hh.2.trans hh.1.symm
      · omega
    have hu : U = (1-θ)*M+θ*N+s*j := by dsimp [U]; rw [he]; ring
    rw [hu]
    exact fast_zero θ s j M N (p i) (q i) (y i) (z i) (hpot i hi').1 (hpot i hi').2
  have hmix := mix_error m k T s δ (δ*T) U V f g h (proj θ p y) (proj θ q z)
    hk hT hs rfl mono (fun i ki im =>
      (add_le_add_left (steps i ki im.le) δ).trans (hgap i im)) hU hV hkill hF hG
  have hk' : s*h k + δ*T/1000 ≤ h m*s + δ*T/1000 := by
    linarith only [mul_le_mul_of_nonneg_left (steps m hk le_rfl) hS]
  have hc := clip_mix_error m (δ*T) s (h m) θ U V f g a p q y z hS hD hθ
    (hU.trans hk') (hV.trans hk') (by simp [a, hz0]) (exp_pos _) hw hp hq hy hz
  exact total_budget (E T f g) (a k * E s f g)
    (E s (blend m a f (proj θ p y)) (blend m a g (proj θ q z))) r (δ*T) s
    hd hD hcmp.1 hcmp.2 hmix hc

private theorem row_loss {E : Type} (I : Finset E) (W A B : E → ℝ) (D M K : ℝ)
    (hd : 100 ≤ D) (he : ∀ e, B e ≤ A e + exp (-D/4) ∧ |B e| ≤ |A e| + exp (-D/4))
    (hw : ∀ e ∈ I, 0 ≤ W e) (hs : ∑ e ∈ I, W e ≤ exp (D/100))
    (hK : 0 ≤ K) (hM : -D/100 ≤ M-K)
    (hab : ∀ e ∈ I, |A e| ≤ exp (M+K)) (hsave : ∑ e ∈ I, W e * A e ≤ -exp (M-K)) :
    (∀ e ∈ I, |B e| ≤ 2 * exp (M+K)) ∧ ∑ e ∈ I, W e * B e ≤ -exp (M-K)/2 := by
  constructor
  · intro e hi
    rw [two_mul]
    exact (he e).2.trans (add_le_add (hab e hi) (exp_le_exp.mpr (by linarith)))
  apply (sum_le_sum (fun e h => mul_le_mul_of_nonneg_left (he e).1 (hw e h))).trans
  simp_rw [mul_add, sum_add_distrib, ← sum_mul]
  have hcost := mul_le_mul_of_nonneg_right hs (exp_pos (-D/4)).le
  rw [← exp_add] at hcost
  linarith only [hsave, hcost, exp_factor (D/100 + -D/4) (M-K) 2 (by linarith)]

/-- **Section 6, restoration with a finite range.** T and s are the reduced and
restored norms multiplied by log pressure. The m positive cuts h are separated by
δ, starting from h(0)=0. Each edge e from l to r has residual scores M and N in
the same logarithmic units. Positive indices coincide at cut k, otherwise k is
zero and each index is zero or at most −δ. At each cut the inputs are potential
P and the corresponding value Y of f at a chosen minimum. Assume the projection
estimate, size bounds and potential identities through k. The explicit clipped
mixture g is positive. The signed and absolute scaled edge values increase by at
most exp(−δT/4). On any finite row with nonnegative coefficients of total at
most exp(δT/100) and the indicated old bounds, the absolute bound doubles at
most and at least half the negative drift remains. This is one restoration
step given the fast-component data and estimates. -/
theorem restore_scaled {S E : Type} (m : ℕ) (s T δ θ : ℝ) (h : ℕ → ℝ)
    (l r : E → S) (k : E → ℕ) (j j' M N : E → ℝ) (f : S → ℝ) (P Y : S → ℕ → ℝ)
    (hT : 0 ≤ T) (hs : T ≤ s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 100 ≤ δ*T)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 1) (hz0 : h 0 = 0) (hgap : ∀ i < m, h i + δ ≤ h (i+1))
    (hm : ∀ e, M e ≤ δ*T / 1000) (hn : ∀ e, N e ≤ δ*T / 1000) (hk : ∀ e, k e ≤ m)
    (hcase : ∀ e, (j e = h (k e) ∧ j' e = h (k e)) ∨
      (k e = 0 ∧ (j e = 0 ∨ j e ≤ -δ) ∧ (j' e = 0 ∨ j' e ≤ -δ)))
    (hf : ∀ x, 0 < f x ∧ f x ≤ exp (δ*T/40))
    (hp : ∀ x i, i < m → 0 ≤ P x i)
    (hy : ∀ x i, i < m → 0 ≤ Y x i ∧ Y x i ≤ exp (δ*T/40))
    (hpot : ∀ e i, i < k e → P (r e) i - P (l e) i = N e - M e ∧ Y (r e) i = Y (l e) i)
    (hproj : ∀ x i, i < m →
      |exp (-θ*P x i)*Y x i - f x| ≤ exp (-T*h (i+1) + δ*T/10)) :
    let a := fun i => exp ((T-s)*h i)
    let g := fun x => a m * f x + ∑ i ∈ range m, (a i - a (i+1)) *
      (if P x i ≤ 2 * (h m+2) * s then exp (-θ*P x i) * Y x i else 0)
    let D := fun t (u : S → ℝ) e =>
      exp ((1-θ)*M e + θ*N e + t*((1-θ)*j e + θ*j' e)) * u (r e) - exp (M e+t*j e) * u (l e)
    (∀ x, 0 < g x) ∧
    (∀ e, D s g e ≤ D T f e + exp (-(δ*T)/4) ∧ |D s g e| ≤ |D T f e| + exp (-(δ*T)/4)) ∧
    ∀ (I : Finset E) (W : E → ℝ) (C K : ℝ),
      (∀ e ∈ I, 0 ≤ W e) → (∑ e ∈ I, W e) ≤ exp (δ*T/100) →
      0 ≤ K → -(δ*T)/100 ≤ C-K →
      (∀ e ∈ I, |D T f e| ≤ exp (C+K)) → (∑ e ∈ I, W e * D T f e) ≤ -exp (C-K) →
      (∀ e ∈ I, |D s g e| ≤ 2 * exp (C+K)) ∧ (∑ e ∈ I, W e * D s g e) ≤ -exp (C-K)/2 := by
  intro a g D
  have hy' : ∀ x i, i < m → |Y x i| ≤ exp (δ*T/40) := by
    intro x i hi
    rw [abs_of_nonneg (hy x i hi).1]
    exact (hy x i hi).2
  have he : ∀ e, D s g e ≤ D T f e + exp (-(δ*T)/4) ∧
      |D s g e| ≤ |D T f e| + exp (-(δ*T)/4) := by
    intro e
    exact restore_one m (k e) s T δ θ (j e) (j' e) (M e) (N e) (f (l e)) (f (r e)) h
      (P (l e)) (P (r e)) (Y (l e)) (Y (r e)) hT hs hδ hδ' hd hθ hθ' hz0 hgap
      (hm e) (hn e) (hk e) (hcase e) (hf _).1.le (hf _).1.le (hf _).2 (hf _).2
      (hp _) (hp _) (hy' _) (hy' _) (hpot e) (hproj _) (hproj _)
  refine ⟨?_, he, fun I W C K => row_loss I W (D T f) (D s g) (δ*T) C K hd he⟩
  intro x
  apply add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) (hf x).1)
  refine sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr ?_) ?_
  · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (show h i ≤ h (i+1) by linarith only [hgap i (mem_range.mp hi), hδ]) (by linarith))
  · split
    · exact mul_nonneg (exp_pos _).le (hy x i (mem_range.mp hi)).1
    · exact le_rfl

end SharpTailsProofs
