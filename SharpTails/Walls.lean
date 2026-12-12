module

public import SharpTails.Geometry

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset

variable {d : ℕ}

def rationalSpace (U : Submodule ℝ (Fin d → ℝ)) : Prop :=
  ∀ (f : ℝ →ₗ[ℚ] ℝ) (x : Fin d → ℝ), x ∈ U → (fun i => f (x i)) ∈ U

def simplexRay (z : Price d) : Fin d → ℝ := (weight z)⁻¹ • z.val

def axisCone (a : Axis d) : Set (Fin d → ℝ) :=
  {x | (a.D:ℝ) * (∑ i, |x i - a.dir i|) < 1}

theorem axis_open (a : Axis d) : IsOpen (axisCone a) :=
  isOpen_lt (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).abs)) continuous_const

theorem ray_unit (z : Price d) (hz : 0 < weight z) : simplexRay z ∈ unitPrices d := by
  constructor
  · intro i
    exact mul_nonneg (inv_nonneg.mpr hz.le) (z.property i)
  simp only [simplexRay,Pi.smul_apply,smul_eq_mul,← mul_sum]
  exact inv_mul_cancel₀ hz.ne'

theorem ray_inside (z : Price d) (hz : 0 < weight z) (a : Axis d) :
    simplexRay z ∈ axisCone a ↔ (a.D:ℝ) * residual a z < weight z := by
  change (a.D:ℝ) * (∑ i, |simplexRay z i - a.dir i|) < 1 ↔ _
  rw [← mul_lt_mul_iff_right₀ hz, mul_one,mul_left_comm, mul_sum]
  have aux (i) : weight z * |simplexRay z i - a.dir i| =
      |z.val i - weight z*a.dir i| := by
    rw [← abs_of_pos hz,← abs_mul,abs_of_pos hz,mul_sub]
    simp [simplexRay,hz.ne']
  simp only [aux,residual]

def axisWall (a : Axis d) (s : Finset (Fin d)) : Submodule ℝ (Fin d → ℝ) :=
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (a.D:ℝ) * (∑ i, (if i ∈ s then (1:ℝ) else -1) *
        (x i - (∑ j, x j)*a.dir i)) - ∑ i, x i
      map_add' := by
        intro x y
        simp only [Pi.add_apply,sum_add_distrib]
        have e (i) : x i + y i - ((∑ j, x j) + ∑ j, y j)*a.dir i =
            (x i - (∑ j, x j)*a.dir i) + (y i - (∑ j, y j)*a.dir i) := by ring
        simp only [e,mul_add,sum_add_distrib]
        ring
      map_smul' := by
        intro r x
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum]
        have e (i) : (if i ∈ s then (1:ℝ) else -1) *
            (r*x i - r*(∑ j, x j)*a.dir i) =
            r*((if i ∈ s then (1:ℝ) else -1)*(x i - (∑ j, x j)*a.dir i)) := by ring
        simp only [e,← mul_sum]
        ring }
  LinearMap.ker f

theorem wall_iff (a : Axis d) (s : Finset (Fin d)) (x : Fin d → ℝ) :
    x ∈ axisWall a s ↔ (a.D:ℝ) * (∑ i, (if i ∈ s then (1:ℝ) else -1) *
      (x i - (∑ j, x j)*a.dir i)) = ∑ i, x i := by
  exact sub_eq_zero

theorem wall_proper (a : Axis d) (s : Finset (Fin d)) : a.dir ∉ axisWall a s := by
  have e : ∑ i, a.dir i = 1 := a.unit.2
  simp [wall_iff,e]

theorem wall_rational (a : Axis d) (s : Finset (Fin d)) : rationalSpace (axisWall a s) := by
  intro f x hx
  rw [wall_iff] at hx ⊢
  have aux (i) (y : ℝ) : f (y * a.dir i) = f y * a.dir i := by
    simpa [Axis.dir,Rat.smul_def,mul_comm] using f.map_smul (a.q i) y
  have lin (i : Fin d) (y : ℝ) : f ((if i ∈ s then (1:ℝ) else -1) * y) =
      (if i ∈ s then (1:ℝ) else -1) * f y := by split <;> simp
  have eq := congrArg f hx
  simp only [← nsmul_eq_mul,map_nsmul,map_sum,lin,map_sub,aux] at eq
  simpa [nsmul_eq_mul] using eq

theorem reduce_inside (T : ℕ) (z : Price d) (a : Axis d) (hin : simplexRay z ∈ axisCone a)
    (h : (T:ℝ) < weight (reduce T z a)) :
    (∃ s, simplexRay (reduce T z a) ∈ axisWall a s) ∧
      ∀ U : Submodule ℝ (Fin d → ℝ), simplexRay z ∈ U → a.dir ∈ U →
        simplexRay (reduce T z a) ∈ U := by
  have hz : 0 < weight z := lt_of_lt_of_le ((Nat.cast_nonneg T).trans_lt h)
    ((reduce_weight T z a).trans_le (size_le _ _ _))
  have h1 := (ray_inside z hz a).mp hin
  have h2 : (T:ℝ) < (a.D:ℝ) * residual a z := by
    rw [reduce_weight,reducedSize] at h
    exact (lt_max_iff.mp (lt_min_iff.mp h).2).resolve_left (lt_irrefl _)
  have h3 : weight (reduce T z a) = (a.D:ℝ) * residual a (reduce T z a) := by
    rw [residual_eq,reduce_weight,reducedSize,max_eq_right h2.le,min_eq_right h1.le]
  constructor
  · let y := reduce T z a
    have hy : 0 < weight y := (Nat.cast_nonneg T).trans_lt h
    have one : ∑ i, simplexRay y i = 1 := (ray_unit y hy).2
    let s := univ.filter fun i => a.dir i ≤ simplexRay y i
    refine ⟨s,(wall_iff a s (simplexRay y)).mpr ?_⟩
    rw [one]
    have aux (i) : weight y * ((if i ∈ s then (1:ℝ) else -1) *
        (simplexRay y i - 1*a.dir i)) = |y.val i - weight y*a.dir i| := by
      have eq : weight y * (simplexRay y i - a.dir i) = y.val i - weight y*a.dir i := by
        simp [simplexRay,mul_sub,hy.ne']
      rw [← eq,abs_mul,abs_of_pos hy,one_mul]
      by_cases hi : a.dir i ≤ simplexRay y i
      · simp [s,hi,abs_of_nonneg (sub_nonneg.mpr hi)]
      · simp [s,hi,abs_of_neg (sub_neg.mpr (not_le.mp hi))]
    apply mul_left_cancel₀ hy.ne'
    rw [mul_one,mul_left_comm,mul_sum]
    simp only [aux]
    exact h3.symm
  intro U hU hc
  have mz := U.smul_mem (weight z) hU
  simp only [simplexRay,smul_inv_smul₀ hz.ne'] at mz
  exact U.smul_mem _ (U.sub_mem mz (U.smul_mem _ hc))

theorem cone_schedule (G : Axis d → Prop)
    (localCover : ∀ F : Finset (Submodule ℝ (Fin d → ℝ)), (∀ U ∈ F, rationalSpace U) →
      ∀ v ∈ unitPrices d, ∃ a, G a ∧ v ∈ axisCone a ∧
        ∀ U ∈ F, ∀ y ∈ unitPrices d, y ∈ U → y ∈ axisCone a → a.dir ∈ U) :
    ∃ L : List {a // G a}, ∀ (T : ℕ) z, weight (L.foldl (fun x a => reduce T x a.val) z) ≤ T := by
  classical
  let walls := fun a : {a // G a} => univ.image (axisWall a.val)
  refine cone_descent (V := Fin d → ℝ) (X := Price d) (I := {a // G a}) (T := ℕ)
    rationalSpace (by intro f x hx; exact Submodule.mem_top) (unitPrices d)
    (fun U _ => (compact_prices d).inter_right U.closed_of_finiteDimensional)
    simplexRay (fun (T : ℕ) z => weight z ≤ (T:ℝ))
    (fun T z n => ray_unit z ((Nat.cast_nonneg T).trans_lt (not_le.mp n)))
    (fun T z a => reduce T z a.val) (fun a => a.val.dir) (fun a => axisCone a.val)
    walls (fun a => axis_open a.val) ?_ ?_ ?_ ?_ ?_
  · intro i W hW
    obtain ⟨s,_,rfl⟩ := mem_image.mp hW
    exact ⟨wall_proper _ _,fun U hU f x hx => ⟨hU f x hx.1,wall_rational _ _ f x hx.2⟩⟩
  · intro F hF x hx _
    obtain ⟨a,g,h,k⟩ := localCover F hF x hx
    exact ⟨⟨a,g⟩,h,k⟩
  · intro T z i h
    exact (reduce_weight T z i.val).trans_le ((size_le T i.val z).trans h)
  · intro T z i out
    apply reduce_eq
    apply min_eq_left
    by_cases h : 0 < weight z
    · exact le_max_of_le_right (not_lt.mp fun lt => out ((ray_inside z h i.val).mpr lt))
    exact le_max_of_le_left ((not_lt.mp h).trans (Nat.cast_nonneg _))
  · intro T z i h n
    obtain ⟨⟨s,hs⟩,all⟩ := reduce_inside T z i.val h (not_le.mp n)
    exact ⟨⟨_,mem_image_of_mem _ (mem_univ s),hs⟩,fun U _ => all U⟩

end SharpTailsProofs
