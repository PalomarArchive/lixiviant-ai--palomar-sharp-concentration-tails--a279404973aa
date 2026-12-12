module

public import SharpTails.IterWiden
public import SharpTails.PriceRows
public import SharpTails.Residues
public import SharpTails.Centers

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing
namespace Graph

open Real Finset

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

def AxisMoves (a : Axis d) (b : ↥G.active → ℝ) (B δ : ℝ) (T₀ : ℕ) : Prop :=
  0 ≤ B ∧ 0 < δ ∧ (∀ x, |b x| ≤ B) ∧ ∀ T ≥ T₀, ∀ U : Set (Price d),
    finiteTypes (fun u : ↥U => u.val) →
    ∃ H : Iter.Limits, H.B = B ∧ H.δ₀ = δ ∧ ∀ z ∈ U, reduce T z a = z ∨
      Nonempty (Iter.Move G.rows (G.price z) (G.price (reduce T z a)) b H)

variable {Good : Axis d → Prop}

private theorem bounds (rec : {a // Good a} → ↥G.active → ℝ)
    (moves : ∀ a, ∃ B δ T₀, G.AxisMoves a.val (rec a) B δ T₀) (l : List {a // Good a}) :
    ∃ (B δ M : ℝ) (T₀ : ℕ), 0 ≤ B ∧ 0 < δ ∧ 0 ≤ M ∧ ∀ a ∈ l,
      3+2*(a.val.D:ℝ) ≤ M ∧ ∃ B' δ' T', B' ≤ B ∧ δ ≤ δ' ∧ T' ≤ T₀ ∧
        G.AxisMoves a.val (rec a) B' δ' T' := by
  induction l with
  | nil => exact ⟨0,1,0,0,le_rfl,one_pos,le_rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨B,δ,M,T,hB,hδ,hM,h⟩ := ih
    obtain ⟨b,t,n,ha⟩ := moves a
    refine ⟨max b B,min t δ,max (3+2*(a.val.D:ℝ)) M,max n T,
      hB.trans (le_max_right _ _),lt_min ha.2.1 hδ,hM.trans (le_max_right _ _),?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨le_max_left _ _,b,t,n,le_max_left _ _,min_le_left _ _,le_max_left _ _,ha⟩
    obtain ⟨hm,x,y,z,hx,hy,hz,h'⟩ := h i hi
    exact ⟨hm.trans (le_max_right _ _),x,y,z,hx.trans (le_max_right _ _),
      (min_le_right _ _).trans hy,hz.trans (le_max_right _ _),h'⟩

def axisStep (T : ℕ) (z : Price d) (a : {a // Good a}) := reduce T z a.val

private theorem dispatch (rec : {a // Good a} → ↥G.active → ℝ)
    (l : List {a // Good a}) (B δ : ℝ) (T : ℕ) (hB : 0 ≤ B) (hδ : 0 < δ)
    (ht : 1000*(4+(l.length:ℝ)) ≤ δ*T)
    (moves : ∀ a ∈ l, ∃ B' δ' T', B' ≤ B ∧ δ ≤ δ' ∧ T' ≤ T ∧
      G.AxisMoves a.val (rec a) B' δ' T')
    (U : Set (Price d)) (hu : finiteTypes (fun u : ↥U => u.val)) :
    ∃ H : Iter.Limits, H.B = B ∧ H.δ₀ = δ ∧
      ∀ u ∈ U, Iter.Admissible G.rows G.price (axisStep T) rec H l u := by
  induction l generalizing U with
  | nil =>
    refine ⟨⟨B,δ,1,0,0,hB,hδ,one_pos,le_rfl⟩,rfl,rfl,fun u hu pre a post h => ?_⟩
    simp at h
  | cons a l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    let V := (fun z => reduce T z a.val) '' U
    have hv : finiteTypes (fun v : ↥V => v.val) := by
      intro i
      obtain ⟨S,hs,h⟩ := hu.reduce_step T a.val i
      refine ⟨S,hs,?_⟩
      rintro ⟨_,u,hu',rfl⟩
      exact h ⟨u,hu'⟩
    obtain ⟨R,hr,hr',hadm⟩ := ih (by linarith only [ht])
      (fun i hi => moves i (by simp [hi])) V hv
    obtain ⟨b,t,n,hb,hy,hn,ha⟩ := moves a (by simp)
    obtain ⟨L,hl,hl',hmove⟩ := ha.2.2.2 T hn U hu
    let H : Iter.Limits := ⟨B,δ,min R.ρ L.ρ,max R.J L.J,max R.L L.L,hB,hδ,lt_min R.hρ L.hρ,
      R.hJ.trans (le_max_left _ _)⟩
    have w : Iter.Wider R H := ⟨hr.le,hr'.ge,min_le_left _ _,le_max_left _ _,le_max_left _ _⟩
    have w' : Iter.Wider L H := ⟨hl.le.trans hb,hy.trans hl'.ge,min_le_right _ _,
      le_max_right _ _,le_max_right _ _⟩
    refine ⟨H,rfl,rfl,fun u hU pre i post he => ?_⟩
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      by_cases heq : reduce T u a.val = u
      · exact Or.inl heq
      obtain ⟨m⟩ := (hmove u hU).resolve_left heq
      refine Or.inr ⟨m.widen w',?_⟩
      change _ ≤ m.δ*weight (reduce T u a.val)
      rw [reduce_weight]
      by_cases hs : weight u ≤ max (T:ℝ) (a.val.D*residual a.val u)
      · exact False.elim (heq (reduce_eq T u a.val (min_eq_left hs)))
      have hz : (T:ℝ) ≤ reducedSize T a.val u := by
        unfold reducedSize
        rw [min_eq_right (le_of_not_ge hs)]
        exact le_max_left _ _
      have hd : δ ≤ m.δ := w'.δ.trans m.gap
      exact le_trans (by linarith only [ht] : 1000*(4+(l.length:ℝ)) ≤ δ*T)
        (mul_le_mul hd hz (by positivity) (hδ.le.trans hd))
    | cons j pre =>
      obtain ⟨rfl,h⟩ := List.cons.inj he
      exact ((hadm (reduce T u a.val) ⟨u,hU,rfl⟩).widen w) pre i post h

theorem scheduled_bounds (rec : {a // Good a} → ↥G.active → ℝ)
    (stable : locallyStable Good)
    (moves : ∀ a, ∃ B δ T₀, G.AxisMoves a.val (rec a) B δ T₀) :
    ∃ (l : List {a // Good a}) (T : ℕ) (B δ M : ℝ), 0 ≤ B ∧ 0 < δ ∧ 0 ≤ M ∧
      (∀ u, weight (l.foldl (axisStep T) u) ≤ T) ∧
      (∀ a ∈ l, ∀ x, |rec a x| ≤ B) ∧
      (∀ a ∈ l, ∀ u v, priceDist (axisStep T u a) (axisStep T v a) ≤ M*priceDist u v) ∧
      ∀ U : Set (Price d), finiteTypes (fun u : ↥U => u.val) →
      ∃ H : Iter.Limits, H.B = B ∧ H.δ₀ = δ ∧
        ∀ u ∈ U, Iter.Admissible G.rows G.price (axisStep T) rec H l u := by
  obtain ⟨l,hl⟩ := rational_schedule Good stable
  obtain ⟨B,δ,M,T₀,hB,hδ,hM,h⟩ := G.bounds rec moves l
  obtain ⟨N,hN⟩ := exists_nat_ge (1000*(4+(l.length:ℝ))/δ)
  let T := max N T₀
  refine ⟨l,T,B,δ,M,hB,hδ,hM,hl T,?_,?_,G.dispatch rec l B δ T hB hδ ?_ ?_⟩
  · intro a ha x
    obtain ⟨_,_,_,_,hb,_,_,hm⟩ := h a ha
    exact (hm.2.2.1 x).trans hb
  · intro a ha u v
    exact (reduce_lip T a.val u v).trans (mul_le_mul_of_nonneg_right (h a ha).1
      ((abs_nonneg _).trans (weight_lip _ _)))
  · rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp (hN.trans (Nat.cast_le.mpr (le_max_left _ _)))
  · intro a ha
    obtain ⟨_,b,t,n,hb,ht,hn,hm⟩ := h a ha
    exact ⟨b,t,n,hb,ht,hn.trans (le_max_right _ _),hm⟩

end Graph
end SharpTailsProofs.Pricing
