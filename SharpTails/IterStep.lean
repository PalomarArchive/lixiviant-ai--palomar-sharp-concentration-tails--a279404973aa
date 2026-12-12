module

public import SharpTails.IterTransport

@[expose] public section

noncomputable section

namespace SharpTailsProofs
namespace Iter

open Real Finset

variable {S E : Type} {F : Rows S E} {z t : Price E} {b : S → ℝ} {L : Limits}

variable {X θ η K C : ℝ} {B g : S → ℝ} {D : Move F z t b L}

theorem reduced_sum (D : Move F z t b L) (X θ : ℝ) (p : Price E)
    (hu : ∀ e, p.u e = D.M e+p.size*D.v e) (hv : ∀ e, p.v e = D.N e+p.size*D.v' e)
    (g : S → ℝ) (x : S) (c : E → ℝ) :
    ∑ e ∈ F.I x, c e * reduced D X θ (p.size*X) (scale b (p.size*X) θ g) e =
      exp (-((1-θ)*(p.size*X)*b x)) * ∑ e ∈ F.I x, c e * drift F p X θ g e := by
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [drift_scale D X θ p hu hv,F.src x e he,mul_left_comm]

theorem Room.scaled_row (r : Room D X θ η K C B) (q : Test F t X θ η K C B g) :
    let f := scale b (t.size*X) θ g
    let f' := cutMix D X θ f
    let A := fun x => B x-(1-θ)*(t.size*X)*b x
    (∀ x, 0 < f' x) ∧ ∀ x (c : E → ℝ),
      (∀ e ∈ F.I x, exp (-η*X) ≤ c e ∧ c e ≤ exp (η*X)) →
      (∀ e ∈ F.I x, |reduced D X θ (z.size*X) f' e| ≤ 2 * exp (A x+K*X)) ∧
      (∑ e ∈ F.I x, c e * reduced D X θ (z.size*X) f' e) ≤ -exp (A x-K*X)/2 := by
  intro f f' A
  have hX : 0 < X := by linarith only [r.large]
  have hp : ∀ x, 0 < f x := fun x => mul_pos (exp_pos _) (q.pos x)
  have hK : X ≤ K*X := by simpa using mul_le_mul_of_nonneg_right r.Kpos hX.le
  obtain ⟨hpos,_,hrow⟩ := restore_scaled D.m (z.size*X) (t.size*X) D.δ θ D.h
    F.l F.r D.k (fun e => D.v e-b (F.l e)) (fun e => D.v' e-b (F.r e))
    (fun e => X*D.M e) (fun e => X*D.N e) f (fun x i => X*D.P x i)
    (fun x i => f (D.Y x i)) (mul_nonneg t.nonneg hX.le)
    (mul_le_mul_of_nonneg_right D.shrink hX.le) (L.hδ.trans_le D.gap) D.unit
    (show 100 ≤ amp D X by linarith only [r.largeD]) r.half r.unit D.zero D.sep
    (fun e => by linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (D.small e).1).2 hX.le])
    (fun e => by linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (D.small e).2).2 hX.le])
    D.level D.indices (fun x => ⟨hp x,r.attained q x⟩)
    (fun x i hi => mul_nonneg hX.le (D.nonneg x i hi))
    (fun _ _ _ => ⟨(hp _).le,r.attained q _⟩)
    (fun e i hi => by
      obtain ⟨h,h'⟩ := D.exactFast e i hi
      rw [← mul_sub,h,h',mul_sub]
      exact ⟨rfl,rfl⟩)
    (fun x i hi => r.project q i hi x)
  refine ⟨hpos,fun x c hc => hrow (F.I x) c (A x) (K*X)
    (fun e he => (exp_pos _).le.trans (hc e he).1) ?_ (hX.le.trans hK)
    (r.budget_bounds x).1 ?_ ?_⟩
  · apply le_trans (sum_le_card_nsmul _ _ _ fun e he => (hc e he).2)
    rw [nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (F.card x)).trans r.rows) (exp_pos _).le)
    rw [← exp_add]
    apply exp_le_exp.mpr
    change _ ≤ amp D X/100
    linarith only [r.big,hK,hX,mul_le_mul_of_nonneg_right r.eta' hX.le]
  · intro e he
    have h := r.old_edge q e
    rw [F.src x e he] at h
    exact h
  · change (∑ e ∈ F.I x, c e * reduced D X θ (t.size*X) f e) ≤ _
    rw [reduced_sum D X θ t D.srcT D.dstT]
    apply le_trans (mul_le_mul_of_nonneg_left (q.row x c hc) (exp_pos _).le)
    rw [mul_neg,← exp_add]
    exact neg_le_neg (exp_le_exp.mpr (by unfold A; linarith))

theorem step_test (r : Room D X θ η K C B) (q : Test F t X θ η K C B g) :
    ∃ u, Test F z X θ η (K+1) (nextCap L C)
      (fun x => B x + (1-θ)*(z.size-t.size)*X*b x) u := by
  let f := scale b (t.size*X) θ g
  let f' := cutMix D X θ f
  let u := fun x => exp (-(θ*(z.size*X))*b x)*f' x
  have hX : 0 < X := by linarith only [r.large]
  have h2 : 2 ≤ exp X := le_trans (by linarith only [r.large]) (add_one_le_exp _)
  have heq : scale b (z.size*X) θ u = cutMix D X θ (scale b (t.size*X) θ g) := by
    funext x
    unfold scale u
    rw [← mul_assoc, ← exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul]
    rfl
  obtain ⟨hp,hr⟩ := r.scaled_row q
  refine ⟨u,fun x => mul_pos (exp_pos _) (hp x),
    mix_values D hX r.cap (scale_values D q.finite (θ*(t.size*X))) (-(θ*(z.size*X))) θ,
    fun e => ?_,fun x c hc => ?_⟩
  · have hη := mul_nonneg r.eta hX.le
    have h := (hr (F.l e) (fun _ => 1) (fun _ _ => ⟨exp_le_one_iff.mpr
      (by linarith only [hη]),one_le_exp_iff.mpr hη⟩)).1 e (F.enabled e)
    rw [← heq,drift_scale D X θ z D.srcZ D.dstZ,abs_mul,abs_of_pos (exp_pos _)] at h
    apply (mul_le_mul_iff_right₀ (exp_pos (-((1-θ)*(z.size*X)*b (F.l e))))).mp
    apply h.trans
    apply le_trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  · have h := (hr x c hc).2
    rw [← heq,reduced_sum D X θ z D.srcZ D.dstZ] at h
    apply (mul_le_mul_iff_right₀ (exp_pos (-((1-θ)*(z.size*X)*b x)))).mp
    apply h.trans
    rw [mul_neg,neg_div,neg_le_neg_iff,← exp_add,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply le_trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)

theorem Test.weaken (q : Test F t X θ η K C B g) {α k c : ℝ} (hX : 0 ≤ X)
    (hα : α ≤ η) (hk : K ≤ k) (hc : C ≤ c) : Test F t X θ α k c B g := by
  obtain ⟨V,hV,hv⟩ := q.finite
  have h := mul_le_mul_of_nonneg_right hk hX
  have h' := mul_le_mul_of_nonneg_right hα hX
  refine ⟨q.pos,⟨V,hV.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hc (by linarith only [t.nonneg]))),hv⟩,
    fun e => (q.individual e).trans (exp_le_exp.mpr (by linarith only [h])),fun x w hw => ?_⟩
  exact (q.row x w (fun e he => ⟨(exp_le_exp.mpr (by linarith only [h'])).trans (hw e he).1,
    (hw e he).2.trans (exp_le_exp.mpr h')⟩)).trans
    (neg_le_neg (exp_le_exp.mpr (by linarith only [h])))

def threshold (F : Rows S E) (L : Limits) (C : ℝ) :=
  max (max 2 (2/L.ρ)) (max (max (F.L:ℝ) L.L) (60*(L.L+C)/L.δ₀))

theorem room_of_large {ε : ℝ} (D : Move F z t b L) (hδ : 1000*K ≤ D.δ*t.size)
    (hX : threshold F L C ≤ X) (hc : 0 ≤ C) (hk : 1 ≤ K) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (heB : ε*L.B ≤ L.δ₀/1000) (ha : 0 ≤ η) (ha' : η ≤ 1)
    (hb : ∀ x, |B x| ≤ ε*L.B*t.size) :
    Room D X (1-ε) η K C (fun x => X*B x) := by
  unfold threshold at hX
  simp only [max_le_iff] at hX
  obtain ⟨⟨hx,hρ⟩,⟨⟨hf,hl⟩,hd⟩⟩ := hX
  have hx' : 0 ≤ X := by linarith
  have ht := t.nonneg
  have ht' : 1 ≤ t.size := by
    linarith only [hδ,hk,mul_le_mul_of_nonneg_right D.unit ht]
  have hbig : 1000*K*X ≤ amp D X := by
    unfold amp
    linarith only [mul_le_mul_of_nonneg_right hδ hx']
  have hh : ε*L.B*t.size*X ≤ amp D X/1000 := by
    unfold amp
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (heB.trans
        (div_le_div_of_nonneg_right D.gap (by norm_num))) ht) hx']
  refine ⟨hx,by linarith,by linarith,ha,ha',(div_le_iff₀ L.hρ).mp hρ,hc,?_,?_,?_,
    hk,hbig,?_,?_⟩
  · have h := (div_le_iff₀ L.hδ).mp hd
    have h' := mul_le_mul_of_nonneg_right D.gap hx'
    unfold amp
    linarith only [mul_le_mul_of_nonneg_right (show 60*(L.L+C) ≤ D.δ*X by
      linarith only [h,h']) ht, mul_le_mul_of_nonneg_left ht'
        (by positivity : 0 ≤ (L.L:ℝ)+C)]
  · apply le_trans hl
    apply le_trans _ (add_one_le_exp _)
    linarith only [hx,hbig,mul_le_mul_of_nonneg_right hk hx']
  · exact hf.trans (le_trans (by linarith) (add_one_le_exp _))
  · intro x
    rw [abs_mul,abs_of_nonneg hx',mul_comm]
    exact (mul_le_mul_of_nonneg_right (hb x) hx').trans hh
  · intro x
    rw [sub_sub_cancel,abs_mul,abs_of_nonneg (show 0 ≤ ε*(t.size*X) by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left (D.bound x) (by positivity))
    linarith only [hh]

end Iter
end SharpTailsProofs
