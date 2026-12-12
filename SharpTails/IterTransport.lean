module

public import SharpTails.IterRange

@[expose] public section

noncomputable section

namespace SharpTailsProofs
namespace Iter

open Real Finset

variable {S E : Type} {F : Rows S E} {z t : Price E} {b : S → ℝ} {L : Limits}

variable {X θ η K C : ℝ} {B g : S → ℝ}

def amp (D : Move F z t b L) (X : ℝ) := D.δ*(t.size*X)

structure Room (D : Move F z t b L) (X θ η K C : ℝ) (B : S → ℝ) : Prop where
  large : 2 ≤ X
  half : 1/2 ≤ θ
  unit : θ ≤ 1
  eta : 0 ≤ η
  eta' : η ≤ 1
  descent : 2 ≤ X*L.ρ
  cap : 0 ≤ C
  speed : (L.L+C)*(1+t.size) ≤ amp D X/30
  paths : (L.L:ℝ) ≤ exp (amp D X/200)
  rows : (F.L:ℝ) ≤ exp X
  Kpos : 1 ≤ K
  big : 1000*K*X ≤ amp D X
  budget : ∀ x, |B x| ≤ amp D X/1000
  extra : ∀ x, |(1-θ)*(t.size*X)*b x| ≤ amp D X/1000

def scale (b : S → ℝ) (T θ : ℝ) (g : S → ℝ) (x : S) := exp (θ*T*b x)*g x

def reduced (D : Move F z t b L) (X θ s : ℝ) (f : S → ℝ) (e : E) :=
  exp ((1-θ)*(X*D.M e)+θ*(X*D.N e)+s*((1-θ)*(D.v e-b (F.l e))+θ*(D.v' e-b (F.r e)))) *
    f (F.r e) - exp (X*D.M e+s*(D.v e-b (F.l e)))*f (F.l e)

theorem drift_scale (D : Move F z t b L) (X θ : ℝ) (p : Price E)
    (hu : ∀ e, p.u e = D.M e+p.size*D.v e) (hv : ∀ e, p.v e = D.N e+p.size*D.v' e)
    (g : S → ℝ) (e : E) :
    reduced D X θ (p.size*X) (scale b (p.size*X) θ g) e =
      exp (-((1-θ)*(p.size*X)*b (F.l e))) * drift F p X θ g e := by
  unfold reduced scale drift
  rw [hu,hv,mul_sub (exp _)]
  simp only [← mul_assoc (exp _) (exp _), ← exp_add]
  ring_nf

variable {D : Move F z t b L}

theorem Room.largeD (r : Room D X θ η K C B) : 400 ≤ amp D X := by
  linarith only [r.big,r.large,mul_le_mul_of_nonneg_right r.Kpos
    (by linarith only [r.large] : 0 ≤ X)]

theorem Room.budget_bounds (r : Room D X θ η K C B) (x : S) :
    -(amp D X)/100 ≤ B x-(1-θ)*(t.size*X)*b x - K*X ∧
    B x-(1-θ)*(t.size*X)*b x + K*X ≤ amp D X/100 ∧ B x + K*X ≤ amp D X/100 := by
  have h := abs_le.mp (r.budget x)
  have h' := abs_le.mp (r.extra x)
  constructor
  · linarith only [h,h',r.big,r.largeD]
  constructor <;> linarith only [h,h',r.big,r.largeD]

theorem Room.old_edge (_r : Room D X θ η K C B) (q : Test F t X θ η K C B g) (e : E) :
    |reduced D X θ (t.size*X) (scale b (t.size*X) θ g) e| ≤
      exp (B (F.l e)-(1-θ)*(t.size*X)*b (F.l e) + K*X) := by
  rw [drift_scale D X θ t D.srcT D.dstT,abs_mul,abs_of_pos (exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (q.individual e) (exp_pos _).le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem Room.attained (r : Room D X θ η K C B) (q : Test F t X θ η K C B g) (x : S) :
    scale b (t.size*X) θ g x ≤ exp (amp D X/40) := by
  obtain ⟨n,c,p,e,A,W,hn,hc,hx,hpc,ha,hw,hnc,hwc,hstep⟩ := D.attain x
  have hX : 0 ≤ X := by linarith only [r.large]
  have ht := mul_nonneg t.nonneg hX
  have h := attaining_bound n c (amp D X) θ (t.size*X*b x) (fun j => g (p j))
    (fun j => X*A j) (fun j => t.size*X*W j) (fun j => X*D.M (e j))
    (fun j => t.size*X*D.v (e j)) r.largeD r.half r.unit hc
    ((Nat.cast_le.mpr hn).trans r.paths) (by simp [ha,hw]) (by simp [hpc]) (q.pos _).le
    (by rw [hwc]; linarith only [mul_le_mul_of_nonneg_left hnc hX,r.large])
    (fun j hj => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hstep j hj).2.2.2.2.1 ht)
    (fun _ _ => mul_nonneg ht (D.vpos _)) (by
      intro j hj
      unfold amp
      linarith only [mul_le_mul_of_nonneg_left (hstep j hj).2.2.2.2.2 hX]) (by
      intro j _
      unfold amp
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (D.small (e j)).1).1 hX]) (by
      intro j hj
      obtain ⟨hl,hr,ha',hw',_,_⟩ := hstep j hj
      have he := (q.individual (e j)).trans (exp_le_exp.mpr (r.budget_bounds _).2.2)
      unfold drift at he
      rw [D.srcT,D.dstT,hl,hr] at he
      rw [ha',hw']
      ring_nf at he ⊢
      exact he)
  rw [hx,← mul_assoc] at h
  exact h

theorem Room.project (r : Room D X θ η K C B) (q : Test F t X θ η K C B g)
    (i : ℕ) (hi : i < D.m) :
    let f := scale b (t.size*X) θ g
    ∀ x, |exp (-θ*(X*D.P x i))*f (D.Y x i) - f x| ≤
      exp (-(t.size*X)*D.h (i+1) + amp D X/10) := by
  intro f
  have hX : 0 < X := by linarith only [r.large]
  have hθ : 0 < θ := by linarith only [r.half]
  have ht := mul_nonneg t.nonneg hX.le
  have hd := L.hδ.trans_le D.gap
  obtain ⟨V,hV,hv⟩ := scale_values D q.finite (θ*(t.size*X))
  rw [neg_mul]
  refine fast_projection (amp D X) (t.size*X*D.h (i+1)) θ f (fun x => X*D.P x i)
    (fun x => D.Y x i) (D.move i) V (by linarith only [r.largeD]) hθ r.unit
    (fun _ => mul_nonneg hX.le (D.nonneg _ i hi)) hv (hV.trans (exp_le_exp.mpr r.speed)) ?_ ?_ ?_
  · intro x y hxy
    obtain ⟨n,p,e,hn,hx,hy,hw⟩ := D.word _ hi x y hxy
    refine ⟨n,p,fun j => X*D.M (e j)+t.size*X*D.h (D.k (e j)), hx,hy,
      ((Nat.cast_le.mpr hn).trans r.paths).trans
        (exp_le_exp.mpr (by linarith only [r.largeD])), ?_⟩
    intro j hj
    obtain ⟨hl,hr,hk,hp⟩ := hw j hj
    have hm : D.h (i+1) ≤ D.h (D.k (e j)) := by
      have aux : ∀ a, i+1 ≤ a → a ≤ D.m → D.h (i+1) ≤ D.h a := by
        intro a ha
        induction a, ha using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ a _ ih =>
          intro h
          exact (ih (by omega)).trans (by linarith only [D.sep a h,hd])
      exact aux _ hk (D.level _)
    refine ⟨?_,?_,?_⟩
    · unfold amp
      linarith only [mul_le_mul_of_nonneg_left hp hX.le]
    · unfold amp
      linarith only [mul_le_mul_of_nonneg_left hm ht,
        mul_le_mul_of_nonneg_left (abs_le.mp (D.small (e j)).1).1 hX.le]
    · have h := (r.old_edge q (e j)).trans (exp_le_exp.mpr (r.budget_bounds _).2.1)
      obtain hcase|hbad := D.indices (e j)
      · unfold reduced at h
        rw [hcase.1,hcase.2,hl,hr] at h
        have he := (D.exactFast (e j) i hk).1
        rw [hl,hr] at he
        rw [← mul_sub X,he]
        change |exp _ * scale b (t.size*X) θ g _ - exp _ * scale b (t.size*X) θ g _| ≤ _
        ring_nf at h ⊢
        exact h
      · exact False.elim (by rw [hbad.1] at hk; omega)
  · intro x hx
    obtain ⟨y,j,hm,hp,hy⟩ := D.down _ hi x (pos_of_mul_pos_right hx hX.le)
    refine ⟨y,hm,?_,hy⟩
    rw [← mul_sub,hp]
    have h : 2 ≤ X * D.size i j := r.descent.trans
      (mul_le_mul_of_nonneg_left (D.sizePos i hi j) hX.le)
    linarith only [r.half,mul_le_mul_of_nonneg_left h hθ.le]
  · intro x hx
    obtain ⟨n,p,hp,hq,hz,hm⟩ := D.flat _ hi x ((mul_eq_zero.mp hx).resolve_left hX.ne')
    exact ⟨n,p,hp,hq,fun j hj => by rw [hz j hj,mul_zero],hm⟩

end Iter
end SharpTailsProofs
