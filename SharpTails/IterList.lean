module

public import SharpTails.IterStep

@[expose] public section

noncomputable section

namespace SharpTailsProofs
namespace Iter

open Real Finset

variable {S E : Type} {F : Rows S E} {z t : Price E} {b : S → ℝ} {L : Limits}

variable {Z A : Type} {ε : ℝ}

def Uniform (F : Rows S E) (p : Z → Price E) (ε K : ℝ) (B : Z → S → ℝ) (U : Set Z) :=
  ∃ η C X₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 ≤ C ∧ 1 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ u ∈ U,
    ∃ g, Test F (p u) X (1-ε) η K C (fun x => X * B u x) g

theorem terminal_test (D : Terminal F z ε) (he : 0 < ε) (he' : ε < 1) :
    ∃ η C X₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 ≤ C ∧ 1 ≤ X₀ ∧ ∀ X ≥ X₀,
      ∃ g, Test F z X (1-ε) η 3 C (fun _ => 0) g := by
  obtain ⟨K,_,_,_,_,h⟩ := bounded_price D.R D.V D.hV D.scores D.lift D.back D.strict D.C D.hc
    D.ret (fun x => F.I (D.stock.symm x)) (fun e => D.stock (F.l e))
    (fun e => D.stock (F.r e)) z.u z.v F.L (fun _ => F.card _)
    (fun x e h => by rw [F.src _ e h,Equiv.apply_symm_apply]) D.edge (by
      intro x y a h o hR
      simpa using D.full (D.stock.symm x) y a h o (by simpa using hR))
  obtain ⟨η,X₀,ha,ha',hx,hg⟩ := h ε he he' D.slack
  refine ⟨η,K,X₀,ha,ha',by positivity,hx,fun X hX => ?_⟩
  obtain ⟨g,V,hV,hv,hp,hi,hr⟩ := hg X hX
  refine ⟨fun x => g (D.stock x),fun _ => hp _,⟨V,?_,fun _ => hv _⟩,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr hV)
    exact le_trans (by nlinarith [z.nonneg] : (K:ℝ) ≤ K*(1+z.size)+1) (add_one_le_exp _)
  · intro e
    rw [zero_add]
    exact hi e
  · intro x c hc
    specialize hr (D.stock x) c
    rw [Equiv.symm_apply_apply] at hr
    rw [zero_sub,← neg_mul]
    exact hr hc

theorem finite_test (p : Z → Price E) (he : 0 < ε) (he' : ε < 1) {U : Set Z}
    (fin : U.Finite) (term : ∀ u ∈ U, Nonempty (Terminal F (p u) ε)) :
    Uniform F p ε 3 (fun _ _ => 0) U := by
  induction U, fin using Set.Finite.induction_on with
  | empty => exact ⟨1,0,1,one_pos,le_rfl,le_rfl,le_rfl,fun _ _ _ h => False.elim h⟩
  | @insert z U _ _ ih =>
    obtain ⟨q⟩ := term z (Set.mem_insert _ _)
    obtain ⟨η,C,X₀,ha,ha',hc,hx,h⟩ := terminal_test q he he'
    obtain ⟨η',C',X₀',hb,hb',hd,hy,h'⟩ := ih fun u hu => term u (Set.mem_insert_of_mem _ hu)
    refine ⟨min η η',max C C',max X₀ X₀',lt_min ha hb,(min_le_left _ _).trans ha',
      hc.trans (le_max_left _ _),hx.trans (le_max_left _ _),fun X hX u hu => ?_⟩
    obtain ⟨hX,hY⟩ := max_le_iff.mp hX
    have hpos : 0 ≤ X := by linarith
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · obtain ⟨g,hg⟩ := h X hX
      simp only [mul_zero]
      exact ⟨g,hg.weaken hpos (min_le_left _ _) le_rfl (le_max_left _ _)⟩
    · obtain ⟨g,hg⟩ := h' X hY u hu
      exact ⟨g,hg.weaken hpos (min_le_right _ _) le_rfl (le_max_right _ _)⟩

def budget (p : Z → Price E) (step : Z → A → Z) (rec : A → S → ℝ)
    (ε : ℝ) : List A → Z → S → ℝ
  | [], _, _ => 0
  | a::l, u, x => budget p step rec ε l (step u a) x +
      ε*((p u).size - (p (step u a)).size)*rec a x

theorem budget_bound (p : Z → Price E) (step : Z → A → Z) (rec : A → S → ℝ)
    (B : ℝ) (he : 0 ≤ ε) (hB : 0 ≤ B) (l : List A)
    (shr : ∀ a ∈ l, ∀ u, (p (step u a)).size ≤ (p u).size)
    (hb : ∀ a ∈ l, ∀ x, |rec a x| ≤ B) (u : Z) (x : S) :
    |budget p step rec ε l u x| ≤ ε*B*(p u).size := by
  induction l generalizing u with
  | nil =>
    simpa [budget] using mul_nonneg (mul_nonneg he hB) (p u).nonneg
  | cons a l ih =>
    rw [budget]
    apply (abs_add_le _ _).trans
    have hr := mul_nonneg he (sub_nonneg.mpr (shr a (by simp) u))
    rw [abs_mul,abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_left (hb a (by simp) x) hr,
      ih (fun i hi => shr i (by simp [hi])) (fun i hi => hb i (by simp [hi])) (step u a)]

def Admissible (F : Rows S E) (p : Z → Price E) (step : Z → A → Z)
    (rec : A → S → ℝ) (L : Limits) (l : List A) (u : Z) : Prop :=
  ∀ pre a post, l = pre ++ (a::post) →
    let y := pre.foldl step u
    step y a = y ∨ ∃ m : Move F (p y) (p (step y a)) (rec a) L,
      1000*(4+(post.length:ℝ)) ≤ m.δ*(p (step y a)).size

theorem uniform_test (F : Rows S E) (p : Z → Price E) (step : Z → A → Z)
    (rec : A → S → ℝ) (L : Limits) (l : List A) (U : Set Z)
    (he : 0 < ε) (he' : ε ≤ 1/2) (heB : ε*L.B ≤ L.δ₀/1000)
    (shr : ∀ a ∈ l, ∀ u, (p (step u a)).size ≤ (p u).size)
    (hb : ∀ a ∈ l, ∀ x, |rec a x| ≤ L.B)
    (adm : ∀ u ∈ U, Admissible F p step rec L l u)
    (fin : ((fun u => l.foldl step u) '' U).Finite)
    (term : ∀ u ∈ U, Nonempty (Terminal F (p (l.foldl step u)) ε)) :
    Uniform F p ε (3+l.length) (budget p step rec ε l) U := by
  induction l generalizing U with
  | nil =>
    simp only [List.foldl_nil,Set.image_id'] at fin
    simp only [List.length_nil,Nat.cast_zero,add_zero]
    exact finite_test p he (by linarith) fin term
  | cons a l ih =>
    let V := (fun u => step u a) '' U
    have hshr : ∀ i ∈ l, ∀ u, (p (step u i)).size ≤ (p u).size :=
      fun i hi => shr i (by simp [hi])
    have hrec : ∀ i ∈ l, ∀ x, |rec i x| ≤ L.B := fun i hi => hb i (by simp [hi])
    have ha : ∀ v ∈ V, Admissible F p step rec L l v := by
      rintro _ ⟨u,hu,rfl⟩ pre i post h
      exact adm u hu (a::pre) i post (by simp [h])
    have hf : ((fun u => l.foldl step u) '' V).Finite := by
      unfold V
      rw [Set.image_image]
      exact fin
    have ht : ∀ v ∈ V, Nonempty (Terminal F (p (l.foldl step v)) ε) := by
      rintro _ ⟨u,hu,rfl⟩
      exact term u hu
    obtain ⟨η,C,X₀,hη,hη',hc,hx,hg⟩ := ih V hshr hrec ha hf ht
    refine ⟨η,nextCap L C,max X₀ (threshold F L C),hη,hη',hc.trans (nextCap_ge L C hc),
      hx.trans (le_max_left _ _),fun X hX u hu => ?_⟩
    obtain ⟨hX,hl⟩ := max_le_iff.mp hX
    obtain ⟨g,q⟩ := hg X hX (step u a) ⟨u,hu,rfl⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,← add_assoc]
    rcases adm u hu [] a l rfl with h|⟨m,hm⟩
    · change step u a = u at h
      rw [h] at q
      have eq : budget p step rec ε (a::l) u = budget p step rec ε l u := by
        funext x
        simp [budget,h]
      rw [eq]
      exact ⟨g,q.weaken (by linarith) le_rfl (by linarith) (nextCap_ge L C hc)⟩
    · simp only [List.foldl_nil] at m hm
      have r := room_of_large (K:=3+(l.length:ℝ)) m (by linarith only [hm]) hl hc
        (by linarith only [Nat.cast_nonneg (α:=ℝ) l.length]) he.le he' heB hη.le hη'
        (budget_bound p step rec L.B he.le L.hB l hshr hrec (step u a))
      have h := step_test r q
      have eq : (fun x => X*budget p step rec ε (a::l) u x) =
          (fun x => X*budget p step rec ε l (step u a) x +
            (1-(1-ε))*((p u).size-(p (step u a)).size)*X*rec a x) := by
        funext x
        rw [budget]
        ring
      rw [eq]
      exact h

def lipBound (B M : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => lipBound B M n * M + B * (1+M)

theorem lipBound_nonneg {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (n : ℕ) :
    0 ≤ lipBound B M n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [lipBound]
    positivity

theorem budget_lip (p : Z → Price E) (step : Z → A → Z) (rec : A → S → ℝ)
    (B M : ℝ) (d : Z → Z → ℝ) (he : 0 ≤ ε) (hB : 0 ≤ B) (hM : 0 ≤ M) (l : List A)
    (hs : ∀ u v, |(p u).size-(p v).size| ≤ d u v)
    (hm : ∀ a ∈ l, ∀ u v, d (step u a) (step v a) ≤ M*d u v)
    (hb : ∀ a ∈ l, ∀ x, |rec a x| ≤ B) (u v : Z) (x : S) :
    |budget p step rec ε l u x-budget p step rec ε l v x| ≤
      ε*lipBound B M l.length*d u v := by
  induction l generalizing u v with
  | nil => simp [budget,lipBound]
  | cons a l ih =>
    have hl := hm a (by simp) u v
    have hi := (ih (fun i hi => hm i (by simp [hi])) (fun i hi => hb i (by simp [hi]))
      (step u a) (step v a)).trans
        (mul_le_mul_of_nonneg_left hl (mul_nonneg he (lipBound_nonneg hM hB _)))
    have hd : |((p u).size-(p (step u a)).size)-((p v).size-(p (step v a)).size)| ≤
        d u v + M*d u v := by
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (hs u v) ((hs _ _).trans hl))
    rw [budget,budget,add_sub_add_comm,List.length_cons,lipBound]
    apply (abs_add_le _ _).trans
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg he]
    have hd' := mul_le_mul (mul_le_mul_of_nonneg_left hd he) (hb a (by simp) x)
      (abs_nonneg _) (mul_nonneg he ((abs_nonneg _).trans hd))
    linarith only [hi,hd']

end Iter
end SharpTailsProofs
