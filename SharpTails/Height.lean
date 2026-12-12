module

public import SharpTails.Records

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real


/-- A marked reaction consumes the current height budget p if p ≤ v.
The stock moves from x to y, the running budget changes by h, and the
counter changes by o. The predicate R x y v h o specifies the legal labels. -/
def budgetStep {d : ℕ} (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (x y : (Fin d → ℕ) × ℝ × ℝ) : Prop :=
  ∃ v h o, R x.1 y.1 v h o ∧ x.2.1 ≤ v ∧
    y.2.1 = x.2.1 + h ∧ y.2.2 = x.2.2 + o

/-- A finite prefix followed by a loop returning to its hidden stock with
nonincreasing budget and strictly negative net counter output. The initial
counter value is immaterial. Thus the loop can be repeated indefinitely. -/
def escapeBudget {d : ℕ} (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (x : Fin d → ℕ) (p : ℝ) : Prop :=
  ∃ w : ℝ, ∃ u z, Relation.ReflTransGen (budgetStep R) (x,p,w) u ∧
    Relation.ReflTransGen (budgetStep R) u z ∧ z.1 = u.1 ∧
    z.2.1 ≤ u.2.1 ∧ z.2.2 < u.2.2

private abbrev Pt (d : ℕ) := (Fin d → ℕ) × ℝ × ℝ

private def move {d : ℕ} (x : Pt d) (r : Fin d → ℕ) (p w : ℝ) : Pt d :=
  (x.1+r,x.2.1+p,x.2.2+w)

private theorem transport {d : ℕ} {R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop}
    {x y : Pt d} (path : Relation.ReflTransGen (budgetStep R) x y)
    (r : Fin d → ℕ) (p w : ℝ) (hp : p ≤ 0)
    (tr : ∀ a b v h o, R a b v h o → R (a+r) (b+r) v h o) :
    Relation.ReflTransGen (budgetStep R) (move x r p w) (move y r p w) := by
  induction path with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨v,h,o,he,hv,hb,ho⟩ := e
    exact ih.tail ⟨v,h,o,tr _ _ _ _ _ he,by simp only [move]; linarith,
      by simp only [move]; linarith,by simp only [move]; linarith⟩

private theorem shiftEscape {d : ℕ} {R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop}
    {x : Fin d → ℕ} {p : ℝ} (a : escapeBudget R x p)
    (r : Fin d → ℕ) (w : ℝ) (hw : w ≤ 0)
    (tr : ∀ x y v h o, R x y v h o → R (x+r) (y+r) v h o) :
    escapeBudget R (x+r) (p+w) := by
  obtain ⟨k,u,z,P,Q,he,hb,ho⟩ := a
  exact ⟨k+0, _, _, transport P r w 0 hw tr, transport Q r w 0 hw tr,
    by simp only [move, he],add_le_add_left hb _,add_lt_add_left ho _⟩

private theorem prepend {d : ℕ} {R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop}
    {x y : Pt d} (path : Relation.ReflTransGen (budgetStep R) x y)
    (a : escapeBudget R y.1 y.2.1) : escapeBudget R x.1 x.2.1 := by
  obtain ⟨w,u,z,P,Q,he,hb,ho⟩ := a
  have tr : ∀ a b v h o, R a b v h o → R (a+0) (b+0) v h o := by simp
  have p := transport path 0 0 (w-y.2.2) le_rfl tr
  simp only [move, add_zero, add_sub_cancel] at p
  exact ⟨_,_,_,p.trans P,Q,he,hb,ho⟩

private theorem boundedEscape {d : ℕ} {R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop}
    {M : ℝ} (cap : ∀ x y v h o, R x y v h o → v ≤ M)
    {x : Fin d → ℕ} {p : ℝ} (a : escapeBudget R x p) : p ≤ M := by
  obtain ⟨w,u,z,P,Q,_,_,ho⟩ := a
  by_contra! h
  have only {y : Pt d} (path : Relation.ReflTransGen (budgetStep R) (x,p,w) y) :
      y = (x,p,w) := by
    induction path with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨v,g,t,he,hv,_⟩ := e
      rw [ih] at hv
      exact (h.not_ge (hv.trans (cap _ _ _ _ _ he))).elim
  rw [only P,only (P.trans Q)] at ho
  exact (lt_irrefl _ ho)

private theorem prependSup {d : ℕ} {R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop}
    {M : ℝ} (cap : ∀ x y v h o, R x y v h o → v ≤ M)
    {x y : Pt d} (path : Relation.ReflTransGen (budgetStep R) x y)
    (a : ∃ q, escapeBudget R y.1 q) :
    min x.2.1 (sSup {q | escapeBudget R y.1 q} - y.2.1 + x.2.1) ≤
      sSup {q | escapeBudget R x.1 q} := by
  let B := sSup {q | escapeBudget R x.1 q}
  have aux (q) (hq : escapeBudget R y.1 q) : min 0 (q-y.2.1) + x.2.1 ≤ B := by
    let t := min 0 (q-y.2.1)
    have tr : ∀ a b v h o, R a b v h o → R (a+0) (b+0) v h o := by simp
    have pp := transport path 0 t 0 (min_le_left _ _) tr
    have h0 : y.2.1 + t - q ≤ 0 := by linarith [show t ≤ q-y.2.1 from min_le_right _ _]
    have e := shiftEscape hq 0 _ h0 tr
    rw [show q + (y.2.1+t-q) = y.2.1+t by ring] at e
    have hmem := prepend pp e
    simp only [move,add_zero] at hmem
    rw [add_comm]
    exact le_csSup (show BddAbove {q | escapeBudget R x.1 q} from
      ⟨M,fun _ h => boundedEscape cap h⟩) hmem
  by_cases h : x.2.1 ≤ B
  · exact (min_le_left _ _).trans h
  have ub : sSup {q | escapeBudget R y.1 q} ≤ B - x.2.1 + y.2.1 := by
    apply csSup_le a
    intro q hq
    have z := aux q hq
    rcases min_choice 0 (q-y.2.1) with he|he <;> rw [he] at z <;> linarith
  exact (min_le_right _ _).trans (show _ ≤ B by linarith)


private theorem replay {d : ℕ} {R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop}
    {b : (Fin d → ℕ) → ℝ} {Z : (Fin d → ℕ) → Prop} {strict : Prop}
    {γ : ℝ} (gap : ∀ x y v h o, R x y v h o → Z x → v < b x → γ ≤ b x - v)
    (next : ∀ x y v h o, R x y v h o → Z x → b x ≤ v →
      b y = b x + h ∧ Z y ∧ (strict → b x < v))
    {x y : Pt d} (path : Relation.ReflTransGen (budgetStep R) x y)
    (zx : Z x.1) (near : b x.1 - x.2.1 < γ) :
    Z y.1 ∧ b y.1 - y.2.1 = b x.1 - x.2.1 ∧
    ∃ m : ℝ, 0 ≤ m ∧ (strict → 0 < m) ∧ ∀ a ≤ m,
      Relation.ReflTransGen (budgetStep R) (x.1,b x.1 + a,x.2.2) (y.1,b y.1 + a,y.2.2) := by
  induction path with
  | refl => exact ⟨zx,rfl,1,zero_le_one,fun _ => one_pos,fun _ _ => .refl⟩
  | @tail u z _ edge ih =>
    obtain ⟨zu,eq,m,hm,sm,go⟩ := ih
    obtain ⟨v,h,o,e,hu,hz,ho⟩ := edge
    have hv : b u.1 ≤ v := by
      by_contra! hn
      linarith [gap _ _ _ _ _ e zu hn]
    obtain ⟨be,zz,sv⟩ := next _ _ _ _ _ e zu hv
    refine ⟨zz,by linarith,min m (v-b u.1),le_min hm (sub_nonneg.mpr hv),
      fun hs => lt_min (sm hs) (sub_pos.mpr (sv hs)),?_⟩
    intro a ha
    exact (go a (le_min_iff.mp ha).1).tail
      ⟨v,h,o,e,show b u.1 + a ≤ v by linarith [(le_min_iff.mp ha).2],
        show b z.1 + a = b u.1 + a + h by linarith,ho⟩

private theorem obstruction {d : ℕ} {R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop}
    {b : (Fin d → ℕ) → ℝ} {Z : (Fin d → ℕ) → Prop} (strict : Prop)
    {γ : ℝ} (gap : ∀ x y v h o, R x y v h o → Z x → v < b x → γ ≤ b x - v)
    (next : ∀ x y v h o, R x y v h o → Z x → b x ≤ v →
      b y = b x + h ∧ Z y ∧ (strict → b x < v))
    (x : Fin d → ℕ) (zx : Z x) (approx : ∃ p, escapeBudget R x p ∧ b x - p < γ) :
    ∃ a, 0 ≤ a ∧ (strict → 0 < a) ∧ escapeBudget R x (b x + a) := by
  obtain ⟨p,⟨w,u,z,P,Q,he,hb,ho⟩,near⟩ := approx
  obtain ⟨zu,eq,m,hm,sm,go⟩ := replay gap next P zx near
  obtain ⟨_,_,n,hn,sn,loop⟩ := replay gap next Q zu (eq.trans_lt near)
  refine ⟨min m n,le_min hm hn,fun h => lt_min (sm h) (sn h),w,_,_,
    go _ (min_le_left _ _),loop _ (min_le_right _ _),he,?_,ho⟩
  exact le_of_eq (congrArg (fun a => b a + min m n) he)

/-- The best safe budget is the supremum over all finite prefix and loop
witnesses. Only values at stocks having at least one witness are used. -/
def bestBudget {d : ℕ} (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (x : Fin d → ℕ) : ℝ := sSup {p | escapeBudget R x p}

/-- The active domain consists of stocks admitting an escape at some budget. -/
def activeStocks {d : ℕ} (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop) :
    Set (Fin d → ℕ) := {x | ∃ q, escapeBudget R x q}

/-- The forward and lifted return inequalities force exact transmission
of the height increment whenever the source score is strictly above the
height. At equality only a nonnegative excess at the target is guaranteed. -/
theorem budget_transmission {d : ℕ} {R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop}
    {M : ℝ} (cap : ∀ x y v h o, R x y v h o → v ≤ M)
    {x y : Fin d → ℕ} {v h o : ℝ} (edge : R x y v h o)
    (back : Relation.ReflTransGen (budgetStep R) (y,v+h,o) (x,v,0))
    (ax : x ∈ activeStocks R) :
    y ∈ activeStocks R ∧ min v (bestBudget R y - h) ≤ bestBudget R x ∧
      min (v+h) (bestBudget R x + h) ≤ bestBudget R y := by
  obtain ⟨p,hp⟩ := ax
  have tr : ∀ a b v h o, R a b v h o → R (a+0) (b+0) v h o := by simp
  let t := min 0 (p-v)
  have pp := transport back 0 t 0 (min_le_left _ _) tr
  have e := shiftEscape hp 0 (v+t-p) (by linarith [show t ≤ p-v from min_le_right _ _]) tr
  rw [show p + (v+t-p) = v+t by ring] at e
  have hmem := prepend pp e
  simp only [move,add_zero] at hmem
  have ay : y ∈ activeStocks R := ⟨_,hmem⟩
  have step : budgetStep R (x,v,0) (y,v+h,o) :=
    ⟨v,h,o,edge,le_rfl,rfl,(zero_add _).symm⟩
  have hu := prependSup cap (.single step) ay
  have hl := prependSup cap back ⟨p,hp⟩
  simp only [bestBudget]
  simp only at hu hl
  rw [show sSup {q | escapeBudget R y q} - (v+h) + v =
    sSup {q | escapeBudget R y q} - h by ring] at hu
  rw [show sSup {q | escapeBudget R x q} - v + (v+h) =
    sSup {q | escapeBudget R x q} + h by ring] at hl
  exact ⟨ay,hu,hl⟩


/-- Sections 5.1 and 6.1. For translation-stable reactions with finitely
many real source scores and tight return paths, every active stock attains
its optimal budget. There are finitely many such budgets over all stocks and
a finite list of initial stocks whose optimal witnesses translate to all
active stocks without any loss. No discreteness of the increments is needed. -/
theorem active_records {d : ℕ}
    (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (V : Set ℝ) (hV : V.Finite)
    (scores : ∀ x y v h o, R x y v h o → v ∈ V)
    (lift : ∀ x y v h o, R x y v h o → ∀ r, R (x+r) (y+r) v h o)
    (back : ∀ x y v h o, R x y v h o →
      Relation.ReflTransGen (budgetStep R) (y,v+h,o) (x,v,0)) :
    (∀ x ∈ activeStocks R, IsGreatest {p | escapeBudget R x p} (bestBudget R x)) ∧
    (bestBudget R '' activeStocks R).Finite ∧
    (∀ x ∈ activeStocks R, ∀ r, x+r ∈ activeStocks R) ∧
    MonotoneOn (bestBudget R) (activeStocks R) ∧
    ∃ B : Set (Fin d → ℕ), B.Finite ∧ B ⊆ activeStocks R ∧
      ∀ x ∈ activeStocks R, ∃ y ∈ B, y ≤ x ∧ bestBudget R y = bestBudget R x := by
  classical
  let X := activeStocks R
  let b := bestBudget R
  obtain ⟨M,hM⟩ := hV.bddAbove
  have cap : ∀ x y v h o, R x y v h o → v ≤ M :=
    fun x y v h o e => hM (scores x y v h o e)
  have upper (x) : BddAbove {p | escapeBudget R x p} := ⟨M,fun _ h => boundedEscape cap h⟩
  have top (x p) (h : escapeBudget R x p) : p ≤ b x := le_csSup (upper x) h
  have lower (x) (hx : x ∈ X) (p) (hp : p < b x) : escapeBudget R x p := by
    obtain ⟨q,hq,lt⟩ := exists_lt_of_lt_csSup (show {t | escapeBudget R x t}.Nonempty from hx) hp
    have e := shiftEscape (show escapeBudget R x q from hq) 0 (p-q)
      (by linarith) (fun a b v h o he => lift a b v h o he _)
    simpa using e
  have up (x) (hx : x ∈ X) (r) : x+r ∈ X := by
    obtain ⟨p,hp⟩ := hx
    exact ⟨_,shiftEscape hp r 0 le_rfl (fun a b v h o he => lift a b v h o he r)⟩
  have mono : MonotoneOn b X := by
    intro x hx y _ le
    apply csSup_le (show {p | escapeBudget R x p}.Nonempty from hx)
    intro p hp
    have h := shiftEscape (show escapeBudget R x p from hp) (y-x) 0 le_rfl
      (fun a b v h o he => lift a b v h o he _)
    have eq : x+(y-x) = y := funext fun i => Nat.add_sub_of_le (le i)
    rw [eq, add_zero] at h
    exact top y p h
  obtain ⟨γ,hg,gap⟩ := gap_above mono hV
  have approx (x) (hx : x ∈ X) : ∃ p, escapeBudget R x p ∧ b x - p < γ :=
    ⟨b x - γ/2,lower x hx _ (by linarith),by linarith⟩
  have law (x y v h o) (e : R x y v h o) (hx : x ∈ X) (hv : b x ≤ v) :
      y ∈ X ∧ b x + h ≤ b y ∧ (b x < v → b y = b x + h) := by
    obtain ⟨hy,hu,hl⟩ := budget_transmission cap e (back _ _ _ _ _ e) hx
    change min v (b y - h) ≤ b x at hu
    change min (v+h) (b x+h) ≤ b y at hl
    rw [min_eq_right (by linarith : b x+h ≤ v+h)] at hl
    refine ⟨hy,hl,?_⟩
    intro hlt
    rcases min_le_iff.mp hu with q|q <;> linarith
  have attain (x) (hx : x ∈ X) : escapeBudget R x (b x) := by
    by_contra bad
    let Z := fun y => y ∈ X ∧ ¬escapeBudget R y (b y)
    have step : ∀ a z v h o, R a z v h o → Z a → b a ≤ v →
        b z = b a + h ∧ Z z ∧ (False → b a < v) := by
      intro a z v h o e za hv
      obtain ⟨hz,h1,_⟩ := law _ _ _ _ _ e za.1 hv
      have no : ¬escapeBudget R z (b a+h) := by
        intro hh
        have p : budgetStep R (a,b a,0) (z,b a+h,o) :=
          ⟨v,h,o,e,hv,rfl,(zero_add _).symm⟩
        exact za.2 (prepend (.single p) hh)
      have eq := le_antisymm (not_lt.mp (fun hlt => no (lower z hz _ hlt))) h1
      exact ⟨eq,⟨hz,eq.symm ▸ no⟩,False.elim⟩
    obtain ⟨a,ha,_,p⟩ := obstruction (γ := γ) False
      (fun u z v h o e zu he => gap v (scores _ _ _ _ _ e) u zu.1 he)
      step x ⟨hx,bad⟩ (approx x hx)
    have e : a = 0 := by linarith [top x _ p]
    exact bad (by simpa [e] using p)
  have hit (x) (hx : x ∈ X) : ∃ y ∈ X, b y ∈ V ∧
      Relation.ReflTransGen (recordStep X b V) x y := by
    by_contra bad
    let Z := fun y => y ∈ X ∧ Relation.ReflTransGen (recordStep X b V) x y
    have step : ∀ a z v h o, R a z v h o → Z a → b a ≤ v →
        b z = b a + h ∧ Z z ∧ (True → b a < v) := by
      intro a z v h o e za hv
      have hv' : b a < v := hv.lt_of_ne fun eq =>
        bad ⟨a,za.1,eq.symm ▸ scores _ _ _ _ _ e,za.2⟩
      obtain ⟨hz,_,h1⟩ := law _ _ _ _ _ e za.1 hv
      refine ⟨h1 hv',⟨hz,za.2.tail ⟨za.1,hz,v,scores _ _ _ _ _ e,hv',?_⟩⟩,fun _ => hv'⟩
      intro r hr
      have h2 := (law _ _ _ _ _ (lift _ _ _ _ _ e r) (up a za.1 r) hr.le).2.2 hr
      linarith [h1 hv']
    obtain ⟨a,_,ha,p⟩ := obstruction (γ := γ) True
      (fun u z v h o e zu he => gap v (scores _ _ _ _ _ e) u zu.1 he)
      step x ⟨hx,.refl⟩ (approx x hx)
    linarith [ha trivial,top x _ p]
  obtain ⟨B,hB,hx,cov⟩ := basis_below (fun x => x ∈ X)
  obtain ⟨l,hl⟩ := (hB.image b).bddBelow
  have bounds (x) (h : x ∈ X) : l ≤ b x ∧ b x ≤ M := by
    obtain ⟨y,hy,le⟩ := cov x h
    exact ⟨(hl ⟨_,hy,rfl⟩).trans (mono (hx y hy) h le), boundedEscape cap (attain x h)⟩
  have fin := finite_record_range X b V hV up mono l M bounds hit
  refine ⟨fun x h => ⟨attain x h,fun p hp => top x p hp⟩,fin,up,mono,?_⟩
  choose W hw hs hcov using fun t : ℝ => basis_below (fun x => x ∈ X ∧ b x = t)
  refine ⟨⋃ t ∈ b '' X, W t,fin.biUnion (fun t _ => hw t),?_,?_⟩
  · intro x h
    simp only [Set.mem_iUnion] at h
    obtain ⟨t,_,ht⟩ := h
    exact (hs t x ht).1
  intro x h
  obtain ⟨y,hy,le⟩ := hcov (b x) x ⟨h,rfl⟩
  exact ⟨y,Set.mem_biUnion (Set.mem_image_of_mem b h) hy,le,(hs _ _ hy).2⟩
end SharpTailsProofs
