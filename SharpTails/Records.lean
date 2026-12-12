module

public import SharpTails.Moves

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- A prefix step before the first zero index. At every translation
where the source value is below the source score v, the height changes
by the same amount as on the original step. -/
def recordStep {d : ℕ} (X : Set (Fin d → ℕ)) (b : (Fin d → ℕ) → ℝ)
    (V : Set ℝ) (x y : Fin d → ℕ) : Prop :=
  x ∈ X ∧ y ∈ X ∧ ∃ v ∈ V, b x < v ∧ ∀ r, b (x+r) < v →
    b (y+r) - b y = b (x+r) - b x

theorem gap_above {d : ℕ} {X : Set (Fin d → ℕ)}
    {b : (Fin d → ℕ) → ℝ} (mono : MonotoneOn b X) {V : Set ℝ} (hV : V.Finite) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ v ∈ V, ∀ x ∈ X, v < b x → γ ≤ b x - v := by
  classical
  induction V, hV using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert v V _ _ ih =>
    obtain ⟨γ,hg,prop⟩ := ih
    obtain ⟨B,hB,hx,cover⟩ := basis_below (fun x => x ∈ X ∧ v < b x)
    have single : ∃ g : ℝ, 0 < g ∧ ∀ x ∈ X, v < b x → g ≤ b x - v := by
      by_cases hn : B.Nonempty
      · obtain ⟨m,hm,le⟩ := Finset.exists_min_image hB.toFinset b
          (by simpa using hn)
        have hm' : m ∈ B := by simpa using hm
        refine ⟨b m - v,sub_pos.mpr (hx m hm').2,?_⟩
        intro x xx h
        obtain ⟨z,hz,hle⟩ := cover x ⟨xx,h⟩
        linarith [(le z (by simpa)).trans (mono (hx z hz).1 xx hle)]
      · refine ⟨1,one_pos,?_⟩
        intro x xx h
        obtain ⟨z,hz,_⟩ := cover x ⟨xx,h⟩
        exact (hn ⟨z,hz⟩).elim
    obtain ⟨g,hg',p⟩ := single
    refine ⟨min γ g,lt_min hg hg',?_⟩
    intro w hw x xx h
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact (min_le_right _ _).trans (p x xx h)
    · exact (min_le_left _ _).trans (prop w hw x xx h)

private theorem offsets {d : ℕ} {X : Set (Fin d → ℕ)}
    {b : (Fin d → ℕ) → ℝ} {V : Set ℝ} {γ : ℝ}
    (up : ∀ x ∈ X, ∀ r, x+r ∈ X)
    (gap : ∀ v ∈ V, ∀ x ∈ X, v < b x → γ ≤ b x - v)
    {x y : Fin d → ℕ} (path : Relation.ReflTransGen (recordStep X b V) x y) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ r, b (x+r) - b x < γ →
      (b (x+r) - b x ∈ T ∨ b (y+r) - b y = b (x+r) - b x) := by
  induction path with
  | refl => exact ⟨∅,Set.finite_empty,fun _ _ => .inr rfl⟩
  | @tail a w _ e ih =>
    obtain ⟨xa,_,v,hv,hlt,shift⟩ := e
    obtain ⟨T,ht,p⟩ := ih
    refine ⟨insert (v-b a) T,ht.insert _,?_⟩
    intro r h
    rcases p r h with mem|eq
    · exact .inl (Set.mem_insert_of_mem _ mem)
    rcases lt_trichotomy (b (a+r)) v with hlt'|he|hgt
    · exact .inr ((shift r hlt').trans eq)
    · left
      exact Set.mem_insert_iff.mpr (.inl (by linarith))
    · linarith [gap v hv _ (up a xa r) hgt]

/-- Section 5.1. An upward domain with a bounded monotone height, a finite
set of source scores and a tight prefix to a critical stock from each stock
has finitely many heights over all totals. No rationality is required. -/
theorem finite_record_range {d : ℕ} (X : Set (Fin d → ℕ)) (b : (Fin d → ℕ) → ℝ)
    (V : Set ℝ) (hV : V.Finite) (up : ∀ x ∈ X, ∀ r, x+r ∈ X)
    (mono : MonotoneOn b X) (l u : ℝ) (bound : ∀ x ∈ X, l ≤ b x ∧ b x ≤ u)
    (hit : ∀ x ∈ X, ∃ y ∈ X, b y ∈ V ∧ Relation.ReflTransGen (recordStep X b V) x y) :
    (b '' X).Finite := by
  classical
  obtain ⟨γ,hg,gap⟩ := gap_above mono hV
  have localRange (x) (hx : x ∈ X) :
      {v | ∃ r, v = b (x+r) ∧ v - b x < γ}.Finite := by
    obtain ⟨y,hy,hv,path⟩ := hit x hx
    obtain ⟨T,ht,p⟩ := offsets up gap path
    refine ((ht.insert 0).image (fun w => w + b x)).subset ?_
    rintro _ ⟨r,rfl,h⟩
    refine ⟨b (x+r) - b x,?_,sub_add_cancel _ _⟩
    rcases p r h with mem|eq
    · exact Set.mem_insert_of_mem _ mem
    have hm : b y ≤ b (y+r) := mono hy (up y hy r) (fun i => Nat.le_add_right _ _)
    rcases hm.eq_or_lt with h0|h1
    · exact Set.mem_insert_iff.mpr (.inl (by linarith))
    · linarith [gap _ hv _ (up y hy r) h1]
  have band (c : ℝ) : (b '' {x | x ∈ X ∧ c ≤ b x ∧ b x < c + γ}).Finite := by
    let P := fun x => x ∈ X ∧ c ≤ b x ∧ b x < c + γ
    obtain ⟨B,hB,hx,cov⟩ := basis_below P
    refine (hB.biUnion (fun x h => localRange x (hx x h).1)).subset ?_
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,h,le⟩ := cov z hz
    refine Set.mem_biUnion h ⟨z-x,?_,?_⟩
    · congr 1
      funext i
      exact (Nat.add_sub_of_le (le i)).symm
    · linarith [(hx x h).2.1,hz.2.2]
  have init : ∀ n : ℕ, (b '' {x | x ∈ X ∧ b x < l + n * γ}).Finite := by
    intro n
    induction n with
    | zero =>
      refine Set.finite_empty.subset ?_
      rintro _ ⟨x,⟨hx,h⟩,rfl⟩
      simp at h
      exact (not_lt_of_ge (bound x hx).1 h).elim
    | succ n ih =>
      refine (ih.union (band (l+n*γ))).subset ?_
      rintro _ ⟨x,⟨hx,h⟩,rfl⟩
      push_cast at h
      rcases lt_or_ge (b x) (l+n*γ) with hl|hl
      · exact .inl ⟨x,⟨hx,hl⟩,rfl⟩
      · exact .inr ⟨x,⟨hx,hl,by linarith⟩,rfl⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((u-l)/γ)
  have h := (div_lt_iff₀ hg).mp hn
  exact (init n).subset (Set.image_mono fun x hx => ⟨hx,by linarith [(bound x hx).2]⟩)

end SharpTailsProofs

