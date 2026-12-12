module

public import SharpTails.JumpReserve
public import SharpTails.Glue
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-! The fixed auxiliary graph. The eight extra slots are B,C,F,W,D,E,Z,Y. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- An original complex padded by two reserves, a volume species, spectator
and mode. The simulation mode corresponds to true. -/
def jumpPad {d : ℕ} (q : ℕ) (mode : Bool) (y : Fin d → ℕ) : Fin d ⊕ Fin 8 → ℕ :=
  Sum.elim y ![q - countStock y, q - countStock y, countStock y, 1,
    if mode then 1 else 0, if mode then 0 else 1, 0, 0]

/-- Source of the forward switch in simulation mode and the reverse switch
in reset mode. -/
def jumpSwitch {d : ℕ} (q : ℕ) (mode : Bool) : Fin d ⊕ Fin 8 → ℕ :=
  Sum.elim 0 ![0, 0, 0, 0, if mode then 1 else 0, if mode then 0 else 1,
    if mode then 2*q+1 else 2*q, if mode then 0 else 1]

/-- The four groups of labels are simulation, death, birth and switch. -/
def jumpLiftA {I : Type} {d : ℕ} (q : ℕ) (y : I → Fin d → ℕ) :
    I ⊕ Fin d ⊕ Fin d ⊕ Bool → Fin d ⊕ Fin 8 → ℕ :=
  Sum.elim (fun e => jumpPad q true (y e))
    (Sum.elim (fun i => jumpPad q false (Pi.single i 1))
      (Sum.elim (fun _ => jumpPad q false 0) (jumpSwitch q)))

/-- Products of the four groups of lifted labels. -/
def jumpLiftB {I : Type} {d : ℕ} (q : ℕ) (z : I → Fin d → ℕ) :
    I ⊕ Fin d ⊕ Fin d ⊕ Bool → Fin d ⊕ Fin 8 → ℕ :=
  Sum.elim (fun e => jumpPad q true (z e))
    (Sum.elim (fun _ => jumpPad q false 0)
      (Sum.elim (fun i => jumpPad q false (Pi.single i 1)) (fun m => jumpSwitch q (!m))))

/-- Birth has a unit counter input, with no hidden stock requirement. -/
def jumpLiftIn {I : Type} {d : ℕ} : I ⊕ Fin d ⊕ Fin d ⊕ Bool → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))

/-- Death has a unit counter output. -/
def jumpLiftOut {I : Type} {d : ℕ} : I ⊕ Fin d ⊕ Fin d ⊕ Bool → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))

/-- Lift an original stock with the reserve, spectator and switch counts. -/
def jumpStock {d : ℕ} (q N Z w : ℕ) (mode : Bool) (x : Fin d → ℕ) : Fin d ⊕ Fin 8 → ℕ :=
  Sum.elim x ![N - countStock x, N - countStock x, Z + countStock x, w,
    if mode then 1 else 0, if mode then 0 else 1,
    if mode then 2*q+1 else 2*q, if mode then w else w+1]

theorem jump_count_zero {d : ℕ} : countStock (0 : Fin d → ℕ) = 0 := by
  simp [countStock]

theorem jump_count_unit {d : ℕ} (j : Fin d) : countStock (Pi.single j 1 : Fin d → ℕ) = 1 := by
  simp [countStock, Pi.single_apply]

theorem jump_pad_size {d : ℕ} {q : ℕ} {y : Fin d → ℕ} (mode : Bool)
    (h : countStock y ≤ q) : (∑ j, jumpPad q mode y j) = 2*q+2 := by
  cases mode <;> simp [jumpPad, Fintype.sum_sum_type, Fin.sum_univ_succ]
  all_goals unfold countStock at *; omega

theorem jump_switch_size {d : ℕ} (q : ℕ) (mode : Bool) :
    (∑ j, jumpSwitch (d := d) q mode j) = 2*q+2 := by
  cases mode <;> simp [jumpSwitch, Fintype.sum_sum_type, Fin.sum_univ_succ] <;> omega

theorem jump_degree {d q : ℕ} {I : Type} {y z : I → Fin d → ℕ} (hq : 1 ≤ q)
    (hy : ∀ e, countStock (y e) ≤ q) (hz : ∀ e, countStock (z e) ≤ q)
    (e : I ⊕ Fin d ⊕ Fin d ⊕ Bool) :
    (∑ j, jumpLiftA q y e j) = 2*q+2 ∧ (∑ j, jumpLiftB q z e j) = 2*q+2 := by
  rcases e with i | j | j | m
  · exact ⟨jump_pad_size _ (hy i), jump_pad_size _ (hz i)⟩
  · exact ⟨jump_pad_size _ ((jump_count_unit j).le.trans hq),
      jump_pad_size _ (jump_count_zero.le.trans (Nat.zero_le _))⟩
  · exact ⟨jump_pad_size _ (jump_count_zero.le.trans (Nat.zero_le _)),
      jump_pad_size _ ((jump_count_unit j).le.trans hq)⟩
  · exact ⟨jump_switch_size _ _, jump_switch_size _ _⟩

/-- Weak reversibility of a labelled graph on ordered complexes. -/
def jumpCycles {I S : Type} (a b : I → S) : Prop :=
  ∀ e, Relation.ReflTransGen (fun x y => ∃ i, a i = x ∧ b i = y) (b e) (a e)

theorem jump_lift_cycles {d q : ℕ} {I : Type} {y z : I → Fin d → ℕ} (h : jumpCycles y z) :
    jumpCycles (fun e => (jumpLiftA q y e, jumpLiftIn e))
      (fun e => (jumpLiftB q z e, jumpLiftOut e)) := by
  intro e
  rcases e with i | j | j | m
  · let f := fun x : Fin d → ℕ => (jumpPad q true x, (0 : ℕ))
    refine Relation.ReflTransGen.lift f ?_ _ _ (h i)
    rintro _ _ ⟨i, rfl, rfl⟩
    exact ⟨.inl i, rfl, rfl⟩
  · exact .single ⟨.inr (.inr (.inl j)), rfl, rfl⟩
  · exact .single ⟨.inr (.inl j), rfl, rfl⟩
  · cases m
    · exact .single ⟨.inr (.inr (.inr true)), rfl, rfl⟩
    · exact .single ⟨.inr (.inr (.inr false)), rfl, rfl⟩

theorem jump_stock_update {d q N Z w : ℕ} {x y z : Fin d → ℕ}
    (mode : Bool) (hx : 2*(countStock x+q) ≤ N) (hy : y ≤ x)
    (hyq : countStock y ≤ q) (hzq : countStock z ≤ q) (hw : 1 ≤ w) :
    jumpStock q N Z w mode x - jumpPad q mode y + jumpPad q mode z =
      jumpStock q N Z w mode (x - y + z) := by
  have hsize : countStock y ≤ countStock x := sum_le_sum (fun t _ => hy t)
  have hsum : countStock (x - y + z) + countStock y = countStock x + countStock z := by
    unfold countStock
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.sub_apply]
    have ht : y j ≤ x j := hy j
    omega
  funext j
  rcases j with j | j
  · rfl
  · fin_cases j <;> simp [jumpStock, jumpPad] <;> omega

theorem jump_stock_switch {d : ℕ} (q N Z w : ℕ) (x : Fin d → ℕ) (mode : Bool) :
    jumpStock q N Z w mode x - jumpSwitch q mode + jumpSwitch q (!mode) =
      jumpStock q N Z w (!mode) x := by
  funext j
  rcases j with j | j
  · simp [jumpStock, jumpSwitch]
  · cases mode <;> fin_cases j <;> simp [jumpStock, jumpSwitch]

end SharpTailsProofs

end
