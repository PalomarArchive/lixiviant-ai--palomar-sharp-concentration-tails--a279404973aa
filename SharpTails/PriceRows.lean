module

public import SharpTails.Activity
public import SharpTails.IterData

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing

open Finset Relation

namespace Graph

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

abbrev Occ := Σ x : ↥G.active, ↥(G.edges x.val)

def row (x : ↥G.active) : Finset G.Occ :=
  univ.map ⟨fun e => ⟨x,e⟩,fun _ _ h => by simpa using h⟩

def rows : Iter.Rows ↥G.active G.Occ where
  I := G.row
  l := fun e => e.1
  r := fun e => ⟨e.1.val-G.a e.2.val+G.b e.2.val,G.target e.1.property e.2.property⟩
  L := Fintype.card E
  card := by
    intro x
    rw [row,card_map,card_univ,Fintype.card_coe]
    exact card_le_univ _
  src := by
    intro x e he
    obtain ⟨u,_,rfl⟩ := mem_map.mp he
    rfl
  enabled := by
    rintro ⟨x,u⟩
    exact mem_map.mpr ⟨u,mem_univ _,rfl⟩

def price (z : Price d) : Iter.Price G.Occ where
  size := weight z
  nonneg := weight_nonneg z
  u := fun e => score z.val 1 (G.src e.2.val)
  v := fun e => score z.val 1 (G.dst e.2.val)

theorem terminal (z : Price d) (ε : ℝ)
    (slack : ∀ x ∈ activeStocks (G.firing z.val 1),
      ε * |bestBudget (G.firing z.val 1) x| ≤ 1) :
    Nonempty (Iter.Terminal G.rows (G.price z) ε) := by
  obtain ⟨C,hC,ret⟩ := G.matched
  let e : ↥G.active ≃ ↥(activeStocks (G.firing z.val 1)) :=
    ⟨fun x => ⟨x.val,by rw [G.active_eq _ _ zero_le_one]; exact x.property⟩,
     fun x => ⟨x.val,by rw [← G.active_eq z.val 1 zero_le_one]; exact x.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  refine ⟨⟨d,G.firing z.val 1,G.values z.val 1,Set.finite_range _,
    G.scores _ _,G.lift _ _,G.back _ _,?_,C,hC,ret z.val 1,e,?_,?_,slack⟩⟩
  · intro x y path eq lt
    have h := G.balance _ _ path
    rw [eq] at h
    linarith
  · intro u
    exact ⟨_,G.legal z.val 1 u.2.property⟩
  rintro x y v h o ⟨i,r,ha,hb,rfl,rfl,rfl⟩
  change x.val = G.a i+r at ha
  have le : G.a i ≤ x.val := by rw [ha]; exact fun j => Nat.le_add_right _ _
  let u : G.Occ := ⟨x,i,(G.enabled _ _).mpr le⟩
  refine ⟨u,G.rows.enabled u,?_,rfl,?_⟩
  · change x.val-G.a i+G.b i = y
    rw [ha,hb,show G.a i+r-G.a i = r from funext fun j => Nat.add_sub_cancel_left _ _,add_comm]
  change score z.val 1 (G.dst i) = _
  ring

end Graph
end SharpTailsProofs.Pricing

