import CutOverlaps.PlaceSelectSpliceBox

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Line

variable {M L : ℕ} {X : Type} [Fintype X]
    {W : Plan φ I M} (a : Target φ I M n X) (Q : Slotted W.S)

namespace Box

variable (B : Box A)

variable [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (κ : Measure X) [IsProbabilityMeasure κ]

local notation "T" => B.draw a Q κ m
local notation "G" => B.E × Word Q.T m
local notation "U" => Word W.S.A (m*Q.slots)
local notation "I₀" => B.key (m := m) a Q κ
local notation "X₀" => B.target (m := m) a Q κ

def record : (G × X) × U ≃ (T).R where
  toFun z := ((z.1.1.1,Q.batch m (z.1.1.2,z.2)),z.1.2)
  invFun y := (((I₀ y).1, X₀ y),(I₀ y).2)
  left_inv := by
    rintro ⟨⟨⟨e,u⟩,x⟩,v⟩
    simp [key,target]
  right_inv := by
    rintro ⟨⟨e,v⟩,x⟩
    simp [key,target]

theorem spells (j : (T).R) :
    (T).word j = B.outer (I₀ j).1.1 ++ (a.word (X₀ j) ++ B.guard Q (I₀ j).1 (I₀ j).2) := by
  rcases j with ⟨⟨e,v⟩,x⟩
  change B.spell a Q e v x = _
  simp [spell,key,target,guard]

private theorem atom {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (ν : Measure E) (μ : Measure F) [SFinite μ] (e : E) (f : F) :
    (ν.prod μ).real {(e,f)} = ν.real {e} * μ.real {f} := by
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod]

theorem factors {μ : X → ℝ} (h : ∀ x, κ.real {x} = μ x) :
    Factors (T).ν I₀ X₀ (fun z => B.extra Q z.1 * Iid.weight W.S.ν z.2) μ := by
  rintro ⟨⟨e,u⟩,v⟩ x
  let E := B.record (m := m) a Q κ
  have eq : {y | I₀ y = ((e,u),v) ∧ X₀ y = x} = {E (((e,u),x),v)} := by
    ext y
    change (I₀ y = ((e,u),v) ∧ X₀ y = x) ↔ y = E (((e,u),x),v)
    rw [← E.symm_apply_eq]
    change _ ↔ (((I₀ y).1, X₀ y),(I₀ y).2) = _
    simp only [Prod.ext_iff]
    tauto
  rw [eq]
  change ((B.ν.prod (Q.q.roll m)).prod κ).real {((e,Q.batch m (u,v)),x)} = _
  rw [atom,atom,h,Q.batch_weight]
  simp only [extra]
  ring

variable {μ : X → ℝ} (h : ∀ x, κ.real {x} = μ x) (short : B.Short a Q m L)
    (enough : W.b*n ≤ m*Q.slots)

def layout : Layout W a T μ (m*Q.slots) L where
  «G» := B.E × Word Q.T m
  weight := B.extra Q
  nonneg := B.extra_nonneg Q
  total := B.extra_total Q m
  key := I₀
  target := X₀
  law := B.factors a Q κ h
  outer := fun g => B.outer g.1
  guard := B.guard Q
  placed := B.free Q
  spelling := B.spells a Q κ
  short := fun g x v => short g.1 (Q.batch m (g.2,v)) x
  enough := enough

theorem complete : (B.layout a Q κ h short enough).Complete :=
  (B.record a Q κ).symm.bijective

end Box
end Shield

end CutOverlaps.History.Sets
