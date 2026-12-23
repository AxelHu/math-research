import CutOverlaps.PlaceSelectBaselineCaption

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain Cells

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)


variable {M : ℕ} {W : Plan φ I M} (Q : Slotted W.S) (a : Target φ I M n ↥(level F n))

namespace Box
variable (B : Box A)
  [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
  (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ] {t u v : ℕ}

local notation "run" => RealMultipliers.word φ
local notation "T" => B.draw a Q κ m
local notation "E₀" => B.outside (m := m) a Q κ
local notation "V₀" => B.copies (m := m) a Q κ
local notation "X₀" => B.target (m := m) a Q κ
local notation "new₀" => symbol E₀


variable (law : ∀ x, κ.real {x} = p.mass n x)

include law in
theorem target_part (t : ℕ) :
    entropy (T).paths univ (symbol (a.tag t ∘ X₀)) (blank _) =
      CollisionSum.entropy (p.mass n) (a.tag t) := by
  rw [symbol_price]
  have h := B.read_target (m := m) a Q κ
  exact price_on_support (T).ν X₀ (fun x =>
    (h.measureReal_preimage (measurableSet_singleton x).nullMeasurableSet).trans (law x)) _

include law in
theorem refinements (le : t ≤ u) :
    let m := repeats p W Q n
    entropy (B.draw a Q κ m).paths univ (symbol (B.caption p Q a κ m u)) (symbol (B.caption p Q a κ m t)) ≤
      expense p W Q a B.last u - expense p W Q a B.last t := by
  intro m
  rw [B.exposed,B.exposed]
  have sr : (symbol (a.tag u ∘ B.target (m := m) a Q κ)).refines
      (symbol (a.tag t ∘ B.target (m := m) a Q κ)) := by
    let x := B.target (m := m) a Q κ
    intro w z h
    change a.tag t (x (z 0)) = a.tag t (x (w 0))
    rw [a.parent le (x (z 0)),a.parent le (x (w 0)),(show a.tag u (x (z 0)) = a.tag u (x (w 0)) from h)]
  have tv : (symbol (Q.q.oldTag p B.last u ∘ B.copies (m := m) a Q κ)).refines
      (symbol (Q.q.oldTag p B.last t ∘ B.copies (m := m) a Q κ)) := by
    intro w z h
    exact Q.q.old_nested p B.last le h
  refine (label_cost _ sr tv).trans_eq ?_
  rw [B.target_part p Q a κ law,B.target_part p Q a κ law,B.second_part,B.second_part]
  rfl

include law in
theorem low_cost {δ : ℝ} (live : 1 ≤ M) (le : t ≤ u) (fine : v+1 ≤ u)
    (bill : expense p W Q a B.last u - expense p W Q a B.last t ≤ δ) :
    let m := repeats p W Q n
    Scan.LowCost (B.draw a Q κ m) φ I (B.caption p Q a κ m t) v δ := by
  intro m
  obtain ⟨L,eq⟩ := PacketGain.compress (B.caption p Q a κ m u)
  refine ⟨L,?_,?_⟩
  · intro x y same z hz
    exact (B.diameter p Q a κ live x y ((eq x y).mp same) hz).trans
      ((mul_le_mul_of_nonneg_left (TestGeometry.mesh_mono fine)
        (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (Phase.finer _).symm)
  rw [symbol_same eq]
  exact (B.refinements p Q a κ law le).trans bill

end Box
end Shield

end CutOverlaps.History.Sets
