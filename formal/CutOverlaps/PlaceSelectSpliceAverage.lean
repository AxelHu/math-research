import CutOverlaps.PlaceSelectSplicePrice

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable {M L : ℕ} {W : Plan φ I M} (δ : Distortion.Data φ I)
    (a : Target φ I M n ↥(level F n)) (Q : Slotted W.S) (B : Box A) {w : List A} {c : ℝ}

local notation "run" => RealMultipliers.word φ


namespace Box

variable [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
    (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ] (h : ∀ x, κ.real {x} = p.mass n x)


include h in
theorem average (m : ℕ) (anchor : ∀ x, a.word x = spelling F x ++ w)
    (budget : B.Budget φ I w c) :
    (B.draw a Q κ m).chi φ ≤ p.mean n + m * Q.q.chi φ + c + 3 * toll δ := by
  let q := B.draw a Q κ m
  let v := B.copies (m := m) a Q κ
  let u := B.target (m := m) a Q κ
  let f := fun x : ↥(level F n) => Pressure.loss (Sets.scale K) x.val
  let g := fun y : Word Q.q.R m => cost φ (Q.q.row y) 0
  let bound := fun j : q.R => f (u j) + g (v j) + (c + 2 * toll δ)
  have first : Integrable (fun j => f (u j)) q.ν := Integrable.of_finite
  have second : Integrable (fun j => g (v j)) q.ν := Integrable.of_finite
  have law : (∫ j, bound j ∂q.ν) =
      p.mean n + (∫ y, g y ∂Q.q.roll m) + (c + 2 * toll δ) := by
    unfold bound
    rw [integral_add (show Integrable (fun j => f (u j) + g (v j)) q.ν from first.add second) (integrable_const _),integral_add first second,
      integral_const,probReal_univ,one_smul]
    have hf := pulled_mean (B.read_target (m := m) a Q κ)
      (show Integrable f κ from Integrable.of_finite)
    have hg := pulled_mean (B.read_copies (m := m) a Q κ)
      (show Integrable g (Q.q.roll m) from Integrable.of_finite)
    exact congrArg (· + (c + 2*toll δ)) (congrArg₂ (· + ·) (hf.trans (target_mean p κ h)) hg)
  have finite : Integrable bound q.ν := Integrable.of_finite
  have upper := integral_mono (q.integrable p) (q.head_map.integrable_comp_of_integrable finite)
    (fun x => B.pointwise p δ a Q anchor budget _ _ _ (q.point_mem p (shift 1 x)))
  have total := upper.trans_eq ((pulled_mean q.head_map finite).trans law)
  have old : (∫ y, g y ∂Q.q.roll m) ≤ m*Q.q.chi φ + toll δ := old_mean p δ Q.q _
  change q.chi φ ≤ _ at total
  change q.chi φ ≤ _
  linarith only [total,old]

end Box
end Shield

end CutOverlaps.History.Sets
