import CutOverlaps.PlaceSelectSpliceMean
import CutOverlaps.PlaceSelectSpliceParts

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

def Budget (φ : A → ℂ → ℂ) (I : Set ℂ) (w : List A) (c : ℝ) : Prop :=
  ∀ e : B.E, ∀ z ∈ I, ∀ z₁ ∈ I, ∀ z₂ ∈ I, ∀ z₃ ∈ I,
    cost φ (B.outer e) z₃ + cost φ w z₂ + cost φ (B.bridge e) z₁ + cost φ B.last z ≤ c

include p in
theorem pointwise (anchor : ∀ x, a.word x = spelling F x ++ w)
    (budget : B.Budget φ I w c) (e : B.E) (v : Word Q.q.R m) (x : ↥(level F n)) {z : ℂ} (hz : z ∈ I) :
    cost φ (B.spell a Q e v x) z ≤ Pressure.loss (Sets.scale K) x.val +
      cost φ (Q.q.row v) 0 + (c + 2 * toll δ) := by
  have h₀ := Layout.keep p B.last hz
  have h₁ := Layout.keep p (Q.q.row v) h₀
  have h₂ := Layout.keep p (B.bridge e) h₁
  have h₃ := Layout.keep p w h₂
  have h₄ := Layout.keep p (spelling F x) h₃
  have pay := budget e _ hz _ h₁ _ h₂ _ h₄
  have vary := variation p δ (Q.q.row v) h₀ (interior_subset p.room)
  have price := chosen_price p δ x h₃
  rw [spell,anchor,cost_append p _ _ hz,cost_append p _ _ hz,
    cost_append p _ _ hz,cost_append p _ _ hz]
  simp only [Shield.app]
  rw [cost_append p _ _ h₂]
  linarith only [pay,vary,price]

variable [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
    (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ] (h : ∀ x, κ.real {x} = p.mass n x)


include h in
theorem target_mean :
    (∫ x : ↥(level F n), Pressure.loss (Sets.scale K) x.val ∂κ) = p.mean n := by
  let f := fun x : ↥(level F n) => Pressure.loss (Sets.scale K) x.val
  rw [integral_fintype (show Integrable f κ from Integrable.of_finite),
    Normal.mean,Pressure.meanLoss,← Finset.sum_attach (level F n)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul,h]
  rfl

end Box
end Shield

end CutOverlaps.History.Sets
