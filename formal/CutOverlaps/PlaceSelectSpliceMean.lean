import CutOverlaps.PlaceSelectSpliceLoss
import CutOverlaps.PlaceSelectSpliceBatch
import CutOverlaps.PointDerivative
import CutOverlaps.PacketGainMeans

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

variable (δ : Distortion.Data φ I) {z y : ℂ}
local notation "run" => RealMultipliers.word φ

open Line

variable (q : Pack A)
include p

theorem exact_product (v : Path q.R) (m : ℕ) :
    Drift.total (shift 1) (q.speed φ) m v =
      cost φ (q.row (block 0 m v)) (q.point φ (shift m v)) := by
  obtain ⟨d⟩ := q.distortion p
  rw [q.speed_eq p,(q.model p).observation.exact_sum d p.conn.nonempty (q.model p).contains,
    cost,q.row_path,q.value p]

theorem old_mean (m : ℕ) :
    (∫ w, cost φ (q.row w) 0 ∂q.roll m) ≤ m * q.chi φ + toll δ := by
  have speed := q.integrable p
  have shiftLaw : MeasurePreserving (shift 1) q.paths q.paths :=
    shift_preserving (bernoulli q.ν) 1
  have integrable : Integrable (fun w => cost φ (q.row w) 0) (q.roll m) := Integrable.of_finite
  rw [← pulled_mean (q.roll_map m) integrable]
  have left := (q.roll_map m).integrable_comp_of_integrable integrable
  have right := Drift.total_integrable shiftLaw speed m
  have bound := integral_mono left (right.add (integrable_const (toll δ)))
    (fun x => show cost φ (q.row (block 0 m x)) 0 ≤ Drift.total (shift 1) (q.speed φ) m x + toll δ
      from by rw [exact_product p q]; exact variation p δ _ (interior_subset p.room) (q.point_mem p _))
  simp only [Pi.add_apply] at bound
  rw [integral_add right (integrable_const _),integral_const,probReal_univ,one_smul,
    drift_mean shiftLaw speed] at bound
  exact bound

theorem chosen_price (x : ↥(level F n)) (hz : z ∈ I) :
    cost φ (spelling F x) z ≤ Pressure.loss (Sets.scale K) x.val + toll δ := by
  obtain ⟨y,hy,eq,_⟩ := p.core.realizes x.property
  have same : act x.val =ᶠ[𝓝 y] run (spelling F x) := by
    have t := read_word F (spelling F x)
    rw [(spelling_spec F x).2] at t
    exact t.eventuallyEq_of_mem (F.op.mem_nhds (p.core.sub hy))
  rw [Pressure.loss,eq,slope,same.deriv_eq,Pressure.bits,← neg_div]
  exact variation p δ _ hz (interior_subset (p.sub hy))

end Shield

end CutOverlaps.History.Sets
