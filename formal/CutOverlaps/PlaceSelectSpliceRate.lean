import CutOverlaps.PlaceSelectMeshFinal
import CutOverlaps.ImageHausdorff
import DistinctPressure.DefectWindow

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

open DistinctPressure Defect

def speed (φ : A → ℂ → ℂ) (x : Path q.R) :=
  bits ‖deriv (q.map φ (x 0)) (q.point φ (shift 1 x))‖

def chi (φ : A → ℂ → ℂ) := ∫ x, q.speed φ x ∂q.paths

def data (l : ℕ) (hl : 0 < l) : Packet where
  slots := l
  slots_pos := hl
  information := q.limit p
  lyapunov := q.chi φ

include p

theorem small (w : List A) (pos : 0 < w.length) {z : ℂ} (hz : z ∈ V) :
    ‖deriv (RealMultipliers.word φ w) z‖ < 1 := by
  induction w with
  | nil => simp at pos
  | cons a w ih =>
    by_cases h : 0 < w.length
    · let g := RealMultipliers.word φ w
      have hx := Pack.keep p w hz
      have chain := deriv_comp z ((F.letter a).hol _ (p.inside hx)).differentiableAt
        (F.hol w _ (p.inside hz)).differentiableAt
      change ‖deriv (φ a ∘ g) z‖ < 1
      unfold g
      rw [chain,norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (p.derivative a _ hx) (ih h).le
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact p.derivative a _ hz

theorem distortion : Nonempty (Distortion.Data (q.map φ) I) :=
  Distortion.analytic (q.system p) p.compact p.sys.sub
    (fun a _ hx => (q.system p).forward a (p.sys.sub hx))
    (fun a => (F.hol (q.word a)).mono p.base)
    (fun a _ hx => small p _ (q.positive a) (p.sys.sub hx))

theorem speed_eq : q.speed φ = (q.model p).observation.speed := by
  funext x
  rw [speed, q.value p]
  rfl

theorem integrable : Integrable (q.speed φ) q.paths := by
  obtain ⟨d⟩ := q.distortion p
  rw [q.speed_eq p]
  exact (q.model p).observation.integrable_speed d p.conn.nonempty
    (q.model p).contains (Line.bernoulli q.ν)

theorem rate : 0 < q.chi φ ∧ q.limit p ≤ (dimH K).toReal * q.chi φ := by
  obtain ⟨d⟩ := q.distortion p
  let s := (q.model p).observation
  let b := Line.bernoulli q.ν
  have pos := s.lyapunov_positive d p.conn.nonempty (q.model p).contains b
  have dim := s.image_hausdorff d p.conn.nonempty (q.model p).contains b
  have full : s.imageLaw b K = 1 := by
    have pre : (Subtype.val ∘ s.point) ⁻¹' K = univ := eq_univ_of_forall
      (fun x => by
        change ((q.model p).observation.point x).val ∈ K
        rw [← q.value p]
        exact q.mem p x)
    rw [Presentation.imageLaw,Measure.map_apply (measurable_subtype_coe.comp s.on_core)
      p.core.compact.measurableSet,pre,measure_univ]
  have h := dim.positive K (by rw [full]; exact one_ne_zero)
  have finite : dimH K ≠ ⊤ := by
    intro ht
    exact p.gap.1.ne ((congrArg ENNReal.toReal ht).trans ENNReal.toReal_top).symm
  rw [chi,q.speed_eq p,q.projected p]
  exact ⟨pos,(div_le_iff₀ pos).mp ((ENNReal.ofReal_le_iff_le_toReal finite).mp h)⟩

theorem nonnegative (l : ℕ) (hl : 0 < l) :
    0 ≤ (q.data p l hl).defect (dimH K).toReal := sub_nonneg.mpr (q.rate p).2

end Pack

end CutOverlaps.History.Sets
