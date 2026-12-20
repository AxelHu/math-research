import SliceOscillations.Averages.Displaced
import SliceOscillations.Averages.CentralRun

/-! The all-word counting measure at the inverse branch coordinates.
A central run confines the tail error to the diameter of one cylinder. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.OffsetCount

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant CentralRun Displaced

def base (v : Circle) {n : ℕ} (w : Word n) := project v (tiny.wordMap n w 0)

def selected (v : Circle) (y a t : ℝ) (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w => dist (base v w) (centre a n y) ≤ t * radius n

def mass (v : Circle) (y a t : ℝ) (n : ℕ) :=
  ((125:ℝ)/169)^n * (selected v y a t n).card

def address (v : Circle) (y : ℝ) {n : ℕ} (w : Word n) := (y - base v w) / radius n

theorem criterion {v : Circle} {y a t : ℝ} {n : ℕ} {w : Word n} :
    w ∈ selected v y a t n ↔ address v y w ∈ Icc (a-t) (a+t) := by
  classical
  rw [selected,Finset.mem_filter,and_iff_right (Finset.mem_univ _),Real.dist_eq,
    abs_le,centre,address,Set.mem_Icc,le_div_iff₀ (rad_pos n),div_le_iff₀ (rad_pos n)]
  constructor <;> intro h <;> constructor <;> linarith

def region (v : Circle) (y a t : ℝ) (n : ℕ) :=
  obs v ⁻¹' closedBall (centre a n y) (t * radius n)

def sample (v : Circle) (y a t : ℝ) (k n : ℕ) :=
  p.real (region v y a t n ∩ future n k) / (freq k * radius n)

def words {n : ℕ} (k : ℕ) (F : Finset (Word n)) :=
  ⋃ w ∈ F, symbolic w ∩ future n k

theorem total {n : ℕ} (k : ℕ) (F : Finset (Word n)) :
    p.real (words k F) = (F.card:ℝ) * ((169:ℝ)⁻¹^n * freq k) := by
  have disjoint : Set.PairwiseDisjoint (↑F : Set (Word n))
      (fun w => symbolic w ∩ future n k) := by
    intro w _ z _ ne
    exact Set.disjoint_left.mpr (fun _ h g => ne (funext fun i => (h.1 i).symm.trans (g.1 i)))
  rw [words,measureReal_biUnion_finset disjoint (fun w _ =>
    (symbolic_meas w).inter (measurable_future n k))]
  simp only [CentralRun.conditional,Finset.sum_const,nsmul_eq_mul]

theorem read (v : Circle) (y a t : ℝ) (k n : ℕ) :
    mass v y a t n =
      p.real (words k (selected v y a t n)) / (freq k * radius n) := by
  rw [total,mass,radius,scale,div_eq_mul_inv (125:ℝ),mul_pow]
  have fk := (CentralRun.pos k).ne'
  field_simp

theorem close {v : Circle} {n k : ℕ} {w : Word n} {x : Stream}
    (hx : x ∈ symbolic w) (hx' : x ∈ future n k) :
    dist (obs v x) (base v w) ≤ r k * radius n := by
  rw [project_word v w x hx,branch,base,Real.dist_eq,add_sub_cancel_left,abs_mul,
    abs_of_pos (rad_pos n),mul_comm (radius n)]
  exact mul_le_mul_of_nonneg_right
    ((projection_le (v * spin n) _).trans (CentralRun.near hx')) (rad_pos n).le

theorem right (v : Circle) (y a t : ℝ) (k n : ℕ) :
    mass v y a t n ≤ sample v y a (t+r k) k n := by
  rw [read v y a t k n,sample]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_)
    (mul_nonneg (CentralRun.pos k).le (rad_pos n).le)
  intro x hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  obtain ⟨hw',h⟩ := mem_iUnion.mp hw
  classical
  rw [selected,Finset.mem_filter] at hw'
  have e := hw'.2
  refine ⟨mem_closedBall.mpr ?_,h.2⟩
  rw [add_mul,add_comm]
  exact (dist_triangle _ (base v w) _).trans (add_le_add (close h.1 h.2) e)

theorem left (v : Circle) (y a t : ℝ) (k n : ℕ) :
    sample v y a (t-r k) k n ≤ mass v y a t n := by
  rw [read v y a t k n,sample]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_)
    (mul_nonneg (CentralRun.pos k).le (rad_pos n).le)
  rintro x ⟨hx,hk⟩
  let w := addr n x
  have hw : x ∈ symbolic w := fun _ => rfl
  refine mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨?_,hw,hk⟩⟩
  classical
  rw [selected,Finset.mem_filter]
  refine ⟨Finset.mem_univ w,(dist_triangle _ (obs v x) _).trans ?_⟩
  rw [dist_comm (base v w)]
  refine (add_le_add (close hw hk) (mem_closedBall.mp hx)).trans ?_
  exact le_of_eq (by ring)

end SliceOscillations.Averages.OffsetCount
