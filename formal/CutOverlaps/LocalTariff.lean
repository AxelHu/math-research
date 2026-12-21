import CutOverlaps.GridTariff
import CutOverlaps.PriceLedger

/-! Local versions of the two-rate code. All prices and forecasts
use the same conditional samples as the packet bound. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Ledger
open Cells Tariff

variable {F I K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] [Fintype K] (P Q : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (C : Cells F)

def cost (f : F → I) (x : F) := (Kernel.draw C P f x).information
def mass (f : F → I) (x : F) := (Kernel.draw C P f x).atom

theorem cost_nonneg (f : F → I) (x : F) : 0 ≤ cost P C f x :=
  entropy_nonneg _ MeasurableSet.univ _ _

theorem integrate_cost (f : F → I) :
    (∫ x, cost P C f x ∂P) = entropy P Set.univ (label f) C :=
  Kernel.expected C P f

theorem mass_valid (f : F → I) (x : F) : Valid (mass P C f x) :=
  valid_atom _

theorem mass_fixed (f : F → I) {x y : F} (hy : y ∈ C.atPoint x) :
    mass P C f y = mass P C f x := by
  unfold mass Kernel.draw
  rw [C.stable hy]

theorem self_cost (f : F → I) (B : ℝ) (x : F) :
    avg P C (fun y => capped B (mass P C f x (f y))) x ≤ cost P C f x := by
  let d := Kernel.draw C P f x
  rw [cost,Law.formula]
  change (∑ i, d.weight i * capped B (d.atom (d.value i))) ≤ ∑ i, d.weight i*bits (d.fiber i)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((d.positive i).le)
  change capped B (d.atom (d.value i)) ≤ bits (d.fiber i)
  have eq : d.atom (d.value i) = d.fiber i := (d.fiber_sum i).symm
  rw [eq,capped,if_pos (d.fiber_positive i)]
  exact min_le_left _ _

def test (f : F → I) (B : ℝ) (x : F) :=
  capped B (mass P C f x (f x))

theorem test_range (f : F → I) {B : ℝ} (nn : 0 ≤ B) (x : F) :
    0 ≤ test P C f B x ∧ test P C f B x ≤ B :=
  clipped nn ((mass_valid P C f x).1 _) ((mass_valid P C f x).le_one _)

theorem test_cost (f : F → I) (B : ℝ) {x : F} (h : 0 < P.real (C.atPoint x)) :
    avg P C (test P C f B) x ≤ cost P C f x := by
  refine le_trans ?_ (self_cost P C f B x)
  exact avg_mono P h fun y hy => by rw [test,mass_fixed P C f hy]

theorem test_mean (f : F → I) (B : ℝ) :
    (∫ x, test P C f B x ∂P) ≤ entropy P Set.univ (label f) C := by
  rw [←integrate_cost,←avg_cost P C (test P C f B)]
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  filter_upwards [Kernel.live C P] with x hx
  exact test_cost P C f B hx

theorem cost_bound (Z : F → K → ℤ) (x : F) (D : ℕ)
    {w : (K → ℤ) → ℝ} (ok : Valid w) :
    cost Q C Z x ≤ 1 + avg Q C (fun y => capped (limit K D) (w (Z y))) x +
      avg Q C (fun y => size (Z y)) x/2^D := by
  rw [sample_eq,sample_eq]
  exact estimate (Kernel.sample Q (C.atPoint x)).mass
    (fun i => Z ((Kernel.sample Q (C.atPoint x)).value i)) ok D

theorem insured (Z : F → K → ℤ) {x : F} (h : 0 < Q.real (C.atPoint x)) (D : ℕ) :
    cost Q C Z x ≤ 1 + avg Q C (test P C Z (limit K D)) x +
      avg Q C (fun y => size (Z y)) x/2^D := by
  have e := cost_bound Q C Z x D (mass_valid P C Z x)
  refine e.trans_eq ?_
  have see := avg_equal Q h
    (f := fun y => capped (limit K D) (mass P C Z x (Z y)))
    (g := test P C Z (limit K D)) (fun y hy => by rw [test,mass_fixed P C Z hy])
  rw [see]

theorem direct_cost (Z : F → K → ℤ) (x : F) :
    cost P C Z x ≤ Tariff.width K 0 + avg P C (fun y => size (Z y)) x := by
  rw [sample_eq]
  exact direct (Kernel.sample P (C.atPoint x)).mass
    (fun i => Z ((Kernel.sample P (C.atPoint x)).value i))

theorem rough_cost (Z : F → K → ℤ) (x : F) (D : ℕ) :
    cost P C Z x ≤ 1 + min (Tariff.width K 0 + avg P C (fun y => size (Z y)) x) (limit K D) +
      avg P C (fun y => size (Z y)) x/2^D := by
  refine (cost_bound P C Z x D (valid_code 0)).trans
    (add_le_add (add_le_add le_rfl (le_min ?_ ?_)) le_rfl)
  · rw [←avg_fixed P C x (Tariff.width K 0),←avg_add]
    rw [sample_eq,sample_eq]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun i => coarse_free _ _
  conv_rhs => rw [←avg_fixed P C x (limit K D)]
  rw [sample_eq,sample_eq]
  have hn : 0 ≤ limit K D := zero_le_one.trans (one_le D)
  exact integral_mono Integrable.of_finite Integrable.of_finite fun i =>
    (clipped hn ((valid_code 0).1 _) ((valid_code 0).le_one _)).2

end CutOverlaps.Dictionary.Ledger
