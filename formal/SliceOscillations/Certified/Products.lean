import SliceOscillations.Certified.Perturb

/-! Telescoping the local count inequality along a certified path of interval choices. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Products

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Dynamics Tree

theorem refine_one (v : Circle) (y : ℝ) (U : Set ℂ) (n m : ℕ)
    (b : Children.Cap (v * spin n) m) :
    count v y U (n+1) ≤ count v y U n * m := by
  rw [Local.total]
  have u := Finset.sum_le_sum (s := hit v y U n) (fun w _ =>
    (Finset.card_le_card (Local.part v y U w 1)).trans (b _))
  simpa only [Finset.sum_const,smul_eq_mul] using u

structure Gauge where
  weight : ℕ → ℕ
  low : ℕ
  cost : ℕ
  numerator : ℕ
  denominator : ℕ
  pos : 0 < low
  small {d : ℕ} : 750 ≤ d → low ≤ weight d
  large {d : ℕ} : 750 ≤ d → d ≤ 7500 → weight d ≤ cost * low
  edge {d e m : ℕ} : 750 ≤ d → d ≤ 7500 → e ≤ 7500 → 4*m*d ≤ 15*e →
    denominator * m * weight d ≤ numerator * weight e

def original : Gauge :=
  ⟨id,750,10,15,4,by decide,fun t => t,fun _ t => t,fun _ _ _ t => t⟩

def adjusted : Gauge :=
  ⟨Perturb.weight,675000000,11,14999985,4000000,by decide,
    Perturb.lower,Perturb.upper,Perturb.transition⟩

theorem weighted (g : Gauge) {root : Table} (p : Good root) (v : Circle) (y : ℝ) (U : Set ℂ)
    (n k d : ℕ) (j : frame root (v * spin n) d) :
    count v y U (n+k) * g.denominator^k * g.weight d ≤
      count v y U n * g.numerator^k * (g.cost * g.low) := by
  induction k generalizing n d with
  | zero =>
    rw [Nat.add_zero,pow_zero,pow_zero]
    obtain ⟨l,h⟩ := (Dynamics.step p j).1
    exact Nat.mul_le_mul_left _ (g.large l h)
  | succ k ih =>
    obtain ⟨⟨l,h⟩,m,f,b,a,q⟩ := Dynamics.step p j
    rw [mul_assoc,← spin_add] at a
    have t := ih (n+1) f a
    have r := refine_one v y U n m b
    obtain ⟨l',h'⟩ := (Dynamics.step p a).1
    have u : 0 < g.weight f := g.pos.trans_le (g.small l')
    refine Nat.le_of_mul_le_mul_right ?_ u
    calc
      _ = count v y U (n+1+k) * g.denominator^k * g.weight f *
          (g.denominator*g.weight d) := by
        rw [show n+(k+1) = n+1+k by omega,pow_succ]
        ring
      _ ≤ count v y U (n+1) * g.numerator^k * (g.cost*g.low) *
          (g.denominator*g.weight d) := Nat.mul_le_mul_right _ t
      _ ≤ count v y U n * m * g.numerator^k * (g.cost*g.low) *
          (g.denominator*g.weight d) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ r))
      _ = count v y U n * g.numerator^k * (g.cost*g.low) *
          (g.denominator*m*g.weight d) := by ring
      _ ≤ count v y U n * g.numerator^k * (g.cost*g.low) *
          (g.numerator*g.weight f) := Nat.mul_le_mul_left _ (g.edge l h h' q)
      _ = _ := by rw [pow_succ];ring

theorem count_all (g : Gauge) {root : Table} (p : Good root) (v : Circle) (y : ℝ)
    (U : Set ℂ) (n k : ℕ) :
    count v y U (n+k) * g.denominator^k ≤ g.cost * count v y U n * g.numerator^k := by
  obtain ⟨d,j⟩ := Dynamics.start root (v * spin n)
  refine Nat.le_of_mul_le_mul_right ?_ g.pos
  calc
    _ ≤ count v y U (n+k) * g.denominator^k * g.weight d :=
      Nat.mul_le_mul_left _ (g.small (Dynamics.step p j).1.1)
    _ ≤ count v y U n * g.numerator^k * (g.cost*g.low) := weighted g p v y U n k d j
    _ = _ := by ring

end SliceOscillations.Certified.Products
