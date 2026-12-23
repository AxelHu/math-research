import CutOverlaps.PlaceSelectMeshTarget

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

open DistinctPressure DistinctPressure.PacketGain Cells Shield

variable {M : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} (a : Target φ I M n X)
    {ζ ε C x : ℝ}

private theorem length_bound {x ε : ℝ} (large : 2 ≤ x) (small : ε < 1/2)
    {l : ℕ} (extra : (l:ℝ) ≤ ε/10*⌈x^2⌉₊) :
    ((⌈x^2⌉₊+l:ℕ):ℝ) ≤ (1+ε/10)*⌈x^2⌉₊ ∧ ((⌈x^2⌉₊+l:ℕ):ℝ) ≤ x^3 := by
  rw [Nat.cast_add,add_mul,one_mul]
  refine ⟨add_le_add le_rfl extra,?_⟩
  have sl := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg ⌈x^2⌉₊ : (0:ℝ) ≤ _)
  have floor := Nat.ceil_lt_add_one (sq_nonneg x)
  have sq : 4 ≤ x^2 := by nlinarith only [large]
  have room' := mul_le_mul_of_nonneg_left large (sq_nonneg x)
  linarith only [extra,sl,floor,sq,room']

theorem charge {P : Cells (Path q.R)} {E : ℝ} {d : ℕ}
    (eps : 0 < ε) (small : ε < 1/2) (hz : 0 < ζ) (tiny : ζ < 1/20)
    (nn : 0 ≤ C) (fits : 2 ≤ x ∧ 4 ≤ ζ*x ∧ x^5 ≤ (depth ((1-ζ)*x):ℝ))
    (inv : q.Inverse φ I d) (per : (d:ℝ)+1 ≤ x^2)
    (extra : (l:ℝ) ≤ ε/10*⌈x^2⌉₊)
    (known : (CutOverlaps.words q.R ⌈x^2⌉₊).refines P)
    (uniform : q.Uniform φ I P ⌈x^2⌉₊ (⌈x^2⌉₊ * Components.tolerance (Scale.resolution x)))
    (price : CollisionSum.conditional μ (a.tag (depth x)) (a.tag (depth (2*x))) ≤
      E / ⌈x^2⌉₊ + (a.classes (2*x) - a.classes x) * slack M n)
    (test : (1-ε/10) * E ≤ q.rowInfo p ⌈x^2⌉₊ l P ((2+5*ζ)*x) + C) :
    a.score μ (2*x) - a.score μ x ≤
      (1+ε) * Scale.span (q.track p) ζ x + 2*(C+5*nine)/x^2 +
       slack M n * (a.classes (2*x) - a.classes x) := by
  have hx : 0 < x := by linarith only [fits.1]
  have hk : (0:ℝ) < ⌈x^2⌉₊ := (sq_pos_of_pos hx).trans_le (Nat.le_ceil _)
  obtain ⟨length,many⟩ := length_bound fits.1 small extra
  have inner := q.row_bound p known uniform inv per many tiny fits
  have bound := test.trans (add_le_add_left inner C)
  rw [add_assoc,add_comm (5*nine)] at bound
  have adj := Scale.adjusted_price eps small hx
    (add_nonneg nn (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) nine_nonneg)) (Nat.le_ceil _)
    (Scale.span_nonneg (q.track_mono p) hz hx.le) length bound
  rw [a.layer μ hx.le,mul_comm _ (slack M n)] at price
  exact price.trans (add_le_add ((div_le_iff₀ hk).mpr (adj.trans_eq (mul_comm _ _))) le_rfl)

theorem tail {s : ℕ} {b : ℝ} (live : 1 ≤ M) (hn : 0 < n)
    (pos : ∀ x, 0 < μ x) (eps : 0 < ε) (nn : 0 ≤ C) (margins : Scale.Margins ε s b ζ)
    (step : Scale.Step (q.track p) (a.score μ) a.classes n ε ζ (2*(C+5*nine)) (slack M n))
    (h : ℝ) (large : n ≤ h) :
    CollisionSum.conditional μ (a.tag (depth (2*h))) id ≤
      (1+2*ε) * (q.limit p - q.track p (h/2)) +
        8*(C+5*nine)/(3*h^2) + ((4:ℝ)^n)⁻¹ := by
  have err : slack M n * (M:ℝ)^n = ((4:ℝ)^n)⁻¹ := by
    have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr live
    unfold slack
    rw [mul_pow,mul_inv, mul_assoc,inv_mul_cancel₀ (by positivity : (M:ℝ)^n ≠ 0),mul_one]
  rw [a.last]
  have hcost : 0 ≤ 2*(C+5*nine) := by have := nine_nonneg; positivity
  have htail := Scale.tail (Nat.cast_pos.mpr hn) eps margins hcost (slack_nonneg M n)
    (q.track_mono p) (a.score_mono pos) (q.track_le p) (fun t => Nat.cast_nonneg _)
    a.classes_bound (a.exact_score μ) step h large
  rw [err] at htail
  exact htail.trans_eq (by ring)

end Pack

end CutOverlaps.History.Sets
