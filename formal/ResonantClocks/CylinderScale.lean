import ResonantClocks.Slabs

/-! Choose one ordinary generation on a single factor. All its contraction
ratios lie between the square root of the sublevel threshold and the
cube of the gradient threshold. -/
noncomputable section
namespace ResonantClocks.CodedEscape
open MeasureTheory Filter Topology Real
open SimilarityDimension SimilarityDimension.SIFS PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension
open scoped ENNReal

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : SIFS A E)

theorem decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => exp (-(a*t))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)

theorem price_of_constant (B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, B * exp (-(a*t)) ≤ 1/2 := by
  have h := (decay ha).const_mul B
  rw [mul_zero] at h
  exact (h.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).mono fun _ ht => ht.le

def rate := D.low / (12 * D.high)

theorem rate_pos : 0 < rate D :=
  div_pos D.low_pos (mul_pos (by norm_num) D.high_pos)

theorem scale : ∀ᶠ t : ℝ in atTop, ∃ n : ℕ, ∀ w : W A n,
    exp (-t) ≤ (D.L w)^2 ∧ D.L w ≤ exp (-(rate D*t))^3 := by
  have hp := D.high_pos
  filter_upwards [eventually_ge_atTop (4 * D.high)] with t ht
  have ht' : 0 ≤ t := by linarith
  have hh : 0 < 2*D.high := by positivity
  let n := ⌊t / (2*D.high)⌋₊
  have h1 : (n:ℝ) * (2*D.high) ≤ t :=
    (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  have h2 : t < ((n:ℝ)+1) * (2*D.high) :=
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have hx : 3*(rate D*t) ≤ (n:ℝ)*D.low := by
    have hu : t ≤ 4*(n:ℝ)*D.high := by linarith
    have hb := mul_le_mul_of_nonneg_right hu D.low_pos.le
    unfold rate
    field_simp
    linarith
  refine ⟨n,fun w => ?_⟩
  rw [← D.exp_neg_ell,← exp_nat_mul,← exp_nat_mul,exp_le_exp,exp_le_exp]
  push_cast
  constructor
  · linarith only [D.le_high w,h1]
  · linarith only [D.low_le w,hx]

theorem small_slab {r C R t a l y : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hy : 0 ≤ y) (h1 : exp (-t) ≤ r^2) (h2 : r ≤ a^3) (ha : 0 < a)
    (hB : (2 + C*(2*R)^2)*a ≤ 1/2) (hl : a ≤ l) (hd : y ≤ r * (2 * R)) :
    2*exp (-t) + C*y^2 ≤ r * (a/2*l) := by
  calc
    _ ≤ 2*r^2 + C*(r*(2*R))^2 := by gcongr
    _ = r * ((2+C*(2*R)^2)*r) := by ring
    _ ≤ r * ((2+C*(2*R)^2)*a^3) := by gcongr
    _ = r * (((2+C*(2*R)^2)*a)*a^2) := by ring
    _ ≤ r * (1/2*a^2) := by gcongr
    _ = r * (a/2*a) := by ring
    _ ≤ _ := by gcongr

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Estimate any measurable set with a sufficiently large first derivative
at each of its points and a uniform quadratic Taylor bound on pairs. -/
theorem escape (hf : D.Full) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (S : Set E), MeasurableSet S →
        (∀ x ∈ S, ∃ l : E →L[ℝ] ℝ, exp (-(rate D*t)) ≤ ‖l‖ ∧
          ∀ y ∈ S, ‖l (y-x)‖ ≤ 2 * exp (-t) + C * ‖y-x‖^2) →
        D.measure.real S ≤ exp (-(c*t)) := by
  obtain ⟨c,hc,h⟩ := linear_avoidance D hf (rate_pos D)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,scale D,price_of_constant (2+C*(2*D.radius)^2) (rate_pos D)] with t ht he hb
  intro S hs hh
  obtain ⟨n,hn⟩ := he
  apply word_cap D hs n
  intro w
  apply on_preimage D ht hs w
  intro x hx
  obtain ⟨l,hl,hl'⟩ := hh x hx
  refine ⟨l,(exp_pos _).trans_le hl,?_⟩
  intro y hy hd
  exact (hl' y hy).trans (small_slab (D.Lpos w) hC (norm_nonneg _)
    (hn w).1 (hn w).2 (exp_pos _) hb hl hd)

end ResonantClocks.CodedEscape
