import CutOverlaps.PairMetricQuotient

/-! Remove the unit-ball convention by one common positive dilation.
Every exact quotient dictionary is preserved length by length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {b : A → Space K} {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)

theorem rescale [Fintype A] [Nonempty A] (b : A → Space K)
    (contract : ∀ i, (s i).ratio < 1) :
    ∃ (B : ℝ) (c : A → Space K), 0 < B ∧ Layout.normalized s c ∧ ∀ i, B • c i = b i := by
  let cost := fun i => ‖b i‖ / (1 - (s i).ratio)
  obtain ⟨i,_,high⟩ := Finset.exists_max_image Finset.univ cost Finset.univ_nonempty
  let B := max 1 (cost i)
  have pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,fun j => B⁻¹ • b j,pos,?_,fun j => smul_inv_smul₀ pos.ne' _⟩
  intro j
  have h : cost j ≤ B := (high j (Finset.mem_univ _)).trans (le_max_right _ _)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,←div_eq_inv_mul]
  apply add_le_of_le_sub_right
  rw [div_le_iff₀ pos,mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr (contract j))).mp h

include eq in
theorem scale_letter (i : A) (x : Space K) :
    B • Affine.letter (RatioMark.linear s) c i x =
      Affine.letter (RatioMark.linear s) b i (B • x) := by
  change B • (c i + (s i).act x) = b i + (s i).act (B • x)
  rw [smul_add,eq,RatioMark.act_unitary,RatioMark.act_unitary,map_smul,smul_comm B]

include eq in
theorem scale_word (n : ℕ) (w : Path A) (x : Space K) :
    B • multiply (Affine.letter (RatioMark.linear s) c) n w x =
      multiply (Affine.letter (RatioMark.linear s) b) n w (B • x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change B • multiply (Affine.letter (RatioMark.linear s) c) n w
      (Affine.letter (RatioMark.linear s) c (w n) x) = _
    rw [ih,scale_letter eq]
    rfl

include pos eq in
theorem scaled_coset {V : Plane K} (v : invariant s V) (n : ℕ) (x y : Path A) :
    multiply (induced s b V) n x = multiply (induced s b V) n y ↔
    multiply (induced s c V) n x = multiply (induced s c V) n y := by
  rw [quotient_eq v,quotient_eq v]
  constructor
  · intro h z
    apply smul_right_injective _ pos.ne'
    dsimp only
    rw [←map_smul,←map_smul,scale_word eq,scale_word eq,h]
  intro h z
  rw [←smul_inv_smul₀ pos.ne' z,←scale_word eq,←scale_word eq,map_smul,map_smul,h]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

include pos eq in
theorem scaled_rate {V : Plane K} (v : invariant s V) :
    rateOf (induced s b V) p = rateOf (induced s c V) p := by
  have labels : productLabel (induced s b V) = productLabel (induced s c V) := by
    funext n
    apply Cells.ext
    intro x
    ext y
    rw [product_eq,product_eq,scaled_coset pos eq v]
  have lim := rate_limit (induced s b V) p
  rw [labels] at lim
  exact tendsto_nhds_unique lim (rate_limit _ p)


end CutOverlaps.Dictionary.MetricCode
