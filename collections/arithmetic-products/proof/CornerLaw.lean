import MultiplicativeConvolutions.OriginalRadialDirection
import MultiplicativeConvolutions.FrostmanGridInformation
import MultiplicativeConvolutions.CompactSubsystemDimension

/-!
# The three-digit law for the difference set

We take independent, equiprobable difference digits. We need a lower
information dimension for this particular law, not just a set dimension.
The Frostman estimate and its conversion to grid entropy are from #162.
-/

noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory Metric Topology
open scoped ENNReal NNReal MeasureTheory
open MultiplicativeConvolutions
open CompactSubsystemCoding CompactSubsystemDimension PrefixFrostmanMass
open IntegerGridMarginal BareAffineSystem GlobalAnalyticSublevel OriginalRadialDirection

structure Ratio where
  d : ℝ
  pos : 0 < d
  small : d ≤ 1 / 4

namespace Ratio

variable (p : Ratio)

theorem lt_one : p.d < 1 := p.small.trans_lt (by norm_num)

theorem log_pos : 0 < -Real.log p.d :=
  neg_pos.mpr (Real.log_neg p.pos p.lt_one)

def exponent (m : ℕ) : ℝ := Real.log m / (-Real.log p.d)

theorem exponent_pos {m : ℕ} (hm : 1 < m) : 0 < p.exponent m :=
  div_pos (Real.log_pos (by exact_mod_cast hm)) p.log_pos

theorem price {m : ℕ} (hm : 0 < m) : p.d ^ p.exponent m = (m : ℝ)⁻¹ := by
  rw [Real.rpow_def_of_pos p.pos, exponent,
      show Real.log p.d * (Real.log m / -Real.log p.d) = -Real.log m by
        field_simp [ne_of_lt (Real.log_neg p.pos p.lt_one)],
      Real.exp_neg, Real.exp_log (by exact_mod_cast hm : 0 < (m : ℝ))]

theorem above (h : 1 / 9 < p.d) : 1 < p.exponent 3 + p.exponent 3 := by
  have hh := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 9) h
  rw [one_div, Real.log_inv, show (9 : ℝ) = 3 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)] at hh
  unfold exponent
  rw [← add_div, lt_div_iff₀ p.log_pos]
  norm_num
  linarith

def step (m : ℕ) (_ : Fin m) := p.d
def digit (j : Fin 3) := (1 - p.d) * ((j.val : ℝ) - 1)
def bit (j : Fin 2) := (1 - p.d) * j.val

theorem contracts (m : ℕ) (j : Fin m) : 0 < |p.step m j| ∧ |p.step m j| < 1 := by
  rw [step, abs_of_pos p.pos]
  exact ⟨p.pos, p.lt_one⟩

/-- A model on the actual hull, on which the separation is explicit. -/
def model : CodingData (Icc (-1 : ℝ) 1) 3 where
  S j := {
    map := fun x => p.digit j + p.d * x
    ratio := p.d
    stays := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := hx
      have lo := mul_le_mul_of_nonneg_left h₁ p.pos.le
      have hi := mul_le_mul_of_nonneg_left h₂ p.pos.le
      fin_cases j <;> constructor <;> norm_num [digit] <;> linarith [p.small]
    dist_mul := by
      intro x y
      rw [Real.dist_eq, Real.dist_eq,
          show p.digit j + p.d*x - (p.digit j + p.d*y) = p.d * (x-y) by ring,
          abs_mul, abs_of_pos p.pos] }
  center := 0
  center_mem := by norm_num
  compact := isCompact_Icc
  β := p.d
  β_nonneg := p.pos.le
  β_lt_one := p.lt_one
  ratio_bounds := fun _ => ⟨p.pos.le,le_rfl⟩
  D := 2
  diameter_bound := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem separated (i j : Fin 3) (hij : i ≠ j) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1)
    (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
    1 - 3 * p.d ≤ dist ((p.model.S i).map x) ((p.model.S j).map y) := by
  change 1 - 3 * p.d ≤ dist (p.digit i + p.d * x) (p.digit j + p.d * y)
  have hx₁ := mul_le_mul_of_nonneg_left hx.1 p.pos.le
  have hx₂ := mul_le_mul_of_nonneg_left hx.2 p.pos.le
  have hy₁ := mul_le_mul_of_nonneg_left hy.1 p.pos.le
  have hy₂ := mul_le_mul_of_nonneg_left hy.2 p.pos.le
  rw [Real.dist_eq, le_abs]
  fin_cases i <;> fin_cases j <;> simp [digit] at hij ⊢ <;>
    first | left; linarith [p.small] | right; linarith [p.small]

def raw : Measure ℝ :=
  rawLaw (invariantCode p.digit (p.step 3) (p.contracts 3)) (symbol 3)

instance : IsProbabilityMeasure p.raw := by unfold raw; infer_instance

theorem raw_eq : p.raw = codedLaw p.model := by
  let C := invariantCode p.digit (p.step 3) (p.contracts 3)
  have he (w : ℕ → Fin 3) : C.code w = p.model.code w := by
    have hf (n : ℕ) : wordMap C.S n w 0 = wordMap p.model.S n w 0 := by
      induction n generalizing w with
      | zero => rfl
      | succ n ih =>
        rw [wordMap, wordMap, ih (tail w)]
        rfl
    have tend := limit_from_zero p.digit (p.step 3) (p.contracts 3) w
    change Tendsto (fun n => wordMap C.S n w 0) atTop (𝓝 (C.code w)) at tend
    simp_rw [hf] at tend
    exact tendsto_nhds_unique tend (p.model.prefix_tendsto w)
  change (productLaw 3).map C.code = (productLaw 3).map p.model.code
  rw [funext he]

/-- Absolute continuity will be applied using this lower bound alone. -/
theorem information_and_atoms :
    p.exponent 3 ≤ lowerDimension p.raw ∧ ∀ x : ℝ, p.raw {x} = 0 := by
  rw [p.raw_eq]
  have he := p.exponent_pos (m := 3) (by decide)
  let a : ℝ≥0 := ⟨p.exponent 3,he.le⟩
  have ha : 0 < a := he
  obtain ⟨R,D,hR,_,hd,hat,hball⟩ :=
    codedLaw_frostman p.model p.pos p.lt_one (show 0 < 1 - 3*p.d by linarith [p.small])
      (fun _ => le_rfl) p.separated a ha (p.price (m := 3) (by decide)).ge
  have hb : ∀ᵐ x ∂codedLaw p.model, |x| ≤ ((1 : ℕ) : ℝ) := by
    rw [codedLaw, ae_map_iff p.model.code_measurable.aemeasurable
      (show MeasurableSet {x : ℝ | |x| ≤ ((1 : ℕ) : ℝ)} from
        measurableSet_le measurable_id.abs measurable_const)]
    exact ae_of_all _ (fun w => by simpa using abs_le.mpr (p.model.code_mem w))
  exact ⟨FrostmanGridInformation.frostman_information _ 1 hb _ hR hd hball,hat⟩

theorem nontrivial : p.raw.support.Nontrivial := by
  by_contra h
  have hsub := Set.not_nontrivial_iff.mp h
  have ha : ∀ᵐ x ∂p.raw, x ∈ p.raw.support := ae_iff.mpr Measure.measure_compl_support
  obtain ⟨a,ha'⟩ := ha.exists
  have hne : ∀ᵐ x ∂p.raw, x ≠ a := by
    rw [ae_iff]
    simpa using p.information_and_atoms.2 a
  obtain ⟨x,hx,hx'⟩ := (ha.and hne).exists
  exact hx' (hsub hx ha')

end Ratio
end CornerProjection
