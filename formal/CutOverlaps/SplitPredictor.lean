import CutOverlaps.SplitGain
import CutOverlaps.NodeSplit

/-! On a positive test, use the 3/4 prediction. Otherwise reuse
the prior distribution of the split. The achieved code saving
is a lower bound for information in the common observation. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Decision
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B D E : Set Ω} {O : Cells Ω}

theorem positive_cost (mB : MeasurableSet B) (mA : MeasurableSet A) :
    entropy μ B (flag A mA) (blank Ω) ≤
      μ.real (B ∩ A) * (1/2) + μ.real (B ∩ Aᶜ) * 2 := by
  have row := cut_mass μ mB mA
  have a := gibbs_atom (show 0 ≤ μ.real (B ∩ A) from measureReal_nonneg)
    (measureReal_mono inter_subset_left) (by norm_num : (0:ℝ) ≤ 3/4)
    (fun _ => by norm_num)
  have c := gibbs_atom (show 0 ≤ μ.real (B ∩ Aᶜ) from measureReal_nonneg)
    (measureReal_mono inter_subset_left) (by norm_num : (0:ℝ) ≤ 1/4)
    (fun _ => by norm_num)
  rw [bits_miss] at c
  have h := mul_le_mul_of_nonneg_left bits_hit
    (show 0 ≤ μ.real (B ∩ A) from measureReal_nonneg)
  have z : (μ.real B * (3/4) - μ.real (B ∩ A)) / Real.log 2 +
      (μ.real B * (1/4) - μ.real (B ∩ Aᶜ)) / Real.log 2 = 0 := by
    rw [←add_div,show μ.real B * (3/4) - μ.real (B ∩ A) +
      (μ.real B * (1/4) - μ.real (B ∩ Aᶜ)) = 0 by linarith only [row],zero_div]
  rw [entropy,flag_row μ mB mA]
  linarith only [a,c,h,z]

theorem saving (mD : MeasurableSet D) (mA : MeasurableSet A)
    (mE : MeasurableSet E) (read : O.refines (flag E mE)) :
    μ.real ((D ∩ E) ∩ A) * (bits (μ.real (D ∩ A)) - bits (μ.real D) - 1/2) -
      2 * μ.real ((D ∩ E) ∩ Aᶜ) ≤
    entropy μ D (flag A mA) (blank Ω) - entropy μ D (flag A mA) O := by
  let X := flag A mA
  have a := entropy_mono μ mD X read
  rw [←pair_unit (flag E mE),flag_on μ mD mE] at a
  have c := predict μ (mD.inter mE.compl) mD inter_subset_left X
    (show (blank Ω).refines (blank Ω) from fun _ => Subset.rfl)
  have d := positive_cost μ (mD.inter mE) mA
  have eq := cut_integral μ mD mE (score_integrable μ D X (blank Ω))
  rw [flag_row μ (mD.inter mE) mA D] at eq
  change entropy μ D X (blank Ω) = _ at eq
  have z : 0 ≤ μ.real ((D ∩ E) ∩ Aᶜ) *
      (bits (μ.real (D ∩ Aᶜ)) - bits (μ.real D)) := by
    rcases (show 0 ≤ μ.real (D ∩ Aᶜ) from measureReal_nonneg).eq_or_lt with h|h
    · have g := (measureReal_mono (μ := μ)
        (show (D ∩ E) ∩ Aᶜ ⊆ D ∩ Aᶜ from fun _ t => ⟨t.1.1,t.2⟩)).trans_eq h.symm
      rw [le_antisymm g measureReal_nonneg,zero_mul]
    have q := Real.log_le_log h (measureReal_mono inter_subset_left)
    exact mul_nonneg measureReal_nonneg
      (sub_nonneg.mpr (div_le_div_of_nonneg_right (neg_le_neg q) log_two_pos.le))
  unfold X at *
  linarith only [a,c,d,eq,z]

end CutOverlaps.Decision
