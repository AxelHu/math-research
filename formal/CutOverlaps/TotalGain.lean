import CutOverlaps.LocalGain
import CutOverlaps.Thresholds
import CutOverlaps.Peak

/-! The mutual information of the word with the entire exterior
is the difference between its entropy and the infimum over finite
exterior observations. The same upper bound holds for every such
observation before taking the infimum. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} [MeasurableSpace A]

theorem Cells.pair_trivial (X : Cells (Path A)) :
    (Cells.trivialCells A).pair X = X :=
  Cells.ext fun _ => univ_inter _

variable [MeasurableSingletonClass A] [Fintype A]

def exteriorInfo (p : Process A) (n : ℕ) :=
  entropyOf p (words A n) - Cells.outside p n (words A n) (Cells.trivialCells A)

theorem exteriorInfo_nonneg (p : Process A) (n : ℕ) : 0 ≤ exteriorInfo p n := by
  have e : Cells.exterior n (Cells.trivialCells A) := fun _ _ _ => mem_univ _
  have a := Cells.outside_le p n (words A n) (Cells.trivialCells A) e
  rw [Cells.pair_trivial] at a
  exact sub_nonneg.mpr a

def gainBound (m n : ℕ) (D η : ℝ) :=
  Real.log D / Real.log 2 + limitBits m n * η + 2 / Real.log 2 * (1/2:ℝ)^n

variable [Nonempty A] (p : Process A)

theorem gain_integrated (n : ℕ) (F : Cells (Path A)) {D η : ℝ}
    (hD : 1 ≤ D) (small : p.law.real (overpredicted p n F D) ≤ η) :
    entropyOf p (words A n) - Cells.entropy p.law univ (words A n) F ≤
      gainBound (Fintype.card A) n D η := by
  let U := overpredicted p n F D
  let L := limitBits (Fintype.card A) n
  let b := Real.log D / Real.log 2
  have hu := overpredicted_measurable p n F D
  have hl : 0 ≤ L := limit_nonneg Fintype.card_pos n
  have c := Cells.score_integrable p.law univ (words A n) F
  have v : Integrable (information p n) p.law := (information_depends p n).integrable _
  have price : Integrable (fun x => b + L * bit U x) p.law :=
    (integrable_const b).add ((bit_integrable p.law hu).const_mul L)
  have sp := spill_integrable p n L
  have e : entropyOf p (words A n) = ∫ x, information p n x ∂p.law := by
    rw [entropyOf,Cells.entropy,setIntegral_univ]
    exact integral_congr_ae (ae_of_all _ (word_score _ _))
  rw [e,Cells.entropy,setIntegral_univ,←integral_sub v c]
  calc
    _ ≤ ∫ x, b + L * bit U x + spill (information p n) L x ∂p.law := by
      apply integral_mono_ae (v.sub c) (price.add sp)
      have alive := Cells.positive_cells p.law (F.pair (words A n)) univ
      filter_upwards [alive] with x hx
      have u := hx (mem_univ _)
      rw [univ_inter] at u
      exact gain_point p hD hl F x (lt_of_le_of_ne measureReal_nonneg (Ne.symm u))
    _ ≤ _ := by
      rw [integral_add price sp,integral_add (integrable_const b)
        ((bit_integrable p.law hu).const_mul L),integral_const,probReal_univ,one_smul,
        integral_const_mul,bit_mean _ hu]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left small hl)) (tail_decay p n)

theorem exteriorInfo_bound {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n, exteriorInfo p n ≤ gainBound (Fintype.card A) n D η := by
  obtain ⟨D,hD,e⟩ := uniform_exterior p hη
  refine ⟨D,hD,fun n => ?_⟩
  rw [exteriorInfo,sub_le_comm]
  refine le_csInf (Cells.possible_nonempty p n (words A n) (Cells.trivialCells A)) ?_
  rintro z ⟨F,hF,rfl⟩
  rw [Cells.pair_trivial,sub_le_comm]
  exact gain_integrated p n F hD (e n F hF)

end CutOverlaps
