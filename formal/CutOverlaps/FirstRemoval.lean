import CutOverlaps.FirstSchedule

/-! Remove conditioning on the retained event by revealing
one bit and paying for the whole spelling only on the rejected
event. The estimate also holds if either event has mass zero. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Cells Grid

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    {V F : Cells (Path A)} {n : ℕ} {ε η : ℝ}

theorem spellings (h : (words A n).refines V) (F : Cells (Path A)) :
    Lists V F (Fintype.card (Word A n)) := by
  classical
  intro x
  refine ⟨Finset.univ.image (fun w : Word A n => V.atPoint (extend w)),
    Finset.card_image_le.trans (by simp),?_⟩
  intro y _
  exact Finset.mem_image.mpr ⟨block 0 n y,Finset.mem_univ _,
    V.stable (h y (read_extend (block 0 n y)))⟩

theorem bit_count (A : Type*) [Fintype A] (n : ℕ) :
    bits (1/(Fintype.card (Word A n):ℝ)) = (n:ℝ)*symbolBits (Fintype.card A) := by
  have eq : (Fintype.card (Word A n):ℝ) = (Fintype.card A:ℝ)^n := by simp [Word]
  rw [bits,one_div,Real.log_inv,neg_neg,eq,Real.log_pow,symbolBits]
  ring

theorem remove (e : Ends p ν ε η) (j : ι)
    (h : (words A n).refines V) (F : Cells (Path A)) :
    entropyOf p V ≤ entropyOf p F + 1 +
      entropy (ProbabilityTheory.cond p.law (e.rejected j n n)ᶜ) univ V F +
      (2*η+(1/4:ℝ)^n) * ((n:ℝ)*symbolBits (Fintype.card A)) := by
  let D := e.rejected j n n
  have mD := e.rejected_measurable j n n
  have split := reveal p.law mD V F ((words A n).pair F) (snd _ _)
    ((fst _ _).trans h)
  have b := binary_bound p.law (flag D mD) F (flag_size _)
  rw [probReal_univ] at b
  have r := entropy_nonneg p.law MeasurableSet.univ (flag D mD) ((words A n).pair F)
  have y := entropy_nonneg p.law MeasurableSet.univ F V
  have low : entropy p.law Dᶜ V F ≤ entropy (ProbabilityTheory.cond p.law Dᶜ) univ V F := by
    rw [normalized_entropy p.law mD.compl]
    have mass := measureReal_mono (subset_univ Dᶜ) (μ := p.law)
    rw [probReal_univ] at mass
    exact mul_le_of_le_one_left (entropy_nonneg _ MeasurableSet.univ _ _) mass
  have high := ((spellings h F).price p.law Fintype.card_pos mD).trans
    (mul_le_mul_of_nonneg_right (e.rejected_mass j le_rfl)
      (list_price_nonneg Fintype.card_pos))
  rw [bit_count] at high
  dsimp only [D] at low b r
  linarith only [split,b,r,y,low,high,swap_cost p V F]

end CutOverlaps.First
