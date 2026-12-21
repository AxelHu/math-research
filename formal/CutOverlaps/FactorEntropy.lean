import CutOverlaps.FactorList

/-! Entropy of the list costs at most the sum of the
single block entropies under stationarity. The stationary
law gives a fixed reference code for all posterior laws. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine
open Cells

variable {A E : Type*} [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [AddCommMonoid E] (p : Process A)
    (f : A → AddMonoid.End E) (b t : ℕ)

theorem record_cost :
    entropyOf p (record f b t) ≤ (t:ℝ)*entropyOf p (productLabel f b) := by
  induction t with
  | zero =>
    have eq : record f b 0 = trivialCells A := by
      apply Cells.ext
      intro x
      ext y
      rw [readings]
      exact iff_of_true (fun i => Fin.elim0 i) (mem_univ _)
    rw [eq,Nat.cast_zero,zero_mul]
    unfold entropyOf entropy
    have same (x) : score p.law univ (trivialCells A) (trivialCells A) x = 0 := by
      rw [one_score]
      change bits (p.law.real univ) = 0
      rw [probReal_univ]
      simp [bits]
    simp only [same,integral_zero,le_refl]
  | succ t ih =>
    refine (entropy_two p (refine f b t)).trans ?_
    rw [entropy_shift,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

def code (v : Fin t → AddMonoid.End E) :=
  p.law.real {x | factors f b t (block 0 (t*b) x) = v}

def bill (w : Word A (t*b)) := bits (code p f b t (factors f b t w))

theorem bill_mean :
    (∫ x, bill p f b t (block 0 (t*b) x) ∂p.law) = entropyOf p (record f b t) := by
  rw [entropyOf,entropy,Measure.restrict_univ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (one_score p (record f b t) x).symm)

theorem bill_integrable :
    Integrable (fun x => bill p f b t (block 0 (t*b) x)) p.law :=
  (show Depends (t*b) (fun x => bill p f b t (block 0 (t*b) x)) from
    fun _ _ eq => congrArg (bill p f b t) eq).integrable p.law

end CutOverlaps.Dictionary.Affine
