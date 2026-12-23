import CutOverlaps.HistorySetsChosen
import CutOverlaps.IidFormula

/-! The exact map readout of a free Bernoulli family reveals
the entire word. Work in the same partition conventions as the
open-domain stationary theorem. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
open MeasureTheory hiding cylinder
open scoped ENNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] (ν : Measure A)
    [IsProbabilityMeasure ν] (pos : ∀ i, 0 < ν.real {i})

def surprise (w : Path A) := CutOverlaps.bits (ν.real {w 0})

omit [Nonempty A] in
theorem paid : Integrable (surprise ν) (Line.bernoulli ν).law := by
  have mp : MeasurePreserving (fun w : Path A => w 0) (Line.independent ν) ν :=
    ⟨measurable_pi_apply 0,Measure.infinitePi_map_eval (fun _ : ℤ => ν) 0⟩
  exact mp.integrable_comp_of_integrable
    (Integrable.of_finite (f := fun i => CutOverlaps.bits (ν.real {i})))

theorem Free.cell (free : Free Ω f)
    (n : ℕ) (w : Path A) :
    (originalLabel f Ω n).atPoint w = cylinder 0 (block 0 n w) := by
  ext v
  rw [original_eq]
  exact ⟨free n v w,fun eq _ _ => congrFun (maps_agree f n eq) _⟩

include pos

theorem Free.cost (free : Free Ω f) (n : ℕ) (w : Path A) :
    Cells.score (Line.bernoulli ν).law univ (originalLabel f Ω n) (Cells.trivialCells A) w =
      ∑ i : Fin n, surprise ν (shift i.val w) := by
  rw [one_score,free.cell]
  change CutOverlaps.bits ((Line.independent ν).real _) = _
  rw [Line.Iid.probability,Line.Iid.weight,CutOverlaps.bits,
    Real.log_prod (fun _ _ => (pos _).ne'),←Finset.sum_neg_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by simp [surprise,CutOverlaps.bits,shift,block]

theorem Free.entropy (free : Free Ω f) (n : ℕ) :
    entropyOf (Line.bernoulli ν) (originalLabel f Ω n) =
      n * ∫ w, surprise ν w ∂(Line.bernoulli ν).law := by
  have integrable (i : Fin n) :
      Integrable (fun x => surprise ν (shift i.val x)) (Line.bernoulli ν).law :=
    (shift_preserving (Line.bernoulli ν) i.val).integrable_comp_of_integrable (paid ν)
  rw [entropyOf,Cells.entropy,Measure.restrict_univ]
  simp_rw [Free.cost ν pos free]
  rw [integral_finset_sum _ (fun i _ => integrable i)]
  simp only [mean_preserved (shift_preserving (Line.bernoulli ν) _) (paid ν),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Free.rate (free : Free Ω f) :
    Tendsto (fun n : ℕ => entropyOf (Line.bernoulli ν) (originalLabel f Ω n) / n)
      atTop (𝓝 (∫ w, surprise ν w ∂(Line.bernoulli ν).law)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Free.entropy ν pos free,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

end CutOverlaps.History.Sets
