import CutOverlaps.AngleFrame

/-! Recover the product of the actual screened word law and
the original two-sided tail. The shift returns the tail to time zero. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Grid

variable {A : Type*} [MeasurableSpace A] {b m l k : ℕ}
    {c : ℕ → ℤ} {S : Set (Path A)}

def angleLaw (p : Process A) (c : ℕ → ℤ) (k : ℕ) (S : Set (Path A)) (m l : ℕ) :=
  (ProbabilityTheory.cond (p.reference c k) S).map (block m l)

theorem pre_positive (p : Process A) (last : c k = ((m+l:ℕ):ℤ))
    (mS : MeasurableSet S) (screen : Screening m l S)
    (mass : 0 < (p.reference c (k+1)).real S) :
    0 < (p.reference c k).real S := by
  rwa [measureReal_def,←last_mass p last mS screen]

theorem angle_probability (p : Process A) (last : c k = ((m+l:ℕ):ℤ))
    (mS : MeasurableSet S) (screen : Screening m l S)
    (mass : 0 < (p.reference c (k+1)).real S) :
    IsProbabilityMeasure (angleLaw p c k S m l) := by
  letI := conditioned_prob (pre_positive p last mS screen mass)
  exact Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable

variable [Nonempty A]

theorem frame_distribution (p : Process A) (last : c k = ((m+l:ℕ):ℤ))
    (mS : MeasurableSet S) (screen : Screening m l S)
    (u : Word A b) (H : Word A m) :
    (ProbabilityTheory.cond (p.reference c (k+1)) S).map (place u ∘ insertWord H) =
      ((angleLaw p c k S m l).prod p.law).map (frame u H) := by
  let μ := ProbabilityTheory.cond (p.reference c k) S
  have eq : (angleLaw p c k S m l).prod p.law =
      (μ.prod p.law).map (Prod.map (block m l) (shift ((m+l:ℕ):ℤ))) := by
    rw [←Measure.map_prod_map μ p.law (measurable_block _ _) (measurable_shift _),
      p.stationary]
    rfl
  rw [last_cut p last mS screen,eq,
    Measure.map_map ((measurable_place u).comp (measurable_insert H)) (measurable_splice _),
    Measure.map_map (measurable_frame u H l) ((measurable_block _ _).prodMap (measurable_shift _))]
  apply congrArg (fun f => Measure.map f (μ.prod p.law))
  funext z
  exact (frame_eq u H l z.1 z.2).symm

end CutOverlaps.Angles
