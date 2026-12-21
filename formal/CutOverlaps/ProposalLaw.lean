import CutOverlaps.FrameLaw

/-! Under Q given W,H, every future test is exactly a test of
one independent pair, the screened word G and the original tail.
The identity is stated without conditioning on a null atom. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Grid Avoid

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {b m l k : ℕ} {c : ℕ → ℤ} {S E : Set (Path A)}

def pairWord (u : Word A b) (H : Word A m) := wordEvent u ∩ cylinder b H

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem event_tail {H : Word A m} (h : later 0 E) :
    later 0 (E ∩ cylinder b H) := by
  intro x y eq
  refine and_congr (h x y eq) ?_
  have same : block b m x = block b m y := by
    funext i
    apply eq
    omega
  change block b m x = H ↔ block b m y = H
  rw [same]

theorem pair_price (p : Process A) (cuts : FirstCut c m (k+1))
    (tail : later m S) (mS : MeasurableSet S)
    (mass : 0 < (p.reference c (k+1)).real S)
    (u : Word A b) (H : Word A m) (h : later 0 E) (me : MeasurableSet E) :
    let ν := ProbabilityTheory.cond (p.reference c (k+1)) S
    (experiment p b (ν.map future)).real (E ∩ pairWord u H) =
      (wordProb p u * wordProb p H) * ν.real ((place u ∘ insertWord H) ⁻¹' E) := by
  let ν := ProbabilityTheory.cond (p.reference c (k+1)) S
  haveI : IsProbabilityMeasure ν := conditioned_prob mass
  have pull : place u ⁻¹' (E ∩ cylinder b H) = (place u ⁻¹' E) ∩ wordEvent H := by
    ext x
    change (place u x ∈ E ∧ block b m (place u x) = H) ↔
      place u x ∈ E ∧ block 0 m x = H
    rw [read_place]
  have first : E ∩ pairWord u H = (E ∩ cylinder b H) ∩ wordEvent u := by
    rw [pairWord,inter_comm (wordEvent u),inter_assoc]
  dsimp only
  rw [first,freeze_word p ν u (event_tail h) (me.inter (cylinder_measurable b H)),pull,
    freeze_H p cuts tail mS H (place_event u) (measurable_place _ me),mul_assoc]
  rfl

theorem proposal_law (p : Process A) (cuts : FirstCut c m (k+1))
    (last : c k = ((m+l:ℕ):ℤ)) (mS : MeasurableSet S) (screen : Screening m l S)
    (mass : 0 < (p.reference c (k+1)).real S)
    (u : Word A b) (H : Word A m) (h : later 0 E) (me : MeasurableSet E) :
    let Q := experiment p b ((ProbabilityTheory.cond (p.reference c (k+1)) S).map future)
    Q.real (E ∩ pairWord u H) = Q.real (pairWord u H) *
      ((angleLaw p c k S m l).prod p.law).real (frame u H ⁻¹' E) := by
  have total := pair_price p cuts screen.after mS mass u H
    (E := univ) (fun _ _ _ => Iff.rfl) MeasurableSet.univ
  letI := conditioned_prob mass
  simp only [univ_inter,preimage_univ,probReal_univ,mul_one] at total
  have exactMap := congrArg (fun μ : Measure (Path A) => μ E)
    (frame_distribution p last mS screen u H)
  dsimp only at exactMap ⊢
  rw [Measure.map_apply ((measurable_place u).comp (measurable_insert H)) me,
    Measure.map_apply (measurable_frame u H l) me] at exactMap
  rw [total,pair_price p cuts screen.after mS mass u H h me,measureReal_def,exactMap]
  rfl

end CutOverlaps.Angles
