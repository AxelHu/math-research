import CutOverlaps.WordStitch

/-! The same finite word law can be sampled after any
deterministic prefix, followed by a fresh independent tail. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Angles

variable {A : Type*} [MeasurableSpace A] (p : Process A)

theorem initial_piece (m l : ℕ) (pos : ℕ → ℕ) :
    (p.reference (locations m pos) 1).map (block m l) = marginal p l := by
  rw [Process.reference,locations,Process.reference,
    Measure.map_map (measurable_block _ _) (measurable_splice _)]
  have e : block (A := A) m l ∘ splice m = block m l ∘ Prod.snd := by
    funext z
    exact after_splice m l z.1 z.2
  rw [e,←Measure.map_map (measurable_block _ _) measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,marginal_at p m l]

theorem pieces_at (m l : ℕ) (pos : ℕ → ℕ) (k : ℕ) :
    (p.reference (locations m pos) (k+1)).map (block m l) = pieces p l pos k := by
  induction k with
  | zero => exact initial_piece p m l pos
  | succ k ih =>
    rw [Process.reference,locations,Measure.map_map (measurable_block _ _) (measurable_splice _),
      pieces,←ih,marginal_at p (m+pos k) (l-pos k),
      Measure.map_prod_map _ _ (measurable_block _ _) (measurable_block _ _),
      Measure.map_map (stitch_measurable _ _) ((measurable_block _ _).prodMap (measurable_block _ _))]
    apply congrArg (fun f => Measure.map f _)
    funext z
    exact stitch_block _ _ _ z.1 z.2

instance pieces_probability (l : ℕ) (pos : ℕ → ℕ) (k : ℕ) :
    IsProbabilityMeasure (pieces p l pos k) := by
  rw [←pieces_at p 0 l pos k]
  exact Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable

theorem locations_first (m : ℕ) (pos : ℕ → ℕ) (k : ℕ) :
    Avoid.FirstCut (locations m pos) m (k+2) := by
  refine ⟨rfl,?_⟩
  rintro (_|i) hi _
  · omega
  · rw [locations]
    omega

end CutOverlaps.Angles
