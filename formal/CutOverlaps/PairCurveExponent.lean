import CutOverlaps.PairCurveCoordinates

/-! The chart contributes an integrable coboundary to the
logarithmic contraction, including when its sign is not fixed.
The cancellation only uses stationarity of the original process. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Curve.Coding
open Components History

variable {A : Type*} [MeasurableSpace A] {Ω U : Set ℂ} {f g : A → ℂ → ℂ}
    {h k : ℂ → ℂ} {o : ℂ} (u : Coding Ω f o)
    (F : OpenFamily Ω f) (G : OpenFamily U g) (C : Chart Ω U h k)
    (eq : ∀ i, ∀ z ∈ Ω, g i (h z) = h (f i z))

def cost (h : ℂ → ℂ) (f : A → ℂ → ℂ) (o : ℂ) (x : Path A) :=
  bits ‖deriv h (codingPoint f o x)‖

include C u in
theorem cost_integrable (p : Process A) : Integrable (cost h f o) p.law := by
  have cont : ContinuousOn (fun z => bits ‖deriv h z‖) u.K :=
    ((C.hol.deriv.continuousOn.mono u.sub).norm.log
      fun _ hz => norm_ne_zero_iff.mpr (C.nonzero (u.sub hz))).neg.div_const _
  have meas : Measurable (cost h f o) :=
    ((measurable_deriv h).comp u.meas).norm.log.neg.div_const _
  obtain ⟨M,bound⟩ := u.compact.exists_bound_of_continuousOn cont
  exact Integrable.of_bound meas.aestronglyMeasurable M <| ae_of_all _ fun x => bound _ (u.point x)

variable (v : Coding U g (h o)) (ho : o ∈ Ω)

include u v F G C eq ho

theorem coboundary (x : Path A) :
    originalSpeed g (h o) x + cost h f o (shift 1 x) =
      cost h f o x + originalSpeed f o x := by
  let z := codingPoint f o (shift 1 x)
  have hz : z ∈ Ω := u.mem _
  have key := C.transport_deriv (F.letter (x 0)).hol (F.letter _).maps (eq _) hz
  have nz := G.regular (x 0) _ (C.forward hz)
  dsimp only [z] at key nz hz
  rw [u.step x] at key
  rw [originalSpeed,originalSpeed,point_eq F C eq u v ho,cost,cost]
  unfold bits
  rw [←add_div,←neg_add,←Real.log_mul (norm_ne_zero_iff.mpr nz)
    (norm_ne_zero_iff.mpr (C.nonzero hz)),←norm_mul,key,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (C.nonzero (u.mem _)))
      (norm_ne_zero_iff.mpr (F.regular _ _ hz)),neg_add,add_div]

theorem exponent (p : Process A) : originalExponent g (h o) p = originalExponent f o p := by
  have iu := u.speed p
  have iv := v.speed p
  have ic := cost_integrable u C p
  have it : Integrable (fun x => cost h f o (shift 1 x)) p.law := (shift_preserving p 1).integrable_comp_of_integrable ic
  have ee := congrArg (fun w : Path A → ℝ => ∫ x, w x ∂p.law)
    (funext (coboundary u F G C eq v ho))
  dsimp only at ee
  rw [integral_add iv it,integral_add ic iu,mean_preserved (shift_preserving p 1) ic] at ee
  unfold originalExponent
  linarith only [ee]

end CutOverlaps.Curve.Coding