import CutOverlaps.LocalSecant

/-! Joint continuity of the secant on an analytic neighborhood,
including at the diagonal. Away from the diagonal the local
distance bound follows by continuity and a positive denominator. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Distortion

variable {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {x y : 𝕜}

def sec (f : 𝕜 → 𝕜) (p : 𝕜 × 𝕜) := dslope f p.1 p.2

theorem off_diagonal (hf : ContinuousAt f x) (hg : ContinuousAt f y) (ne : y ≠ x) :
    ContinuousAt (sec f) (x,y) := by
  let a := fun z : 𝕜 × 𝕜 => (z.2-z.1)⁻¹ * (f z.2-f z.1)
  have den : ContinuousAt (fun z : 𝕜 × 𝕜 => z.2-z.1) (x,y) :=
    continuousAt_snd.sub continuousAt_fst
  have c : ContinuousAt a (x,y) := (den.inv₀ (sub_ne_zero.mpr ne)).mul
    ((hg.comp continuousAt_snd).sub (hf.comp continuousAt_fst))
  refine c.congr ?_
  filter_upwards [den.eventually_ne (sub_ne_zero.mpr ne)] with z hz
  change _ = dslope f z.1 z.2
  rw [dslope_of_ne _ (sub_ne_zero.mp hz),slope_def_module]
  rfl

theorem on_diagonal (hf : AnalyticAt 𝕜 f x) : ContinuousAt (sec f) (x,x) := by
  obtain ⟨C,_,near⟩ := near_diagonal hf
  have c : ContinuousAt (fun z : 𝕜 × 𝕜 => deriv f z.1) (x,x) :=
    (show ContinuousAt (deriv f) x from hf.deriv.continuousAt).comp (g := deriv f) (x := (x,x)) continuousAt_fst
  have t : ContinuousAt (fun z : 𝕜 × 𝕜 => C*dist z.2 z.1) (x,x) :=
    continuousAt_const.mul (continuousAt_snd.dist continuousAt_fst)
  have zero : Tendsto (fun z : 𝕜 × 𝕜 => C*dist z.2 z.1) (𝓝 (x,x)) (𝓝 0) := by
    simpa using t.tendsto
  have err : Tendsto (fun z => dist (deriv f z.1) (sec f z)) (𝓝 (x,x)) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ zero
    filter_upwards [near] with z b
    rw [dist_comm,dist_eq_norm]
    exact b.1
  have lim := c.tendsto.congr_dist err
  simpa [ContinuousAt,sec] using lim

theorem continuous_sec (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 f y) :
    ContinuousAt (sec f) (x,y) := by
  rcases eq_or_ne y x with rfl|ne
  · exact on_diagonal hf
  exact off_diagonal hf.continuousAt hg.continuousAt ne

theorem nearby_error (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 f y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,y),
      ‖dslope f z.1 z.2-deriv f z.1‖ ≤ C*dist z.2 z.1 ∧
      ‖deriv f z.2-deriv f z.1‖ ≤ C*dist z.2 z.1 := by
  rcases eq_or_ne y x with rfl|ne
  · exact near_diagonal hf
  let A := fun z : 𝕜 × 𝕜 => ‖sec f z-deriv f z.1‖
  let D := fun z : 𝕜 × 𝕜 => ‖deriv f z.2-deriv f z.1‖
  let C := (A (x,y) + D (x,y) + 1) / dist y x
  have a : ContinuousAt A (x,y) :=
    ((continuous_sec hf hg).sub ((show ContinuousAt (deriv f) x from hf.deriv.continuousAt).comp (g := deriv f) (x := (x,y)) continuousAt_fst)).norm
  have d : ContinuousAt D (x,y) := (((show ContinuousAt (deriv f) y from hg.deriv.continuousAt).comp (g := deriv f) (x := (x,y)) continuousAt_snd).sub
    ((show ContinuousAt (deriv f) x from hf.deriv.continuousAt).comp (g := deriv f) (x := (x,y)) continuousAt_fst)).norm
  have t : ContinuousAt (fun z : 𝕜 × 𝕜 => C*dist z.2 z.1) (x,y) :=
    continuousAt_const.mul (continuousAt_snd.dist continuousAt_fst)
  have pos := dist_pos.mpr ne
  have bound : A (x,y)+D (x,y) < C*dist y x := by
    unfold C
    rw [div_mul_cancel₀ _ pos.ne']
    exact lt_add_one _
  refine ⟨C,by unfold C A D; positivity,?_⟩
  filter_upwards [(a.add d).eventually_lt t bound] with z h
  change ‖sec f z-deriv f z.1‖ + ‖deriv f z.2-deriv f z.1‖ < C*dist z.2 z.1 at h
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h.le,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h.le⟩

end CutOverlaps.Distortion
