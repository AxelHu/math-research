import CutOverlaps.DifferenceStep

/-! A uniform quantitative interpolation estimate. The number
of sampled values is q. The residual is proportional to the
q-th power of the diameter scale, even with a nonconvex core. -/

noncomputable section
namespace CutOverlaps.Interpolate

theorem uniform (X : Type*) (q : ℕ) {D R M : ℝ} (pd : 0 < D) (pr : 0 < R) (pm : 0 < M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (V : X → ℂ) (s : Fin q → X) (f : ℂ → ℂ) (b E : ℝ),
      0 < b → b ≤ 1 → D*b < δ → 0 ≤ E →
      Frame V s D b → Tube V f R M → (∀ i, ‖f (V (s i))‖ ≤ E) →
      Control V f b (C*(E+b^q)) := by
  induction q generalizing R M with
  | zero =>
    let C := max M (2*M/R)
    have pos : 0 < C := pm.trans_le (le_max_left _ _)
    refine ⟨C,R,pos,pr,?_⟩
    intro V s f b E _ small short nn frame tube _
    have close (x y) := (frame.width x y).trans_lt short
    exact (tube.control pr pm close small).mono
      (le_mul_of_one_le_right pos.le (by rw [pow_zero]; linarith only [nn]))
  | succ q ih =>
    obtain ⟨C,δ,pc,positive,ind⟩ := ih (half_pos pr)
      (show 0 < 2*M/R by positivity)
    refine ⟨1+(1+D)*C*(2*D+1),min δ (R/2),by positivity,by positivity,?_⟩
    intro V s f b E pb small short nn frame tube samples
    obtain ⟨ready,thin⟩ := lt_min_iff.mp short
    have close (x y) := (frame.width x y).trans_lt thin
    have next := tube.difference pr close (s 0)
    have trial := ind V (fun i => s i.succ) _ b (2*D*E/b)
      pb small ready (by positivity) frame.drop next (frame.slope pd.le pb samples)
    exact (lift (s 0) trial (samples _) pb.le pd.le (fun x => frame.width x _)).mono
      (amount q pb pd.le pc.le nn)

end CutOverlaps.Interpolate
