import CutOverlaps.TraceWords

/-! The two presentations encode the same point for every
path. This suffices to identify both the Lyapunov integrals
and the projection entropies without any extra conditional
measure hypotheses. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift.Aligned
open Components Angles

variable {A : Type*} [MeasurableSpace A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ} {r : Realized f I Unit} {q : Realized g J Unit}
    [Fintype A] [Nonempty A] (h : Aligned r q)

include h

theorem point (w : Path A) :
    (q.observation.point w:ℂ) = Complex.ofReal (r.observation.point w) := by
  by_contra ne
  obtain ⟨n,close⟩ := (q.system.shrinking.uniform (dist_pos.mpr ne)).exists
  let x := r.observation.point (shift n w)
  have hx : (x:ℝ) ∈ I := r.coded _
  have lower := close w (q.observation.point (shift n w))
    ⟨Complex.ofReal x,h.mem hx⟩
  have eq : composeMaps f n w x = (r.observation.point w:ℝ) := by
    rw [←r.system.value n w x]
    exact congrArg Subtype.val (r.observation.word n w)
  rw [q.observation.word,Subtype.dist_eq,q.system.value] at lower
  change dist (q.observation.point w:ℂ) (composeMaps g n w (x:ℝ)) < _ at lower
  rw [h.trace.words h.forward _ _ hx,eq] at lower
  exact (lt_irrefl _ lower)

theorem near (w : Path A) (L : ℕ) :
    q.observation.nearBall w L = r.observation.nearBall w L := by
  ext y
  simp only [Phase.Presentation.nearBall,mem_preimage,Metric.mem_ball,Subtype.dist_eq,
    h.point,Complex.isometry_ofReal.dist_eq]

theorem speed (w : Path A) : q.observation.speed w = r.observation.speed w := by
  rw [Phase.Presentation.speed,Phase.Presentation.speed,h.point,
    h.trace.slope _ _ (r.coded _),Complex.norm_real]

theorem lyapunov (p : Process A) : q.observation.lyapunov p = r.observation.lyapunov p := by
  rw [Phase.Presentation.lyapunov,Phase.Presentation.lyapunov,funext h.speed]

variable [MeasurableSingletonClass A]

theorem ratio (df : Distortion.Data f I) (dg : Distortion.Data g (line I)) (p : Process A) :
    q.observation.ratio p = r.observation.ratio p := by
  have live := h.nontrivial.mono interior_subset
  have limit := q.observation.dyadic_balls dg (line_live live) h.inside p
  have old := r.observation.dyadic_balls df live r.contains p
  obtain ⟨x,u,v⟩ := (limit.and old).exists
  simp only [h.near] at u
  exact tendsto_nhds_unique u v

theorem entropy (df : Distortion.Data f I) (dg : Distortion.Data g (line I)) (p : Process A) :
    q.observation.projectionEntropy p = r.observation.projectionEntropy p := by
  have e := h.ratio df dg p
  rw [Phase.Presentation.ratio,Phase.Presentation.ratio,h.lyapunov] at e
  exact (div_left_inj' (r.observation.lyapunov_positive df
    (h.nontrivial.mono interior_subset) r.contains p).ne').mp e

end CutOverlaps.Lift.Aligned
