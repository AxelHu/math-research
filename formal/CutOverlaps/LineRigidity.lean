import CutOverlaps.LineMultipliers

/-! The part of the log derivative left after subtracting the
similarity multiplier varies at most linearly with the output,
at each fixed coded input. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts

namespace CutOverlaps.Line.Frame
open Components Dictionary Angles TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} (q : Frame f)
    (d : Distortion.Data f segment)

theorem closed_estimate (n m : ℕ) (v w : Path A) {x ε : ℝ} (hx : x ∈ segment)
    (near : ∀ y ∈ segment, dist (composeMaps f n v y) x ≤ ε) :
    |q.deviation n v (composeMaps f m w x) + q.deviation m w x| ≤ d.rate * ε := by
  obtain ⟨t,same,add⟩ := q.concatenate d n m v w
  have cont : ContinuousOn (composeMaps f (n+m) t) segment :=
    fun _ hy => (d.derivative _ _ hy).continuousAt.continuousWithinAt
  obtain ⟨z,hz,fixed⟩ := exists_mem_Icc_isFixedPt_of_mapsTo cont zero_le_one
    (compose_invariant d.forward (n+m) t)
  have dist_le := near _ (compose_invariant d.forward m w hz)
  rw [←Function.comp_apply (f := composeMaps f n v),←same,fixed.eq] at dist_le
  have bound := q.deviation_distance d (n+m) t hz hx
  rw [q.fixed_deviation d _ _ hz fixed.eq,sub_zero,dist_comm] at bound
  rw [←add _ hx]
  exact bound.trans (mul_le_mul_of_nonneg_left dist_le d.rate_nonneg)

variable [MeasurableSpace A] [Fintype A] (r : Realized f segment Unit)

theorem location (y : Path A) (m k : ℕ) (v w : Path A) :
    let x : ℝ := r.observation.point y
    |q.deviation m v x - q.deviation k w x| ≤
      d.rate * dist (composeMaps f m v x) (composeMaps f k w x) := by
  let x : ℝ := r.observation.point y
  have hx : x ∈ segment := r.coded y
  let u := composeMaps f m v x
  let z := composeMaps f k w x
  have hu : u ∈ segment := compose_invariant d.forward _ _ hx
  have hz : z ∈ segment := compose_invariant d.forward _ _ hx
  suffices step : ∀ ε : ℝ, 0 < ε →
      |q.deviation m v x - q.deviation k w x| ≤ d.rate * dist u z + 2 * d.rate * ε by
    have small : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have lim := ((small.const_mul (2 * d.rate)).const_add (d.rate * dist u z))
    rw [mul_zero,add_zero] at lim
    exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε hε => step ε hε)
  intro ε pos
  obtain ⟨n,close⟩ := (r.system.shrinking.uniform pos).exists
  have near (b : ℝ) (hb : b ∈ segment) : dist (composeMaps f n y b) x ≤ ε := by
    have held := close y ⟨b,r.contains hb⟩ (r.observation.point (shift n y))
    rw [r.observation.word,Subtype.dist_eq,r.system.value] at held
    exact held.le
  have h := abs_le.mp (q.closed_estimate d n m y v hx near)
  have j := abs_le.mp (q.closed_estimate d n k y w hx near)
  have s := abs_le.mp (q.deviation_distance d n y hz hu)
  unfold u z at *
  exact abs_le.mpr ⟨by linarith only [h,j,s],by linarith only [h,j,s]⟩

end CutOverlaps.Line.Frame
