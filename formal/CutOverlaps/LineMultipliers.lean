import CutOverlaps.LineExponent
import Mathlib.Topology.Order.IntermediateValue

/-!
Periodic words recover their exact absolute multipliers in a
bi-Lipschitz coordinate. Closing a word with a long common prefix
then bounds its logarithmic derivative, after removing the
multiplier, by the location of its image. No derivative of the
coordinate is needed.
-/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Frame
open Components Dictionary Angles TestGeometry

variable {A : Type*} {f : A → ℝ → ℝ} (q : Frame f) (d : Distortion.Data f segment)

def deviation (n : ℕ) (w : Path A) (x : ℝ) :=
  Real.log ‖deriv (composeMaps f n w) x‖ - Real.log (multiply q.marker n w).ratio

include d in
theorem derivative_pos (n : ℕ) (w : Path A) {x : ℝ} (hx : x ∈ segment) :
    0 < ‖deriv (composeMaps f n w) x‖ :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower n w hx))
    (pow_nonneg (zero_le_one.trans d.big) n)

theorem deviation_distance (n : ℕ) (w : Path A) {x y : ℝ}
    (hx : x ∈ segment) (hy : y ∈ segment) :
    |q.deviation n w y - q.deviation n w x| ≤ d.rate * dist y x := by
  have h := (d.all_words n w hx hy).2
  have a := derivative_pos d n w hx
  have b := derivative_pos d n w hy
  have fwd := Real.log_le_log b h.forward.growth
  have rev := Real.log_le_log a h.reverse.growth
  rw [Real.log_mul (Real.exp_pos _).ne' a.ne',Real.log_exp] at fwd
  rw [Real.log_mul (Real.exp_pos _).ne' b.ne',Real.log_exp] at rev
  unfold deviation
  exact abs_le.mpr ⟨by linarith only [rev],by linarith only [fwd]⟩

theorem bounded_deviation (n : ℕ) (w : Path A) {x : ℝ} (hx : x ∈ segment) :
    |q.deviation n w x| ≤ Real.log (d.maximum * q.C * q.C) := by
  have b : 0 < d.maximum * q.C * q.C :=
    mul_pos (mul_pos (zero_lt_one.trans_le d.large) q.pos) q.pos
  have g := derivative_pos d n w hx
  have r := (multiply q.marker n w).pos
  obtain ⟨left,right⟩ := q.distortion d n w hx
  have lo := Real.log_le_log r right
  have hi := Real.log_le_log g left
  rw [Real.log_mul b.ne' g.ne'] at lo
  rw [Real.log_mul b.ne' r.ne'] at hi
  unfold deviation
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩

variable [Nonempty A]

include d in
theorem concatenate (n m : ℕ) (v w : Path A) :
    ∃ t : Path A, composeMaps f (n+m) t = composeMaps f n v ∘ composeMaps f m w ∧
      ∀ x ∈ segment, q.deviation (n+m) t x =
        q.deviation n v (composeMaps f m w x) + q.deviation m w x := by
  let t := place (block 0 n v) w
  have before : block 0 n t = block 0 n v := by
    unfold t
    rw [place,before_attach,read_extend]
  have after : block 0 m (shift n t) = block 0 m w := by
    rw [shifted,read_place]
  have e : composeMaps f (n+m) t = composeMaps f n v ∘ composeMaps f m w := by
    rw [compose_add,maps_agree _ n before,maps_agree _ m after]
  refine ⟨t,e,?_⟩
  intro x hx
  have inner := compose_invariant d.forward m w hx
  have mult : (multiply q.marker (n+m) t).ratio =
      (multiply q.marker n v).ratio * (multiply q.marker m w).ratio := by
    rw [multiply_add,multiply_depends q.marker n before,multiply_depends q.marker m after]
    rfl
  unfold deviation
  rw [e,mult,deriv_comp x (d.derivative _ _ inner) (d.derivative _ _ hx),norm_mul,
    Real.log_mul (derivative_pos d _ _ inner).ne' (derivative_pos d _ _ hx).ne',
    Real.log_mul (multiply q.marker n v).pos.ne' (multiply q.marker m w).pos.ne']
  ring

include d in
theorem fixed_deviation (n : ℕ) (v : Path A) {x : ℝ} (hx : x ∈ segment)
    (fixed : composeMaps f n v x = x) : q.deviation n v x = 0 := by
  have powers (k : ℕ) : ∃ m, ∃ w : Path A, composeMaps f m w x = x ∧
      q.deviation m w x = (k:ℝ) * q.deviation n v x := by
    induction k with
    | zero =>
      refine ⟨0,v,rfl,?_⟩
      have e : (multiply q.marker 0 v).ratio = 1 := rfl
      simp [deviation,e,composeMaps]
    | succ k ih =>
      obtain ⟨m,w,fix,eq⟩ := ih
      obtain ⟨t,a,b⟩ := q.concatenate d n m v w
      refine ⟨n+m,t,?_,?_⟩
      · rw [a,Function.comp_apply,fix,fixed]
      rw [b x hx,fix,eq,Nat.cast_succ]
      ring
  by_contra ne
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log (d.maximum * q.C * q.C) / |q.deviation n v x|)
  obtain ⟨m,w,_,eq⟩ := powers k
  have h := q.bounded_deviation d m w hx
  rw [eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact not_lt.mpr h ((div_lt_iff₀ (abs_pos.mpr ne)).mp hk)

end CutOverlaps.Line.Frame
