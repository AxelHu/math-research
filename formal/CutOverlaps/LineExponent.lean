import CutOverlaps.LineProducts
import CutOverlaps.PointDerivative

/-!
The two logarithmic clocks differ by a bounded amount along every
prefix. This uses secants of the conjugacy, never its derivative.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Frame
open Components Dictionary Dictionary.Transfer

variable {A : Type*} {f : A → ℝ → ℝ} (q : Frame f) (d : Distortion.Data f segment)

theorem distortion (n : ℕ) (w : Path A) {x : ℝ} (hx : x ∈ segment) :
    let D := ‖deriv (composeMaps f n w) x‖
    let r := (multiply q.marker n w).ratio
    let B := d.maximum * q.C * q.C
    D ≤ B * r ∧ r ≤ B * D := by
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ segment, y ≠ x := by
    by_cases h : 0 = x
    · exact ⟨1,endpoint,by rw [←h]; exact one_ne_zero⟩
    exact ⟨0,origin,h⟩
  let P := composeMaps f n w
  let D := ‖deriv P x‖
  let r := (multiply q.marker n w).ratio
  have pr : 0 < r := (multiply q.marker n w).pos
  have pm : 0 < d.maximum := zero_lt_one.trans_le d.large
  have xy : 0 < dist y x := dist_pos.mpr ne
  have inv := compose_invariant d.forward n w
  have eq : dist (q.h (P y)) (q.h (P x)) = r * dist (q.h y) (q.h x) :=
    q.distance d.forward n w hy hx
  obtain ⟨lo,hi⟩ := d.bilipschitz n w hx hy
  constructor
  · apply le_of_mul_le_mul_right _ xy
    calc
      D * dist y x ≤ d.maximum * dist (P y) (P x) := hi
      _ ≤ d.maximum * (q.C * dist (q.h (P y)) (q.h (P x))) :=
        mul_le_mul_of_nonneg_left (q.lower (inv hy) (inv hx)) pm.le
      _ = d.maximum * (q.C * (r * dist (q.h y) (q.h x))) := by rw [eq]
      _ ≤ d.maximum * (q.C * (r * (q.C * dist y x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (q.upper hy hx) pr.le) q.pos.le) pm.le
      _ = d.maximum * q.C * q.C * r * dist y x := by ring
  apply le_of_mul_le_mul_right _ xy
  calc
    r * dist y x ≤ r * (q.C * dist (q.h y) (q.h x)) :=
      mul_le_mul_of_nonneg_left (q.lower hy hx) pr.le
    _ = q.C * dist (q.h (P y)) (q.h (P x)) := by rw [eq,mul_left_comm]
    _ ≤ q.C * (q.C * dist (P y) (P x)) :=
      mul_le_mul_of_nonneg_left (q.upper (inv hy) (inv hx)) q.pos.le
    _ ≤ q.C * (q.C * (d.maximum * D * dist y x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo q.pos.le) q.pos.le
    _ = d.maximum * q.C * q.C * D * dist y x := by ring

theorem compare_bits {u v B : ℝ} (pu : 0 < u) (pv : 0 < v) (pb : 0 < B)
    (h : u ≤ B * v) : bits B + bits v ≤ bits u := by
  have eq : bits (B * v) = bits B + bits v := by
    unfold bits
    rw [Real.log_mul pb.ne' pv.ne',neg_add,add_div]
  exact eq.ge.trans (Cells.bit_order pu h)

theorem limit_order {u v : ℕ → ℝ} {a b c : ℝ}
    (h : ∀ n, c + u n ≤ v n)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ => v n / n) atTop (𝓝 b)) : a ≤ b := by
  have small : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := small.add hu
  rw [zero_add] at hlim
  refine le_of_tendsto_of_tendsto hlim hv (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg _)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (r : Realized f segment Unit) (p : Process A)

include d in
theorem exponent_eq : Natural.chi p q.marker = r.observation.lyapunov p := by
  let s := r.observation
  have live : segment.Nonempty := ⟨0,origin⟩
  have it := s.integrable_speed d live r.contains p
  have erg := p.ergodic (b := 1) one_ne_zero
  have speed : ∀ᵐ x ∂p.law, Tendsto
      (fun n : ℕ => Drift.total (shift 1) s.speed n x / n) atTop (𝓝 (s.lyapunov p)) := by
    refine Information.almost_limit ?_ ?_
    · intro t ht
      exact Drift.point_lower erg s.measurable_speed it
        (fun x => (s.speed_range d live r.contains x).2) ht
    intro t ht
    exact Drift.point_upper erg s.measurable_speed it
      (fun x => (bits_nonneg d.small.1.le d.small.2.le).trans
        (s.speed_range d live r.contains x).1) ht
  obtain ⟨w,h1,h2⟩ := ((Natural.time_limit q.clock p).and speed).exists
  let B := d.maximum * q.C * q.C
  have pb : 0 < B := mul_pos (mul_pos (zero_lt_one.trans_le d.large) q.pos) q.pos
  let u (n : ℕ) := Lags.time (RatioMark.timeOf q.marker) w n
  let v (n : ℕ) := Drift.total (shift 1) s.speed n w
  have comp (n : ℕ) : bits B + u n ≤ v n ∧ bits B + v n ≤ u n := by
    have hx := r.coded (shift n w)
    have pd := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower n w hx))
      (pow_nonneg (zero_le_one.trans d.big) n)
    have pr := (multiply q.marker n w).pos
    have bounds := q.distortion d n w hx
    unfold v u
    rw [← RatioMark.cost_word,s.exact_sum d live r.contains]
    exact ⟨compare_bits pd pr pb bounds.1,compare_bits pr pd pb bounds.2⟩
  exact le_antisymm (limit_order (fun n => (comp n).1) h1 h2)
    (limit_order (fun n => (comp n).2) h2 h1)

end CutOverlaps.Line.Frame
