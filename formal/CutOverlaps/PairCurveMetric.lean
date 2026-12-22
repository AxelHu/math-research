import CutOverlaps.PairProduct
import CutOverlaps.StepScalar
import CutOverlaps.PairCurveExperiment

/-! Uniform derivative and displacement bounds on the actual
compact support, which need not be an interval. -/

noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open TestGeometry GroupGain Components

variable {A 𝕜 : Type*} [Nonempty A] [RCLike 𝕜] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {l b m n : ℕ} (d : Distortion.Data f Z) {x y : 𝕜}

def reading (g : 𝕜 → 𝕜) (x : 𝕜) := Angles.radial (deriv g x)

def observation (f : A → 𝕜 → 𝕜) (w : Word A m) := reading (product f w)

def signal (f : A → 𝕜 → 𝕜) (L : Bool → Word A l) (W : Word A m) (x : 𝕜) :=
  observation f (Fin.append W (L false)) x - observation f (Fin.append W (L true)) x

def scalar (f : A → 𝕜 → 𝕜) (Z : Set 𝕜) (L : Bool → Word A l) : Step.Scalar f Z :=
  ⟨signal f L⟩

include d in
theorem forward (v : Word A m) : MapsTo (product f v) Z Z :=
  compose_invariant d.forward _ _

include d in
theorem positive (v : Word A m) (hx : x ∈ Z) : 0 < ‖deriv (product f v) x‖ :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower m (extend v) hx))
    (pow_nonneg (zero_le_one.trans d.big) m)

include d in
theorem add (u : Word A m) (v : Word A n) (hx : x ∈ Z) :
    reading (product f u ∘ product f v) x =
      observation f u (product f v x) + observation f v x := by
  unfold observation reading Angles.radial
  have first : DifferentiableAt 𝕜 (product f u) (product f v x) :=
    d.derivative _ _ (forward d v hx)
  have second : DifferentiableAt 𝕜 (product f v) x := d.derivative _ _ hx
  rw [deriv_comp x first second,norm_mul,
    Real.log_mul (positive d u (forward d v hx)).ne' (positive d v hx).ne',add_div]

theorem contracts (v : Word A m) (hx : x ∈ Z) (hy : y ∈ Z) :
    dist (product f v x) (product f v y) ≤ d.ρ ^ m * dist x y := by
  suffices ∀ n : ℕ,
      dist (composeMaps f n (extend v) x) (composeMaps f n (extend v) y) ≤
        d.ρ ^ n * dist x y from this m
  intro n
  induction n generalizing x y with
  | zero => simp [composeMaps]
  | succ n ih =>
    let i := extend v n
    rw [composeMaps,Function.comp_apply,Function.comp_apply,pow_succ,mul_assoc]
    exact (ih (d.forward i hx) (d.forward i hy)).trans
      (mul_le_mul_of_nonneg_left (d.step i y hy x hx).contracts (pow_nonneg d.small.1.le n))

theorem distortion (v : Word A m) (hx : x ∈ Z) (hy : y ∈ Z) :
    dist (reading (product f v) x) (reading (product f v) y) ≤
      (d.rate / Real.log 2) * dist x y := by
  have h := (d.all_words m (extend v) hy hx).2
  have pos (t : 𝕜) (ht : t ∈ Z) : 0 < ‖deriv (composeMaps f m (extend v)) t‖ :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower m (extend v) ht))
      (pow_nonneg (zero_le_one.trans d.big) m)
  have a := Real.log_le_log (pos x hx) h.forward.growth
  have b := Real.log_le_log (pos y hy) h.reverse.growth
  rw [Real.log_mul (Real.exp_pos _).ne' (pos y hy).ne',Real.log_exp] at a
  rw [Real.log_mul (Real.exp_pos _).ne' (pos x hx).ne',Real.log_exp] at b
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold reading Angles.radial product
  rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos logpos,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith only [b],by linarith only [a]⟩) logpos.le

def radius (d : Distortion.Data f Z) (b : ℕ) := d.ρ ^ b * diam Z

omit [Nonempty A] in
theorem radius_nn (b : ℕ) : 0 ≤ radius d b :=
  mul_nonneg (pow_nonneg d.small.1.le _) diam_nonneg

theorem cylinder_bound (v : Word A m) (hx : x ∈ Z) (hy : y ∈ Z) :
    dist (product f v x) (product f v y) ≤ radius d m :=
  (contracts d v hx hy).trans (mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem d.compact.isBounded hx hy) (pow_nonneg d.small.1.le _))

end CutOverlaps.Curve
