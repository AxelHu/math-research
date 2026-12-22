import CutOverlaps.HistoryPackLift
import CutOverlaps.HistoryPlaneChoice
import CutOverlaps.PairCurveHead
import CutOverlaps.PairChoice

/-! Use the true principal logarithm on one side and translate it
by the chosen analytic signal on the other. This makes the paired
difference exact, including its unwrapped argument. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open GroupGain Phase
variable [Nonempty A] {q : Step.Planar f K} {L : Bool → Word A l} {b : ℕ}
    {B C δ ε : ℝ}

open Line.Packets (core)
variable (d : Distortion.Data f K) (read : Reading L q) (ho : o ∈ K)

def term (q : Step.Planar f K) (L : Bool → Word A l) (o : ℂ) (b : ℕ)
    (a : Word A b × Word A b) (i : Bool) (v : Word A b) :=
  let z := product f a.2 o
  let u := phase f (core L (a,true) v) z
  cond i u (q.signal a.1 (product f v z) + u)

theorem gap (q : Step.Planar f K) (L : Bool → Word A l) (o : ℂ)
    (a : Word A b × Word A b) (v : Word A b) :
    term q L o b a false v - term q L o b a true v =
      q.signal a.1 (product f v (product f a.2 o)) := by
  simp [term]

include d in
theorem chain (u : Word A m) (v : Word A n) (hx : x ∈ K) :
    deriv (product f u ∘ product f v) x =
      deriv (product f u) (product f v x) * deriv (product f v) x :=
  deriv_comp _ (d.derivative _ (extend u) (Curve.forward d v hx)) (d.derivative _ (extend v) hx)

include d in
theorem core_chain (L : Bool → Word A l) (a : Word A b × Word A b)
    (i : Bool) (v : Word A b) (hx : x ∈ K) :
    deriv (product f (core L (a,i) v)) x =
      deriv (product f (Fin.append a.1 (L i))) (product f v x) * deriv (product f v) x := by
  rw [← chain d _ _ hx]
  simp only [core,product_append,Function.comp_assoc]

include d read ho in
theorem term_exp (a : Word A b × Word A b) (i : Bool) (v : Word A b) :
    Complex.exp (term q L o b a i v) = deriv (product f (core L (a,i) v)) (product f a.2 o) := by
  have hz := Curve.forward d a.2 ho
  have ht := Curve.forward d v hz
  cases i with
  | true => exact phase_exp d _ hz
  | false =>
    have live := norm_pos_iff.mp (Curve.positive d (Fin.append a.1 (L true)) ht)
    simp only [term,cond_false,Complex.exp_add,phase_exp d _ hz,read.exp _ _ ht,
      core_chain d L _ _ v hz]
    rw [← mul_assoc,div_mul_cancel₀ _ live]

def Cap (q : Step.Planar f K) (B : ℝ) : Prop :=
  ∀ {m} (W : Word A m), ∀ z ∈ K, ‖q.signal W z‖ ≤ B

include d ho in
theorem term_angle (cap : Cap q B) (nn : 0 ≤ B)
    (a : Word A b × Word A b) (i : Bool) (v : Word A b) :
    |(term q L o b a i v).im| ≤ B + Real.pi := by
  have base := phase_im f (core L (a,true) v) (product f a.2 o)
  cases i with
  | true => exact base.trans (le_add_of_nonneg_left nn)
  | false =>
    simp only [term,cond_false,Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add
      ((Complex.abs_im_le_norm _).trans (cap _ _ (Curve.forward d v (Curve.forward d a.2 ho)))) base)

end CutOverlaps.History.Plane
