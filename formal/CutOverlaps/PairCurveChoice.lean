import CutOverlaps.PairCurveMetric
import CutOverlaps.PairLength

/-! Recover the independent scalar signal and the error for
one marked group over a compact, possibly disconnected set. -/

noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open TestGeometry GroupGain Components

variable {A 𝕜 : Type*} [Nonempty A] [RCLike 𝕜] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {l b m n : ℕ} (d : Distortion.Data f Z) {x y : 𝕜}

variable (L : Bool → Word A l) (origin : (0:𝕜) ∈ Z)

open Line.Packets (core)

def term (f : A → 𝕜 → 𝕜) (L : Bool → Word A l) (b : ℕ)
    (a : Word A b × Word A b) (i : Bool) (v : Word A b) :=
  observation f (core L (a,i) v) (product f a.2 0)

include d in
theorem append (u : Word A m) (v : Word A n) (hx : x ∈ Z) :
    observation f (Fin.append u v) x =
      observation f u (product f v x) + observation f v x := by
  unfold observation
  rw [product_append]
  exact add d u v hx

include d in
theorem single_split (a : Mark A b) (v : Word A b) (hx : x ∈ Z) :
    observation f (single L a v) x =
      observation f (core L a v) (product f a.1.2 x) + observation f a.1.2 x := by
  have p : product f (single L a v) = product f (core L a v) ∘ product f a.1.2 := by
    change product f (Fin.append a.1.1 (Fin.append (L a.2) (Fin.append v a.1.2))) = _
    simp only [core,product_append,Function.comp_assoc]
  unfold observation
  rw [p]
  exact add d _ _ hx

include d origin in
theorem split_term (a : Word A b × Word A b) (i : Bool) (v : Word A b) :
    term f L b a i v =
      observation f (Fin.append a.1 (L i)) (product f v (product f a.2 0)) +
        observation f v (product f a.2 0) := by
  have p : product f (core L (a,i) v) = product f (Fin.append a.1 (L i)) ∘ product f v := by
    simp only [core,product_append,Function.comp_assoc]
  unfold term observation
  rw [p]
  exact add d _ _ (forward d a.2 origin)

include d origin in
theorem gap (a : Word A b × Word A b) (v : Word A b) :
    term f L b a false v - term f L b a true v =
      signal f L a.1 (product f v (product f a.2 0)) := by
  rw [split_term d L origin,split_term d L origin,add_sub_add_right_eq_sub]
  rfl

def cost (d : Distortion.Data f Z) (b : ℕ) :=
  2 * (d.rate / Real.log 2) * radius d b

theorem price (u : Word A n) (hx : x ∈ Z) (hy : y ∈ Z)
    (close : dist x y ≤ radius d b) :
    |observation f u x - observation f u y| ≤ (d.rate / Real.log 2) * radius d b := by
  rw [←Real.dist_eq]
  exact (distortion d u hx hy).trans (mul_le_mul_of_nonneg_left close
    (div_nonneg d.rate_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le))

include origin in
theorem single_error (a : Mark A b) (v : Word A b) (hx : x ∈ Z) (hy : y ∈ Z)
    (close : dist x y ≤ radius d b) :
    |observation f (single L a v) x -
      (term f L b a.1 a.2 v + observation f a.1.2 y)| ≤ cost d b := by
  have p := price d (core L a v) (forward d a.1.2 hx) (forward d a.1.2 origin)
    (cylinder_bound d a.1.2 hx origin)
  have r := price d a.1.2 hx hy close
  rw [single_split d L a v hx,term,show (a.1,a.2) = a from rfl,add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add p r)).trans_eq (by unfold cost; ring)

end CutOverlaps.Curve
