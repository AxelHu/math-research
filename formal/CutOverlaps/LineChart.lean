import CutOverlaps.LineStatement
import CutOverlaps.PrefixMarkers

/-!
A common bi-Lipschitz coordinate on the interval can be translated
and shrunk so that every induced similarity preserves the unit ball.
No information about its derivative or the stationary source is used.
-/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components Dictionary Dictionary.Transfer

variable {A : Type*} {f : A → ℝ → ℝ}

structure Chart (f : A → ℝ → ℝ) where
  h : ℝ → ℝ
  m : A → ℝ
  size : ∀ i, 0 < |m i| ∧ |m i| < 1
  C : ℝ
  pos : 0 < C
  upper : ∀ {x y}, x ∈ segment → y ∈ segment → dist (h x) (h y) ≤ C * dist x y
  lower : ∀ {x y}, x ∈ segment → y ∈ segment → dist x y ≤ C * dist (h x) (h y)
  affine : ∀ i, ∀ x ∈ segment, h (f i x) - h (f i 0) = m i * (h x - h 0)

structure Frame (f : A → ℝ → ℝ) extends Chart f where
  centered : h 0 = 0
  normalized : ∀ i, |h (f i 0)| + |m i| ≤ 1

theorem Chart.frame [Fintype A] [Nonempty A] (q : Chart f) : Nonempty (Frame f) := by
  obtain ⟨b,_,big⟩ := Finset.exists_max_image Finset.univ
    (fun i => |q.h (f i 0) - q.h 0| / (1 - |q.m i|)) Finset.univ_nonempty
  let B := 1 + |q.h (f b 0) - q.h 0| / (1 - |q.m b|)
  have large : 1 ≤ B :=
    le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (sub_nonneg.mpr (q.size b).2.le))
  have pb : 0 < B := zero_lt_one.trans_le large
  let g (x : ℝ) := (q.h x - q.h 0) / B
  have distance (x y : ℝ) : dist (g x) (g y) = dist (q.h x) (q.h y) / B := by
    simp only [g,Real.dist_eq,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos pb]
  have largeC := le_mul_of_one_le_right q.pos.le large
  refine ⟨⟨⟨g,q.m,q.size,q.C * B,mul_pos q.pos pb,?_,?_,?_⟩,?_,?_⟩⟩
  · intro x y hx hy
    rw [distance]
    exact (div_le_self dist_nonneg large).trans
      ((q.upper hx hy).trans (mul_le_mul_of_nonneg_right largeC dist_nonneg))
  · intro x y hx hy
    rw [distance,mul_assoc,mul_div_cancel₀ _ pb.ne']
    exact q.lower hx hy
  · intro i x hx
    simp only [g,←sub_div,sub_sub_sub_cancel_right,sub_self,sub_zero,q.affine i x hx,mul_div_assoc]
  · simp [g]
  intro i
  have h : |q.h (f i 0) - q.h 0| / (1 - |q.m i|) ≤ B :=
    (big i (Finset.mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)
  rw [div_le_iff₀ (sub_pos.mpr (q.size i).2)] at h
  change |(q.h (f i 0) - q.h 0) / B| + |q.m i| ≤ 1
  rw [abs_div,abs_of_pos pb,←le_sub_iff_add_le,div_le_iff₀ pb]
  exact h.trans_eq (mul_comm _ _)

def embed (x : ℝ) : Space Unit := EuclideanSpace.single () x

theorem coordinate (x : ℝ) : embed x () = x := by simp [embed]

theorem length (x : ℝ) : ‖embed x‖ = |x| := by
  exact (PiLp.norm_single 2 (fun _ : Unit => ℝ) () x).trans (Real.norm_eq_abs x)

theorem metric (x y : ℝ) : dist (embed x) (embed y) = dist x y := by
  have sub : embed x - embed y = embed (x-y) := by
    ext i
    cases i
    simp [embed]
  rw [dist_eq_norm,sub,length,Real.dist_eq]

namespace Frame
variable (q : Frame f)

def radius (i : A) := |q.m i|
def sign (i : A) := q.m i / q.radius i
def orthogonal (i : A) : Module.End ℝ (Space Unit) :=
  q.sign i • LinearMap.id
def translation (i : A) := embed (q.h (f i 0))

theorem positive (i : A) : 0 < q.radius i := (q.size i).1
theorem contract (i : A) : q.radius i < 1 := (q.size i).2

theorem isometry (i : A) (x : Space Unit) : ‖q.orthogonal i x‖ = ‖x‖ := by
  change ‖q.sign i • x‖ = ‖x‖
  rw [norm_smul,Real.norm_eq_abs,sign,abs_div,abs_of_pos (q.positive i),
    show |q.m i| = q.radius i from rfl,div_self (q.positive i).ne',one_mul]

def marker := RatioMark.maps q.radius q.orthogonal q.positive q.contract q.isometry

theorem bounded : Layout.normalized q.marker q.translation := by
  intro i
  change ‖embed (q.h (f i 0))‖ + |q.m i| ≤ 1
  rw [length]
  exact q.normalized i

def letter := Affine.letter (RatioMark.linear q.marker) q.translation

theorem step (i : A) {x : ℝ} (hx : x ∈ segment) :
    q.letter i (embed (q.h x)) = embed (q.h (f i x)) := by
  have val := q.affine i x hx
  rw [q.centered,sub_zero] at val
  change embed (q.h (f i 0)) + q.radius i • q.sign i • embed (q.h x) = _
  rw [smul_smul,sign,mul_div_cancel₀ _ (q.positive i).ne']
  ext j
  cases j
  simp only [PiLp.add_apply,PiLp.smul_apply,coordinate,smul_eq_mul]
  linarith only [val]

end Frame
end CutOverlaps.Line
