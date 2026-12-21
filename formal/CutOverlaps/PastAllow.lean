import CutOverlaps.PastPull

/-! A collision list involving only one block of affine maps.
Blocks that fall short of the nominal depth are always admitted,
so that no lower tail estimate for the block clock is an input. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components Phase
variable {A K : Type*} [Fintype K]
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [Nonempty A] {a : ℕ}

def compatible (s : A → RatioMark K) (c : A → Space K) (d : ℕ)
    (v z : Space K) (w : Word A a) :=
  Natural.L s a (extend w) < d ∨
    (2:ℝ)^d * dist (project v (Natural.B s c a (extend w))) z ≤ 2*extent K+2

theorem next_allowed {j k d : ℕ} {x y : Path A} (u : Space K) (hu : ‖u‖ = 1)
    (same : block 0 j x = block 0 j y)
    (fine : Natural.L s j y + d ≤ k)
    (cell : x ∈ projectedCell r norm k u y) :
    let v := (multiply s j y).unitaryPart.symm u
    compatible s c d v (project v (Natural.code r norm (shift j y))) (block j a x) := by
  let v := (multiply s j y).unitaryPart.symm u
  have unit : ‖v‖ = 1 := by unfold v; rw [LinearIsometryEquiv.norm_map,hu]
  have id : block 0 a (extend (block j a x)) = block 0 a (shift j x) := by
    rw [read_extend]
    funext l
    simp [MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,add_comm]
  simp only [compatible,Natural.same_translation id]
  rw [show Natural.L s a (extend (block j a x)) = Natural.L s a (shift j x)
    by unfold Natural.L; rw [multiply_depends s _ id]]
  by_cases short : Natural.L s a (shift j x) < d
  · exact Or.inl short
  right
  let t := MobiusOverlaps.Cuts.shift j x
  have close : (2:ℝ)^d * dist (Natural.B s c a t) (Natural.code r norm t) ≤ 1 := by
    rw [dist_comm]
    apply (mul_le_mul_of_nonneg_left (Natural.error r norm t a) (by positivity)).trans
    rw [Phase.period,Components.tolerance_nat,div_pow,one_pow,mul_one_div,
      div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) (not_lt.mp short)
  have b : dist (project v (Natural.B s c a t)) (project v (Natural.code r norm t)) ≤
      2 * dist (Natural.B s c a t) (Natural.code r norm t) :=
    view_dist (⟨v,Or.inr unit⟩ : Mode K) _ _
  have h := view_pull r norm u same fine cell
  have l := mul_le_mul_of_nonneg_left (dist_triangle (project v (Natural.B s c a t))
    (project v (Natural.code r norm t)) (project v (Natural.code r norm (shift j y))))
    (by positivity : 0 ≤ (2:ℝ)^d)
  unfold v t at l b close
  linarith only [l,close,h,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2:ℝ)^d)]

variable [Fintype A]

def permits (s : A → RatioMark K) (c : A → Space K) (d : ℕ)
    (g : Word A a → ℝ) (u : Space K) :=
  ∀ j (x : Path A) (z : Space K),
    (∑ w ∈ Finset.univ.filter (compatible s c d ((multiply s j x).unitaryPart.symm u) z),
      tolerance (g w)) ≤ 1

end CutOverlaps.Dictionary.Past
