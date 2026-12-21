import CutOverlaps.PastAtlas

/-! If a line is invariant under all prefix rotations, pulling
a nearby direction through any prefix changes the projected block
by at most one mesh unit. The estimates below ignore orientation. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components Phase
variable {A K : Type*} [Fintype K]
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def invariantLine (s : A → RatioMark K) (u : Space K) :=
  ∀ j (x : Path A) (z : Space K),
    project ((multiply s j x).unitaryPart.symm u) z = project u z

theorem move_normal {u v : Space K} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {x : Space K} (small : ‖x‖ ≤ 1) :
    dist (project u x) (project v x) ≤ 2*dist u v := by
  have e : project u x - project v x =
      ⟪v-u,x⟫ • v + ⟪u,x⟫ • (v-u) := by
    rw [project,project,inner_sub_left,sub_smul,smul_sub]
    abel
  rw [dist_eq_norm,e,dist_comm u v,dist_eq_norm,two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,hv,mul_one]
  have h := (norm_inner_le_norm (𝕜 := ℝ) u x).trans
    (show ‖u‖*‖x‖ ≤ 1 by rwa [hu,one_mul])
  exact add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) small))
    (mul_le_of_le_one_left (norm_nonneg _) h)

variable [Nonempty A] {a d : ℕ} {u v : Space K}

theorem near_admitted (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (inv : invariantLine s u)
    (close : dist u v ≤ period d) (j : ℕ) (x : Path A) (z : Space K)
    (y : Path A) (long : d ≤ Natural.L s a y)
    (hit : compatible s c d ((multiply s j x).unitaryPart.symm v) z (block 0 a y)) :
    (2:ℝ)^d * dist (project u (Natural.code r norm y)) z ≤ 2*extent K+6 := by
  let B := Natural.B s c a y
  let O := (multiply s j x).unitaryPart.symm
  have eq := read_extend (block 0 a y)
  have eqL : Natural.L s a (extend (block 0 a y)) = Natural.L s a y := by
    unfold Natural.L
    rw [multiply_depends s _ eq]
  rw [compatible,eqL,Natural.same_translation eq] at hit
  have n := hit.resolve_left (not_lt.mpr long)
  have err : (2:ℝ)^d * dist (Natural.code r norm y) B ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (Natural.error r norm y a) (by positivity)).trans
    rw [period,tolerance_nat,div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) long
  have tail : dist (project u (Natural.code r norm y)) (project u B) ≤
      2 * dist (Natural.code r norm y) B :=
    view_dist (⟨u,Or.inr hu⟩ : Mode K) _ _
  have mov : dist (project u B) (project (O v) B) ≤ 2*period d := by
    rw [← inv j x B]
    refine (move_normal (u := O u) (by rw [LinearIsometryEquiv.norm_map,hu])
      (by rw [LinearIsometryEquiv.norm_map,hv]) (Layout.unit s c norm a y)).trans ?_
    rw [O.isometry.dist_eq]
    exact mul_le_mul_of_nonneg_left close (by norm_num)
  have h := dist_triangle4 (project u (Natural.code r norm y)) (project u B)
    (project (O v) B) z
  have pos : 0 ≤ (2:ℝ)^d := by positivity
  change (2:ℝ)^d * dist (project (O v) B) z ≤ _ at n
  linarith only [mul_le_mul_of_nonneg_left tail pos,mul_le_mul_of_nonneg_left h pos,
    mul_le_mul_of_nonneg_left mov pos,n,err,TestGeometry.cancel_period d]

end CutOverlaps.Dictionary.Past
