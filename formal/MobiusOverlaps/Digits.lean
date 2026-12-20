import MobiusOverlaps.Conformal

/-! Closed-ball representatives of the two digits. Their images are
separated along the first coordinate and lie in the closed ball of
radius 7/12. The two-point formula gives the scale on the nose. -/

noncomputable section
namespace MobiusOverlaps.Example

def body (i : Bool) (x : Point) : Point :=
  if i then (1/16 : ℝ) • special x + axis (1/2)
  else (1/16 : ℝ) • x

def factor (i : Bool) (x : Point) : ℝ :=
  if i then 1/(16*den x) else 1/16

theorem digit_body (i : Bool) {x : Point} (hx : x ∈ unit) :
    digit i (some x) = some (body i x) := by
  cases i <;> simp [digit,shift,shrink,body,twist_formula hx]

theorem body_radius (i : Bool) {x : Point} (hx : x ∈ unit) :
    sq (body i x) ≤ (7/12 : ℝ)^2 := by
  cases i
  · change sq ((1/16 : ℝ) • x) ≤ _
    rw [sq_scale]
    linarith [show sq x ≤ 1 from hx]
  · change sq ((1/16 : ℝ) • special x + axis (1/2)) ≤ _
    rw [sq_axis_add,sq_scale,Prod.smul_fst,smul_eq_mul]
    have h := special_bound hx
    linarith [(coord_bound (by norm_num : (0 : ℝ) ≤ 4/3) h).2]

theorem maps_unit (i : Bool) {x : Point} (hx : x ∈ unit) : body i x ∈ unit :=
  (body_radius i hx).trans (by norm_num)

theorem digit_left {x : Point} (hx : x ∈ unit) : (body false x).1 ≤ 1/16 := by
  change (1/16 : ℝ)*x.1 ≤ _
  linarith [(unit_coord hx).2]

theorem digit_right {x : Point} (hx : x ∈ unit) : 5/12 ≤ (body true x).1 := by
  change 5/12 ≤ (1/16 : ℝ)*(special x).1 + 1/2
  linarith [(coord_bound (by norm_num : (0 : ℝ) ≤ 4/3) (special_bound hx)).1]

theorem disjoint_digits {x y : Point} (hx : x ∈ unit) (hy : y ∈ unit) :
    body false x ≠ body true y := by
  intro eq
  have h := digit_left hx
  rw [eq] at h
  linarith [digit_right hy]

theorem first_digit {i j : Bool} {x y : Point} (hx : x ∈ unit) (hy : y ∈ unit)
    (eq : body i x = body j y) : i = j := by
  cases i <;> cases j
  · rfl
  · exact (disjoint_digits hx hy eq).elim
  · exact (disjoint_digits hy hx eq.symm).elim
  · rfl

theorem factor_bounds (i : Bool) {x : Point} (hx : x ∈ unit) :
    1/25 ≤ factor i x ∧ factor i x ≤ 1/9 := by
  cases i
  · norm_num [factor]
  · have h := den_pos hx
    simp only [factor,if_true]
    constructor
    · apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      linarith [(denominator_bounds hx).2]
    · apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      linarith [(denominator_bounds hx).1]

theorem body_distance (i : Bool) {x y : Point} (hx : x ∈ unit) (hy : y ∈ unit) :
    sq (body i x-body i y) = factor i x * factor i y * sq (x-y) := by
  cases i
  · change sq ((1/16 : ℝ) • x - (1/16 : ℝ) • y) = (1/16 : ℝ) * (1/16) * _
    rw [←smul_sub,sq_scale]
    ring
  · simp only [body,factor,if_true,add_sub_add_right_eq_sub,←smul_sub,sq_scale,
      special_distance hx hy]
    have a := (den_pos hx).ne'
    have b := (den_pos hy).ne'
    field_simp

def step (a : Letter) (x : Point) := body a.1 (rotate a.2 x)

theorem spin_unit (a : Bool) {x : Point} (hx : x ∈ unit) : rotate a x ∈ unit :=
  (rotate_sq a x).trans_le hx

theorem letter_step (a : Letter) {x : Point} (hx : x ∈ unit) :
    letter a (some x) = some (step a x) := digit_body _ (spin_unit a.2 hx)

theorem factor_rotate (i a : Bool) (x : Point) :
    factor i (rotate a x) = factor i x := by
  simp only [factor,den,rotate_sq]
  rfl

theorem step_distance (a : Letter) {x y : Point} (hx : x ∈ unit) (hy : y ∈ unit) :
    sq (step a x-step a y) = factor a.1 x * factor a.1 y * sq (x-y) := by
  unfold step
  rw [body_distance _ (spin_unit _ hx) (spin_unit _ hy),factor_rotate,factor_rotate,
    ←rotate_sub,rotate_sq]

end MobiusOverlaps.Example
