import SeparatedIndicators.Hinge

/-!
For the transition across a single price level, the preceding label
can never receive its highest price in the same matching. We treat it
by a separate prefix test. The other labels are charged to the slack
in the joint test. Price ordering and the geometric margin are inputs.
-/

noncomputable section
namespace SeparatedIndicators.Cubic.Transition

open Finset

/-- The inclusion probability of the first label, before any increase. -/
def head (s e : ℝ) := 1 - s - e

/-- The unscaled cost to raise the critical inclusion to 1-s+d. -/
def cost (s L d : ℝ) := (L - s) * d + d^2 / 2

theorem tail_identity {P s : ℝ} (hP : 2 * P = 1 + s) (y : ℝ) :
    call (s * y) - (1 - s) * (P - s * y) = s^2 * call y := by
  unfold call
  linarith only [congrArg (fun v : ℝ => (1 - s) * v) hP]

theorem price_identity {P s : ℝ} (hP : 2 * P = 1 + s) (L d e : ℝ) :
    P * head s e + L * (d + e) - cap (1 - s + d) =
      cost s L d - (P - L) * e := by
  unfold cost head cap
  linarith only [congrArg (fun v : ℝ => (1 - s) * v) hP]

/-- The exceptional preceding label, with price m, has its own budget.
Compare any upper feasible prefix to the equality prefix at a smaller
head deficit. This avoids squaring a putative bound of unknown sign. -/
theorem predecessor_bound {P m s e ε z w : ℝ}
    (hm : s < m) (hP : m ≤ P) (he : e ≤ ε) (hw : e ≤ w)
    (hz : P * head s ε + m * z ≤ cap (head s ε + z))
    (heq : P * head s e + m * w = cap (head s e + w)) :
    z - w ≤ (P - s) / (m - s) * (ε - e) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hm)]
  by_cases h : z - ε ≤ w - e
  · have hle := mul_le_mul_of_nonneg_right
      (show z - w ≤ ε - e by linarith only [h]) (sub_nonneg.mpr hm.le)
    linarith only [hle, mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr he)]
  · have hsq : (w - e)^2 ≤ (z - ε)^2 := by
      nlinarith only [mul_nonneg
        (show 0 ≤ (z - ε) - (w - e) by linarith only [h])
        (show 0 ≤ (z - ε) + (w - e) by linarith only [h, hw])]
    unfold head cap at hz heq
    linarith only [hz, heq, hsq]

/-- Upper bound for every finite list before the exceptional label.
The hypotheses are the head test, one joint test for each earlier
price, and the separate test at the preceding label. -/
theorem reduction {ι : Type*} [Fintype ι] (q M u : ι → ℝ)
    {P L m s T d e ε z w : ℝ}
    (hP : 2 * P = 1 + s) (hL : L < P) (hm : s < m) (hmp : m ≤ P)
    (hM : ∀ i, L < M i)
    (he : (P - L) * e = cost s L d)
    (hw : e ≤ w)
    (hbase : P * head s ε + L * (d + ε) ≤ cap (1 - s + d))
    (hearly : ∀ i, P * head s ε + L * (d + ε) +
      (M i - L) * u i ≤ cap (1 - s + d))
    (hprev : P * head s ε + m * z ≤ cap (head s ε + z))
    (heq : P * head s e + m * w = cap (head s e + w))
    (hmargin : m^2 * ((P - s) / (m - s)) +
      (P - L) * (∑ i, q i ^ 2 / (M i - L)) ≤ T) :
    L^2 * d - T * ε + m^2 * z + (∑ i, q i ^ 2 * u i) ≤
      L^2 * d - T * e + m^2 * w := by
  have hi := price_identity hP L d ε
  have hdef : e ≤ ε := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hL)
    linarith only [hi, hbase, he]
  have hp := predecessor_bound hm hmp hdef hw hprev heq
  have hs : (∑ i, q i ^ 2 * u i) ≤
      (∑ i, q i ^ 2 / (M i - L)) * ((P - L) * (ε - e)) := by
    rw [sum_mul]
    refine sum_le_sum (fun i _ => ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr (hM i))]
    have hcut : (M i - L) * u i ≤ (P - L) * (ε - e) := by
      linarith only [hi, he, hearly i]
    linarith only [mul_le_mul_of_nonneg_left hcut (sq_nonneg (q i))]
  linarith only [hs, mul_le_mul_of_nonneg_left hp (sq_nonneg m),
    mul_le_mul_of_nonneg_right hmargin (sub_nonneg.mpr hdef)]

/-- The endpoint tests for the realizing nested law, for both choices
of the edge just before the critical price. -/
theorem realizing_prefixes {P L m s d e w r a : ℝ}
    (hP : 2 * P = 1 + s) (hd : d ≤ s)
    (he : 0 ≤ e) (hx : 0 ≤ head s e)
    (hcost : (P - L) * e = cost s L d)
    (hprev : P * head s e + m * w = cap (head s e + w))
    (hgap : (m - L) * w ≤ (1 - r) * L * (d + e - w))
    (htail : a * L ≤ (s - d) / 2) :
    P * head s e ≤ cap (head s e) ∧
    P * head s e + L * (d + e) = cap (1 - s + d) ∧
    P * head s e + m * w ≤ cap (head s e + w) ∧
    P * head s e + m * w + r * L * (d + e - w) ≤ cap (1 - s + d) ∧
    cap (1 - s + d) + a * L * (s - d) ≤ cap 1 := by
  have hjoin : P * head s e + L * (d + e) = cap (1 - s + d) := by
    linarith only [hcost, price_identity hP L d e]
  refine ⟨?_, hjoin, hprev.le, ?_, ?_⟩
  · have h : P ≤ 1 - head s e / 2 := by
      unfold head
      linarith only [hP, he]
    unfold cap
    linarith only [mul_le_mul_of_nonneg_right h hx]
  · linarith only [hjoin, hgap]
  · unfold cap
    linarith only [mul_le_mul_of_nonneg_right htail (sub_nonneg.mpr hd)]

def start (β : ℝ) := |β| - β

def gain (A β t : ℝ) := 2 * A * (t - start β) - 2 * β * t - t^2

theorem gain_shift (A β t : ℝ) :
    gain A β t =
      2 * (A - |β|) * (t - start β) - (t - start β)^2 := by
  unfold gain start
  linarith only [sq_abs β]

/-- The fourth-order coefficient, after multiplication by 2A. -/
theorem optimal_gain (A β : ℝ) :
    let z := max (A - |β|) 0
    start β ≤ start β + z ∧ gain A β (start β + z) = z^2 ∧
      ∀ t, start β ≤ t → gain A β t ≤ z^2 := by
  dsimp only
  refine ⟨le_add_of_nonneg_right (le_max_right _ _), ?_, ?_⟩
  · rw [gain_shift]
    rcases le_total (A - |β|) 0 with h | h
    · rw [max_eq_right h]
      ring
    · rw [max_eq_left h]
      ring
  · intro t ht
    rw [gain_shift]
    have hx := sub_nonneg.mpr ht
    have h := mul_le_mul_of_nonneg_right (le_max_left (A - |β|) 0) hx
    linarith only [h, sq_nonneg (max (A - |β|) 0 - (t - start β))]

/-- Reciprocal phase coordinates. -/
def normalized (V : ℝ → ℝ) (x : ℝ) := x^3 * V (1 / x)

def branch (r x : ℝ) := 2 - r * x

/-- The exact value identity at a point outside the transition
intervals implies an affine recursion with cubic scaling. -/
theorem reciprocal {V : ℝ → ℝ} {x y r s v : ℝ}
    (hx : x ≠ 0) (hs : x * s = r * y) (hb : x = branch r y)
    (hrec : V (1 / x) = (1 - s) * (1 / x)^2 / (1 - v) +
      s^3 * V (1 / y)) :
    normalized V x = (2 / (1 - v)) * (x - 1) + r^3 * normalized V y := by
  have ht : x * (1 - s) = 2 * (x - 1) := by
    unfold branch at hb
    linarith only [hs, hb]
  have hi : x^3 * (1 / x)^2 = x := by
    calc
      _ = x * (x * x⁻¹)^2 := by ring
      _ = x := by rw [mul_inv_cancel₀ hx]; ring
  unfold normalized
  rw [hrec]
  calc
    _ = (x^3 * (1 / x)^2) * (1 - s) / (1 - v) +
        (x * s)^3 * V (1 / y) := by ring
    _ = _ := by rw [hi, ht, hs]; ring

/-- Address maps and their induced slope maps. The head of the
list is the outermost branch. -/
def position (rs : List ℝ) (x : ℝ) := rs.foldr branch x

def slope (c : ℝ) (rs : List ℝ) (p : ℝ) :=
  rs.foldr (fun r z => c - r^2 * z) p

def error (W : ℝ → ℝ) (p x y : ℝ) := W y - W x - p * (y - x)

theorem cylinder_error (W : ℝ → ℝ) (I : Set ℝ) (c : ℝ)
    (rs : List ℝ) (p x y : ℝ) (hx : x ∈ I) (hy : y ∈ I)
    (h : ∀ r ∈ rs, ∀ z ∈ I,
      branch r z ∈ I ∧ W (branch r z) = c * (branch r z - 1) + r^3 * W z) :
    position rs x ∈ I ∧ position rs y ∈ I ∧
    error W (slope c rs p) (position rs x) (position rs y) =
      rs.prod ^ 3 * error W p x y := by
  induction rs with
  | nil => simp [hx, hy, position, slope]
  | cons r rs ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun t ht => h t (List.mem_cons_of_mem r ht))
    obtain ⟨x₁, x₂⟩ := h r (by simp) _ h₁
    obtain ⟨y₁, y₂⟩ := h r (by simp) _ h₂
    refine ⟨x₁, y₁, ?_⟩
    change error W (c - r^2 * slope c rs p) (branch r (position rs x))
      (branch r (position rs y)) = (r * rs.prod)^3 * error W p x y
    unfold error at *
    rw [x₂, y₂, mul_pow, mul_assoc, ← h₃]
    unfold branch
    ring

/-- The ratio of a slope gap to a squared spatial gap is unchanged
under common prefixes of any finite length. -/
theorem cylinder_gaps (c : ℝ) (rs : List ℝ) (p q x y : ℝ) :
    |slope c rs p - slope c rs q| = rs.prod^2 * |p - q| ∧
      (position rs x - position rs y)^2 = rs.prod^2 * (x - y)^2 := by
  induction rs with
  | nil => simp [position, slope]
  | cons r rs ih =>
    constructor
    · change |c - r^2 * slope c rs p - (c - r^2 * slope c rs q)| =
        (r * rs.prod)^2 * |p - q|
      rw [show c - r^2 * slope c rs p - (c - r^2 * slope c rs q) =
        -(r^2 * (slope c rs p - slope c rs q)) by ring,
        abs_neg, abs_mul, abs_of_nonneg (sq_nonneg r), ih.1]
      ring
    · change (branch r (position rs x) - branch r (position rs y))^2 =
        (r * rs.prod)^2 * (x - y)^2
      unfold branch
      rw [show 2 - r * position rs x - (2 - r * position rs y) =
        -r * (position rs x - position rs y) by ring, mul_pow, ih.2]
      ring

/-- Separation of the two slope intervals on the first different
branch, with factors r and r*a. -/
theorem first_slope_gap {a c p q r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hsep : r^2 + a^2 < 1) (hp : c * (1-r^2) ≤ p) (hq : q ≤ c) :
    0 < c * r^2 * (1-r^2-a^2) ∧
      c * r^2 * (1-r^2-a^2) ≤ (c - (r*a)^2*q) - (c - r^2*p) := by
  constructor
  · exact mul_pos (mul_pos hc (sq_pos_of_pos hr)) (by linarith only [hsep])
  · linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg r),
      mul_le_mul_of_nonneg_left hq (sq_nonneg (r*a))]

end SeparatedIndicators.Cubic.Transition
