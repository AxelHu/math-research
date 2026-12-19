import QuadraticRank.Incidence

/-! Comparison of the two candidate codimensions. -/
noncomputable section
namespace QuadraticRank.Count

def M (n : ℝ) : ℝ := n * (n + 1) / 2

def rows (b v k u : ℝ) : ℝ :=
  (k-u) * (M (b+v) - M b - u)

def inputs (b v k u : ℝ) : ℝ :=
  k * (M (b+v) - M (b+u)) - u * (v-u)

theorem comparison (b v k u : ℝ) :
    2 * (inputs b v k u - rows b v k u) =
      u * (v*(v-u) - (k-v)*(2*b+u-1)) := by
  unfold rows inputs M
  ring

theorem square {n : ℝ} (hn : 2 ≤ n) (b : ℝ) :
    rows b n n (n-1) = M (n-1) + b*n + 1 ∧
    rows b n n (n-1) < inputs b n n (n-1) := by
  constructor
  · unfold rows M
    ring
  · have h := comparison b n n (n-1)
    linarith only [h,mul_pos (show 0 < n-1 by linarith) (show 0 < n by linarith)]

theorem step {b v k u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hv : u+1 ≤ v) (hk : u+1 ≤ k) :
    rows b v k (u+1) < rows b v k u ∧ inputs b v k (u+1) < inputs b v k u := by
  have hv' : 1 ≤ v := by linarith
  have hk' : 1 ≤ k := by linarith
  constructor
  · unfold rows M
    linarith only [hk,hv, hv',mul_nonneg hb (show 0 ≤ v by linarith),
      mul_nonneg (show 0 ≤ v by linarith) (sub_nonneg.mpr hv')]
  · unfold inputs M
    linarith only [hv,hk,hk',mul_nonneg (show 0 ≤ k by linarith) hb,
      mul_nonneg (show 0 ≤ k by linarith) hu]

theorem difference (b u w c : ℝ) :
    inputs b (u+w) (u+c) u - rows b (u+w) (u+c) u =
    u*(w*(u+b-1) + M w) - c*(b*u + M (u-1)) := by
  unfold rows inputs M
  ring

/-- The two normalizations use different values of n and j but the
unused parameter count d has the same two expressions. -/
theorem chart (b l ε : ℝ) (h : ε = 0 ∨ b = 0 ∧ ε = 1) :
    l*(l+b+ε-1) - M (l-1) = (l+ε)*b + M (l+ε-1) := by
  rcases h with rfl | ⟨rfl,rfl⟩ <;> unfold M <;> ring

end QuadraticRank.Count
