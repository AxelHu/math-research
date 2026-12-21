import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The pair constraint and transfer at fixed first variation

The distinguished tail entries are x and y. The sequence u lists all remaining
atoms. The difference between one and the total sum is diffuse. We use the
Newton formula for the normalized triple-to-pair ratio as the definition of p.
-/

noncomputable section
namespace SharpRemainder.MomentTransfer

def moment (x y : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  x ^ k + y ^ k + ∑' n, u n ^ k

def ratio (x y : ℝ) (u : ℕ → ℝ) : ℝ :=
  (1 - 3 * moment x y u 2 + 2 * moment x y u 3) /
    (3 * (1 - moment x y u 2))

def cost (p x : ℝ) : ℝ := x ^ 2 * (3 * (1 - p) / 2 - x)

private theorem tail_bound {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    {t : ℝ} (ht : (∑' i, u i) ≤ t) (k : ℕ) :
    (∑' i, u i ^ (k + 1)) ≤ t ^ (k + 1) := by
  have hpos : 0 ≤ t := (tsum_nonneg hu).trans ht
  have hdom (i : ℕ) : u i ^ (k + 1) ≤ t ^ k * u i := by
    rw [pow_succ]
    have hle : u i ≤ t := (hs.le_tsum i (fun j _ => hu j)).trans ht
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu i) hle k) (hu i)
  have hf := hs.mul_left (t ^ k)
  have hg := Summable.of_nonneg_of_le (fun i => pow_nonneg (hu i) (k + 1)) hdom hf
  calc
    _ ≤ ∑' i, t ^ k * u i := hg.tsum_le_tsum hdom hf
    _ = t ^ k * ∑' i, u i := hs.tsum_mul_left _
    _ ≤ t ^ k * t := mul_le_mul_of_nonneg_left ht (pow_nonneg hpos _)
    _ = t ^ (k + 1) := (pow_succ _ _).symm

/-- Every positive pair has a strict gap, even with a countably infinite tail. -/
theorem pair_gap {x y : ℝ} {u : ℕ → ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    (hm : x + y + (∑' i, u i) ≤ 1) (hp : 0 < ratio x y u) :
    x + y < 1 - ratio x y u := by
  let t := 1 - (x + y)
  let a := ∑' i, u i ^ 2
  let b := ∑' i, u i ^ 3
  have ht : (∑' i, u i) ≤ t := by unfold t; linarith
  have ht0 : 0 ≤ t := (tsum_nonneg hu).trans ht
  have ha : a ≤ t ^ 2 := tail_bound hu hs ht 1
  have hb : b ≤ t ^ 3 := tail_bound hu hs ht 2
  have ha0 : 0 ≤ a := tsum_nonneg (fun i => sq_nonneg (u i))
  have hxy := add_pos hx hy
  have hd : 0 < 3 * (1 - moment x y u 2) := by
    change 0 < 3 * (1 - (x ^ 2 + y ^ 2 + a))
    have htt := mul_nonneg hxy.le ht0
    unfold t at htt ha
    nlinarith [mul_pos hx hy]
  have hgap :
      t * (3 * (1 - moment x y u 2)) - (1 - 3 * moment x y u 2 + 2 * moment x y u 3)
        = 3 * (x + y) * (t ^ 2 + a) + 2 * (t ^ 3 - b) := by
    unfold moment t a b
    ring
  have h₀ : 0 ≤ 2 * (t ^ 3 - b) := by linarith
  have hp' : 0 < 1 - 3 * moment x y u 2 + 2 * moment x y u 3 := by
    have hi := (lt_div_iff₀ hd).mp hp
    simpa only [zero_mul] using hi
  have ht' : 0 < t := by
    have hfirst : 0 ≤ 3 * (x + y) * (t ^ 2 + a) := by positivity
    apply lt_of_le_of_ne ht0
    intro heq
    have htzero : t * (3 * (1 - moment x y u 2)) = 0 := by rw [← heq, zero_mul]
    linarith
  have hlt : ratio x y u < t := by
    apply (div_lt_iff₀ hd).mpr
    have : 0 < 3 * (x + y) * (t ^ 2 + a) := by positivity
    linarith
  unfold t at hlt
  linarith

theorem cost_mono {p a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 - p) :
    cost p a ≤ cost p b := by
  have hi : cost p b - cost p a =
      (b - a) * (3 * (1 - p - b) * (b + a) + (b - a) * (b + 2 * a)) / 2 := by
    unfold cost
    ring
  apply sub_nonneg.mp
  rw [hi]
  have h₁ := sub_nonneg.mpr hb
  have h₂ := sub_nonneg.mpr hab
  have h₃ : 0 ≤ b := ha.trans hab
  positivity

/-- Moving a positive amount of cost from the smaller atom to the larger
strictly decreases their combined mass. The other atoms are held fixed.
The upper bound on w selects the increasing branch of the cubic. -/
theorem transfer_mass_lt {x y v w : ℝ} {u : ℕ → ℝ}
    (hxy : x ≤ y) (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    (hm : x + y + (∑' i, u i) ≤ 1) (hp : 0 < ratio x y u)
    (hv : 0 ≤ v) (hvx : v < x) (hw : w ≤ 1 - ratio x y u)
    (hkeep : cost (ratio x y u) v + cost (ratio x y u) w =
      cost (ratio x y u) x + cost (ratio x y u) y) :
    v + w < x + y := by
  let p := ratio x y u
  have hx := hv.trans_lt hvx
  have hgap : 0 < 1 - p - (x + y) :=
    sub_pos.mpr (pair_gap hx (hx.trans_le hxy) hu hs hm hp)
  have hd : 0 < x - v := sub_pos.mpr hvx
  have he : 0 < y - v := sub_pos.mpr (hvx.trans_le hxy)
  have hi : cost p v + cost p (x + y - v) - (cost p x + cost p y) =
      3 * (x - v) * (y - v) * (1 - p - (x + y)) := by
    unfold cost
    ring
  by_contra! hbad
  have hle : cost p (x + y - v) ≤ cost p w :=
    cost_mono (by linarith) (by linarith) hw
  have hpos : 0 < 3 * (x - v) * (y - v) * (1 - p - (x + y)) := by positivity
  change cost p v + cost p w = cost p x + cost p y at hkeep
  linarith

end SharpRemainder.MomentTransfer
