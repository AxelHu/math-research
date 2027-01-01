import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The negative root and the two possible overshoots -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace RareSteps


structure Root (ε z : ℝ) : Prop where
  small : 0 < ε
  upper : ε < 1
  neg : z < 0
  inside : -1 < z
  quadratic : (1-ε)*(z+1)^2 + ε*z = 0

variable {ε z : ℝ}

def step (ε : ℝ) (f : ℤ → ℝ) (j : ℤ) :=
  (1-ε)/2 * (f (j-2) + f (j+2)) + ε/2 * (f (j-1)+f (j+1))

/-- Probability of exiting at -1 by the indicated time, given the initial site. -/
def exitOne (ε : ℝ) : ℕ → ℤ → ℝ
  | 0, j => if j = -1 then 1 else 0
  | n+1, j => if j < 0 then (if j = -1 then 1 else 0)
                        else step ε (exitOne ε n) j

def survives (ε : ℝ) : ℕ → ℤ → ℝ
  | 0, j => if j < 0 then 0 else 1
  | n+1, j => if j < 0 then 0 else step ε (survives ε n) j

def potential (z : ℝ) (j : ℤ) := (1-z^(j+2).toNat)/(1-z)

theorem characteristic (r : Root ε z) :
    (1-ε)/2 * (1+z^4) + ε/2*(z+z^3) = z^2 := by
  linarith only [congrArg (fun x : ℝ ↦ x * ((z-1)^2/2)) r.quadratic]

theorem harmonic (r : Root ε z) {j : ℤ} (hj : 0 ≤ j) :
    step ε (potential z) j = potential z j := by
  have hd : 1-z ≠ 0 := ne_of_gt (by linarith [r.neg])
  simp only [step,potential]
  rw [show (j-2+2).toNat = j.toNat by omega,
      show (j+2+2).toNat = j.toNat+4 by omega,
      show (j-1+2).toNat = j.toNat+1 by omega,
      show (j+1+2).toNat = j.toNat+3 by omega,
      show (j+2).toNat = j.toNat+2 by omega]
  simp only [pow_add,pow_one]
  have he := congrArg (fun x : ℝ ↦ z^j.toNat*x) (characteristic r)
  field_simp
  linarith only [he]

lemma boundary (z : ℝ) (hz : z < 0) {j : ℤ} (hl : -2 ≤ j) (hu : j < 0) :
    potential z j = if j = -1 then 1 else 0 := by
  have hh : 1-z ≠ 0 := by linarith
  have hp : j = -1 ∨ j = -2 := by omega
  rcases hp with rfl|rfl <;> norm_num [potential,hh]

lemma potential_size (r : Root ε z) (j : ℤ) :
    0 ≤ potential z j ∧ potential z j ≤ 2 := by
  have hd : 0 < 1-z := by linarith only [r.neg]
  have hs : |z| ≤ 1 := abs_le.mpr ⟨r.inside.le,by linarith only [r.neg]⟩
  have hv : |z^(j+2).toNat| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs
  unfold potential
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith only [abs_le.mp hv,r.neg]

/-- No optional stopping hypotheses are needed for this finite-horizon formula. -/
theorem squeeze_exit (r : Root ε z) (n : ℕ) (j : ℤ) (hj : -2 ≤ j) :
    0 ≤ potential z j - exitOne ε n j ∧
      potential z j - exitOne ε n j ≤ 2*survives ε n j := by
  have hc : 0 ≤ (1-ε)/2 := by linarith only [r.upper]
  have he : 0 ≤ ε/2 := by linarith only [r.small]
  induction n generalizing j with
  | zero =>
    rcases lt_or_ge j 0 with h|h
    · simp [boundary _ r.neg hj h,exitOne,survives,h]
    simpa [exitOne,survives,not_lt.mpr h,show j ≠ -1 by omega] using potential_size r j
  | succ n ih =>
    rcases lt_or_ge j 0 with h|h
    · simp [boundary _ r.neg hj h,exitOne,survives,h]
    rw [← harmonic r h,exitOne,survives,if_neg (not_lt.mpr h),if_neg (not_lt.mpr h)]
    have hp (k : ℤ) (hk : -2 ≤ k) (a : ℝ) (ha : 0 ≤ a) :=
      And.intro (mul_nonneg ha (ih k hk).1) (mul_le_mul_of_nonneg_left (ih k hk).2 ha)
    simp only [step]
    constructor <;> linarith only [hp (j-2) (by omega) _ hc,hp (j+2) (by omega) _ hc,
      hp (j-1) (by omega) _ he,hp (j+1) (by omega) _ he]

lemma potential_zero (r : Root ε z) : potential z 0 = 1+z := by
  have hd : 1-z ≠ 0 := by linarith only [r.neg]
  rw [potential,show ((0:ℤ)+2).toNat = 2 by decide,div_eq_iff hd]
  ring

theorem rare_exit (r : Root ε z) (n : ℕ) :
    exitOne ε n 0 ≤ 1+z ∧ (1+z)^2 = ε * |z| / (1-ε) := by
  have he := (squeeze_exit r n 0 (by decide)).1
  rw [potential_zero r] at he
  refine ⟨sub_nonneg.mp he,?_⟩
  rw [abs_of_neg r.neg,eq_div_iff (by linarith only [r.upper])]
  linarith only [r.quadratic]

theorem exit_limit (r : Root ε z)
    (hs : Tendsto (fun n ↦ survives ε n 0) atTop (𝓝 0)) :
    Tendsto (fun n ↦ exitOne ε n 0) atTop (𝓝 (1+z)) := by
  have limit := (hs.const_mul 2)
  rw [mul_zero] at limit
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limit
    (fun n ↦ (squeeze_exit r n 0 (by decide)).1) (fun n ↦ (squeeze_exit r n 0 (by decide)).2)
  rw [potential_zero r] at h
  simpa only [sub_sub_cancel,sub_zero] using h.const_sub (1+z)

end RareSteps
end
