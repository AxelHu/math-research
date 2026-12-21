import JointImages.Digits.Schedule

/-!
# A slowly increasing diagonal

No monotonicity of the individual thresholds is assumed. The diagonal
grows monotonically and works for all but finitely many stages.
-/

open Filter
noncomputable section
namespace JointImages.Digits

theorem slow_diagonal {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ m : ℕ → ℕ, Monotone m ∧ Tendsto m atTop atTop ∧ ∀ᶠ n in atTop, P (m n) n := by
  have q (k : ℕ) := eventually_atTop.mp (h k)
  choose d hd using q
  let m := fun n => Nat.findGreatest (fun k => d k ≤ n) n
  have hm : Monotone m := fun _ _ hnm =>
    Nat.findGreatest_mono (fun _ hk => hk.trans hnm) hnm
  refine ⟨m, hm, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (d k)] with n hkn hdn
    exact Nat.le_findGreatest hkn hdn
  · filter_upwards [eventually_ge_atTop (d 0)] with n hn
    exact hd (m n) n (Nat.findGreatest_spec (P := fun k => d k ≤ n) (Nat.zero_le n) hn)

def precision (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

theorem precision_bounds (k : ℕ) : 0 < precision k ∧ precision k < 1 := by
  unfold precision
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) k)])

theorem precision_antitone : Antitone precision := by
  intro k l h
  unfold precision
  gcongr

theorem precision_limit : Tendsto precision atTop (nhds 0) := by
  have h : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have q := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h
  convert q using 1
  ext k
  simp [precision, add_assoc, one_add_one_eq_two]

theorem absorb_constant (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K ≤ (2 : ℝ) ^ (ε * n) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε)
  filter_upwards [h.eventually (eventually_ge_atTop K)] with n hn
  rwa [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

end JointImages.Digits
