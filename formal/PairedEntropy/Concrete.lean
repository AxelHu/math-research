import PairedEntropy.Prior
import PairedEntropy.Caps
import PairedEntropy.Uniform
import PairedEntropy.Witness

/-! Two independent initial variables give different natural conditioning labels on the two trees. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


/-- The pin depth cost in shell estimates fits the angular entropy margin. -/
theorem shell_factor {A H M r ε η L : ℝ} {u W : ℕ}
    (ha : 0 ≤ A) (hh : 0 ≤ H) (hr : 0 < r) (he : 0 ≤ ε)
    (h₁ : A*H*(1/(1-exp (-r))) ≤ M)
    (h₂ : 2*ε*L ≤ η) (h₃ : (u:ℝ) ≤ L*W) :
    A*(H*exp (2*ε*bits u))*(1/(1-exp (-r))) ≤ M*exp (η*bits W) := by
  have hp : 0 < 1-exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hm : 0 ≤ M := (by positivity : 0 ≤ A*H*(1/(1-exp (-r)))).trans h₁
  have hc : 2*ε*u ≤ η*W := by
    linarith only [mul_le_mul_of_nonneg_left h₃ he,
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) W)]
  rw [←mul_assoc A H,mul_right_comm]
  apply mul_le_mul h₁ (exp_le_exp.mpr ?_) (exp_pos _).le hm
  unfold bits
  linarith only [mul_le_mul_of_nonneg_right hc (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

variable {X Θ I K F G : Type*} [Fintype X] [Fintype Θ] [Fintype I] [Fintype K]
  {l k m : ℕ}
  (T : Tilt (X × Θ) I (duration l m)) (Y : ℕ → ℕ → X × Θ → K)
  (source : X × Θ → F) (V : ℕ → Θ → G) (noise : X × Θ → Prop)
  (ρ : Law X) (κ : Law Θ)

/-- The source-side observation includes the pin and target. X, fixed when
testing pin directions, can carry source and noise. No term in the reverse
prior mentions the target. No bound on either posterior entropy is assumed. -/
structure Concrete (n : ℕ) (d s q η ε A B R M a : ℝ) : Prop where
  law : T.μ = ρ.pair κ
  terminal : ∀ x, T.A (duration l m) x ≤ B
  fanout : Fanout T.cell (duration l m) (exp (d*bits k))
  direction : Angular Y l m (d*bits k)
  source_ref : Refines source (T.cell 0)
  source_root : branching source (T.cell 0) (rootCost m (bits k) d R)
  pin_ref : ∀ i < l, Refines (pinPrior (V i)) (Y i 0)
  pin_root : ∀ i < l, branching (pinPrior (V i)) (Y i 0) R
  observation : Nonempty (Observation T.μ T.E source (T.cell (duration l m))
    l m (bits n) (bits k) s η R a M)
  shells : ∀ i < l, ShellInput ρ κ T.E (V i) (Y i m) (m*k) q η M
  tail : T.μ.mass noise ≤ allowance m (bits k) a M
  counts : ∀ h : 0 < T.delta, Polar T (Plan.reversed l m) Y h noise ε (threshold (bits k) d)
    (productCost d (bits k) A)

variable {n : ℕ} {d s q η ε A B R M a : ℝ}

theorem from_concrete [Fintype F] (h : Concrete (k:=k) T Y source V noise ρ κ n d s q η ε A B R M a)
    (hw : Clock l m (bits n) (bits k)) (he : 0 < a) (ha : a ≤ η/2) (hM : 0 ≤ M) :
    Inputs T Y source (fun i => pinPrior (V i)) noise (bits n) (bits k) d s q η ε A B R M a := by
  have hh := T.nested 0 (duration l m) (Nat.zero_le _) le_rfl
  obtain ⟨W⟩ := h.observation
  refine ⟨h.terminal,h.fanout,h.direction,h.source_ref,h.source_root,h.pin_ref,h.pin_root,
    observed_tail W (h.source_ref.trans hh) hw he ha hM,?_,h.tail,h.counts⟩
  intro i hi
  rw [h.law]
  exact angular_tail (h.shells i hi) (by linarith only [he,ha]) hM

end PairedEntropy
