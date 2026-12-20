import DependentRotations.Dyadic

/-!
Pad a partition by its last point and then iterate two projection
families. No relation between the two families is assumed.
-/

noncomputable section
namespace DependentRotations
open Finset

def variationFactor (N : ℕ) : ℝ := (Nat.clog 2 N : ℝ) + 2

theorem variationFactor_nonneg (N : ℕ) : 0 ≤ variationFactor N := by
  unfold variationFactor
  positivity

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ} {x : ℕ → E} {B B' : ℝ}

theorem VariationLE.mono (hx : VariationLE N x B) (h : B ≤ B') :
    VariationLE N x B' := fun m t h0 ht hN => (hx m t h0 ht hN).trans h

theorem VariationLE.adjacent (hx : VariationLE N x B) :
    ∑ i ∈ range N, ‖x (i+1) - x i‖ ^ 2 ≤ B := by
  have h := hx N id rfl monotone_id le_rfl
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h

theorem variationLE_const (N : ℕ) (v : E) : VariationLE N (fun _ => v) (‖v‖^2) := by
  intro m t _ _ _
  simp [energy]

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]
variable {P Q : ℕ → E →L[𝕜] E}

theorem Chain.variation_depth (hp : Chain N P) (hx : VariationLE N x B)
    {d : ℕ} (hd : N ≤ 2^d) :
    VariationLE N (fun i => P i (x i)) (((d:ℝ)+2)^2 * B) := by
  rw [variationLE_iff]
  intro m t hz ht hN
  have hm : m ≤ 2^d := (ht.id_le m).trans (hN.le.trans hd)
  let u : ℕ → ℕ := fun i => t (min i m)
  have hu : Monotone u := ht.monotone.comp (monotone_id.min monotone_const)
  have hu0 : u 0 = 0 := by simpa [u] using hz
  have huN : u (2^d) ≤ N := by simpa [u, min_eq_right hm] using hN.le
  let y : ℕ → E := fun i => P i (x i)
  have hagree : energy (y ∘ t) m = energy (y ∘ u) m := by
    refine energy_agree ?_
    intro j hj
    simp [u, min_eq_left hj]
  exact hagree.le.trans ((energy_mono _ hm).trans (hp.dyadic hx d u hu0 hu huN))

theorem Chain.variation (hp : Chain N P) (hx : VariationLE N x B) :
    VariationLE N (fun i => P i (x i)) (variationFactor N ^ 2 * B) :=
  hp.variation_depth hx (Nat.le_pow_clog (by decide : 1 < 2) N)

theorem Chain.variation_with (hp : Chain N P) (hx : VariationLE N x B)
    {D : ℝ} (hD : variationFactor N ≤ D) :
    VariationLE N (fun i => P i (x i)) (D ^ 2 * B) :=
  (hp.variation hx).mono
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (variationFactor_nonneg N) hD _) hx.nonneg)

theorem Chain.alternating (hp : Chain N P) (hq : Chain N Q) (hx : VariationLE N x B)
    {D : ℝ} (hD : variationFactor N ≤ D) (k : ℕ) :
    VariationLE N (fun i => ((P i * Q i)^k) (x i)) (D^(4*k) * B) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := hp.variation_with (hq.variation_with ih hD) hD
    rw [show D^2 * (D^2 * (D^(4*k) * B)) = D^(4*(k+1)) * B by
      rw [Nat.mul_succ, pow_add]; ring] at h
    simpa only [pow_succ' (P _ * Q _), ContinuousLinearMap.mul_apply] using h

theorem Chain.adjacent_pow (hp : Chain N P) (hq : Chain N Q)
    {D : ℝ} (hD : variationFactor N ≤ D) (k : ℕ) (v : E) :
    ∑ i ∈ range N, ‖((P (i+1) * Q (i+1))^k) v - ((P i * Q i)^k) v‖ ^ 2
      ≤ D^(4*k) * ‖v‖^2 :=
  (hp.alternating hq (variationLE_const N v) hD k).adjacent

theorem manuscript_factor (N : ℕ) :
    variationFactor N ≤ 3 + (Nat.clog 2 (N+1) : ℝ) := by
  have h : (Nat.clog 2 N : ℝ) ≤ Nat.clog 2 (N+1) := by
    exact_mod_cast Nat.clog_mono_right 2 (Nat.le_succ N)
  unfold variationFactor
  linarith

end DependentRotations
