import TrigonometricGaps.MellinSplit
import TrigonometricGaps.Band

/-!
The sine factor for a simple pole produces two allowed frequencies.
An integral shift of the exponent only multiplies the pair by the
corresponding power of the root. This also handles the integer nodes
without evaluating any improper integral separately there.
-/

noncomputable section
open Set Real
open TrigonometricGaps.Exchange

namespace TrigonometricGaps.Mellin

def sign (B : Finset ℝ) : ℝ := -((-1 : ℝ) ^ B.card)

def pair (s w : ℝ) : ℂ :=
  π * Complex.I * root (π - s) * (root ((s - 2*π)*w) - root (s*w))

def seed (B : Finset ℝ) (t : ℝ) : ℂ :=
  ∑ s ∈ B, coeff B s * pair s (t + half B)

variable {B : Finset ℝ} {s t v : ℝ}

theorem sign_abs (B : Finset ℝ) : |sign B| = 1 := by
  simp [sign]

theorem mask (B : Finset ℝ) (t : ℝ) :
    1 + sign B * cos (2*π*t) = 2 * sin (π*(t + half B)) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (π*(t + half B))
  rw [show 2 * (π*(t + half B)) = B.card * π + 2*π*t by unfold half; ring,
    Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi] at h
  unfold sign
  linarith

theorem pair_nat_add (s : ℝ) (k : ℕ) (v : ℝ) :
    pair s (k + v) = root s ^ k * pair s v := by
  unfold pair
  rw [mul_add (s-2*π), mul_add s, mul_comm _ (k : ℝ), mul_comm s (k : ℝ),
    root_add, root_add, root_nat, root_nat, root_shift]
  ring

@[simp] theorem pair_nat (s : ℝ) (k : ℕ) : pair s k = 0 := by
  simpa [pair, root] using pair_nat_add s k 0

private theorem sine_identity (v : ℝ) :
    ((sin (π*v) : ℝ) : ℂ) =
      (root (-(π*v)) - root (π*v)) * Complex.I / 2 := by
  simp only [Complex.ofReal_sin, Complex.sin, root, Complex.ofReal_neg]

private theorem pair_identity (s v : ℝ) :
    pair s v = 2 * (sin (π*v) : ℂ) * π * root ((v-1)*(s-π)) := by
  rw [sine_identity, pair,
    show (s - 2*π)*v = -(π*v) + v*(s-π) by ring,
    show s*v = π*v + v*(s-π) by ring,
    show (v-1)*(s-π) = (π-s) + v*(s-π) by ring,
    root_add (-(π*v)), root_add (π*v), root_add (π-s)]
  ring

theorem pair_formula (s : ℝ) (hv : 0 < v) (hv' : v < 1) :
    pair s v = ((2 * sin (π*v) ^ 2 : ℝ) : ℂ) *
      (((π / sin (π*v) : ℝ) : ℂ) * root ((v-1)*(s-π))) := by
  have h : (sin (π*v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by simpa using mul_lt_mul_of_pos_left hv' pi_pos)).ne'
  rw [pair_identity]
  push_cast
  field_simp

theorem mask_nat_add (k : ℕ) (v : ℝ) :
    sin (π*(k+v)) ^ 2 = sin (π*v) ^ 2 := by
  rw [mul_add, mul_comm π (k : ℝ), Real.sin_add, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi, zero_mul, zero_add, mul_pow, ← pow_mul, mul_comm k,
    pow_mul]
  simp

private theorem root_wave (s t : ℝ) : root (s*t) = wave s t := by
  unfold root wave pole
  rw [Complex.ofReal_mul, mul_right_comm]

theorem Symmetric.band (hB : Symmetric B) : Band B (seed B) := by
  apply Band.sum B (fun s t => coeff B s * pair s (t+half B))
  intro s hs
  have hp : |s| ∈ B := by rwa [abs_of_pos (hB.bounds _ hs).1]
  have hm : |s-2*π| ∈ B := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hB.bounds _ hs).2)]
    exact hB.flip _ hs
  let c := coeff B s * (π * Complex.I * root (π-s))
  have he : (fun t => coeff B s * pair s (t+half B)) =
      fun t => c * root ((s-2*π)*half B) * wave (s-2*π) t +
        (-c * root (s*half B)) * wave s t := by
    funext t
    rw [pair, mul_add (s-2*π), mul_add s, root_add, root_add,
      root_wave (s-2*π) t, root_wave s t]
    unfold c
    ring
  rw [he]
  exact Band.add (.term _ _ hm) (.term _ _ hp)

end TrigonometricGaps.Mellin
