import BoundedRemainder.Information

/-!
The full words can lose information at shared prime factors. The
residues modulo the coprime part remain permutations given the carry.
This yields a finite quantitative estimate for the mismatch event.
-/

noncomputable section

namespace BoundedRemainder

open Finset

theorem carry_iff {M a x y x' y' z : ℕ} (hc : Nat.Coprime M a)
    (hx : x' ≡ a*x + z [MOD M]) (hy : y' ≡ a*y + z [MOD M]) :
    x ≡ y [MOD M] ↔ x' ≡ y' [MOD M] := by
  constructor
  · intro h
    exact hx.trans (((h.mul_left a).add_right z).trans hy.symm)
  · intro h
    have hh := hx.symm.trans (h.trans hy)
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl z) hh).cancel_left_of_coprime hc

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}

theorem projected_joint {R R' Z : Ω → ℕ} {M a : ℕ} (hc : Nat.Coprime M a)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD M]) (w : Ω → ℝ) :
    entropy s w (join ((fun r => r % M) ∘ R) Z) =
      entropy s w (join ((fun r => r % M) ∘ R') Z) := by
  apply entropy_congr
  intro x hx y hy
  simp only [join, Function.comp_apply, Prod.mk.injEq]
  by_cases he : Z x = Z y
  · have hh := h x hx
    rw [he] at hh
    exact and_congr (carry_iff hc hh (h y hy)) Iff.rfl
  · simp [he]

theorem lift_bound (hw : ∀ x ∈ s, 0 < w x) (R : Ω → ℕ)
    {M L : ℕ} (hm : 0 < M) (hl : 0 < L) (hr : ∀ x ∈ s, R x < M * L) :
    entropy s w R ≤ entropy s w ((fun r => r % M) ∘ R) + mass s w * Real.log L := by
  refine refine_upper hw _ _ (fun x => R x / M) hl ?_ ?_
  · intro x hx
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [mul_comm]
    exact hr x hx
  · intro x _ y _ he hq
    exact (Nat.ext_div_modEq_iff M (R x) (R y)).mpr ⟨hq, he⟩

/-- Only one information term is necessary. We can discard the
nonnegative conditional information of the second residue. -/
theorem transport (hw : ∀ x ∈ s, 0 < w x) (R R' Z : Ω → ℕ)
    {M L a : ℕ} (hm : 0 < M) (hl : 0 < L) (hc : Nat.Coprime M a)
    (hr : ∀ x ∈ s, R x < M * L)
    (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD M]) (V : Ω → Bool) :
    let t := cell s V true
    entropy t w R ≤ entropy t w R' + mass t w * Real.log L +
      info s w R Z + mass s w * Real.log 2 := by
  let t := cell s V true
  let π (r : ℕ) := r % M
  have hs : t ⊆ s := cell_sub s V true
  have ht : ∀ x ∈ t, 0 < w x := fun x hx => hw x (hs hx)
  have hr₀ := lift_bound ht R hm hl (fun x hx => hr x (hs hx))
  have h₁ : info t w (π ∘ R) Z ≤ info s w R Z + mass s w * Real.log 2 :=
    (info_event hw (π ∘ R) Z V).trans (add_le_add_left (info_projection hw R Z π) _)
  have h₂ := info_nonneg ht (π ∘ R') Z
  have h₃ : entropy t w (π ∘ R') ≤ entropy t w R' :=
    entropy_mono ht fun _ _ _ _ e => congrArg π e
  have h₄ : entropy t w (join (π ∘ R) Z) = entropy t w (join (π ∘ R') Z) :=
    projected_joint hc (fun x hx => h x (hs hx)) w
  change entropy t w R ≤ entropy t w R' + mass t w * Real.log L +
      info s w R Z + mass s w * Real.log 2
  change entropy t w R ≤ entropy t w (π ∘ R) + mass t w * Real.log L at hr₀
  unfold info at h₁ h₂ ⊢
  linarith

/-- Finite version of the mismatch bound on V. The two errors are the
old word's distance from maximal entropy and the new word's entropy. -/
theorem mismatch (hw : ∀ x ∈ s, 0 < w x) (R R' Z : Ω → ℕ)
    {p₀ p₁ q m j : ℕ} (h₀ : 1 < p₀) (h₁ : 0 < p₁) (hc : Nat.Coprime p₀ q)
    (hr : ∀ x ∈ s, R x < (p₀*p₁)^m)
    (h : ∀ x ∈ s, R' x ≡ q^j*R x + Z x [MOD (p₀*p₁)^m])
    (V : Ω → Bool) {old new : ℝ}
    (hmax : mass (cell s V true) w * Real.log (((p₀*p₁)^m : ℕ):ℝ) - old ≤
      entropy (cell s V true) w R)
    (hmin : entropy (cell s V true) w R' ≤ new) :
    mass (cell s V true) w * (m * Real.log p₀) ≤
      old + new + info s w R Z + mass s w * Real.log 2 := by
  have hp : 0 < p₀^m := pow_pos (Nat.zero_lt_of_lt h₀) _
  have hq : 0 < p₁^m := pow_pos h₁ _
  have hdiv : p₀^m ∣ (p₀*p₁)^m := by rw [mul_pow]; exact dvd_mul_right _ _
  have htr := transport hw R R' Z hp hq (hc.pow m j)
    (by simpa only [mul_pow] using hr) (fun x hx => (h x hx).of_dvd hdiv) V
  rw [mul_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne')
    (by exact_mod_cast hq.ne'), Nat.cast_pow p₀, Real.log_pow] at hmax
  linarith

end BoundedRemainder
