import PhaseScales.NormRadius
import PhaseScales.SevenTables
import PhaseScales.ConstraintSum

/-!
# Lower bounds for the two seven-site distinguishing orders

The ambient state normalization, order on the two tables, and zero-based
coefficient numbering agree with the paired-readout moment definition.
The conclusions apply to all fourteen permutations at once.
-/

namespace PhaseScales.Seven

open Matrix PhaseDetection PhaseDetection.Refinement

variable {p : ℕ} [Fact p.Prime] {t : ZMod p}
variable {I : Type*} [DecidableEq I] [Fintype I]

private theorem sum_transfer {α β : Type*} (e : α ≃ β) (f : α → ℂ) (g : β → ℂ)
    (he : ∀ x, f x = g (e x)) {a : Fintype α} {b : Fintype β} :
    ∑ x, f x = ∑ x, g x :=
  Fintype.sum_equiv e f g he

theorem moment_eq_kernelSum (ht : t ^ 2 = 2) (π τ : Fin 7 → Equiv.Perm I)
    (ψ : AddChar (ZMod p) ℂ) :
    moment (readout p) (twist t) π τ ψ 1 =
      kernelSum ψ (spec ht (phase I)) (spec ht (constraints π τ)) /
        (Fintype.card (Cubic p) : ℂ) ^ Fintype.card I := by
  classical
  unfold moment kernelSum
  congr 1
  symm
  let e := matchEquiv ht π τ
  let f := fun x : {x : Vars I → ZMod p // spec ht (constraints π τ) *ᵥ x = 0} =>
    ψ (x.val ⬝ᵥ spec ht (phase I) *ᵥ x.val)
  let g := fun z : {z : Tables I (Cubic p) // Match (readout p) π τ z.1 z.2} =>
    ψ (1 * defect (twist t) z.val.1 z.val.2)
  have he : ∀ x, f x = g (e x) := by
    intro x
    unfold f g
    rw [phase_value, one_mul]
    rfl
  exact sum_transfer e f g he

variable {ψ : AddChar (ZMod p) ℂ}

omit [DecidableEq I] in
/-- Equal absolute permutation moments below the prime-size threshold. -/
theorem moment_norm_eq (ht : t ^ 2 = 2) (hF : p ≠ 2) (hψ : ψ.IsPrimitive)
    (π τ : Fin 7 → Equiv.Perm I) (hp : 40 ^ (32 * Fintype.card I) < p) :
    ‖moment (readout p) (twist t) π τ ψ 1‖ =
      ‖moment (readout p) (twist (-t)) π τ ψ 1‖ := by
  classical
  rw [moment_eq_kernelSum ht, moment_eq_kernelSum (neg_root ht), norm_div, norm_div]
  congr 1
  apply kernelSum_norm_eq ht (by rwa [ZMod.ringChar_zmod_n]) hψ _ phase_symm _
    (by decide : 0 < 40) (column_bound π τ)
  rw [vars_card, ← pow_mul, show 16 * Fintype.card I * 2 = 32 * Fintype.card I by omega]
  exact hp

omit [DecidableEq I] in
/-- Equal complex permutation moments below the short-norm threshold.
There is no separate prime-size hypothesis here. -/
theorem moment_eq (ht : t ^ 2 = 2) (hF : p ≠ 2) (hψ : ψ.IsPrimitive)
    (π τ : Fin 7 → Equiv.Perm I) (hb : NormBox p (40 ^ (16 * Fintype.card I))) :
    moment (readout p) (twist t) π τ ψ 1 = moment (readout p) (twist (-t)) π τ ψ 1 := by
  classical
  rw [moment_eq_kernelSum ht, moment_eq_kernelSum (neg_root ht)]
  congr 1
  apply kernelSum_eq ht (by rwa [ZMod.ringChar_zmod_n]) hψ _ phase_symm _
    (by decide : 0 < 40) (column_bound π τ)
  rwa [vars_card]

omit [DecidableEq I] in
theorem prime_bound_of_norm_ne (ht : t ^ 2 = 2) (hF : p ≠ 2) (hψ : ψ.IsPrimitive)
    (π τ : Fin 7 → Equiv.Perm I)
    (hd : ‖moment (readout p) (twist t) π τ ψ 1‖ ≠
      ‖moment (readout p) (twist (-t)) π τ ψ 1‖) :
    p ≤ 40 ^ (32 * Fintype.card I) :=
  le_of_not_gt (fun hp => hd (moment_norm_eq ht hF hψ π τ hp))

omit [DecidableEq I] in
theorem norm_witness_of_moment_ne (ht : t ^ 2 = 2) (hF : p ≠ 2) (hψ : ψ.IsPrimitive)
    (π τ : Fin 7 → Equiv.Perm I)
    (hd : moment (readout p) (twist t) π τ ψ 1 ≠ moment (readout p) (twist (-t)) π τ ψ 1) :
    ∃ a b : ℤ, a.natAbs ≤ 40 ^ (16 * Fintype.card I) ∧
      b.natAbs ≤ 40 ^ (16 * Fintype.card I) ∧
      quadraticChar (ZMod p) (↑(a ^ 2 - 2 * b ^ 2 : ℤ)) = -1 := by
  by_contra! h
  exact hd (moment_eq ht hF hψ π τ h)

omit [DecidableEq I] in
/-- Form using the least radius in the paper. -/
theorem moment_eq_of_lt_radius (ht : t ^ 2 = 2) (hF : p ≠ 2) (hψ : ψ.IsPrimitive)
    (π τ : Fin 7 → Equiv.Perm I) (hb : 40 ^ (16 * Fintype.card I) < normRadius p) :
    moment (readout p) (twist t) π τ ψ 1 = moment (readout p) (twist (-t)) π τ ψ 1 :=
  moment_eq ht hF hψ π τ ((normBox_iff_lt_radius ht hF).mpr hb)

omit [DecidableEq I] in
theorem radius_bound_of_moment_ne (ht : t ^ 2 = 2) (hF : p ≠ 2) (hψ : ψ.IsPrimitive)
    (π τ : Fin 7 → Equiv.Perm I)
    (hd : moment (readout p) (twist t) π τ ψ 1 ≠ moment (readout p) (twist (-t)) π τ ψ 1) :
    normRadius p ≤ 40 ^ (16 * Fintype.card I) :=
  le_of_not_gt (fun hb => hd (moment_eq_of_lt_radius ht hF hψ π τ hb))

end PhaseScales.Seven
