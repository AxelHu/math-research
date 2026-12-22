import EntropySubgroups.Spectrum.Boundary
import EntropySubgroups.Spectrum.Frequencies
import EntropySubgroups.Spectrum.Span

/-!
# Near-zero characters for a finite set of small doubling

The subgroup is the common kernel of a large family of near-zero
characters. Only a small subfamily is needed to test membership on the
difference set. Its common kernel on the ambient group may be larger.
-/

noncomputable section

open Finset Real
open scoped Pointwise

namespace EntropySubgroups.Spectrum

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A polynomial number of circle coordinates, each small on A-A, separates
points of A modulo a subgroup whose logarithmic size has linear cost in L.
The subgroup uses the entire narrow spectrum, before basis selection. -/
theorem near_zero_characters (A : Finset G) (hA : A.Nonempty) {R L : ℝ}
    (hR : ((A - A).card : ℝ) ≤ R * A.card) (hL : 1 ≤ L) :
    ∃ (V : AddSubgroup G) (r : ℕ) (χ : Fin r → G →+ AddCircle (1 : ℝ)),
      (r : ℝ) ≤ R^5 ∧
      log (Nat.card V) ≤ log A.card + 64 * R^6 * L ∧
      (∀ i d, d ∈ A - A → ‖χ i d‖ ≤ exp (-L)) ∧
      ∀ a ∈ A, ∀ c ∈ A, (∀ i, χ i a = χ i c) → a - c ∈ V := by
  have hr := one_le_doubling hA hR
  have hr' : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨X, hX, hx, hc⟩ := exists_carries A hA hR
  obtain ⟨B, hB, hlog, hboundary⟩ := exists_small_boundary A hA hR hL hx hc
  have hexp : exp (-2*L) = exp (-L)^2 := by rw [sq, ← exp_add]; ring_nf
  rw [hexp] at hboundary
  obtain ⟨Γ, hsmall, hcount⟩ := many_small_characters A B hA hB hr'
    (exp_pos (-L)) hR hboundary
  let V : AddSubgroup G := ⨅ ψ : ↥Γ, (circleChar ψ.val).ker
  have hsize : (Nat.card V : ℝ) ≤ 2 * B.card := by
    have hΓ : (0 : ℝ) < Γ.card := by
      have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
      exact pos_of_mul_pos_right
        (pos_of_mul_pos_left (hg.trans_le hcount) (by positivity)) (by norm_num)
    have hv : (Γ.card : ℝ) * Nat.card V ≤ Fintype.card G := by
      apply annihilator_bound
      intro ψ hψ v hv
      have hker := AddSubgroup.mem_iInf.mp hv (⟨ψ, hψ⟩ : ↥Γ)
      exact circleChar_eq_zero ψ (AddMonoidHom.mem_ker.mp hker)
    apply le_of_mul_le_mul_left _ hΓ
    exact (hv.trans hcount).trans_eq (by ring)
  have ht (ψ) (hψ : ψ ∈ Γ) (d) (hd : d ∈ A - A) :
      4 * |turn ψ d| ≤ exp (-L) := (turn_chord_bound ψ d).trans (hsmall ψ hψ d hd)
  have he : exp (-L) ≤ 1/2 := by
    have h2 : 2 ≤ exp L := by linarith only [hL, add_one_le_exp L]
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hs (ψ) (hψ : ψ ∈ Γ) (d) (hd : d ∈ A - A) :
      |turn ψ d| ≤ 1/8 := by linarith only [ht ψ hψ d hd, he]
  obtain ⟨r, ι, hcard, hsep⟩ := separating_indices hX hc hs
  refine ⟨V, r, fun i => circleChar (ι i).val, le_trans (by exact_mod_cast hcard) hx,
    ?_, ?_, ?_⟩
  · have hp : (0 : ℝ) < Nat.card V := by exact_mod_cast (Nat.card_pos (α := V))
    have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    have h := log_le_log hp hsize
    rw [log_mul (by norm_num) hb.ne'] at h
    have hrl : 1 ≤ R^6 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) hL
    linarith only [h, hlog, hrl, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · intro i d hd
    rw [norm_circleChar]
    linarith only [ht _ (ι i).property d hd, abs_nonneg (turn (ι i).val d)]
  · intro a ha c hc' hχ
    have hz (i) : circleChar (ι i).val (a-c) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hχ i
    apply AddSubgroup.mem_iInf.mpr
    intro ψ
    exact AddMonoidHom.mem_ker.mpr (hsep (a-c) (sub_mem_sub ha hc') hz ψ.val ψ.property)

end EntropySubgroups.Spectrum
