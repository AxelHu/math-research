import EntropySubgroups.Spectrum.Parseval
import Mathlib.Tactic.FieldSimp

/-!
# Many characters small on a whole difference set

For a bad difference a-c, all the pairs (a-t,c-t) with t in A detect the
same discrepancy. This pays for uniform control over D without a union
bound over D. A second application of Parseval bounds any subgroup
annihilated by the resulting characters.
-/

noncomputable section

open Finset
open scoped Pointwise

namespace EntropySubgroups.Spectrum

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem discrepancy (A : Finset G) (ψ : AddChar G ℂ)
    {d : G} (hd : d ∈ A - A) :
    A.card * ‖ψ d - 1‖^2 ≤ 4 * ∑ t ∈ A - A, ‖ψ t - 1‖^2 := by
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_sub.mp hd
  let q : G → ℝ := fun u => ‖ψ u - 1‖^2
  have hshift (x : G) (hx : x ∈ A) :
      ∑ t ∈ A, q (x-t) ≤ ∑ t ∈ A - A, q t := by
    have hinc : A.image (fun t => x-t) ⊆ A - A := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact sub_mem_sub hx ht
    rw [← sum_image (sub_right_injective (b := x)).injOn]
    exact sum_le_sum_of_subset_of_nonneg hinc (fun _ _ _ => sq_nonneg _)
  have hpair (t : G) : ‖ψ (a-c) - 1‖^2 ≤ 2 * (q (a-t) + q (c-t)) := by
    have he : (ψ (a-c) - 1) * ψ (c-t) = ψ (a-t) - ψ (c-t) := by
      rw [sub_mul, one_mul, ← ψ.map_add_eq_mul, sub_add_sub_cancel]
    have h := norm_sub_le_norm_sub_add_norm_sub (ψ (a-t)) 1 (ψ (c-t))
    rw [← he, norm_mul, ψ.norm_apply, mul_one, norm_sub_rev 1 (ψ (c-t))] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    unfold q
    nlinarith only [hsq, sq_nonneg (‖ψ (a-t) - 1‖ - ‖ψ (c-t) - 1‖)]
  have hsum := sum_le_sum (s := A) (fun t _ => hpair t)
  rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at hsum
  change _ ≤ 4 * ∑ t ∈ A - A, q t
  linarith only [hsum, hshift a ha, hshift c hc]

private theorem weighted_discrepancy {A B : Finset G} {δ : ℝ} (hA : A.Nonempty)
    (hb : ((B + (A - A)).card : ℝ) ≤ (1 + δ) * B.card) :
    ∑ ψ : AddChar G ℂ, (∑ d ∈ A - A, ‖ψ d - 1‖^2) * mass B ψ ≤
      (A - A).card * (2 * δ * ((Fintype.card G : ℝ) * B.card)) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have h := sum_le_sum (s := A - A) (fun _ hd => boundary_energy hA.zero_mem_sub hb hd)
  simpa only [sum_const, nsmul_eq_mul] using h

private theorem count_from_energy {a b d u r e c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hr : 0 < r) (he : 0 < e)
    (hd : d ≤ r * a)
    (h : a * e^2 * (u * b) ≤
      4 * (d * (2 * (e^2 / (32*r)) * (u * b))) + c * (a * e^2 * b^2)) :
    u ≤ 2 * c * b := by
  have hle : 4 * (d * (2 * (e^2 / (32*r)) * (u * b))) ≤
      a * e^2 * (u * b) / 4 := by
    calc
      _ ≤ 4 * (r * a * (2 * (e^2 / (32*r)) * (u * b))) := by gcongr
      _ = _ := by field_simp; ring
  apply le_of_mul_le_mul_right _ (show 0 < a * e^2 * b by positivity)
  have h0 : 0 ≤ a * e^2 * (u * b) := by positivity
  linarith only [h, hle, h0]

/-- A positive fraction of the Parseval mass lies on characters with a
uniform chord bound on the entire difference set. -/
theorem many_small_characters (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    {R ε : ℝ} (hr : 0 < R) (he : 0 < ε)
    (hR : ((A - A).card : ℝ) ≤ R * A.card)
    (hb : ((B + (A - A)).card : ℝ) ≤ (1 + ε^2 / (32*R)) * B.card) :
    ∃ Γ : Finset (AddChar G ℂ), (∀ ψ ∈ Γ, ∀ d ∈ A - A, ‖ψ d - 1‖ ≤ ε) ∧
      (Fintype.card G : ℝ) ≤ 2 * Γ.card * B.card := by
  classical
  let P (ψ : AddChar G ℂ) := ∀ d ∈ A - A, ‖ψ d - 1‖ ≤ ε
  let Γ := univ.filter P
  refine ⟨Γ, fun _ h => (mem_filter.mp h).2, ?_⟩
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb' : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  refine count_from_energy ha hb' (by positivity) hr he hR ?_
  have hpoint (ψ : AddChar G ℂ) :
      (A.card * ε^2) * mass B ψ ≤
        4 * ((∑ d ∈ A - A, ‖ψ d - 1‖^2) * mass B ψ) +
        (if P ψ then A.card * ε^2 * (B.card : ℝ)^2 else 0) := by
    have hm := mass_nonneg B ψ
    by_cases hg : P ψ
    · rw [if_pos hg]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (mass_le B ψ) (by positivity))
    · rw [if_neg hg, add_zero, ← mul_assoc]
      unfold P at hg
      push Not at hg
      obtain ⟨d, hd, hbad⟩ := hg
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hbad.le 2) ha.le).trans
          (discrepancy A ψ hd)) hm
  have hsum := sum_le_sum (s := univ) (fun ψ _ => hpoint ψ)
  rw [← mul_sum, sum_mass, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const,
      nsmul_eq_mul] at hsum
  exact hsum.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (weighted_discrepancy hA hb) (by norm_num)) _)

/-- Parseval on the subgroup bounds its order, without requiring the
chosen set of characters itself to be a subgroup. -/
theorem annihilator_bound {Γ : Finset (AddChar G ℂ)} (V : AddSubgroup G)
    (hv : ∀ ψ ∈ Γ, ∀ v ∈ V, ψ v = 1) :
    (Γ.card : ℝ) * Nat.card V ≤ Fintype.card G := by
  classical
  let U := (univ : Finset V).image (fun x : V => (x : G))
  have hu : U.card = Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    unfold U
    rw [card_image_of_injective _ Subtype.val_injective, card_univ]
  have hval (ψ) (hψ : ψ ∈ Γ) : mass U ψ = (U.card : ℝ)^2 := by
    have h : ∀ x ∈ U, ψ x = 1 := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := mem_image.mp hx
      exact hv ψ hψ v v.property
    rw [mass, sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one]
    simp
  have hs : (∑ ψ ∈ Γ, mass U ψ) ≤ ∑ ψ : AddChar G ℂ, mass U ψ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ Γ) (fun ψ _ _ => mass_nonneg U ψ)
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, sum_mass, hu, sq, ← mul_assoc] at hs
  exact le_of_mul_le_mul_right hs (by exact_mod_cast (Nat.card_pos (α := V)))

end EntropySubgroups.Spectrum
