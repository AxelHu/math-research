import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! Separating a point from a nonempty closed convex upper set in a
finite product. The separator is a probability vector. Its entries may
vanish, and the empty-index case is included. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open Finset

variable {I : Type*} [Fintype I]

theorem probability_separator {S : Set (I → ℝ)} (hc : Convex ℝ S) (hcl : IsClosed S)
    (hs : S.Nonempty) (hup : ∀ ⦃u v⦄, u ∈ S → u ≤ v → v ∈ S)
    {v : I → ℝ} (hv : v ∉ S) :
    ∃ θ : I → ℝ, (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i = 1) ∧
      ∀ u ∈ S, (∑ i, θ i * v i) < ∑ i, θ i * u i := by
  classical
  obtain ⟨p, hp⟩ := hs
  obtain ⟨L, a, hva, ha⟩ := geometric_hahn_banach_point_closed hc hcl hv
  have hpos (u : I → ℝ) (hu : 0 ≤ u) : 0 ≤ L u := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt ((L p - a) / (-L u))
    have hnp : p + (n : ℝ) • u ∈ S :=
      hup hp (le_add_of_nonneg_right (smul_nonneg (Nat.cast_nonneg n) hu))
    have h₁ := ha _ hnp
    rw [map_add, map_smul, smul_eq_mul] at h₁
    have h₂ := (div_lt_iff₀ (neg_pos.mpr h)).mp hn
    linarith
  let e : I → I → ℝ := fun i j => if i = j then 1 else 0
  let w : I → ℝ := fun i => L (e i)
  have hw (i : I) : 0 ≤ w i := by
    apply hpos
    intro j
    change 0 ≤ if i = j then (1 : ℝ) else 0
    split <;> simp
  have hlinear (u : I → ℝ) : L u = ∑ i, w i * u i := by
    have hsum : (∑ i, u i • e i) = u := by
      funext j
      simp [e, Finset.sum_apply]
    calc
      L u = L (∑ i, u i • e i) := congrArg L hsum.symm
      _ = _ := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul]
        exact mul_comm _ _
  have htotal : 0 < ∑ i, w i := by
    by_contra! h
    have hz (i : I) : w i = 0 :=
      le_antisymm ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans h) (hw i)
    have hlt := hva.trans (ha p hp)
    simp only [hlinear, hz, zero_mul, sum_const_zero, lt_self_iff_false] at hlt
  let θ : I → ℝ := fun i => w i / ∑ j, w j
  have hdot (u : I → ℝ) : (∑ i, θ i * u i) = L u / ∑ j, w j := by
    simp only [θ, div_eq_mul_inv]
    rw [hlinear, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  refine ⟨θ, (fun i => div_nonneg (hw i) htotal.le), ?_, ?_⟩
  · simp only [θ, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ htotal.ne']
  · intro u hu
    rw [hdot, hdot]
    exact div_lt_div_of_pos_right (hva.trans (ha u hu)) htotal

end AnalyticSpectrum.Uncross
