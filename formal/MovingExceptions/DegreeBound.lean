import MovingExceptions.Simplex
import MovingExceptions.Codimension
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A differential Hilbert bound in characteristic zero. In the
homogeneous case the differences of exponent vectors lie in a proper
hyperplane of their linear span. -/
namespace MovingExceptions

open MvPolynomial Submodule Module

variable {σ F K : Type*} [Fintype σ] [Field F] [CharZero F] [Field K]
  (m : MonomialOrder σ) (φ : MvPolynomial σ F →+* K)

include m

theorem ordinary_dimension (hφ : Function.Injective φ) (S : Submodule F (MvPolynomial σ F))
    (W : Submodule K (σ → K)) (hg : ∀ p ∈ S, gradAt φ p ∈ W)
    {d : ℕ} (hs : ∀ p ∈ S, p.totalDegree ≤ d+1) :
    finrank F S ≤ count d 1 (finrank K W) := by
  let U := span F (initialVector m '' (S : Set (MvPolynomial σ F)))
  have hu (p) (hp : p ∈ S) : initialVector m p ∈ U :=
    subset_span (Set.mem_image_of_mem _ hp)
  have hd (p) (hp : p ∈ S) (h0 : p ≠ 0) : ∑ i, m.degree p i ≤ d+1 := by
    have h := (le_totalDegree (m.degree_mem_support h0)).trans (hs p hp)
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hr : finrank F U ≤ finrank K W := initial_rank m φ hφ S W hg
  have h := exponent_count m S U hd (fun p hp _ q hq _ => U.sub_mem (hu p hp) (hu q hq))
  exact h.trans (Nat.choose_le_choose _ (show finrank F U + (d+1) ≤ finrank K W + d + 1 by omega))

theorem forms_dimension (hφ : Function.Injective φ) (S : Submodule F (MvPolynomial σ F))
    (W : Submodule K (σ → K)) (hg : ∀ p ∈ S, gradAt φ p ∈ W)
    {d : ℕ} (hs : ∀ p ∈ S, IsHomogeneous p (d+1)) :
    finrank F S ≤ count d 0 (finrank K W) := by
  classical
  by_cases hz : S = ⊥
  · rw [hz,finrank_bot]
    exact Nat.zero_le _
  let U := span F (initialVector m '' (S : Set (MvPolynomial σ F)))
  let L : (σ → F) →ₗ[F] F := ∑ i, LinearMap.proj i
  let V := U ⊓ L.ker
  have hu (p) (hp : p ∈ S) : initialVector m p ∈ U :=
    subset_span (Set.mem_image_of_mem _ hp)
  have hd (p) (hp : p ∈ S) (h0 : p ≠ 0) : ∑ i, m.degree p i = d+1 := by
    have h : (m.degree p).degree = d+1 := by
      by_contra hn
      exact (m.leadingCoeff_ne_zero_iff.mpr h0) ((hs p hp).coeff_eq_zero hn)
    change ((m.degree p).sum fun _ n => n) = d+1 at h
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hl (p) (hp : p ∈ S) (h0 : p ≠ 0) :
      L (initialVector m p) = ((d+1 : ℕ) : F) := by
    simp only [L,LinearMap.sum_apply,LinearMap.proj_apply,initialVector]
    rw [← Nat.cast_sum,hd p hp h0]
  have hv : V < U := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    obtain ⟨p,hp,h0⟩ := exists_mem_ne_zero_of_ne_bot hz
    have he : L (initialVector m p) = 0 := (h (hu p hp)).2
    rw [hl p hp h0] at he
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) he
  have hr : finrank F U ≤ finrank K W := initial_rank m φ hφ S W hg
  have hr' := finrank_lt_finrank_of_lt hv
  have hv' (p) (hp : p ∈ S) (hp0 : p ≠ 0) (q) (hq : q ∈ S) (hq0 : q ≠ 0) :
      initialVector m p - initialVector m q ∈ V := by
    refine ⟨U.sub_mem (hu p hp) (hu q hq),?_⟩
    change L (initialVector m p - initialVector m q) = 0
    rw [map_sub,hl p hp hp0,hl q hq hq0,sub_self]
  have h := exponent_count m S V (fun p hp h0 => (hd p hp h0).le) hv'
  exact h.trans (Nat.choose_le_choose _ (show finrank F V + (d+1) ≤ finrank K W + d + 0 by omega))

end MovingExceptions
