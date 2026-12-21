import CircleLists.Ordered.LocalInverse

/-! No physical-space cutoff approximation is needed for the nested row blocks. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : (i : I) → H →L[ℂ] K i) (s : Finset I)

variable {J : Type*} {e : Finset I} [DecidableEq I]

theorem local_delta (t : Finset J) (R : J → H →L[ℂ] H)
    (hs : ∑ j ∈ t, R j = 1) (he : ∀ j ∈ t, adjoint (R j) = R j)
    (hp : ∀ j ∈ t, R j * R j = R j)
    (h : ∀ j ∈ t, ∀ i ∈ s ∪ e, (P i).comp (R j) = P i ∨ (P i).comp (R j) = 0) :
    ∑ j ∈ t, R j * delta P s e * R j = delta P s e := by
  simp only [delta,mul_sub,sub_mul,sum_sub_distrib]
  rw [localize P s t R hs he hp (fun j hj i hi => h j hj i (mem_union_left _ hi)),
    localize P (s ∪ e) t R hs he hp h]

theorem exact_scales (n : ℕ) (u v : ℕ → Finset I)
    (hu : u 0 = ∅) (hv : ∀ k < n, u (k+1) = u k ∪ v k)
    (t : ℕ → Finset J) (R : ℕ → J → H →L[ℂ] H)
    (hs : ∀ k < n, ∑ j ∈ t k, R k j = 1)
    (he : ∀ k < n, ∀ j ∈ t k, adjoint (R k j) = R k j)
    (hp : ∀ k < n, ∀ j ∈ t k, R k j * R k j = R k j)
    (h : ∀ k < n, ∀ j ∈ t k, ∀ i ∈ u (k+1),
      (P i).comp (R k j) = P i ∨ (P i).comp (R k j) = 0) :
    1 - solve P (u n) =
      ∑ k ∈ range n, ∑ j ∈ t k, R k j * delta P (u k) (v k) * R k j := by
  have hz : solve P (u 0) = 1 := by simp [hu,solve,system,block]
  rw [←hz,←sum_range_sub' (fun k => solve P (u k)) n]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hd := h k hk'
  rw [hv k hk'] at hd ⊢
  exact (local_delta P (u k) _ _ (hs k hk') (he k hk') (hp k hk') hd).symm

end Hilbert

end CircleLists.Ordered
