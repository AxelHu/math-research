module

public import CommutingLifts.RibbonFiltrationLine

/-!
# Interchange on the actual jet quotient

We work with the span in (1.1) of the ribbon filtration paper. The
coefficient of order k is a generator of the quotient of levels k
and k−1. A calculation on a line works for any parametrization with
polynomial line expansions over an infinite field.
-/

@[expose] public section

namespace CommutingLifts.RibbonFiltration
noncomputable section

open Polynomial Finset
open scoped Classical

open TensorProduct
open scoped TensorProduct

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]

variable [Infinite K] {n : ℕ} {v : W → V} {c : W → W → ℕ → V}
    (h : Expansion K v c n)

local notation "S" => TensorProduct.comm K V V
local notation "J" => jets K v c n

omit [Infinite K] [AddCommGroup W] [Module K W] in
theorem jet_mem (x z : W) {i k : ℕ} (hi : i ≤ n) (hk : i < k) :
    v x ⊗ₜ[K] c x z i ∈ J k :=
  Submodule.subset_span ⟨x,z,i,hi,hk,rfl⟩

omit [Infinite K] [AddCommGroup W] [Module K W] in
theorem jet_le {i k : ℕ} (he : i ≤ k) : J i ≤ J k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,z,j,hj,hk,rfl⟩
  exact jet_mem x z hj (lt_of_lt_of_le hk he)

include h in
theorem difference (x z : W) {i : ℕ} (hi : i ≤ n) :
    S (v x ⊗ₜ[K] c x z i) - (-1 : K)^i • (v x ⊗ₜ[K] c x z i) ∈ J i := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro L hL
  rw [comm_tmul,map_sub,map_smul,smul_eq_mul,sub_eq_zero]
  exact pair_sign h L hi hL x z

include h in
theorem swap_generator (x z : W) {i k : ℕ} (hi : i ≤ n) (hk : i < k) :
    S (v x ⊗ₜ[K] c x z i) ∈ J k := by
  have hd := jet_le hk.le (difference h x z hi)
  have hm := (J k).smul_mem ((-1 : K)^i) (jet_mem x z hi hk)
  simpa only [sub_add_cancel] using (J k).add_mem hd hm

include h in
theorem swap_stable (k : ℕ) : ∀ t ∈ J k, S t ∈ J k := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨x,z,i,hi,hk,rfl⟩ := he
    exact swap_generator h x z hi hk
  | zero => rw [map_zero]; exact (J k).zero_mem
  | add _ _ _ _ hu hv => rw [map_add]; exact (J k).add_mem hu hv
  | smul a _ _ hu => rw [map_smul]; exact (J k).smul_mem a hu

include h in
theorem sign_mod (k : ℕ) : ∀ t ∈ J (k+1), S t - (-1 : K)^k • t ∈ J k := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨x,z,i,hi,hk,rfl⟩ := he
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|hlt
    · exact difference h x z hi
    · exact (J k).sub_mem (swap_generator h x z hi hlt)
        ((J k).smul_mem _ (jet_mem x z hi hlt))
  | zero =>
    rw [map_zero,smul_zero,sub_zero]
    exact (J k).zero_mem
  | add _ _ _ _ hu hv =>
    rw [map_add,smul_add,add_sub_add_comm]
    exact (J k).add_mem hu hv
  | smul a t _ hu =>
    rw [map_smul,smul_comm ((-1 : K)^k) a,← smul_sub]
    exact (J k).smul_mem a hu

/-- Level k−1 considered inside level k. -/
def previous (K : Type*) [Field K] [Module K V] (v : W → V) (c : W → W → ℕ → V)
    (n k : ℕ) : Submodule K (jets K v c n (k+1)) :=
  (jets K v c n k).comap (jets K v c n (k+1)).subtype

/-- The actual action induced by the tensor-square symmetry. -/
def swapGrade (h : Expansion K v c n) (k : ℕ) :
    Module.End K ((J (k+1)) ⧸ previous K v c n k) :=
  Submodule.mapQ _ _ ((S).toLinearMap.restrict (swap_stable h (k+1)))
    (fun t ht => swap_stable h k t.val ht)

/-- Final assertion of the jet theorem, expressed on the graded piece itself. -/
theorem graded_sign (k : ℕ) : swapGrade h k = (-1 : K)^k • 1 := by
  apply LinearMap.ext
  intro t
  obtain ⟨x,rfl⟩ := (previous K v c n k).mkQ_surjective t
  change (previous K v c n k).mkQ ((S).toLinearMap.restrict (swap_stable h (k+1)) x) =
    (-1 : K)^k • (previous K v c n k).mkQ x
  rw [← map_smul]
  exact (Submodule.Quotient.eq _).mpr (sign_mod h k _ x.property)

end
end CommutingLifts.RibbonFiltration
