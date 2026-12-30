module
public import PriceTriangle.Real
public import Mathlib.FieldTheory.Finiteness

/-!
# The increment as a log cardinality

Appending scalar readings increases the log cardinality of a linear
projection by the rank of the readings on its old kernel times the
logarithm of the field size. All the identities are finite-dimensional.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Module

variable {K U V W H I : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup H] [Module K H] [DecidableEq I]

def readout (v : I → Dual K V) (s : Finset I) : V →ₗ[K] (I → K) :=
  LinearMap.pi fun i => if i ∈ s then v i else 0

theorem readout_apply (v : I → Dual K V) (s : Finset I) (x : V) (i : I) :
    readout v s x i = if i ∈ s then v i x else 0 := by
  by_cases h : i ∈ s <;> simp [readout,h]

theorem readout_kernel (v : I → Dual K V) (s : Finset I) :
    (readout v s).ker = (Submodule.span K (v '' ↑s)).dualCoannihilator := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_dualCoannihilator]
  constructor
  · intro hx
    have h : Submodule.span K (v '' ↑s) ≤ (Dual.eval K V x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change v i x = 0
      simpa only [readout_apply,ite_eq_left (show i ∈ s from hi),Pi.zero_apply] using congrFun hx i
    exact fun _ hφ => h hφ
  intro hx
  funext i
  rw [readout_apply]
  split
  · next h => exact hx (v i) (Submodule.subset_span ⟨i,h,rfl⟩)
  rfl

theorem readout_rank [FiniteDimensional K V] (v : I → Dual K V) (s : Finset I) :
    finrank K (readout v s).range = Set.finrank K (v '' ↑s) := by
  have h := (readout v s).finrank_range_add_finrank_ker
  rw [readout_kernel] at h
  exact Nat.add_right_cancel (h.trans
    (Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span K (v '' ↑s))).symm)

theorem extended_rank [FiniteDimensional K U]
    (M : U →ₗ[K] W) (L : U →ₗ[K] H) (e : V →ₗ[K] U) (he : e.range = M.ker) :
    finrank K (M.prod L).range = finrank K M.range + finrank K (L.comp e).range := by
  let F := L.domRestrict M.ker
  have hk : finrank K F.ker = finrank K (M.prod L).ker := by
    rw [← M.ker.finrank_map_subtype_eq F.ker,LinearMap.ker_prod]
    unfold F
    rw [LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype]
  have hr : F.range = (L.comp e).range := by
    rw [LinearMap.range_comp,he,LinearMap.range_domRestrict]
  have h₁ := (M.prod L).finrank_range_add_finrank_ker
  have h₂ := M.finrank_range_add_finrank_ker
  have h₃ := F.finrank_range_add_finrank_ker
  rw [hk,hr] at h₃
  omega

def logSize (M : U →ₗ[K] W) : ℝ := Real.log (Nat.card M.range : ℝ)

theorem logSize_eq [FiniteDimensional K U] (M : U →ₗ[K] W) :
    logSize M = (finrank K M.range : ℝ) * Real.log (Nat.card K : ℝ) := by
  rw [logSize,Module.natCard_eq_pow_finrank (K := K),Nat.cast_pow,Real.log_pow]

/-- The old kernel is parameterized by e. On this kernel the readings
are precisely the entries of v indexed by s. -/
theorem log_increment [FiniteDimensional K U] [FiniteDimensional K V]
    (M : U →ₗ[K] W) (L : U →ₗ[K] (I → K)) (e : V →ₗ[K] U) (he : e.range = M.ker)
    (v : I → Dual K V) (s : Finset I) (hl : L.comp e = readout v s) :
    logSize (M.prod L) - logSize M =
      (Set.finrank K (v '' ↑s) : ℝ) * Real.log (Nat.card K : ℝ) := by
  rw [logSize_eq,logSize_eq,extended_rank M L e he,hl,readout_rank,Nat.cast_add,add_mul]
  ring

theorem log_increment_injective [FiniteDimensional K U] (M : U →ₗ[K] W)
    (L : U →ₗ[K] H) (hinj : Function.Injective M) : logSize (M.prod L) - logSize M = 0 := by
  have hi : Function.Injective (M.prod L) :=
    fun _ _ h => hinj (congrArg Prod.fst h)
  rw [logSize_eq,logSize_eq,LinearMap.finrank_range_of_inj hi,LinearMap.finrank_range_of_inj hinj,
    sub_self]

end PhasePrices.Triangle
