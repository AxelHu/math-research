module

public import OrderedPhases.Incidence
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.Topology.Instances.AddCircle.Real

/-! Additive retractions of the scalar residues inside truncated Witt rings. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

/-- In any ring of positive characteristic the prime subring splits additively.
Extend its faithful circle character and use the torsion bound on the image. -/
theorem additive_residue_retraction (R : Type*) [CommRing R] (n : ℕ)
    [NeZero n] [CharP R n] : ∃ f : R →+ ZMod n, f 1 = 1 := by
  let e := ZMod.castHom (dvd_refl n) R
  let j : ZMod n →+ UnitAddCircle := ZMod.toAddCircle
  have hk : e.toAddMonoidHom.toIntLinearMap.ker ≤ j.toIntLinearMap.ker := by
    intro x hx
    have h : e x = 0 := LinearMap.mem_ker.mp hx
    have h0 : x = 0 := ZMod.castHom_injective R (h.trans (map_zero e).symm)
    rw [h0]
    exact Submodule.zero_mem _
  obtain ⟨u,hu⟩ := OrderedPhases.extend _ _ hk
  have hex (x : R) : ∃ k : ZMod n, j k = u x := by
    have ht : n • u x = 0 := by
      rw [← map_nsmul,nsmul_eq_mul,CharP.cast_eq_zero R n,zero_mul,map_zero]
    obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp ht
    refine ⟨m,?_⟩
    rw [mul_one] at hm
    exact (ZMod.toAddCircle_natCast (N := n) m).trans hm
  choose f hf using hex
  have hadd (x y : R) : f (x+y) = f x + f y := by
    apply ZMod.toAddCircle_injective n
    change j (f (x+y)) = j (f x + f y)
    rw [map_add,hf,hf,hf,map_add]
  refine ⟨AddMonoidHom.mk' f hadd,?_⟩
  apply ZMod.toAddCircle_injective n
  change j (f 1) = j 1
  rw [hf]
  have h := hu 1
  change u (e 1) = j 1 at h
  rwa [map_one] at h

variable {p : ℕ} [hp : Fact p.Prime]
variable (K : Type*) [CommRing K] [CharP K p]

/-- A nonzero truncation kills exactly the indicated power of the prime.
Length zero gives characteristic one. -/
theorem truncated_witt_char (n : ℕ) :
    CharP (TruncatedWittVector p n K) (p^n) := by
  obtain ⟨c,hc⟩ := CharP.exists (TruncatedWittVector p n K)
  have hc' : c ∣ p^n := by
    rw [← CharP.cast_eq_zero_iff (TruncatedWittVector p n K) c, Nat.cast_pow]
    have h : (p : TruncatedWittVector p n K)^n =
        WittVector.truncate n ((p : WittVector p K)^n) := by rw [map_pow,map_natCast]
    rw [h]
    apply TruncatedWittVector.ext
    intro i
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact WittVector.coeff_p_pow_eq_zero p K i.isLt.ne
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hc'
  have h : i = n := TruncatedWittVector.eq_of_le_of_cast_pow_eq_zero p n K i hi
    (by rw [← Nat.cast_pow, CharP.cast_eq_zero])
  rwa [h] at hc

/-- The coefficient map needed for descent is additive. In particular this
does not assume a residue field map back to the prime field. -/
theorem witt_additive_residue (n : ℕ) :
    ∃ f : WittVector p K →+ ZMod (p^n), f 1 = 1 := by
  let := truncated_witt_char (p := p) K n
  obtain ⟨g,hg⟩ := additive_residue_retraction (TruncatedWittVector p n K) (p^n)
  refine ⟨g.comp (WittVector.truncate n).toAddMonoidHom,?_⟩
  change g (WittVector.truncate n 1) = 1
  rw [map_one,hg]

/-- The copied integers remain distinct, via the Witt vectors of the prime field. -/
theorem witt_int_injective :
    Function.Injective (Int.castRingHom (WittVector p K)) := by
  let e := ZMod.castHom (dvd_refl p) K
  have he : Function.Injective (WittVector.map (p := p) e) :=
    WittVector.map_injective _ (ZMod.castHom_injective _)
  intro m n h
  apply Int.cast_injective (α := ℤ_[p])
  apply (WittVector.equiv p).symm.injective
  apply he
  rw [map_intCast,map_intCast,map_intCast,map_intCast]
  exact h

end PhasePrices.Polar
