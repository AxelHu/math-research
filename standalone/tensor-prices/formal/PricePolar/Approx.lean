module

public import PricePolar.Local
public import Mathlib.RingTheory.Noetherian.Basic

/-! Exact integral relations from approximate ones over powers of a prime. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra



section General

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module ℤ M] [Module ℤ N] [IsNoetherian ℤ N]

def chain (T : M →ₗ[ℤ] N) (p : ℕ) : ℕ →o Submodule ℤ N where
  toFun n := T.range.comap ((p^n : ℕ) • LinearMap.id)
  monotone' := by
    intro i j hij y
    change (p^i : ℕ) • y ∈ T.range → (p^j : ℕ) • y ∈ T.range
    intro h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add,mul_comm,mul_smul]
    exact T.range.nsmul_mem h _

theorem remove_error (T : M →ₗ[ℤ] N) (p s : ℕ) :
    ∃ n, ∀ x y, T x = (p^(s+n) : ℕ) • y →
      ∃ v, T (x - (p^s : ℕ) • v) = 0 := by
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ N) (chain T p)
  refine ⟨n,fun x y he => ?_⟩
  have hy : y ∈ chain T p n := by
    rw [hn (s+n) (Nat.le_add_left _ _)]
    change (p^(s+n) : ℕ) • y ∈ T.range
    exact ⟨x,he⟩
  change (p^n : ℕ) • y ∈ T.range at hy
  obtain ⟨v,hv⟩ := hy
  exact ⟨v,by rw [map_sub,map_nsmul,hv,he,pow_add,mul_smul,sub_self]⟩

end General
variable {R S : Type*} [CommRing R] [CommRing S]
variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]
variable {n d : ℕ}

def modTable (G : Type*) [AddCommGroup G] (n : ℕ) : Table ℤ G →+* Table (ZMod n) G :=
  mapRingHom G (Int.castRingHom (ZMod n))

theorem mod_surjective (n : ℕ) [NeZero n] : Function.Surjective (modTable G n) := by
  apply AddMonoidAlgebra.map_surjective
  intro t
  exact ⟨t.val,by simp⟩

theorem mod_dvd [Fintype G] (x : Table ℤ G) (h : modTable G n x = 0) :
    ∃ y, x = n • y := by
  have he (a : G) : (n : ℤ) ∣ x.coeff a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ht := congrArg (fun w : Table (ZMod n) G => w.coeff a) h
    change (AddMonoidAlgebra.map (Int.castRingHom (ZMod n)).toAddMonoidHom x).coeff a = _ at ht
    simp only [coeff_map,Finsupp.mapRange_apply,coeff_zero,zero_apply] at ht
    exact ht
  choose y hy using he
  refine ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm y),?_⟩
  apply AddMonoidAlgebra.ext
  rw [coeff_smul]
  ext a
  simpa only [smul_apply,coeff_ofCoeff,Finsupp.equivFunOnFinite_symm_apply_apply,
    nsmul_eq_mul] using hy a

end PhasePrices.Polar
