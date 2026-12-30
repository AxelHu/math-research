module
public import PriceParity.Generated

@[expose] public section

/-!
# Square roots of unipotent operators by taking a power

Among the powers of a unipotent operator the square map is injective
in odd characteristic. Finiteness then gives a square root which is
itself a power. This avoids adding arbitrary self-adjoint operators
when the phase is not quadratic.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

variable {R : Type*}

lemma root_by_power [CommRing R] [Finite R] (h₂ : IsUnit (2 : R)) {x : R}
    (h : x-1 ∈ nilradical R) : ∃ n : ℕ, (x^n)^2=x := by
  have hn (n : ℕ) : x^n-1 ∈ nilradical R := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',show x*x^n-1=x*(x^n-1)+(x-1) by ring]
      exact (nilradical R).add_mem ((nilradical R).mul_mem_left _ ih) h
  let A := {a : R // ∃ n : ℕ, x^n=a}
  have hh (a : A) : a.val-1 ∈ nilradical R := by
    obtain ⟨n,en⟩ := a.property
    rw [← en]
    exact hn n
  let f : A → A := fun a => ⟨a.val^2,by
    obtain ⟨n,en⟩ := a.property
    exact ⟨n*2,by rw [pow_mul,en]⟩⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have hv : IsUnit (u.val+v.val) := unit_perturb h₂ (by
      rw [show u.val + v.val - 2 = (u.val-1)+(v.val-1) by ring]
      exact (nilradical R).add_mem (hh u) (hh v))
    have he : u.val^2=v.val^2 := congrArg Subtype.val huv
    apply Subtype.ext
    apply hv.mul_left_inj.mp
    rw [mul_add,mul_add,← sq,← sq,he,mul_comm v.val u.val,add_comm]
  obtain ⟨v,he⟩ := Finite.injective_iff_surjective.mp hinj ⟨x,1,pow_one _⟩
  obtain ⟨n,hn⟩ := v.property
  exact ⟨n,by rw [hn]; exact congrArg Subtype.val he⟩

theorem unipotent_power [Ring R] [Finite R] (h₂ : IsUnit (2 : R)) {x : R}
    (h : IsNilpotent (x-1)) : ∃ n : ℕ, (x^n)^2=x := by
  let S := Subring.closure ({x} : Set R)
  let _ := generatedRing x
  let v : S := ⟨x,Subring.subset_closure rfl⟩
  have hh : IsUnit (2 : S) := subring_unit (by
    change IsUnit (S.subtype 2)
    rw [map_ofNat]
    exact h₂)
  have hv : IsNilpotent (v-1) := by
    obtain ⟨n,hn⟩ := h
    refine ⟨n,Subtype.ext ?_⟩
    change S.subtype ((v-1)^n) = S.subtype 0
    rw [map_pow,map_sub,map_one,map_zero]
    exact hn
  obtain ⟨n,he⟩ := root_by_power hh (mem_nilradical.mpr hv)
  have hr := congrArg S.subtype he
  rw [map_pow,map_pow] at hr
  exact ⟨n,hr⟩


end
end PhasePrices.Parity
