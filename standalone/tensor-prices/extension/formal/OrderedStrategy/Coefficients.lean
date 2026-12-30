module

public import OrderedStrategy.Threshold

@[expose] public section

/-!
# Exact locality criterion after a change of coefficient group

For two blocks, the modular test asks whether the image of one is
a p-fold multiple. This is sufficient as well. For more blocks the
integral witness forces the entire homomorphism to be zero.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]

theorem factor_scale (χ : ZMod p →+ A) (h : ∃ b, p • b = χ 1) :
    ∃ ψ : ZMod (p^2) →+ A, ∀ x, ψ (scale p x) = χ x := by
  obtain ⟨b,hb⟩ := h
  have hψ : zmultiplesHom A b ((p^2 : ℕ) : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, sq, mul_smul, hb, ← map_nsmul,
      nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
  refine ⟨ZMod.lift (p^2) ⟨_,hψ⟩, fun x => ?_⟩
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
  rw [scale_int, ZMod.lift_coe]
  change zmultiplesHom A b ((p : ℤ)*n) = _
  rw [zmultiplesHom_apply, mul_comm, mul_smul, natCast_zsmul, hb, ← map_zsmul,
    zsmul_eq_mul, mul_one]

variable {I : Type} [DecidableEq I] [Fintype I] {Y : Type} [CommGroup Y]
    (v : Digits p Y) (χ : ZMod p →+ A)

theorem local_two_iff (hi : Fintype.card I = 2) :
    Local (fun (j : I × ZMod p) x => readout v j x) (χ ∘ target v) ↔
      ∃ b : A, p • b = χ 1 := by
  constructor
  · intro h
    obtain ⟨k,l,hne,_⟩ := card_eq_two.mp ((card_univ (α := I)).trans hi)
    obtain ⟨b,hb⟩ := pin_local_divisible v hne h
    refine ⟨b, ?_⟩
    rw [← pin_target v hne, map_sub, map_sum, map_sum]
    exact hb
  intro h
  obtain ⟨ψ,hψ⟩ := factor_scale χ h
  obtain ⟨c,hc⟩ := scaled_local_two v hi
  refine ⟨fun j y => ψ (c j y), fun x => ?_⟩
  rw [Function.comp_apply, ← hψ, ← map_sum]
  exact congrArg ψ (hc x)

variable [Fintype Y] [DecidableEq Y]

theorem local_many_iff (hi : 3 ≤ Fintype.card I) :
    Local (fun (j : I × ZMod p) x => readout v j x) (χ ∘ target v) ↔ χ = 0 := by
  constructor
  · intro h
    obtain ⟨_,n,hn,he⟩ := readout_separates hi v id Function.injective_id
    have hz : χ 1 = 0 := by
      rw [← he]
      have hu : χ (eval (target v) n) = eval (χ ∘ target v) n := by
        simp only [eval_apply, map_sum, map_zsmul, Function.comp_apply]
      exact hu.trans (local_vanishes h hn)
    ext x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
    simpa only [zsmul_eq_mul, mul_one, hz, smul_zero, AddMonoidHom.zero_apply]
      using (map_zsmul χ n 1)
  intro h
  subst χ
  exact ⟨fun _ _ => 0, by simp⟩

end OrderedPhases.Strategy
