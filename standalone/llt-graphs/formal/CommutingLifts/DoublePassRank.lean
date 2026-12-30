module
public import CommutingLifts.DoublePassOnto
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension recursion for the alternating-chain correction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

theorem rank_at {W : Type*} [AddCommGroup W] [Module K W]
    (P : Submodule K V) [FiniteDimensional K P] (f : V →ₗ[K] W) :
    finrank K (P.map f) + finrank K (P ⊓ ker f : Submodule K V) = finrank K P := by
  have h := (f.comp P.subtype).finrank_range_add_finrank_ker
  rw [range_comp, ker_comp, Submodule.range_subtype] at h
  have he := (Submodule.equivMapOfInjective P.subtype P.subtype_injective
    ((ker f).comap P.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  rwa [he] at h

namespace Board

def initial (a b : ℕ) : (ℕ → V) →ₗ[K] (V ⧸ A.box a b) :=
  (A.box a b).mkQ.comp (LinearMap.proj 0)

def phi (a b : ℕ) : (ℕ → V) →ₗ[K] (A.Next ⧸ A.step.box (a+1) (b+1)) :=
  (A.step.box (a+1) (b+1)).mkQ.comp A.firstMap

def C (a b : ℕ) := finrank K ((A.chains b).map (A.initial a b))

theorem equal_image [CharZero K] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R) (h : A.III) :
    (A.step.chains (b+1)).map (A.step.initial (a+1) (b+1)) =
      (A.stop b).map (A.phi a b) := by
  ext z
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨m,hm,he⟩ := A.onto hab hb h hv
    exact ⟨m,hm,((Submodule.Quotient.eq _).mpr he).symm⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨_, A.transport hm, rfl⟩

theorem minor_rank {a b : ℕ} (hb : b ≤ R) :
    finrank K (A.minor a b) =
      finrank K ((A.start a b) ⊓ ker tailMap : Submodule K (ℕ → V)) := by
  rw [← A.tail_kernel hb, ← range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  rw [← ker_eq_bot, ker_eq_bot']
  intro m hm
  exact Subtype.ext (tail_kernel_inj m.property.2 hm)

variable [FiniteDimensional K V]

theorem finite_chains (b : ℕ) : FiniteDimensional K (A.chains b) := by
  let f : (A.chains b) →ₗ[K] (Fin (R+1) → V) :=
    { toFun := fun m j => m.val j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro m n he
  apply Subtype.ext
  funext j
  by_cases hj : j < R+1
  · exact congrFun he ⟨j,hj⟩
  · rw [(A.in_chains.mp m.property).vanish j (by omega),
        (A.in_chains.mp n.property).vanish j (by omega)]

theorem correction [CharZero K] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R)
    (hI : A.I) (hII : A.II) (hIII : A.III) :
    A.step.C (a+1) (b+1) + finrank K A.terminal =
      A.C a b + finrank K (A.minor a b) := by
  let := A.finite_chains b
  let : FiniteDimensional K (A.start a b) :=
    Submodule.finiteDimensional_of_le (show A.start a b ≤ A.chains b from inf_le_left)
  let : FiniteDimensional K (A.stop b) :=
    Submodule.finiteDimensional_of_le (show A.stop b ≤ A.chains b from inf_le_left)
  have r1 : A.C a b + finrank K (A.start a b) = finrank K (A.chains b) := by
    have he := rank_at (A.chains b) (A.initial a b)
    rw [initial, ker_comp, Submodule.ker_mkQ] at he
    exact he
  have r2 := rank_at (A.chains b) (LinearMap.proj (R-b))
  rw [A.reaches hb hI hII] at r2
  change finrank K A.terminal + finrank K (A.stop b) = finrank K (A.chains b) at r2
  have r3 := rank_at (A.start a b) tailMap
  rw [← A.minor_rank hb] at r3
  have r4 := rank_at (A.stop b) (A.phi a b)
  rw [← A.equal_image hab hb hIII, phi, ker_comp, Submodule.ker_mkQ,
      ← A.tail_image hab hb] at r4
  change A.step.C (a+1) (b+1) + finrank K ((A.start a b).map tailMap) =
      finrank K (A.stop b) at r4
  omega

end Board

end DoublePass

end
end CommutingLifts
