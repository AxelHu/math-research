module
public import CommutingLifts.CumulantsCatalog

/-!
# Positive orientation and norm one for the virtual Young character
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable {V I : Type*} [Fintype V]

open Virtual
variable {p q : Perm (Fin n) → Prop}

variable (K : Type*) [Field K]

theorem univ_eq {ι : Type*} (h k : Fintype ι) : @univ ι h = @univ ι k :=
  congrArg (@Finset.univ ι) (Subsingleton.elim h k)

theorem pair_card (h : ∑ i, a i = Fintype.card V) (p q : Perm (Fin n) → Prop) :
    pairing ((action V a p).perm K) ((action V a q).perm K) =
      ∑ τ : {τ // q τ}, ∑ σ : {σ // p σ}, (Fintype.card (Table a σ.val τ.val) : ℤ) := by
  rw [RightSet.pair_orbits _ _ K joint (joint_onto h) joint_act joint_same]
  simp only [Catalog,Fintype.card_sigma,Nat.cast_sum]

theorem pair_delta (ha : Antitone a) (h : ∑ i, a i = Fintype.card V)
    (q : Perm (Fin n) → Prop) :
    pairing ((action V a pos).perm K) ((action V a q).perm K) -
      pairing ((action V a neg).perm K) ((action V a q).perm K) = if q 1 then 1 else 0 := by
  rw [pair_card K h,pair_card K h,← sum_sub_distrib]
  trans ∑ τ : {τ // q τ}, if τ.val = 1 then (1 : ℤ) else 0
  · refine sum_congr rfl fun τ _ => ?_
    refine Eq.trans ?_ (delta_card τ.val ha)
    refine congrArg (_ - ·) ?_
    exact sum_congr (univ_eq _ _) (fun _ _ => rfl)
  by_cases e : q 1
  · rw [ite_eq_left e,sum_eq_single_of_mem (⟨1,e⟩ : {τ // q τ}) (mem_univ _)]
    · exact ite_eq_left rfl
    · intro i _ hi
      exact ite_eq_right (fun he => hi (Subtype.ext he))
  · rw [ite_eq_right e]
    refine sum_eq_zero fun i _ => ?_
    split
    · rename_i he
      exact (e (he ▸ i.property)).elim
    · rfl

variable {K} [CharZero K] {M : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M]

/-- The virtual Young character has norm one and positive orientation,
even without a splitting-field theorem for the symmetric group. -/
theorem orient (ha : Antitone a) (h : ∑ i, a i = Fintype.card V)
    (μ : Perm V →* Module.End K M) :
    0 ≤ pairing ((action V a pos).perm K) μ - pairing ((action V a neg).perm K) μ := by
  have hp := pair_delta K ha h pos
  have hn := pair_delta K ha h neg
  rw [ite_eq_left (show pos (1 : Perm (Fin n)) from sign_one)] at hp
  rw [ite_eq_right (show ¬neg (1 : Perm (Fin n)) from fun e => e sign_one)] at hn
  exact virtual_positive _ _ ((action V a pos).perm K) μ (by omega) (by omega)

end Alternant

end Cumulants

end
end CommutingLifts
