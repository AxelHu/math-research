module
public import CommutingLifts.CumulantsSchurPolynomial

/-!
# A finite positive sum over precisely the partitions of the required size
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Finset MvPolynomial
open scoped Classical
variable {n : ℕ} {R : Type*} [CommRing R]

def partitions (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => range (d+1))).filter
    (fun a => Antitone a ∧ ∑ i, a i = d)

theorem member {d : ℕ} {a : Fin n → ℕ} :
    a ∈ partitions n d ↔ Antitone a ∧ ∑ i, a i = d := by
  refine (mem_filter.trans ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr ?_,h⟩⟩)
  intro i
  exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum
    (f := a) (fun j _ => Nat.zero_le _) (mem_univ i)).trans_eq h.2))

variable [IsDomain R] [CharZero R] {F : MvPolynomial (Fin n) R}

theorem positive_expansion {V P : Type*} [Fintype V] [Zero P]
    (lift : P → R) (w : (V → Fin n) → R) {d : R} (hd : d ≠ 0)
    (he : enumerate w = C d * F) (hf : Symmetric F)
    (hc : ∀ a, Antitone a → ∃ p, schurCoeff a F = lift p) :
    ∃ p : (Fin n → ℕ) → P,
      (∀ a, Antitone a → schurCoeff a F = lift (p a)) ∧
      F = ∑ a ∈ partitions n (Fintype.card V), C (lift (p a)) * schurPoly R a := by
  have hp (a : Fin n → ℕ) : ∃ t, Antitone a → schurCoeff a F = lift t := by
    by_cases h : Antitone a
    · obtain ⟨t,ht⟩ := hc a h
      exact ⟨t, fun _ => ht⟩
    exact ⟨0, fun e => (h e).elim⟩
  choose p h using hp
  refine ⟨p,h,(schur_expansion hf).trans ?_⟩
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro a ha hne
    have hn : (∑ i, a i) ≠ Fintype.card V :=
      fun hz => hne (member.mpr ⟨(mem_filter.mp ha).2,hz⟩)
    have hz := coefficient w a
    rw [he,zero_of_size _ hn,schurCoeff,mul_left_comm,coeff_C_mul] at hz
    rw [schurCoeff,(mul_eq_zero.mp hz).resolve_left hd,map_zero,zero_mul]
  · intro a ha hne
    have hm := (member.mp ha).1
    have hz : schurCoeff a F = 0 := by
      by_contra e
      exact hne (shape_of_coeff _ hm e)
    rw [← h a hm,hz,map_zero,zero_mul]
  · exact fun a _ ha => by rw [h a (member.mp ha).1]

end Alternant

end Cumulants

end
end CommutingLifts
