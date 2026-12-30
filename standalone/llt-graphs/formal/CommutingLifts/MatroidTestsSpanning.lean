module
public import CommutingLifts.MatroidTestsMobius
public import CommutingLifts.CumulantsConnectedExpansion

/-!
# From spanning edge selections to the normalized flat sum, including parallel copies
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Chains

namespace Flats

variable {s d : ℕ} {P : Type*} [SemilatticeInf P] [OrderTop P] [Fintype P]
    (F : Flats s d P)

open Polynomial Multigraph

variable {E : Type*} (x y : E → Clr s)

def spans (J : Finset E) : Prop := F.close (components x y J) = ⊤

omit [Fintype P] in
theorem lower (J : Finset E) (h : F.spans x y J) : d ≤ J.card := by
  obtain ⟨a,ha,hb⟩ := count_blocks x y J
  have he := F.gc.monotone_l ((components_le x y J a).mpr ha)
  rw [show F.close (components x y J) = ⊤ from h] at he
  have hh := F.large a (top_le_iff.mp he)
  omega

variable [Fintype E]

def spanning : ℤ[X] := ∑ J : Finset E with F.spans x y J, (X-1)^(J.card-d)

theorem expansion :
    (X-1)^d * F.spanning x y =
      F.mobius (fun a => (X : ℤ[X])^(internal x y a)) := by
  have he : (X-1)^d * F.spanning x y =
      ∑ J : Finset E with F.spans x y J, (X-1)^J.card := by
    rw [spanning,mul_sum]
    refine sum_congr rfl fun J h => ?_
    rw [← pow_add,add_tsub_cancel_of_le (F.lower x y J (mem_filter.mp h).2)]
  rw [he, sum_filter]
  simp_rw [binomial, sum_filter, ← Multigraph.components_le]
  rw [F.mobius_sum]
  refine sum_congr rfl fun J _ => ?_
  exact (F.cancel (components x y J) ((X-1)^J.card)).symm

omit [Fintype P] in
theorem spanning_eq_zero (h : ¬ F.spans x y univ) : F.spanning x y = 0 := by
  apply sum_eq_zero
  intro J hJ
  exfalso
  have he := (components_le x y J (components x y univ)).mpr
    (fun e _ => (components_le x y univ _).mp le_rfl e (mem_univ _))
  apply h
  exact top_le_iff.mp (le_trans (le_of_eq (show F.close (components x y J) = ⊤ from
    (mem_filter.mp hJ).2).symm) (F.gc.monotone_l he))

omit [Fintype P] in
theorem one_of_basis (h : F.spans x y univ) (hc : Fintype.card E = d) :
    F.spanning x y = 1 := by
  rw [spanning,sum_eq_single_of_mem univ (mem_filter.mpr ⟨mem_univ _,h⟩)]
  · rw [card_univ,hc,Nat.sub_self,pow_zero]
  · intro J hJ hn
    have hl := F.lower x y J (mem_filter.mp hJ).2
    exact (hn (eq_univ_of_card J (le_antisymm (card_le_univ _) (hc ▸ hl)))).elim

end Flats

end MatroidTests

end
end CommutingLifts
