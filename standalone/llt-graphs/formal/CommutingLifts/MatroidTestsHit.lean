module
public import CommutingLifts.MatroidTestsGroups

/-!
# Triangular inversion restricted to partitions meeting every group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions
attribute [local instance] ChainWeight.partType

namespace Groups

variable {s n : ℕ} (T : Groups s n)

def Hit (π : Part s) : Prop := ∀ i, ¬Disjoint (T.group i) (edges π)

theorem coarser {π ρ : Part s} (h : π ≤ ρ) (hp : T.Hit π) : T.Hit ρ :=
  fun i he => hp i (he.mono_right (edges_le.mpr h))

theorem contains {π : Part s} (hp : T.Hit π) :
    ∃ x, T.transversal x ∧ Set.range x ⊆ edges π := by
  choose x hx hx' using fun i => Set.not_disjoint_iff.mp (hp i)
  refine ⟨x,hx,?_⟩
  rintro _ ⟨i,rfl⟩
  exact hx' i

end Groups

namespace Flats
variable {s d e n : ℕ} {P Q : Type*}
    [SemilatticeInf P] [OrderTop P] [Fintype P]
    [SemilatticeInf Q] [OrderTop Q] [Fintype Q]
    (B : Flats s d P) (C : Flats s e Q)
    {T : Groups s n} {R : Type*} [AddCommGroup R]

def spike (π : Part s) (v : R) (ρ : Part s) := if π = ρ then v else 0

theorem zeta (π : Part s) (v : R) :
    (∑ ρ : Part s with π ≤ ρ, B.mobius (spike ρ v)) = if B.close π = ⊤ then v else 0 := by
  rw [← B.mobius_sum _ (fun ρ => spike ρ v),← B.cancel π v]
  exact congrArg B.mobius (funext fun a => by simp [spike])

variable (h : ∀ π, T.Hit π → (B.close π = ⊤ ↔ C.close π = ⊤))
include h

theorem agree_spike (π : Part s) (hp : T.Hit π) (v : R) :
    B.mobius (spike π v) = C.mobius (spike π v) := by
  induction π using (wellFounded_gt (α := Part s)).induction with
  | h π ih =>
    have he := (B.zeta π v).trans ((if_congr (h π hp) rfl rfl).trans (C.zeta π v).symm)
    let U := univ.filter (fun ρ : Part s => π ≤ ρ)
    have hm : π ∈ U := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    rw [← add_sum_erase _ _ hm,← add_sum_erase _ (fun a => C.mobius (spike a v)) hm] at he
    have rest : ∑ ρ ∈ U.erase π, B.mobius (spike ρ v) =
        ∑ ρ ∈ U.erase π, C.mobius (spike ρ v) := by
      refine sum_congr rfl fun ρ hr => ?_
      obtain ⟨hn,hρ⟩ := mem_erase.mp hr
      have hl := (mem_filter.mp hρ).2
      exact ih ρ (lt_of_le_of_ne hl hn.symm) (T.coarser hl hp)
    rw [rest] at he
    exact add_right_cancel he

theorem agree (f : Part s → R) (hf : ∀ π, ¬ T.Hit π → f π = 0) :
    B.mobius f = C.mobius f := by
  have he : f = (fun a => ∑ π, spike π (f π) a) := funext fun a => by simp [spike]
  rw [he,B.mobius_sum _ (fun π => spike π (f π)),C.mobius_sum _ (fun π => spike π (f π))]
  refine sum_congr rfl fun π _ => ?_
  by_cases hp : T.Hit π
  · exact agree_spike B C h π hp _
  · simp [hf π hp,mobius,spike]

end Flats

end MatroidTests

end
end CommutingLifts
