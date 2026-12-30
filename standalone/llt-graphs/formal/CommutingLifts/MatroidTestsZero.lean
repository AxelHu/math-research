module
public import CommutingLifts.MatroidTestsTheorems

/-!
# Rank zero is the ordinary shifted LLT polynomial, including empty alphabets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Grid Stock Polynomial Alternant

namespace Flats

variable {s n : ℕ} {V C T L : Type*}
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [LinearOrder L] {g : Grid V C T} (D : g.Setting s)
    {P : Type*} [SemilatticeInf P] [OrderTop P] [Fintype P] (F : Flats s 0 P)

attribute [local instance] ChainWeight.partType

def oneBlock : g.Setting 0 := ⟨fun _ => none, D.b, D.ok⟩

theorem mobius_zero {W : Type*} [AddCommGroup W] (f : Part s → W) :
    F.mobius f = f ⊤ := by
  rw [mobius, Finset.sum_range_one, pow_zero, one_smul]
  rw [sum_eq_single_of_mem (topCell P) (mem_univ _)]
  · exact congrArg f F.top
  · exact fun l _ hl => (hl (only_cell l)).elim

theorem weight_zero (u : V → Fin n) : F.weight D u = D.value ⊤ u := by
  have he := F.denominator D u
  rwa [pow_zero,one_mul,F.mobius_zero] at he

theorem weighted_zero (u : V → Fin n) :
    (oneBlock D).weighted u = D.value ⊤ u := by
  have hall (a : Part 0) : a = ⊤ := by
    apply top_unique
    intro i j _
    rw [Subsingleton.elim i j]
  rw [Grid.Setting.weighted, sum_eq_single_of_mem ⊤ (mem_univ _)]
  · rw [Series.mu,ChainWeight.one_block]
    have ht : (oneBlock D).total ⊤ u = D.total ⊤ u := by
      unfold Grid.Setting.total
      refine sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (by trivial), ite_eq_left (by trivial)]
      rfl
    simp [Grid.Setting.value,ht]
  · exact fun a _ hn => (hn (hall a)).elim

theorem test_zero (n : ℕ) : F.test D n = (oneBlock D).cumulant n := by
  have he := (oneBlock D).normalization n
  rw [Grid.Setting.raw_eq,pow_zero,map_one,one_mul] at he
  rw [← he,test]
  exact congrArg enumerate (funext fun u =>
    (F.weight_zero D u).trans (weighted_zero D u).symm)

theorem positive_zero (n : ℕ) : Positive (Fintype.card V) (F.test D n) := by
  rw [F.test_zero]
  exact (oneBlock D).schur_positive n

theorem symmetric_zero (n : ℕ) : Symmetric (F.test D n) := by
  have he := (oneBlock D).normalization n
  rw [pow_zero,map_one,one_mul] at he
  rw [F.test_zero,← he]
  exact (oneBlock D).symmetric n

theorem difference_zero {Q : Type*} [SemilatticeInf Q] [OrderTop Q] [Fintype Q]
    (G : Flats s 0 Q) (n : ℕ) :
    Positive (Fintype.card V) (F.test D n - G.test D n) := by
  rw [F.test_zero,G.test_zero,sub_self]
  refine ⟨fun _ => 0,?_,?_⟩
  · intro a _
    simp [schurCoeff]
  · simp

end Flats

end MatroidTests

end
end CommutingLifts
