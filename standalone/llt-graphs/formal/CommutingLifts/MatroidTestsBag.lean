module
public import CommutingLifts.MatroidTestsMatroid

/-!
# Edge multiplicities and relabeling of inversion copies
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

variable {s d : ℕ}

abbrev Bag (s : ℕ) := Edge s → ℕ

namespace Bag

def one (e : Edge s) : Bag s := fun a => if e = a then 1 else 0

variable {I : Type*} [Fintype I]

def hist (tag : I → Edge s) : Bag s := ∑ i, one (tag i)

theorem fiber (tag : I → Edge s) (e : Edge s) :
    Fintype.card {i // tag i = e} = hist tag e := by
  rw [hist, Finset.sum_apply, Fintype.card_subtype]
  simp [one]

abbrev Numbered (m : Bag s) := (e : Edge s) × Fin (m e)

def relabel (tag : I → Edge s) : I ≃ Numbered (hist tag) :=
  (Equiv.sigmaFiberEquiv tag).symm.trans
    (Equiv.sigmaCongrRight fun e => Fintype.equivFinOfCardEq (fiber tag e))

@[simp] theorem label (tag : I → Edge s) (i : I) : (relabel tag i).1 = tag i := rfl

def used (m : Bag s) : Set (Edge s) := {e | 0 < m e}

theorem used_zero : used (0 : Bag s) = ∅ := by ext; simp [used]

theorem used_add (m n : Bag s) : used (m+n) = used m ∪ used n := by
  ext
  simp [used]

theorem used_one (e : Edge s) : used (one e) = {e} := by
  ext i
  by_cases h : e = i <;> simp [used, one, h, eq_comm]

theorem insert_one (e : Edge s) (m : Bag s) : used (one e + m) = insert e (used m) := by
  rw [used_add, used_one, Set.singleton_union]

theorem used_range (m : Bag s) : Set.range (Sigma.fst : Numbered m → _) = used m := by
  ext e
  exact ⟨by rintro ⟨⟨a,i⟩,rfl⟩; exact Nat.zero_lt_of_lt i.isLt,
    fun h => ⟨⟨e,⟨0,h⟩⟩,rfl⟩⟩

theorem hist_fst (m : Bag s) : hist (Sigma.fst : Numbered m → _) = m := by
  rw [hist, Fintype.sum_sigma]
  ext e
  simp [Finset.sum_apply, one]

end Bag

namespace OnPairs

open Bag

variable (A : OnPairs s d) {I J : Type*} [Fintype I] [Fintype J]

def good (tag : I → Edge s) (U : Finset I) : Prop :=
  A.M.closure (tag '' (U : Set I)) = A.M.E

def num (tag : I → Edge s) : ℤ :=
  ∑ U : Finset I, if A.good tag U then 1 else 0

def count (m : Bag s) : ℤ := A.num (Sigma.fst : Numbered m → _)

theorem num_eq (x : I → Edge s) (y : J → Edge s) (e : I ≃ J)
    (he : ∀ i, y (e i) = x i) : A.num x = A.num y := by
  unfold num
  refine Fintype.sum_equiv e.finsetCongr _ _ fun U => ?_
  have hg : A.good y (e.finsetCongr U) ↔ A.good x U := by
    rw [good, good, Equiv.finsetCongr_apply, coe_map, Set.image_image]
    simp only [Equiv.coe_toEmbedding, he]
  simp only [hg]

theorem as_hist (x : I → Edge s) : A.num x = A.count (hist x) :=
  A.num_eq x _ (relabel x) (label x)

open Polynomial

theorem at_two (x y : I → Clr s) :
    eval (2 : ℤ) (A.tutte x y) = A.count (hist fun i => s(x i,y i)) := by
  rw [← as_hist, tutte, num, eval_finsetSum, sum_filter]
  refine sum_congr rfl fun U _ => ?_
  have h : support x y U = ((fun i => s(x i,y i)) '' (U : Set I)) ∩ A.M.E := by
    rw [A.ground]
    ext e
    constructor
    · rintro ⟨i, hi, hne, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hne, trivial⟩
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      exact ⟨i, hi, h.1, rfl⟩
  rw [h, A.M.closure_inter_ground, good]
  norm_num

end OnPairs

end MatroidTests

end
end CommutingLifts
