module
public import CommutingLifts.MatroidTestsMasked
public import CommutingLifts.CumulantsDifference

/-!
# Mixed finite differences select every specified inversion copy
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Polynomial Cube Cube.Vertex

namespace Toggles

variable {n s d : ℕ} {I : Type*}

def active : ∀ {n : ℕ}, Vertex n → Fin n → Prop
  | 0, _ => Fin.elim0
  | _+1, bit b x => Fin.cases (b = false) (active x)

@[simp] theorem active_zero (b : Bool) (x : Vertex n) :
    active (bit b x) 0 ↔ b = false := Iff.rfl

@[simp] theorem active_succ (b : Bool) (x : Vertex n) (i : Fin n) :
    active (bit b x) i.succ ↔ active x i := by
  simp [active]

theorem disabled {x y : Vertex n} {i : Fin n} (e : Cube.Edge i x y) {j : Fin n} :
    active y j ↔ active x j ∧ j ≠ i := by
  induction e with
  | head => cases j using Fin.cases <;> simp
  | later b _ ih =>
    cases j using Fin.cases <;> simp [ih]
    exact fun _ h => Fin.succ_ne_zero _ h.symm

def allowed (f : Fin n → I) (U : Finset I) (x : Vertex n) :=
  ∀ i, f i ∈ U → active x i

theorem split (f : Fin (n+1) → I) (U : Finset I) (b : Bool) (x : Vertex n) :
    allowed f U (bit b x) ↔ (f 0 ∈ U → b = false) ∧ allowed (f ∘ Fin.succ) U x := by
  simp [allowed,Fin.forall_fin_succ]

/-- A selection survives the full difference exactly when all toggled
copies belong to it. There is no cardinality factor. -/
theorem survives {R : Type*} [AddCommGroup R] (f : Fin n → I) (U : Finset I) (r : R) :
    difference (fun x => if allowed f U x then r else 0) =
      if ∀ i, f i ∈ U then r else 0 := by
  induction n with
  | zero => simp [difference, allowed]
  | succ n ih =>
    rw [difference]
    by_cases h : f 0 ∈ U
    · simp only [split,h,forall_true_left, reduceCtorEq, false_and, true_and, ite_false,
        sub_zero, Fin.forall_fin_succ, ih, Function.comp_apply]
    · simp [split,h,difference_zero,Fin.forall_fin_succ]

variable [Fintype I] (A : OnPairs s d) (tag : I → Edge s)
    (f : Fin n → I) (m : Finset I)

def remaining (x : Vertex n) : Finset I :=
  m.filter fun e => ∀ i, f i = e → active x i

omit [Fintype I] in
theorem subset_iff (x : Vertex n) (U : Finset I) :
    U ⊆ remaining f m x ↔ U ⊆ m ∧ allowed f U x := by
  constructor
  · intro h
    exact ⟨fun _ he => (mem_filter.mp (h he)).1,
      fun i hi => (mem_filter.mp (h hi)).2 i rfl⟩
  · rintro ⟨hm,ha⟩ e he
    exact mem_filter.mpr ⟨hm he, fun i hi => ha i (hi.symm ▸ he)⟩

theorem selection :
    difference (fun x => A.masked tag (remaining f m x)) =
      ∑ U : Finset I, if U ⊆ m ∧ A.good tag U ∧ (∀ i, f i ∈ U)
        then (X-1)^(U.card-d) else 0 := by
  unfold OnPairs.masked
  rw [difference_sum]
  apply sum_congr rfl
  intro U _
  by_cases h : U ⊆ m ∧ A.good tag U
  · simp only [subset_iff, h.1, h.2, and_true, true_and, survives]
  by_cases hu : U ⊆ m
  · have hg : ¬A.good tag U := fun e => h ⟨hu,e⟩
    simp [hg, difference_zero]
  · simp [subset_iff, hu,difference_zero]

end Toggles

end MatroidTests

end
end CommutingLifts
