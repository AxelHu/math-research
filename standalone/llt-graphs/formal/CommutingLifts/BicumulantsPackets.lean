module
public import CommutingLifts.BicumulantsWeight

/-!
# Removing one denominator by a bijection on invariant monomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Scale

variable {s : ℕ} (A : Scale s) (S : Finset (Fin s)) (a d : Bi) (i : Fin s)

def unitExp : Fin s →₀ ℕ := Finsupp.single i (A.order i)

def step := A.mass (A.unitExp i)

theorem step_axis :
    A.step i = if A.axis i then (A.order i,0) else (0,A.order i) := by
  unfold step unitExp mass
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
  · simp
    split <;> rfl
  · intro j _ h
    simp [h]
  · simp
  · intro j _ h
    simp [h]
  · simp

def stop (m : Fin s →₀ ℕ) := ∀ j ∈ S, m j = 0

def count : ℤ := ∑ m : A.Mon a d with stop S m.val, (1 : ℤ)

theorem count_empty : A.count ∅ a d = Fintype.card (A.Mon a d) := by
  simp [count,stop]

theorem count_all : A.count univ a d = if a = d then 1 else 0 := by
  have h (m : A.Mon a d) (hm : stop univ m.val) : m.val = 0 := by
    ext j
    exact hm j (mem_univ _)
  by_cases he : a = d
  · subst d
    have h0 : A.fits a a 0 := by simp [fits,fixed]
    let t : A.Mon a a := ⟨0,h0⟩
    rw [count,sum_eq_single_of_mem t (by simp [stop,t]),ite_eq_left rfl]
    intro m hm hn
    exact False.elim (hn (Subtype.ext (h m (mem_filter.mp hm).2)))
  · rw [count,ite_eq_right he]
    refine sum_eq_zero fun m hm => ?_
    have hh := m.property.2
    rw [h m (mem_filter.mp hm).2, mass_zero,add_zero] at hh
    contradiction

theorem fixed_unit : A.fixed (A.unitExp i) := by
  intro j
  by_cases he : j = i
  · subst j
    simp [unitExp]
  · simp [unitExp,he]

theorem move_unit (m : Fin s →₀ ℕ) :
    A.fits a (A.step i + d) (A.unitExp i + m) ↔ A.fits a d m := by
  have ht : A.fits a (a + A.step i) (A.unitExp i) := ⟨A.fixed_unit i,rfl⟩
  rw [A.cancel ht]
  simp only [fits, add_comm a (A.step i),add_assoc,add_right_inj]

def bump (m : A.Mon a d) : A.Mon a (A.step i + d) :=
  ⟨A.unitExp i + m.val,(A.move_unit a d i m.val).mpr m.property⟩

theorem paid (m : A.Mon a d) (hp : m.val i ≠ 0) :
    ∃ n, A.unitExp i + n = m.val := by
  have h : A.unitExp i ≤ m.val :=
    Finsupp.single_le_iff.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (m.property.1 i))
  obtain ⟨n,hn⟩ := exists_add_of_le h
  exact ⟨n,hn.symm⟩

theorem stop_add (hi : i ∉ S) (m : Fin s →₀ ℕ) :
    stop S (A.unitExp i + m) ↔ stop S m := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hn : j ≠ i := by rintro rfl; contradiction
  simp [unitExp,hn]

theorem count_step (hi : i ∉ S) :
    A.count (insert i S) a (A.step i + d) = A.count S a (A.step i + d) - A.count S a d := by
  let U := univ.filter (fun m : A.Mon a (A.step i + d) => stop S m.val)
  have hf : (univ.filter fun m : A.Mon a (A.step i + d) => stop (insert i S) m.val) =
      U.filter (fun m => m.val i = 0) := by
    ext m
    unfold U
    rw [mem_filter,mem_filter,mem_filter]
    simp [stop,and_comm]
  have he : A.count S a d = ∑ m ∈ U with ¬ m.val i = 0, (1 : ℤ) := by
    apply sum_bij (fun m _ => A.bump a d i m)
    · intro m hm
      have hi' := A.pos i
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · exact (A.stop_add S i hi _).mpr (mem_filter.mp hm).2
      · simp only [bump,add_apply,unitExp,Finsupp.single_eq_same]
        omega
    · intro m _ n _ he
      exact Subtype.ext (add_left_cancel (congrArg Subtype.val he))
    · intro m hm
      obtain ⟨h,hp⟩ := mem_filter.mp hm
      obtain ⟨n,hn⟩ := A.paid _ _ i m hp
      have hn' : A.fits a (A.step i + d) (A.unitExp i + n) := hn.symm ▸ m.property
      refine ⟨⟨n,(A.move_unit a d i n).mp hn'⟩,?_,Subtype.ext hn⟩
      exact mem_filter.mpr ⟨mem_univ _,(A.stop_add S i hi n).mp
        (by rw [hn]; exact (mem_filter.mp h).2)⟩
    · intros
      rfl
  rw [he,eq_sub_iff_add_eq,count,hf,sum_filter_add_sum_filter_not]
  rfl

theorem count_low (hl : ∀ u, A.step i + u ≠ d) :
    A.count (insert i S) a d = A.count S a d := by
  have hz (m : A.Mon a d) : m.val i = 0 := by
    by_contra hp
    obtain ⟨n,hn⟩ := A.paid a d i m hp
    have he := m.property.2
    rw [← hn, mass_add,add_left_comm] at he
    exact hl (a + A.mass n) he
  unfold count
  apply sum_congr _ (fun _ _ => rfl)
  ext m
  rw [mem_filter,mem_filter]
  simp [stop,hz]

end Scale

end Bicumulants

end
end CommutingLifts
