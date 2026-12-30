module
public import CommutingLifts.MatroidTestsEuler

/-!
# Flat Möbius cancellation by insertion of the first element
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

variable {M : Type*} [AddCommGroup M]

def above (p : P) (v : M) (i : ℕ) :=
  ∑ l : Cell P (i+1) with p < l.val.headD ⊤, v

def equal (p : P) (v : M) (i : ℕ) :=
  ∑ l : Cell P (i+1) with p = l.val.headD ⊤, v

omit [Fintype P] in
theorem prepend {i : ℕ} (p : P) (l : Cell P (i+1)) (h : p < l.val.headD ⊤) :
    Good (i+2) (p :: l.val) :=
  ⟨by rw [List.length_cons,l.prop.1],
    List.pairwise_cons.mpr ⟨fun a ha => h.trans_le (l.prop.start_le a ha), l.prop.2.1⟩,
    List.mem_cons_of_mem _ l.prop.2.2⟩

theorem insert_head (p : P) (v : M) (i : ℕ) :
    above p v i = equal p v (i+1) := by
  unfold above equal
  apply sum_bij (fun l hl => ⟨p :: l.val, prepend p l (mem_filter.mp hl).2⟩)
  · intro l _
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro a _ b _ h
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2
  · rintro ⟨l,hl⟩ h
    cases l with
    | nil => exact (hl.nonempty rfl).elim
    | cons a l =>
      have he : p = a := (mem_filter.mp h).2
      subst a
      have hlen : (p :: l).length = i + 2 := hl.1
      have ht : l.length = i + 1 := Nat.succ.inj hlen
      obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hl.2.1
      have hlt : p < l.headD ⊤ := by
        cases l with
        | nil => simp at ht
        | cons b l => exact ha b List.mem_cons_self
      have hn : ⊤ ≠ p := fun he => (not_lt_of_ge le_top) (he ▸ hlt : ⊤ < l.headD ⊤)
      have hg : Good (i+1) l := ⟨ht,hb,(List.mem_cons.mp hl.2.2).resolve_left hn⟩
      exact ⟨⟨l,hg⟩, mem_filter.mpr ⟨mem_univ _,hlt⟩, rfl⟩
  · exact fun _ _ => rfl

theorem first (p : P) (v : M) :
    equal p v 0 = if p = ⊤ then v else 0 := by
  rw [equal, sum_filter, sum_eq_single_of_mem (topCell P) (mem_univ _)]
  · rfl
  · exact fun l _ hn => (hn (only_cell l)).elim

include F in
theorem last (p : P) (v : M) : above p v d = 0 := by
  apply sum_eq_zero
  intro l h
  have he := F.chains_end (prepend p l (mem_filter.mp h).2)
  omega

theorem split_sum (p : P) (v : M) (i : ℕ) :
    (∑ l : Cell P (i+1), if p ≤ l.val.headD ⊤ then v else 0) =
      above p v i + equal p v i := by
  rw [above, equal, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases h : p = l.val.headD ⊤
  · simp [h]
  · simp only [lt_iff_le_and_ne, ne_eq, h, not_false_eq_true, and_true, ite_false, add_zero]

theorem cancel (p : Part s) (v : M) :
    F.mobius (fun a => if p ≤ a then v else 0) =
      if F.close p = ⊤ then v else 0 := by
  rw [mobius]
  simp_rw [← F.gc _ _, split_sum, smul_add]
  rw [sum_add_distrib, sum_range_succ, F.last, smul_zero, add_zero,
    sum_range_succ', first, pow_zero, one_smul]
  simp_rw [← insert_head, pow_succ', mul_smul, neg_one_smul]
  rw [sum_neg_distrib, add_neg_cancel_left]

end Flats

end MatroidTests

end
end CommutingLifts
