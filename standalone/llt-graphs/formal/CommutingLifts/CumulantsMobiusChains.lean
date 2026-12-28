module

public import CommutingLifts.CumulantsTop

/-!
# The Möbius weight of the actual strict-chain complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace ChainWeight

open Chains Restrictions Finset
open scoped Classical

variable {s : ℕ}

/-- The same strict chains as in the complex, with unrestricted length. -/
abbrev Path (s : ℕ) := { l : List (Part s) // Good l.length l }

@[instance_reducible] def partType (s : ℕ) : Fintype (Part s) := by
  have := partitions_finite s
  exact Fintype.ofFinite _

theorem finite_lists (P : List (Part s) → Prop) (n : ℕ)
    (h : ∀ l, P l → l.length ≤ n) : Finite {l // P l} := by
  let := partType s
  apply Finite.of_injective (fun l : {l // P l} => fun i : Fin n => l.val[i.val]?)
  intro a b e
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact congrFun e ⟨i,hi⟩
  · rw [List.getElem?_eq_none ((h _ a.property).trans (le_of_not_gt hi)),
      List.getElem?_eq_none ((h _ b.property).trans (le_of_not_gt hi))]

@[instance_reducible] def cellType (s n : ℕ) : Fintype (Cell (Part s) n) := by
  have := finite_lists (s := s) (Good n) n (fun _ h => h.1.le)
  exact Fintype.ofFinite _

@[instance_reducible] def pathType (s : ℕ) : Fintype (Path s) := by
  have := finite_lists (s := s) (fun l => Good l.length l) (s+1) (fun _ h => chains_end h)
  exact Fintype.ofFinite _

attribute [local instance] pathType

@[instance_reducible] def first (l : Path s) := l.val.headD ⊤

def sign (l : Path s) : ℤ := (-1) ^ (l.val.length - 1)

/-- Euler weight at the least element of a chain. -/
def weight (p : Part s) : ℤ := ∑ l : Path s with first l = p, sign l

theorem len_pos (l : Path s) : 0 < l.val.length :=
  List.length_pos_iff.mpr l.property.nonempty

theorem prepend (p : Part s) (l : Path s) (h : p < first l) :
    Good (p :: l.val).length (p :: l.val) := by
  refine ⟨rfl, List.pairwise_cons.mpr ⟨?_, l.property.2.1⟩, List.mem_cons_of_mem _ l.property.2.2⟩
  intro a ha
  exact h.trans_le (l.property.start_le a ha)

/-- Above a proper partition, insertion of that partition cancels deletion. -/
theorem cancel (p : Part s) (hp : p ≠ ⊤) :
    (∑ l : Path s with p < first l, sign l) = -weight p := by
  rw [weight, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun l hl => ⟨p :: l.val, prepend p l (mem_filter.mp hl).2⟩) ?_ ?_ ?_ ?_
  · intro l _
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro a _ b _ h
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2
  · rintro ⟨l,hl⟩ h
    cases l with
    | nil => exact (hl.nonempty rfl).elim
    | cons a t =>
      have he : a = p := (mem_filter.mp h).2
      subst a
      obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp hl.2.1
      have ht := (List.mem_cons.mp hl.2.2).resolve_left (Ne.symm hp)
      have hg : Good t.length t := ⟨rfl,h₁,ht⟩
      have hi : p < t.headD ⊤ := by
        cases t with
        | nil => exact (hg.nonempty rfl).elim
        | cons b _ => exact h₀ b List.mem_cons_self
      exact ⟨⟨t,hg⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  · intro l _
    have he : (p :: l.val).length - 1 = l.val.length - 1 + 1 := by
      have := len_pos l
      rw [List.length_cons]
      omega
    unfold sign
    change (-1 : ℤ) ^ (l.val.length - 1) = -((-1) ^ ((p :: l.val).length - 1))
    rw [he,pow_succ,mul_neg_one,neg_neg]

theorem weight_top : weight (s := s) ⊤ = 1 := by
  let t : Path s := ⟨[⊤], by simp [Good]⟩
  have ht : t ∈ univ.filter (fun l : Path s => first l = ⊤) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [weight, Finset.sum_eq_single_of_mem t ht]
  · rfl
  · rintro ⟨l,h⟩ hm hn
    exfalso
    cases l with
    | nil => exact h.nonempty rfl
    | cons a l =>
      have ha : a = ⊤ := (mem_filter.mp hm).2
      subst a
      cases l with
      | nil => exact hn rfl
      | cons b _ =>
        have hb := (List.pairwise_cons.mp h.2.1).1 b List.mem_cons_self
        exact (not_lt_of_ge le_top) hb

variable [Fintype (Part s)]

theorem sum_above (p : Part s) (hp : p ≠ ⊤) :
    (∑ q : Part s with p ≤ q, weight q) = 0 := by
  have h : (∑ q : Part s with p ≤ q, weight q) =
      ∑ l : Path s with p ≤ first l, sign l := by
    unfold weight
    simp only [Finset.sum_filter _ sign]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp
  rw [h]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun l : Path s => first l = p)]
  have h₁ : ((univ.filter fun l : Path s => p ≤ first l).filter fun l => first l = p) =
      univ.filter (fun l : Path s => first l = p) := by
    ext l
    simp
    exact fun h => h.ge
  have h₂ : ((univ.filter fun l : Path s => p ≤ first l).filter fun l => ¬first l = p) =
      univ.filter (fun l : Path s => p < first l) := by
    ext l
    simp [lt_iff_le_and_ne, ne_comm]
  rw [h₁,h₂,cancel _ hp]
  exact add_neg_cancel _

/-- Sum the chain weight over a fiber of taking a common refinement. -/
def fiber (c p : Part s) : ℤ := ∑ q : Part s with q ⊓ c = p, weight q

theorem sum_fibers (c p : Part s) (hp : p ≤ c) (hc : c ≠ ⊤) :
    (∑ x : Part s with p ≤ x, fiber c x) = 0 := by
  rw [← sum_above p (fun h => hc (top_le_iff.mp (h ▸ hp)))]
  unfold fiber
  simp only [Finset.sum_filter _ weight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp [le_inf_iff,hp]

/-- Dual Weisner cancellation, directly for the Euler weights. -/
theorem weisner (c p : Part s) (hc : c ≠ ⊤) : fiber c p = 0 := by
  by_cases hp : p ≤ c
  · have h := sum_fibers c p hp hc
    have hm : p ∈ univ.filter (fun x : Part s => p ≤ x) := by simp
    rw [Finset.sum_eq_single_of_mem p hm] at h
    · exact h
    · intro x hx hne
      have hg : p < x := lt_of_le_of_ne (mem_filter.mp hx).2 (Ne.symm hne)
      have := block_drop _ _ hg
      exact weisner c x hc
  · apply Finset.sum_eq_zero
    intro x hx
    have h : x ⊓ c = p := (mem_filter.mp hx).2
    exact (hp (h ▸ inf_le_right)).elim
termination_by blocks p
decreasing_by assumption

end ChainWeight
end Cumulants

end
end CommutingLifts
