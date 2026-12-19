import EllipticTraces.Count
import Mathlib.Data.Finset.Powerset

/-! Relabel the pole indices 0,2,3,...,m as 0,1,2,...,m-1.
The quadratic leading terms in the paper forbid repeated indices,
adjacent pairs, and the additional pair 0,2 in these new labels. -/
namespace EllipticTraces
open Finset

def standard (m q : ℕ) : Finset (Finset ℕ) :=
  ((range m).powersetCard q).filter fun s =>
    (∀ a ∈ s, a+1 ∉ s) ∧ (0 ∈ s → 2 ∉ s)

theorem mem_standard {m q : ℕ} {s : Finset ℕ} :
    s ∈ standard m q ↔
      (∀ a ∈ s, a < m) ∧ s.card = q ∧ (∀ a ∈ s, a+1 ∉ s) ∧ (0 ∈ s → 2 ∉ s) := by
  simp only [standard, mem_filter, mem_powersetCard, subset_iff, mem_range, and_assoc]

theorem away {m q : ℕ} {s : Finset ℕ} (h : s ∈ standard m q) (n : ℕ) (hn : m ≤ n) :
    n ∉ s := fun a => (Nat.not_lt.mpr hn) ((mem_standard.mp h).1 n a)

theorem decompose (m q : ℕ) (hm : 2 ≤ m) :
    standard (m+2) (q+1) =
      standard (m+1) (q+1) ∪ (standard m q).image (insert (m+1)) := by
  ext s
  rw [mem_union, mem_image]
  constructor
  · intro h
    obtain ⟨bd,size,adj,extra⟩ := mem_standard.mp h
    by_cases last : m+1 ∈ s
    · right
      have prev : m ∉ s := fun hs => adj m hs last
      refine ⟨s.erase (m+1), mem_standard.mpr ⟨?_,?_,?_,?_⟩, insert_erase last⟩
      · intro a ha
        obtain ⟨ne,mem⟩ := mem_erase.mp ha
        have := bd a mem
        have neq : a ≠ m := by rintro rfl; exact prev mem
        omega
      · rw [card_erase_of_mem last, size, Nat.add_sub_cancel]
      · intro a ha hb
        exact adj a (mem_of_mem_erase ha) (mem_of_mem_erase hb)
      · intro ha hb
        exact extra (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    · left
      refine mem_standard.mpr ⟨?_,size,adj,extra⟩
      intro a ha
      have := bd a ha
      have ne : a ≠ m+1 := by rintro rfl; exact last ha
      omega
  · rintro (h|⟨t,ht,rfl⟩)
    · obtain ⟨bd,size,adj,extra⟩ := mem_standard.mp h
      exact mem_standard.mpr ⟨fun a ha => Nat.lt_succ_of_lt (bd a ha),size,adj,extra⟩
    · obtain ⟨bd,size,adj,extra⟩ := mem_standard.mp ht
      refine mem_standard.mpr ⟨?_,?_,?_,?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha'
        · omega
        · have := bd a ha'
          omega
      · rw [card_insert_of_notMem (away ht (m+1) (by omega)), size]
      · intro a ha hb
        rcases mem_insert.mp ha with rfl|ha'
        · rcases mem_insert.mp hb with eq|hb'
          · omega
          · exact away ht _ (by omega) hb'
        · rcases mem_insert.mp hb with eq|hb'
          · have := bd a ha'
            omega
          · exact adj a ha' hb'
      · intro ha hb
        exact extra ((mem_insert.mp ha).resolve_left (by omega))
          ((mem_insert.mp hb).resolve_left (by omega))

theorem standard_step (m q : ℕ) (hm : 2 ≤ m) :
    (standard (m+2) (q+1)).card =
      (standard (m+1) (q+1)).card + (standard m q).card := by
  rw [decompose m q hm, card_union_of_disjoint]
  · congr 1
    apply card_image_iff.mpr
    intro s hs t ht eq
    have eq' := congrArg (fun r : Finset ℕ => r.erase (m+1)) eq
    dsimp only at eq'
    rw [erase_insert (away hs _ (by omega)), erase_insert (away ht _ (by omega))] at eq'
    exact eq'
  · rw [disjoint_left]
    intro s hs him
    obtain ⟨t,_,rfl⟩ := mem_image.mp him
    exact away hs _ le_rfl (mem_insert_self _ _)

end EllipticTraces
