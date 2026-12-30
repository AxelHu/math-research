module
public import CommutingLifts.UnitCutsMixed
public import Mathlib.Data.Finset.Max

/-!
# Supports meeting every long interval product
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Contacts
variable {b l i j : ℕ} {S : Finset ℕ}

def Hits (b l : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ l+1 → ∃ i ∈ S, s ≤ i ∧ i < s+(b-l-1)

def Inner (b l i : ℕ) : Prop := l+1 ≤ i ∧ i ≤ b-l-1

def Double (b l i j : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ l ∧ 1 ≤ b-j ∧ b-j ≤ l ∧ l+1 ≤ i+(b-j)

theorem hit_inner (h : Inner b l i) (hi : i ∈ S) : Hits b l S := by
  intro s hs ht
  unfold Inner at h
  exact ⟨i,hi, by omega⟩

theorem hit_double (size : 2*l+3 ≤ b) (h : Double b l i j)
    (hi : i ∈ S) (hj : j ∈ S) : Hits b l S := by
  intro s hs ht
  unfold Double at h
  by_cases e : s ≤ i
  · exact ⟨i,hi, by omega⟩
  · exact ⟨j,hj, by omega⟩

theorem classify (size : 2*l+3 ≤ b) :
    Hits b l S ↔ (∃ i ∈ S, Inner b l i) ∨ (∃ i ∈ S, ∃ j ∈ S, Double b l i j) := by
  constructor
  · intro h
    by_cases e : ∃ i ∈ S, Inner b l i
    · exact Or.inl e
    right
    have absent (i : ℕ) (hi : i ∈ S) : ¬ (l+1 ≤ i ∧ i ≤ b-l-1) :=
      fun t => e ⟨i,hi,t⟩
    let A := S.filter fun i => 1 ≤ i ∧ i ≤ l
    obtain ⟨u,hu,hu1,hu2⟩ := h 1 le_rfl (by omega)
    have miss := absent u hu
    have ne : A.Nonempty := ⟨u, mem_filter.mpr ⟨hu, by omega⟩⟩
    let i := A.max' ne
    have hi : i ∈ A := max'_mem A ne
    obtain ⟨hi₀,hi₁,hi₂⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hj₁,hj₂⟩ := h (i+1) (by omega) (by omega)
    have high : l < j := by
      by_contra! low
      have hj' : j ∈ A := mem_filter.mpr ⟨hj, by omega⟩
      have : j ≤ i := le_max' A j hj'
      omega
    have miss' := absent j hj
    exact ⟨i,hi₀,j,hj,by unfold Double; omega⟩
  · rintro (⟨t,ht,p⟩ | ⟨s,hs,t,ht,p⟩)
    · exact hit_inner p ht
    · exact hit_double size p hs ht

theorem lengths (size : 2*l+3 ≤ b) (h : Double b l i j) :
    3 ≤ j-i ∧ l+1 ≤ i+(j-i) ∧ l+1 ≤ (j-i)+(b-j) := by
  unfold Double at h
  omega

theorem survives (h : Double b l i j) :
    i-1 < l ∧ i-1 < i ∧ l-1-(i-1) < b-j := by
  unfold Double at h
  omega

end Contacts

end UnitCuts

end
end CommutingLifts
