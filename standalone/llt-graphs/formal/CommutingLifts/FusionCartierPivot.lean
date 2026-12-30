module
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Normalized pivots and simultaneous minimization by a contracting product
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K ι κ : Type*} [Field K] [LinearOrder ι]

/-- Finite exponent columns, ordered from smaller to larger. -/
def Pivot (a : ι) (f : ι → K) : Prop :=
  f a = 1 ∧ ∀ i, a < i → f i = 0

def Below (f : ι → K) (w : ι → ℤ) (b : ℤ) : Prop :=
  ∀ i, f i ≠ 0 → w i ≤ b

def Best (S : Submodule K (ι → K)) (W : κ → ι → ℤ) (a : ι) (f : ι → K) : Prop :=
  f ∈ S ∧ Pivot a f ∧
    ∀ g ∈ S, Pivot a g → ∀ k b, Below g (W k) b → Below f (W k) b

/-- A contraction need only retain every old bound of the first input, and
improve a bound by one unit whenever the second input does strictly better. -/
def Contracts (S : Submodule K (ι → K)) (W : κ → ι → ℤ) : Prop :=
  ∀ a f, f ∈ S → Pivot a f → ∀ g, g ∈ S → Pivot a g →
    ∃ h ∈ S, Pivot a h ∧
      ∀ k b, Below f (W k) b →
        Below h (W k) b ∧ (Below g (W k) (b-1) → Below h (W k) (b-1))

variable [Fintype ι]

/-- The support inside all integral half-spaces containing it, restricted to the
given columns. There is no finiteness requirement on κ here. -/
def hull (W : κ → ι → ℤ) (f : ι → K) : Finset ι :=
  univ.filter fun i => ∀ k b, Below f (W k) b → W k i ≤ b

omit [LinearOrder ι] in
theorem mem_hull_iff {W : κ → ι → ℤ} {f : ι → K} {i : ι} :
    i ∈ hull W f ↔ ∀ k b, Below f (W k) b → W k i ≤ b := by
  simp [hull]

theorem pivot_max {f : ι → K} {a : ι} (ha : Pivot a f) (w : ι → ℤ) :
    ∃ i, f i ≠ 0 ∧ Below f w (w i) := by
  let s := univ.filter fun i => f i ≠ 0
  have ht : a ∈ s := mem_filter.mpr ⟨mem_univ _, by simp [ha.1]⟩
  obtain ⟨i, hi, h⟩ := s.exists_max_image w ⟨a, ht⟩
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => h j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem exists_best {S : Submodule K (ι → K)} {W : κ → ι → ℤ}
    (hc : Contracts S W) {a : ι} (ha : ∃ f ∈ S, Pivot a f) :
    ∃ f, Best S W a f := by
  let s := univ.filter fun t : Finset ι => ∃ f ∈ S, Pivot a f ∧ hull W f = t
  obtain ⟨x, hx, hxa⟩ := ha
  have hs : s.Nonempty :=
    ⟨hull W x, mem_filter.mpr ⟨mem_univ _, x, hx, hxa, rfl⟩⟩
  obtain ⟨t, ht, hmin⟩ := s.exists_min_image Finset.card hs
  obtain ⟨f, hf, hfa, rfl⟩ := (mem_filter.mp ht).2
  refine ⟨f, hf, hfa, ?_⟩
  intro g hg hga k b hgb
  obtain ⟨i, hi, hiMax⟩ := pivot_max hfa (W k)
  by_cases hi' : W k i ≤ b
  · exact fun j hj => (hiMax j hj).trans hi'
  obtain ⟨h, hh, hha, hprop⟩ := hc a f hf hfa g hg hga
  have hleft : hull W h ⊆ hull W f := by
    intro j hj
    exact mem_hull_iff.mpr fun k' b' hb' =>
      mem_hull_iff.mp hj k' b' (hprop k' b' hb').1
  have hcard : (hull W f).card ≤ (hull W h).card :=
    hmin _ (mem_filter.mpr ⟨mem_univ _, h, hh, hha, rfl⟩)
  have he := eq_of_subset_of_card_le hleft hcard
  have hmem : i ∈ hull W h := by
    rw [he]
    exact mem_hull_iff.mpr fun _ _ he' => he' i hi
  have hgain := (hprop k (W k i) hiMax).2 (fun j hj => by
    have := hgb j hj
    omega)
  have := mem_hull_iff.mp hmem k _ hgain
  omega

end FusionCartier

end
end CommutingLifts
