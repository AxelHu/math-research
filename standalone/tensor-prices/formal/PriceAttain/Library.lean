module

public import PriceAttain.Plateaux

/-! Independent activation of finitely many plateaux on a common list. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

open PhasePrices.Spectrum



/-- A triple specifies the register count needed for a plateau, its last
order, and its height, respectively. -/
abbrev Choice := ℕ × ℕ × ℕ

def envelope (F : Finset Choice) (j : ℕ) :=
  F.sup fun t => plateau t.2.1 t.2.2 j

theorem envelope_insert (t : Choice) (F : Finset Choice) (j : ℕ) :
    envelope (insert t F) j = max (plateau t.2.1 t.2.2 j) (envelope F j) := by
  rw [envelope, sup_insert]
  rfl

variable [Fintype K] [hp : Fact p.Prime] [CharP K p]

/-- All subsets of a finite collection can be activated independently.
A plateau built with b registers may be used with any m at least b. -/
theorem library (R : Finset Choice)
    (hR : ∀ t ∈ R, 0 < t.1 ∧ Model K p t.1 (plateau t.2.1 t.2.2)) :
    ∃ (Y : Type) (_ : Fintype Y) (S : Finset (Y → K)),
      2 ≤ Fintype.card Y ∧ Frame S ∧ ∀ (m : ℕ) (F : Finset Choice),
      F ⊆ R → (∀ t ∈ F, t.1 ≤ m) → Supports S p m (envelope F) := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨Y,hY,S,hy,hs,_⟩ := model_equal (K := K) (p := p) (m := 1) (d := 2) le_rfl
    refine ⟨Y,hY,S,hy,hs,fun _ F hF _ => ?_⟩
    have he := subset_empty.mp hF
    subst F
    exact supports_zero.congr (by intro j _; simp [envelope])
  | insert t R _ ih =>
    obtain ⟨Y,hY,S,hy,hs,hS⟩ := ih (fun v hv => hR v (mem_insert_of_mem hv))
    obtain ⟨ht,Z,hZ,T,_,hT,hg⟩ := hR t (mem_insert_self _ _)
    obtain ⟨U,hu,A,B,hA,hB⟩ := independent_merge hs hT
    refine ⟨Y ⊕ Z,inferInstance,U,by rw [Fintype.card_sum]; omega,hu,?_⟩
    intro m F hF hm
    by_cases h : t ∈ F
    · have he : F.erase t ⊆ R := by
        intro v hv
        exact (mem_insert.mp (hF (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
      have hf := hS m _ he (fun v hv => hm v (mem_erase.mp hv).2)
      have : NeZero t.1 := ⟨ht.ne'⟩
      refine (B.maximum A hB hA (hg.increase (hm t h)) hf).congr (fun j _ => ?_)
      rw [← envelope_insert,insert_erase h]
    have he : F ⊆ R := by
      intro v hv
      exact (mem_insert.mp (hF hv)).resolve_left (fun e => h (e ▸ hv))
    exact A.supports (hS _ _ he hm)

end PhasePrices.Attain
