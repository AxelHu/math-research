import HolomorphicOverlaps.PlaneFactor

/-!
# Component labels formed from the actual prefix histories
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Guard Relation Set

variable {I : Type*} [Fintype I] {E : I → Prop} {p : I → I} {P : I → ℂ → ℂ}
  {K : Set ℂ} {r : ℝ} {C : Cut I}

def Knows (E : I → Prop) (p : I → I) (P : I → ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∀ i, E i → ∀ j, E j → p i = p j → EqOn (P i) (P j) K

/-- The restriction is taken only after conditioning on success. -/
def view (P : I → ℂ → ℂ) (K : Set ℂ) (i : I) : K → ℂ := fun z => P i z

def views [Fintype I] (E : I → Prop) (P : I → ℂ → ℂ) (K : Set ℂ) : Finset (K → ℂ) :=
  codes E (view P K)

structure Binning (E : I → Prop) (p : I → I) (P : I → ℂ → ℂ)
    (K : Set ℂ) (r : ℝ) (C : Cut I) : Prop where
  input : C.past = p
  nearby : ∀ i, E i → ∀ j, E j → (∀ z ∈ K, ‖P j z - P i z‖ ≤ r) → C.label i = C.label j
  span : ∀ i, E i → ∀ j, E j → C.label i = C.label j →
    ∀ z ∈ K, ‖P j z - P i z‖ ≤ (views E P K).card * r

theorem Knows.cut [Nonempty I] (h : Knows E p P K) (hr : 0 ≤ r) :
    ∃ C, Binning E p P K r C := by
  let R (i j : I) := E i ∧ E j ∧ ∀ z ∈ K, ‖P j z - P i z‖ ≤ r
  have hs : Symmetric R := by
    intro i j h
    exact ⟨h.2.1, h.1, fun z hz => (norm_sub_rev _ _).trans_le (h.2.2 z hz)⟩
  obtain ⟨label, hl⟩ := components hs
  have hc (i : I) (hi : E i) (j : I) (hj : E j) (he : p i = p j) :
      label i = label j := by
    apply (hl i j).mpr
    refine .single ⟨hi, hj, ?_⟩
    intro z hz
    rw [h i hi j hj he hz, sub_self, norm_zero]
    exact hr
  obtain ⟨classify, hf⟩ := factor E p label hc
  let C : Cut I := ⟨p, classify⟩
  have eq (i : I) (hi : E i) : C.label i = label i := hf i hi
  refine ⟨C, rfl, ?_, ?_⟩
  · intro i hi j hj hu
    rw [eq i hi, eq j hj]
    exact (hl i j).mpr (.single ⟨hi, hj, hu⟩)
  · intro i hi j hj hh z hz
    rw [eq i hi, eq j hj] at hh
    exact displacement (x := fun t => P t z) (code := view P K) hr hi
      (fun _ _ _ _ he => congrFun he ⟨z,hz⟩)
      (fun a b h' => ⟨h'.2.1, h'.2.2 z hz⟩) ((hl i j).mp hh)

end HolomorphicOverlaps.History
