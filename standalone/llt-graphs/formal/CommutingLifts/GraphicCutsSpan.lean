module
public import CommutingLifts.GraphicCutsWitness

/-!
# Spanning the full space of polynomials with bounded formal translations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Shift

open MvPolynomial

variable {K : Type*} [CommRing K] {I : Type*}

/-- Possible coefficients at k after all lower coefficients have been
made zero in the chosen submodule. -/
def layer (W : Submodule K (Forms (Option I) K)) (k : ℕ) : Submodule K (Forms I K) where
  carrier := {g | ∃ f, X none ^ k * f ∈ W ∧ restrict K I f = g}
  zero_mem' := ⟨0, by simp, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g, by rw [mul_add]; exact W.add_mem hf hg, map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl⟩
    refine ⟨a • f, ?_, ?_⟩
    · rw [mul_smul_comm]; exact W.smul_mem _ hf
    · simp [smul_eq_C_mul, restrict]

def Complete (n : ℕ) (L : Square (Labels n)) (W : Submodule K (Form n K)) : Prop :=
  ∀ u, Accepted n L u → ∃ f ∈ W, First n u f

variable {n : ℕ} {L : Square (Labels (n+1))} {W : Submodule K (Form (n+1) K)}

theorem Complete.layer (hw : Complete (n+1) L W) (k : ℕ) (g : legal L k) :
    Complete n (project L k) (Shift.layer W k) := by
  intro u hu
  obtain ⟨f,hf,h⟩ := hw (k,u) ⟨g,hu⟩
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,⟨p,hp ▸ hf,rfl⟩,he⟩

variable [IsDomain K]

theorem layer_le (hs : Sym L) (hw : W ≤ space K (n+1) L) (k : ℕ) :
    layer W k ≤ space K n (project L k) := by
  rintro _ ⟨f,hf,rfl⟩
  by_cases e : f = 0
  · simp [e]
  · exact (shortcut (y := directions K n) hs e (hw hf)).2

theorem raise_degree (hs : Sym L) (hw : W ≤ space K (n+1) L)
    (hc : ∀ k, legal L k → space K n (project L k) ≤ layer W k)
    (r k : ℕ) (bound : L none (some (base n)) < k + r)
    (p : Form (n+1) K) (h : X none ^ k * p ∈ space K (n+1) L) :
    X none ^ k * p ∈ W := by
  induction r generalizing k p with
  | zero =>
    by_cases hz : p = 0
    · simp [hz]
    · have g := (shortcut (y := directions K n) hs hz h).1 (base n)
      omega
  | succ r ih =>
    by_cases hz : p = 0
    · simp [hz]
    obtain ⟨g,hr⟩ := shortcut (y := directions K n) hs hz h
    obtain ⟨q,hq,he⟩ := hc k g hr
    obtain ⟨z,hz'⟩ := divisible (g := p - q) (by rw [map_sub, he, sub_self])
    have eq : X none ^ (k+1) * z = X none ^ k * p - X none ^ k * q := by
      rw [pow_succ, mul_assoc, ← hz', mul_sub]
    have hh : X none ^ (k+1) * z ∈ space K (n+1) L := by
      rw [eq]
      exact Submodule.sub_mem _ h (hw hq)
    have hmem := ih (k+1) (by omega) z hh
    rw [eq] at hmem
    simpa using W.add_mem hmem hq

theorem spanning (n : ℕ) (L : Square (Labels n)) (hs : Sym L)
    (W : Submodule K (Form n K)) (hw : W ≤ space K n L) (hc : Complete n L W) :
    space K n L ≤ W := by
  induction n with
  | zero =>
    obtain ⟨f,hf,he⟩ := hc () True.intro
    change f = 1 at he
    subst f
    intro p _
    have e := W.smul_mem (isEmptyAlgEquiv K Empty p) hf
    rw [smul_eq_C_mul, mul_one, ← isEmptyAlgEquiv_symm_apply, AlgEquiv.symm_apply_apply] at e
    exact e
  | succ n ih =>
    intro p hp
    have hl (k : ℕ) (g : legal L k) : space K n (project L k) ≤ layer W k :=
      ih _ (hs.project k) _ (layer_le hs hw k) (hc.layer k g)
    simpa using raise_degree hs hw hl (L none (some (base n)) + 1) 0 (by omega) p (by simpa)

theorem span_poly (K : Type*) [CommRing K] [IsDomain K] (n : ℕ) (L : Square (Labels n))
    (h : Sym L) : Submodule.span K (Set.range (poly K h)) = space K n L := by
  have incl : Submodule.span K (Set.range (poly K h)) ≤ space K n L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact (poly_spec K h u).1
  apply le_antisymm incl
  apply spanning n L h _ incl
  intro u hu
  exact ⟨poly K h ⟨u,hu⟩, Submodule.subset_span (Set.mem_range_self _), (poly_spec K h ⟨u,hu⟩).2⟩

end Shift

end GraphicCuts

end
end CommutingLifts
