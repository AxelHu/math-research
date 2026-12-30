module
public import CommutingLifts.ForestSquares
public import CommutingLifts.Adjoin

/-!
# Descent from the entrywise Frobenius twist on a forest
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix Tensor

namespace Network

variable {E V I K : Type*} [Field K] [Fintype I]

open Adjoin

variable {R : Type*} [CommRing R] {f : R →+* K} {s t : E → V}

lemma compatible_map {T : Type*} [CommRing T] (g : K →+* T) {A : V → Matrix I I K}
    (h : Compatible s t A) : Compatible s t (fun v => (A v).map g) := by
  intro i
  change (A (s i)).map g * (A (t i)).map g = (A (t i)).map g * (A (s i)).map g
  rw [← Matrix.map_mul,← Matrix.map_mul,(h i).eq]

theorem descend_family (hf : Thickening f) (a : R) [Fact (¬ IsSquare (f a))]
    {A : V → Matrix I I K} (h : Lifts (reduction f a) s t
      (fun v => (A v).map (includeRoot (f a)))) : Lifts f s t A := by
  obtain ⟨B,hb,hc⟩ := h
  have hv := fun v => above (hb v)
  exact ⟨fun v => (B v).map (constant a),fun v => (hv v).1,
    fun i => commutes hf (hv _).2 (hv _).2 (hc i)⟩

variable [Fintype V] [Fintype E] [CharP K 2]

theorem lift_pending (hc : Cuts s t) (n : ℕ) (hf : Thickening f) {A : V → Matrix I I K}
    (h : Compatible s t A) (l : List K) (hl : l.length = n)
    (hs : ∀ v i j, Pending l (A v i j)) : Lifts f s t A := by
  induction n generalizing R K with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp hl
    apply squares_only hf hc h
    simpa [Pending,he] using hs
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons x l =>
      have he : l.length = n := Nat.succ.inj hl
      by_cases hx : IsSquare x
      · apply ih hf h l he
        intro v i j
        rcases hs v i j with hh|hh
        · exact Or.inl hh
        · rcases List.mem_cons.mp hh with heq|hm
          · exact Or.inl (heq ▸ hx)
          · exact Or.inr hm
      · obtain ⟨a,rfl⟩ := hf.onto x
        have fact : Fact (¬ IsSquare (f a)) := ⟨hx⟩
        have char : CharP (Root (f a)) 2 :=
          charP_of_injective_ringHom (f := includeRoot (f a))
            QuadraticAlgebra.algebraMap_injective 2
        apply descend_family hf a
        exact ih (extension hf a) (compatible_map (includeRoot (f a)) h)
          (l.map (includeRoot (f a))) (by rw [List.length_map,he])
          (fun v i j => remove_head _ _ _ (hs v i j))

/-- Simultaneous lifting on a finite edge system in which each edge
is separated from all others by a cut. -/
theorem lift_cuts (hf : Thickening f) (hc : Cuts s t)
    {A : V → Matrix I I K} (h : Compatible s t A) : Lifts f s t A := by
  let entries := (Finset.univ : Finset (V × I × I)).toList.map
    (fun p => A p.1 p.2.1 p.2.2)
  apply lift_pending hc _ hf h entries rfl
  intro v i j
  exact Or.inr (List.mem_map.mpr ⟨(v,i,j), Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)

end Network

end
end CommutingLifts
