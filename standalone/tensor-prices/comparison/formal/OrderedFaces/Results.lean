module

public import OrderedFaces.Power

@[expose] public section

/-!
# An alphabet-independent criterion
-/

noncomputable section
namespace OrderedPhases.Power.Faces

open Transfer Fibers

variable {X J D E : Type} [Fintype X] [Fintype J]
  (L : J → X → D) {R : J → X → E}

theorem return_power (f : Recodes L R) (g : Recodes R L)
    (h : Unrestricted R) : Unrestricted L := by
  obtain ⟨c, hc, hu, hp⟩ := h
  refine ⟨c, hc, hu, ?_⟩
  intro I _ _ μ q
  have hv (i : I) : value L (μ i) (q i) = value R (μ i) (q i) :=
    le_antisymm (g.value_le _ _) (f.value_le _ _)
  have hj : joint L μ q = joint R μ q :=
    le_antisymm ((g.strings I).value_le _ _) ((f.strings I).value_le _ _)
  simpa only [hv, hj] using hp I μ q

variable [DecidableEq D]

omit [Fintype J] in
theorem return_relations [DecidableEq E] (f : Recodes L R) (g : Recodes R L) :
    relations L ≤ relations R := by
  intro z hz
  rw [mem_relations] at hz ⊢
  intro j s
  by_cases h : ∃ x, R j x = s
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨u, hu⟩ := f j
    obtain ⟨v, hv⟩ := g j
    have he (y : X) : R j y = R j x ↔ L j y = L j x :=
      ⟨fun ht => by rw [hv y, hv x, ht], fun ht => by rw [hu y, hu x, ht]⟩
    simp only [he]
    exact hz j _
  push Not at h
  simp [h]

variable [DecidableEq X] [Nonempty J]

theorem criterion (S : Finset (Face X)) (hc : Covers L S) :
    Unrestricted L ↔ References L S := by
  classical
  refine ⟨reference_necessary L S, fun h => ?_⟩
  cases isEmpty_or_nonempty D with
  | inl h' =>
    let : Fintype D := Fintype.ofIsEmpty
    exact (finite_criterion L S hc).mpr h
  | inr h' =>
    obtain ⟨T, f, g⟩ := finite_alphabet L
    have he := le_antisymm (return_relations L f g) (return_relations T g f)
    have hc' : Covers T S := by simpa only [Covers, he] using hc
    apply return_power L f g
    apply (finite_criterion T S hc').mpr
    intro A hA
    obtain ⟨t, ht, hu, hb⟩ := h A hA
    exact ⟨t, ht, hu, recode L (flat A) f g hb⟩

theorem circuits_iff : Unrestricted L ↔
    ∀ A : Face X, Circuit (relations L) A.val →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ OnLaw L (flat A) t := by
  classical
  let S : Finset (Face X) := Finset.univ.filter fun A => Circuit (relations L) A.val
  have hc : Covers L S := fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩
  rw [criterion L S hc]
  simp [References, S]

omit [DecidableEq D] in
theorem faces_iff : Unrestricted L ↔
    ∀ A : Face X, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ OnLaw L (flat A) t := by
  classical
  rw [criterion L Finset.univ (fun _ _ => Finset.mem_univ _)]
  simp [References]

end OrderedPhases.Power.Faces
