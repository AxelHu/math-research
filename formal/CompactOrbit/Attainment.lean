import CompactOrbit.Projectors
import CompactOrbit.Strict

/-!
# Attaining the component formula

We use lower semicontinuity only on the dimension profile, never on the exact
entropy rate. The reduction chooses a proper invariant plane of least defect.
-/

namespace CompactOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Matrix lower semicontinuity is stated for column spaces, i.e. after transpose. -/
structure Profile (F : Submodule ℝ E → ℝ) : Prop where
  zero : F ⊥ = 0
  mono : Monotone F
  increment : ∀ {U V}, U ≤ V → F V ≤ dim V - dim U + F U
  lsc : LowerSemicontinuous (fun A : Op E => F (plane A))

/-- The infimum supplied by the entropy argument on the identity component. -/
def ComponentInf (G : Subgroup (E ≃ₗ[ℝ] E)) (F R : Submodule ℝ E → ℝ) : Prop :=
  ∀ P, Stable G P →
    IsGLB ((fun Q => dim P - dim Q + R Q) '' {Q | Stable G Q ∧ Q ≤ P}) (F P)

variable {G : Subgroup (E ≃ₗ[ℝ] E)} {F R : Submodule ℝ E → ℝ}
  {P Q : Submodule ℝ E}

theorem Profile.cap (p : Profile F) (V : Submodule ℝ E) : F V ≤ dim V := by
  simpa [p.zero] using p.increment (bot_le : ⊥ ≤ V)

theorem Profile.le_cost (p : Profile F) (V Q : Submodule ℝ E) :
    F V ≤ cost F V Q := by
  have hi := p.increment (show V ⊓ Q ≤ V from inf_le_left)
  exact hi.trans (add_le_add_right (p.mono (show V ⊓ Q ≤ Q from inf_le_right)) _)

theorem ComponentInf.upper (c : ComponentInf G F R) (hQ : Stable G Q) : F Q ≤ R Q := by
  simpa using (c Q hQ).1 (show dim Q - dim Q + R Q ∈
    (fun W => dim Q - dim W + R W) '' {W | Stable G W ∧ W ≤ Q} from
    ⟨Q, ⟨hQ, le_rfl⟩, rfl⟩)

theorem ComponentInf.proper (c : ComponentInf G F R) (hP : Stable G P)
    (hl : F P < R P) : ∃ Q, Stable G Q ∧ Q < P := by
  by_contra h
  apply hl.not_ge
  refine (c P hP).2 ?_
  rintro _ ⟨W, ⟨hw, hwp⟩, rfl⟩
  have he : W = P := hwp.eq_or_lt.resolve_right fun ht => h ⟨W, hw, ht⟩
  simp [he]

variable [FiniteDimensional ℝ E]

/-- A compact model of the proper G-invariant subspaces below P. -/
def smaller (G : Subgroup (E ≃ₗ[ℝ] E)) (P : Submodule ℝ E) : Set (Op E) :=
  ((projectors E ∩ invariantOps G) ∩ inside P) ∩ {A | tr A + 1 ≤ dim P}

theorem compact_smaller (G : Subgroup (E ≃ₗ[ℝ] E)) (P : Submodule ℝ E) :
    IsCompact (smaller G P) :=
  (((compact_projectors (E := E)).inter_right (closed_invariantOps G)).inter_right
    (closed_inside P)).inter_right (isClosed_le (continuous_tr.add continuous_const) continuous_const)

theorem smaller_iff {A : Op E} :
    A ∈ smaller G P ↔ A ∈ projectors E ∧ Stable G (plane A) ∧ plane A < P := by
  constructor
  · rintro ⟨⟨⟨hA, hi⟩, hin⟩, ht⟩
    change tr A + 1 ≤ dim P at ht
    rw [tr_eq_dim hA] at ht
    refine ⟨hA, (invariant_iff hA).mp hi, lt_of_le_of_ne (inside_iff.mp hin) ?_⟩
    intro he
    rw [he] at ht
    linarith
  · rintro ⟨hA, hi, hlt⟩
    exact ⟨⟨⟨hA, (invariant_iff hA).mpr hi⟩, inside_iff.mpr hlt.le⟩,
      by change tr A + 1 ≤ dim P; rw [tr_eq_dim hA]; exact dim_step hlt⟩

theorem smaller_projection (hQ : Stable G Q) (hl : Q < P) :
    Q.starProjection ∈ smaller G P := by
  rw [smaller_iff, plane_projection]
  exact ⟨projection_mem _, hQ, hl⟩

theorem Profile.min_proper (p : Profile F) (hne : ∃ Q, Stable G Q ∧ Q < P) :
    ∃ W, Stable G W ∧ W < P ∧ ∀ Q, Stable G Q → Q < P →
      F W - dim W ≤ F Q - dim Q := by
  obtain ⟨U, hu, hlt⟩ := hne
  have hs := p.lsc.add (continuous_tr (E := E)).neg.lowerSemicontinuous
  obtain ⟨A, ha, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨U.starProjection, smaller_projection hu hlt⟩ (compact_smaller G P)
    (hs.lowerSemicontinuousOn _)
  obtain ⟨hA, hi, hl⟩ := smaller_iff.mp ha
  refine ⟨plane A, hi, hl, ?_⟩
  intro Q hQ hq
  have he := hmin (smaller_projection hQ hq)
  simpa only [Set.mem_setOf_eq, tr_eq_dim hA, tr_eq_dim (projection_mem Q), plane_projection,
    sub_eq_add_neg] using he

theorem ComponentInf.step (c : ComponentInf G F R) (p : Profile F)
    (hP : Stable G P) (hl : F P < R P) :
    ∃ W, Stable G W ∧ W < P ∧ F P = dim P - dim W + F W := by
  obtain ⟨W, hw, hwp, hmin⟩ := p.min_proper (c.proper hP hl)
  refine ⟨W, hw, hwp, le_antisymm (p.increment hwp.le) ?_⟩
  have hlower : min (R P) (dim P - dim W + F W) ≤ F P := by
    refine (c P hP).2 ?_
    rintro _ ⟨Q, ⟨hq, hqp⟩, rfl⟩
    change _ ≤ dim P - dim Q + R Q
    rcases hqp.eq_or_lt with he | ht
    · rw [he, sub_self, zero_add]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (by linarith [hmin Q hq ht, c.upper hq])
  exact (min_le_iff.mp hlower).resolve_left hl.not_ge

/-- The component infimum is attained, by strict rank descent. -/
theorem ComponentInf.attains (c : ComponentInf G F R) (p : Profile F)
    (P : Submodule ℝ E) (hP : Stable G P) :
    ∃ Q, Stable G Q ∧ Q ≤ P ∧ F P = dim P - dim Q + R Q := by
  rcases (c.upper hP).eq_or_lt with he | hl
  · exact ⟨P, hP, le_rfl, by simpa using he⟩
  obtain ⟨W, hw, hwp, hstep⟩ := c.step p hP hl
  obtain ⟨Q, hq, hqw, hcost⟩ := c.attains p W hw
  exact ⟨Q, hq, hqw.trans hwp.le, by linarith⟩
termination_by Module.finrank ℝ P
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hwp

end CompactOrbit
