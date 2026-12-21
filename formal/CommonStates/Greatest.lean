import CommonStates.Refine

/-!
# A greatest countable common readout

Take the same readout for every target. No separability assumption is
required on the spaces of observations. Absolute continuity is invoked
only to discard non-atomic readings, including those of a joint test.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v w z

variable {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]


namespace Readout

variable {p : Measure (X × Y)}


theorem recode {A : Set Codes} (hA : A.Countable) :
    ∃ (encode : Codes → ℕ) (decode : ℕ → Codes),
      Measurable encode ∧ ∀ c ∈ A, decode (encode c) = c := by
  classical
  letI := hA.toEncodable
  let enc (c : Codes) := if hc : c ∈ A then Encodable.encode (⟨c, hc⟩ : A) else 0
  let dec := Function.extend Encodable.encode (fun x : A => x.val) (fun _ => (0 : Codes))
  refine ⟨enc, dec, ?_, ?_⟩
  · intro B _
    by_cases hb : 0 ∈ B
    · apply MeasurableSet.of_compl
      apply Set.Countable.measurableSet
      apply hA.mono
      intro c hc
      by_contra h
      exact hc (show enc c ∈ B by simpa [enc, h] using hb)
    · apply Set.Countable.measurableSet
      apply hA.mono
      intro c hc
      by_contra h
      exact hb (by simpa [enc, h] using (show enc c ∈ B from hc))
  · intro c hc
    dsimp only [enc]
    rw [dif_pos hc]
    exact Encodable.encode_injective.extend_apply _ _ _

variable [IsProbabilityMeasure p]

theorem IsMinimal.determines {a : Readout p Codes} (ha : a.IsMinimal)
    (hp : p ≪ p.fst.prod p.snd) [MeasurableEq S] (b : Readout p S) :
    ∃ g : Codes → S, ∀ᵐ x ∂p, b.left x.1 = g (a.left x.1) := by
  classical
  letI : MeasurableEq (Codes × S) := measurableEq_pair
  have hpair := Joint.ae_atom p (a.pair b).mLeft (a.pair b).mRight (a.pair b).agree hp
  obtain ⟨x₀, _⟩ := hpair.exists
  let pos (c : Codes) (s : S) := (c, s) ∈ Joint.atoms p (a.pair b).left
  let g (c : Codes) := if h : ∃ s, pos c s then Classical.choose h else b.left x₀.1
  refine ⟨g, ?_⟩
  filter_upwards [hpair] with x hx
  have hh : ∃ s, pos (a.left x.1) s := ⟨b.left x.1, hx⟩
  dsimp only [g]
  rw [dif_pos hh]
  exact ha.unique b hx (Classical.choose_spec hh)

def Factors (a : Readout p S) (b : Readout p T) : Prop :=
  ∃ g : S → T, Measurable g ∧
    ∀ᵐ x ∂p, b.left x.1 = g (a.left x.1) ∧ b.right x.2 = g (a.right x.2)

def minimize (p : Measure (X × Y)) [IsProbabilityMeasure p] : Readout p Codes :=
  Classical.choose (minimal_exists p)

theorem labels_countable (a : Readout p Codes) : (Joint.atoms p a.left).Countable :=
  (Joint.experiment p a.mLeft a.mRight a.agree).countable_positive

def label (a : Readout p Codes) : Codes → ℕ :=
  Classical.choose (recode a.labels_countable)

theorem label_spec (a : Readout p Codes) :
    ∃ decode : ℕ → Codes, Measurable a.label ∧
      ∀ c ∈ Joint.atoms p a.left, decode (a.label c) = c :=
  Classical.choose_spec (recode a.labels_countable)

def greatest (p : Measure (X × Y)) [IsProbabilityMeasure p] : Readout p ℕ :=
  (minimize p).comp (minimize p).label (minimize p).label_spec.choose_spec.1

theorem greatest_factors (hp : p ≪ p.fst.prod p.snd) [MeasurableEq S]
    (b : Readout p S) : (greatest p).Factors b := by
  let a := minimize p
  have ha : a.IsMinimal := Classical.choose_spec (minimal_exists p)
  obtain ⟨g, hg⟩ := ha.determines hp b
  obtain ⟨dec, _, hd⟩ := a.label_spec
  refine ⟨g ∘ dec, measurable_of_countable _, ?_⟩
  filter_upwards [Joint.ae_atom p a.mLeft a.mRight a.agree hp, hg, a.agree, b.agree]
    with x hx hxg hxa hxb
  change b.left x.1 = g (dec (a.label (a.left x.1))) ∧
    b.right x.2 = g (dec (a.label (a.right x.2)))
  rw [← hxa, ← hxb, hd _ hx]
  exact ⟨hxg, hxg⟩

end Readout

end CommonStates
