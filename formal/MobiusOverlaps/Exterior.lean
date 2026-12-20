import MobiusOverlaps.Replacement

/-! The outside observation contains every coordinate except the
chosen interval. Its law and its joint mass with the prescribed
word are mutually absolutely continuous. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts

abbrev Exterior (A : Type*) (b : ℤ) (a : ℕ) :=
  {j : ℤ // j < b ∨ b+a ≤ j} → A

variable {A : Type*} {a : ℕ}

def outside (b : ℤ) (a : ℕ) (x : Path A) : Exterior A b a := fun i => x i.val

theorem unchanged (b : ℤ) (v : Word A a) :
    outside b a ∘ replaceWord b v = outside b a := by
  funext x i
  have h := i.property
  simp only [Function.comp_apply,outside,replaceWord,dif_neg (by omega : ¬(b ≤ i.val ∧ i.val < b+a))]

variable [MeasurableSpace A]

theorem measurable_outside (b : ℤ) (a : ℕ) : Measurable (outside (A := A) b a) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

abbrev exteriorSigma (A : Type*) [MeasurableSpace A] (b : ℤ) (a : ℕ) :
    MeasurableSpace (Path A) := MeasurableSpace.comap (outside b a) inferInstance

theorem exterior_le (b : ℤ) (a : ℕ) : exteriorSigma A b a ≤ (inferInstance : MeasurableSpace (Path A)) :=
  (measurable_outside b a).comap_le

namespace Process

variable [MeasurableSingletonClass A] [Countable A] (p : Process A)
  {b : ℤ} {v : Word A a}

theorem exterior_equivalence (hv : p.law (occurrence b v) ≠ 0) :
    p.law.map (outside b a) ≪ (p.law.restrict (occurrence b v)).map (outside b a) ∧
    (p.law.restrict (occurrence b v)).map (outside b a) ≪ p.law.map (outside b a) := by
  have h := p.replacement_equivalent hv
  have m := measurable_outside (A := A) b a
  have c := h.1.map m
  have d := h.2.map m
  rw [Measure.map_map m (measurable_replaceWord _ _),unchanged] at c d
  exact ⟨c,d⟩

theorem density_positive (hv : p.law (occurrence b v) ≠ 0) :
    ∀ᵐ z ∂p.law.map (outside b a),
      0 < ((p.law.restrict (occurrence b v)).map (outside b a)).rnDeriv
        (p.law.map (outside b a)) z :=
  Measure.rnDeriv_pos' (p.exterior_equivalence hv).1

theorem outside_null (hv : p.law (occurrence b v) ≠ 0)
    {S : Set (Path A)} (hs : MeasurableSet[exteriorSigma A b a] S)
    (h : p.law (S ∩ occurrence b v) = 0) : p.law S = 0 := by
  obtain ⟨T,ht,rfl⟩ := hs
  have m := measurable_outside (A := A) b a
  rw [←Measure.map_apply m ht]
  apply (p.exterior_equivalence hv).1
  rw [Measure.map_apply m ht,Measure.restrict_apply (ht.preimage m)]
  exact h

end Process
end MobiusOverlaps.Cuts
