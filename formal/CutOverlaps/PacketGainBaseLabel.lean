import CutOverlaps.PacketGainBaseCells

/-! Export arbitrary finite reports as natural number labels.
Only the image has to be finite. The middle and old reports are
priced separately, without dependence assumptions. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


variable {A I G J : Type*} [Fintype A]

theorem compress (f : A → I) :
    ∃ F : A → ℕ, ∀ a b, F a = F b ↔ f a = f b := by
  letI : Fintype (Set.range f) := Fintype.ofFinite _
  let e := Fintype.equivFin (Set.range f)
  refine ⟨fun a => (e ⟨f a,a,rfl⟩).val,fun a b => ?_⟩
  exact Fin.val_inj.trans (e.injective.eq_iff.trans Subtype.ext_iff)

def tripleLabel (r : A → I) (u : A → G) (v : A → J) (a : A) :=
  (r a,u a,v a)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem symbol_same {f : A → I} {F : A → J} (e : ∀ a b, F a = F b ↔ f a = f b) :
    symbol F = symbol f := by
  apply Cells.ext
  intro w
  ext z
  exact e (z 0) (w 0)

theorem symbol_triple (r : A → I) (u : A → G) (v : A → J) :
    symbol (tripleLabel r u v) = base (symbol r) (symbol u) (symbol v) := by
  apply Cells.ext
  intro w
  ext z
  change (r (z 0),u (z 0),v (z 0)) = (r (w 0),u (w 0),v (w 0)) ↔
    r (z 0) = r (w 0) ∧ u (z 0) = u (w 0) ∧ v (z 0) = v (w 0)
  simp only [Prod.mk.injEq]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R U V S₁ T : Cells Ω}

theorem label_cost (sr : S₁.refines R) (tv : T.refines V) :
    entropy μ univ (base S₁ U T) (base R U V) ≤
      entropy μ univ S₁ (blank _) + entropy μ univ T (blank _) -
        (entropy μ univ R (blank _) + entropy μ univ V (blank _)) := by
  have known : (base R U V).refines U := (snd R _).trans (fst _ _)
  have prior := Dictionary.Shared.pair μ S₁ (U.pair T) (base R U V)
  have rest := Dictionary.Shared.pair μ U T (base R U V)
  rw [Dictionary.Shared.known μ known,zero_add] at rest
  have first := entropy_mono μ MeasurableSet.univ S₁ (fst R (U.pair V))
  have second := entropy_mono μ MeasurableSet.univ T
    (show (base R U V).refines V from (snd R _).trans (snd _ _))
  rw [refinement_cost μ sr] at first
  rw [refinement_cost μ tv] at second
  unfold base at *
  linarith only [prior,rest,first,second]

end DistinctPressure.PacketGain
