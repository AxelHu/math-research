import CutOverlaps.HistoryProfileGood

/-! Couple an arbitrary independent tail after a long product with
the exact stationary law. The shared prefix controls all short levels. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ]

theorem paired {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {f g : Ω → unitInterval} {P Q : Measure unitInterval}
    (left : MeasurePreserving f ρ P) (right : MeasurePreserving g ρ Q)
    (near : ∀ x, dist (f x) (g x) ≤ period v) :
    level P v ≤ level Q v + three := by
  let U := (bins v).read left.measurable
  let V := (bins v).read right.measurable
  have ls : Cells.Lists U V 3 := by
    intro x
    let d := digit v 0 (g x).val
    let choices (i : Fin 3) := {z | digit v 0 (f z).val = d + i.val - 1}
    refine ⟨Finset.univ.image choices,Finset.card_image_le.trans (by simp),?_⟩
    intro y hy
    have eq : digit v 0 (g y).val = d := (bins_eq v _ _).mp hy
    have h := near y
    rw [Subtype.dist_eq,Real.dist_eq] at h
    have high : digit v 0 (f y).val ≤ digit v 0 (g y).val + 1 := neighbor_le h
    rw [abs_sub_comm] at h
    have low : digit v 0 (g y).val ≤ digit v 0 (f y).val + 1 := neighbor_le h
    let i : Fin 3 := ⟨(digit v 0 (f y).val + 1 - d).toNat,by omega⟩
    have val : d + (i.val:ℤ) - 1 = digit v 0 (f y).val := by dsimp only [i]; omega
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    unfold choices
    rw [val]
    exact Set.ext (fun z => (bins_eq _ _ _).symm)
  have b := ls.price ρ (by decide) MeasurableSet.univ
  rw [probReal_univ,one_mul] at b
  rw [Tail.level,Tail.level,←pull left,←pull right]
  exact (expense U V).trans (add_le_add le_rfl b)

theorem long_compare (r : Draw G) (ρ : Measure unitInterval) [IsProbabilityMeasure ρ]
    (fix : stationary ρ r.avg) (deep : ∀ x, (n:ℝ) ≤ (r.piece x).cost)
    (ν : Measure Y) [IsProbabilityMeasure ν] (z : Y → unitInterval) (le : v ≤ n) :
    |level (observed (r.ν.prod ν) (run r.piece z)) v - level ρ v| ≤ three := by
  have first : MeasurePreserving (@Prod.fst r.A Y) (r.ν.prod ν) r.ν :=
    ⟨measurable_fst,Measure.fst_prod⟩
  have second : MeasurePreserving (@Prod.fst (r.A × Y) unitInterval)
      ((r.ν.prod ν).prod ρ) (r.ν.prod ν) := ⟨measurable_fst,Measure.fst_prod⟩
  have a := (projected (r.ν.prod ν) (run r.piece z)).comp second
  have b := (Draw.preserved ρ r fix).comp (first.prod (MeasurePreserving.id ρ))
  have near (x : (r.A × Y) × unitInterval) :
      dist ((r.piece x.1.1).act (z x.1.2)) ((r.piece x.1.1).act x.2) ≤ period v :=
    (Tail.span _ _ _).trans (Components.tolerance_anti ((Nat.cast_le.mpr le).trans (deep _)))
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (paired a b near),
    sub_le_iff_le_add'.mpr (paired b a (fun x => (dist_comm _ _).le.trans (near x)))⟩

end CutOverlaps.History.Profile
