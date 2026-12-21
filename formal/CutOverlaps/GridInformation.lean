import CutOverlaps.LetterChain
import CutOverlaps.IndependentPieces

/-! Transferring information about the test observation. The
past and the auxiliary shift may be arbitrarily fine finite
readings. Their sizes never occur in the bound. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν Q : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] [IsFiniteMeasure ν]
    {C D : ℝ} {W F H J S Y B Z P : Cells Ω}

theorem first_block (wf : W.refines F) (jh : J.refines H)
    (sep : Separate Q W ((J.pair S).pair Y)) (hc : 0 ≤ C) (dom : Dominates Q ν C) :
    cmi ν W H F ≤ C / Real.log 2 := by
  refine le_trans (cmi_report ν wf) ?_
  have inc : ((blank Ω).pair ((J.pair S).pair Y)).refines H :=
    fun x _ h => jh x h.2.1.1
  exact (cmi_right ν inc).trans (sep.bounded hc dom)

theorem observation (wf : W.refines F)
    (future : Separate Q W ((J.pair S).pair Y))
    (past : Separate Q P ((S.pair B).pair (W.pair J)))
    (hc : 0 ≤ C) (dom : Dominates Q ν C) (hd : 0 ≤ D) (act : Dominates μ ν D)
    {cost u : ℝ} (coarse : entropy ν univ B (F.pair ((J.pair S).pair Y)) ≤ cost)
    (price : cmi μ (W.pair J) Z ((P.pair S).pair B) ≤ u) :
    cmi ν W ((J.pair S).pair Z) F ≤
      C / Real.log 2 + cost + C / Real.log 2 + D*(u + 1/Real.log 2) := by
  have transfer := (cmi_comparison hd act (W.pair J) Z ((P.pair S).pair B)).trans
    (mul_le_mul_of_nonneg_left (add_le_add price le_rfl) hd)
  exact (cmi_observation ν wf J S Y B Z P).trans
    (add_le_add (add_le_add (add_le_add (future.bounded hc dom) coarse)
      (past.bounded hc dom)) transfer)

variable {V L : Cells Ω}

theorem resolved_ae (ν : Measure Ω) [IsFiniteMeasure ν] {V R : Cells Ω}
    (h : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, y ∈ R.atPoint x → y ∈ V.atPoint x) :
    entropy ν univ V R = 0 := by
  rw [entropy,setIntegral_univ]
  have eq : score ν univ V R =ᵐ[ν] (fun _ => (0:ℝ)) := by
    filter_upwards [h] with x hx
    have same : (R.pair V).atPoint x =ᵐ[ν] R.atPoint x := by
      filter_upwards [hx] with y hy
      exact propext ⟨fun a => a.1,fun a => ⟨a,hy a⟩⟩
    simp only [score,pointCost,univ_inter,measureReal_def,measure_congr same,sub_self]
  rw [integral_congr_ae eq,integral_zero]

theorem leaf_covers (wv : W.refines V)
    (covered : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν,
      y ∈ ((F.pair H).pair L).atPoint x → y ∈ V.atPoint x) :
    entropy ν univ V F ≤ cmi ν W H F + entropy ν univ L (F.pair H) := by
  have a := cmi_weaken (X := V) (Y := H) ν ((F.snd W).trans wv)
  have b := balance ν univ V (F.pair H) L
  have u := entropy_nonneg ν MeasurableSet.univ L ((F.pair H).pair V)
  have z := resolved_ae ν covered
  rw [cmi] at a
  linarith only [a,b,u,z]

end CutOverlaps.Cells
