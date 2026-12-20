import ChainOptima.Positive.Segment
import Mathlib.Algebra.BigOperators.Fin

/-! Two generating laws for the full family and a single finite
margin for every prescribed multiplier above one. -/

noncomputable section
namespace ChainOptima.Positive.Family

open SharpChain SharpChain.Sample MeasureTheory Module
open scoped Classical NNReal

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] [PartialOrder α] (C : Family E α)

theorem pair_eq {x y p : E} (hx : x ∈ C.cone) (hy : y ∈ C.cone) (hp : p ∈ C.cone)
    {a b : ℝ≥0} (he : ∀ S, C.mass S p = a*C.mass S x + b*C.mass S y) :
    C.law p = a • C.law x + b • C.law y := by
  ext1 S _
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [pair_real,← C.eval hp,← C.eval hx,← C.eval hy,he]

theorem pair_gap {x y : E} (hx : x ∈ C.cone) (hy : y ∈ C.cone) (a b : ℝ≥0) :
    ∃ e, DistanceGap (a • C.law x + b • C.law y) e := by
  have hp := C.add (C.scale a.coe_nonneg hx) (C.scale b.coe_nonneg hy)
  rw [← C.pair_eq hx hy hp (a := a) (b := b) (fun S => by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])]
  exact C.gap hp

variable [FiniteDimensional ℝ E]

theorem plane_generators (hd : finrank ℝ E ≤ 2) (hcl : IsClosed C.cone) :
    ∃ v : Fin 2 → E, (∀ i, v i ∈ C.cone) ∧ ∀ p ∈ C.cone,
      ∃ a : Fin 2 → ℝ≥0, C.law p = ∑ i, a i • C.law (v i) := by
  obtain ⟨x,hx,y,hy,h⟩ := C.two_coefficients hd hcl
  refine ⟨![x,y],?_,fun p hp => ?_⟩
  · intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact hx
    exact hy
  obtain ⟨a,b,he⟩ := h p hp
  refine ⟨![a,b],?_⟩
  rw [Fin.sum_univ_two]
  exact C.pair_eq hx hy hp he

variable [MeasurableSingletonClass α]

theorem plane_margin (hd : finrank ℝ E ≤ 2) (hcl : IsClosed C.cone)
    {L : ℝ} (hl : 1 < L) :
    ∃ F : Finset α, ∀ p ∈ C.cone, Margin F L (C.law p) := by
  obtain ⟨v,hv,he⟩ := C.plane_generators hd hcl
  have hg : ∀ a : Fin 2 → ℝ≥0, ∃ e, DistanceGap (∑ i, a i • C.law (v i)) e := by
    intro a
    rw [Fin.sum_univ_two]
    exact C.pair_gap (hv _) (hv _) _ _
  obtain ⟨F,hf⟩ := (cone_margin (fun i => C.law (v i)) hl).mp hg
  refine ⟨F,fun p hp => ?_⟩
  obtain ⟨a,ha⟩ := he p hp
  rw [ha]
  exact hf a

end ChainOptima.Positive.Family
