import ChainOptima.Positive.Model
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The evaluations of arbitrary sets are equicontinuous on the cone.
Only the linearity of their restrictions and finiteness of the measures
are assumed. Outside the cone no positivity assumption is needed. -/

noncomputable section
namespace ChainOptima.Positive.Family

open SharpChain SharpChain.Sample MeasureTheory Module
open scoped Classical Topology

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] [PartialOrder α] (C : Family E α)

theorem mass_bounded {p : E} (hp : p ∈ Submodule.span ℝ C.cone) :
    ∃ b : ℝ, ∀ S : Set α, ‖C.mass S p‖ ≤ b := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    refine ⟨(C.law x).real Set.univ,fun S => ?_⟩
    rw [C.eval hx,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Set.subset_univ _)
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨b,hb⟩ := ix
    obtain ⟨c,hc⟩ := iy
    refine ⟨b+c,fun S => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hb _) (hc _))
  | smul a x _ ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨‖a‖*b,fun S => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

variable [FiniteDimensional ℝ E]

theorem uniform_eval {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ev : ι → (V →L[ℝ] ℝ))
    (he : ∀ x : V, ∃ b : ℝ, ∀ i, ‖ev i x‖ ≤ b) :
    ∃ K : ℝ, ∀ i, ∀ z : V, ‖ev i z‖ ≤ K*‖z‖ := by
  let v := Module.finBasis ℝ V
  choose B hb using (fun i => he (v i))
  let M := ∑ i, |B i|
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Fintype.card (Fin (finrank ℝ V)) • ‖v.equivFunL.toContinuousLinearMap‖ * M,?_⟩
  intro S z
  apply ((ev S).le_opNorm z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply v.opNorm_le hm
  intro i
  exact (hb i S).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

theorem mass_lipschitz :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ C.cone, ∀ q ∈ C.cone, ∀ S : Set α,
      ‖C.mass S p - C.mass S q‖ ≤ L * dist p q := by
  let V := Submodule.span ℝ C.cone
  let ev : Set α → (V →L[ℝ] ℝ) := fun S => ((C.mass S).comp V.subtype).toContinuousLinearMap
  have hu := uniform_eval ev (fun x => C.mass_bounded x.2)
  obtain ⟨K,hK⟩ := hu
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),fun p hp q hq S => ?_⟩
  let u : V := ⟨p,Submodule.subset_span hp⟩
  let w : V := ⟨q,Submodule.subset_span hq⟩
  have hh := hK S (u-w)
  rw [map_sub] at hh
  rw [dist_eq_norm]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem near {p : E} (hp : p ∈ C.cone) :
    ∃ U ∈ 𝓝 p, ∀ q ∈ C.cone, q ∈ U → ∀ T, BestChain (C.law q) T →
      BestChain (C.law p) T := by
  obtain ⟨L,hl,he⟩ := C.mass_lipschitz
  obtain ⟨e,hgap⟩ := C.gap hp
  obtain ⟨A,ha⟩ := hgap.attained
  have hpos : 0 < 2*L := mul_pos zero_lt_two hl
  refine ⟨Metric.ball p (e/(2*L)),Metric.ball_mem_nhds _ (div_pos hgap.pos hpos),?_⟩
  intro q hq hu T ht
  have hb := (lt_div_iff₀ hpos).mp (Metric.mem_ball.mp hu)
  rw [dist_comm q p] at hb
  have hs (S : Set α) := he p hp q hq S
  have hh (S : Set α) : |(C.law p).real S - (C.law q).real S| ≤ L*dist p q := by
    rw [← C.eval hp,← C.eval hq,← Real.norm_eq_abs]
    exact hs S
  apply hgap.gap T ht.1
  rw [← ha.2]
  linarith only [hb,(abs_le.mp (hh (T:Set α)ᶜ)).2,(abs_le.mp (hh (A:Set α)ᶜ)).1,
    ht.compare A ha.1]

end ChainOptima.Positive.Family
