import MovingExceptions.PinBlocks
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-! Choose actual anchors on a patch of any cardinality. We use the
dual-basis argument from ProductFibres.NormalRank in #166, here with
surjectivity on the entire pin space, without splitting off directions. -/
noncomputable section
namespace MovingExceptions.Pins
open Module Set Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem onto_evaluations (w : Fin n → E →L[ℝ] ℝ) (hw : LinearIndependent ℝ w) :
    Surjective (ContinuousLinearMap.pi w) := by
  classical
  let A := (ContinuousLinearMap.pi w).toLinearMap
  change Surjective A
  apply LinearMap.dualMap_injective_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  let b := Pi.basisFun ℝ (Fin n)
  have hz : (∑ i, u (b i) • w i) = 0 := by
    ext x
    have hx : u (A x) = 0 := congrArg (fun z : Module.Dual ℝ E => z x) hu
    have he := congrArg (fun y => u y) (b.sum_repr (A x))
    change u (∑ i, b.repr (A x) i • b i) = u (A x) at he
    rw [map_sum,hx] at he
    simp only [map_smul,smul_eq_mul,b,Pi.basisFun_repr] at he
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ContinuousLinearMap.zero_apply]
    exact (Finset.sum_congr rfl (fun i _ => mul_comm (u (b i)) (w i x))).trans he
  have h := linearIndependent_iff'.mp hw Finset.univ (fun i => u (b i)) hz
  exact b.ext fun i => h i (Finset.mem_univ _)

theorem select_anchors [FiniteDimensional ℝ E] {A : Type*} (w : A → E →L[ℝ] ℝ) (a : A)
    (h : n ≤ finrank ℝ (Submodule.span ℝ (Set.range (fun b => w b - w a)))) :
    ∃ t : Fin n → A, Surjective (ContinuousLinearMap.pi (fun j => w (t j) - w a)) := by
  classical
  let s := Set.range (fun b => w b - w a)
  obtain ⟨v,hv,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  let e := Fin.castLEEmb h
  have hr (j : Fin n) : v (e j) ∈ s := hv _
  choose t ht using hr
  refine ⟨t,onto_evaluations _ ?_⟩
  rw [show (fun j => w (t j) - w a) = v ∘ e from funext ht]
  exact hi.comp e e.injective

end MovingExceptions.Pins
