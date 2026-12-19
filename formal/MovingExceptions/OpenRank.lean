import MovingExceptions.Pivots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Linear independence over an extension field is open when the
parameters vary in finite-dimensional real spaces. There is no topology
at all on the field of analytic fractions. -/
namespace MovingExceptions
open Module Submodule Filter Topology

variable {ι W K E : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E]

theorem continuous_finite_multilinear (f : MultilinearMap ℝ (fun _ : ι => W) ℝ) :
    Continuous f := by
  classical
  let b := finBasis ℝ W
  let c (x : ι → W) (i : ι) (j : Fin (finrank ℝ W)) := b.coord j (x i)
  have he (x : ι → W) : f x =
      ∑ a : ι → Fin (finrank ℝ W), (∏ i, c x i (a i)) • f (fun i => b (a i)) := by
    have hv : (fun i => ∑ j, c x i j • b j) = x := funext fun i => b.sum_repr (x i)
    calc
      f x = f (fun i => ∑ j, c x i j • b j) := congrArg f hv.symm
      _ = ∑ a : ι → Fin (finrank ℝ W), f (fun i => c x i (a i) • b (a i)) :=
        f.map_sum (fun i j => c x i j • b j)
      _ = _ := Finset.sum_congr rfl fun a _ =>
        f.map_smul_univ (fun i => c x i (a i)) (fun i => b (a i))
  rw [funext he]
  apply continuous_finset_sum
  intro a _
  apply Continuous.smul _ continuous_const
  apply continuous_finset_prod
  exact fun i _ => (b.coord (a i)).continuous_of_finiteDimensional.comp (continuous_apply i)

omit [Algebra ℝ K] [Module ℝ E] [IsScalarTower ℝ K E] in
theorem coordinates_of_independent [DecidableEq ι] (v : ι → E) (hi : LinearIndependent K v) :
    ∃ g : E →ₗ[K] (ι → K), ∀ i, g (v i) = Pi.single i 1 := by
  let A := Fintype.linearCombination K v
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro c hc
    exact funext (Fintype.linearIndependent_iff.mp hi c hc)
  obtain ⟨g,hg⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨g,fun i => ?_⟩
  have h := LinearMap.congr_fun hg (Pi.single i 1)
  simpa [A,Fintype.linearCombination_apply_single] using h

theorem open_independent {α : Type*} {l : Filter α}
    (T : ι → W →ₗ[ℝ] E) (x : ι → W) (y : α → ι → W)
    (hy : Tendsto y l (𝓝 x))
    (hi : LinearIndependent K (fun i => T i (x i))) :
    ∀ᶠ a in l, LinearIndependent K (fun i => T i (y a i)) := by
  classical
  obtain ⟨g,hg⟩ := coordinates_of_independent _ hi
  obtain ⟨e,he⟩ := Projective.exists_dual_eq_one ℝ (one_ne_zero (α := K))
  let f : MultilinearMap ℝ (fun _ : ι => W) ℝ :=
    e.compMultilinearMap ((Matrix.detRowAlternating.toMultilinearMap.restrictScalars ℝ).compLinearMap
      (fun i => (g.restrictScalars ℝ).comp (T i)))
  let M (z : ι → W) : Matrix ι ι K := Matrix.of fun i => g (T i (z i))
  have hm : M x = 1 := by
    ext i j
    simp [M,hg,Matrix.one_apply,Pi.single_apply,eq_comm]
  have hf : f x ≠ 0 := by
    change e (M x).det ≠ 0
    rw [hm,Matrix.det_one,he]
    exact one_ne_zero
  have hl := (continuous_finite_multilinear f).continuousAt.tendsto.comp hy
  filter_upwards [hl.eventually_ne hf] with a ha
  have hdet : (M (y a)).det ≠ 0 := by
    intro h0
    apply ha
    change e (M (y a)).det = 0
    rw [h0,map_zero]
  exact LinearIndependent.of_comp g (Matrix.linearIndependent_rows_of_det_ne_zero hdet)

end MovingExceptions
