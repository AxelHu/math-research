import MovingExceptions.LocalSlice
import MovingExceptions.OpenRank
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Selecting a maximal family of scalar derivatives and a fixed
coordinate minor, with no regularity hypothesis on the rank locus. -/
namespace MovingExceptions

open Module Submodule Filter Topology

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

noncomputable def gradientRow (f : (σ → ℝ) → ℝ) (a : σ → ℝ) (i : σ) :=
  fderiv ℝ f a (Pi.single i 1)

noncomputable def gradientSpace (A : Set ((σ → ℝ) → ℝ)) (a : σ → ℝ) :=
  span ℝ ((fun f => gradientRow f a) '' A)

theorem gradient_eval (f : (σ → ℝ) → ℝ) (a v : σ → ℝ) :
    fderiv ℝ f a v = ∑ i, v i * gradientRow f a i := by
  have hv : ∑ i, v i • (Pi.single i (1:ℝ) : σ → ℝ) = v := by
    simpa only [← Pi.single_smul',smul_eq_mul,mul_one] using
      (Finset.univ_sum_single (M := fun _ => ℝ) v)
  conv => lhs; arg 2; rw [← hv]
  simp [map_sum,gradientRow]

theorem maximum_gradient (A : Set ((σ → ℝ) → ℝ)) :
    ∃ a, ∀ x, finrank ℝ (gradientSpace A x) ≤ finrank ℝ (gradientSpace A a) := by
  let r x := finrank ℝ (gradientSpace A x)
  have hf : (Set.range r).Finite := by
    apply (Set.finite_Iic (finrank ℝ (σ → ℝ))).subset
    rintro _ ⟨x,rfl⟩
    exact (gradientSpace A x).finrank_le
  obtain ⟨_,⟨a,rfl⟩,h⟩ := Set.exists_max_image _ id hf (Set.range_nonempty r)
  exact ⟨a,fun x => h _ (Set.mem_range_self x)⟩

theorem gradient_basis (A : Set ((σ → ℝ) → ℝ)) (a : σ → ℝ) :
    ∃ f : Fin (finrank ℝ (gradientSpace A a)) → ((σ → ℝ) → ℝ),
      (∀ i, f i ∈ A) ∧ LinearIndependent ℝ (fun i => gradientRow (f i) a) := by
  classical
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℝ ((fun f => gradientRow f a) '' A)
  haveI := hi.finite
  letI := Fintype.ofFinite b
  choose f hf heq using fun u : b => hb u.property
  have hc : Fintype.card b = finrank ℝ (gradientSpace A a) :=
    (basis_card b hi).trans (congrArg (fun U : Submodule ℝ (σ → ℝ) => finrank ℝ U) he)
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨f ∘ e,fun i => hf (e i),?_⟩
  have hm : (fun i => gradientRow ((f ∘ e) i) a) = fun i => (e i).val :=
    funext fun i => heq (e i)
  rw [hm]
  exact hi.comp e e.injective

variable {q : ℕ}

theorem gradient_open (f : Fin q → (σ → ℝ) → ℝ) (a : σ → ℝ)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) Set.univ)
    (hi : LinearIndependent ℝ (fun i => gradientRow (f i) a)) :
    ∀ᶠ x in 𝓝 a, LinearIndependent ℝ (fun i => gradientRow (f i) x) := by
  let v (x : σ → ℝ) i := gradientRow (f i) x
  have ht : ContinuousAt v a := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact (hf i a trivial).fderiv.continuousAt.clm_apply continuousAt_const
  exact open_independent (fun _ => LinearMap.id (R := ℝ) (M := σ → ℝ)) (v a)
    v ht.tendsto hi

theorem gradient_kernel (A : Set ((σ → ℝ) → ℝ)) (f : Fin q → (σ → ℝ) → ℝ)
    (x : σ → ℝ) (hf : ∀ i, f i ∈ A) (ha : ∀ i, DifferentiableAt ℝ (f i) x)
    (hi : LinearIndependent ℝ (fun i => gradientRow (f i) x))
    (hq : finrank ℝ (gradientSpace A x) ≤ q) (g : (σ → ℝ) → ℝ) (hg : g ∈ A)
    (v : σ → ℝ) (hv : fderiv ℝ (fun y i => f i y) x v = 0) :
    fderiv ℝ g x v = 0 := by
  let W := span ℝ (Set.range fun i => gradientRow (f i) x)
  have he : W = gradientSpace A x := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact subset_span ⟨f i,hf i,rfl⟩
    · have hdim : Fintype.card (Fin q) = finrank ℝ W := linearIndependent_iff_card_eq_finrank_span.mp hi
      rw [← hdim,Fintype.card_fin]
      exact hq
  have hg' : gradientRow g x ∈ W := by
    rw [he]
    exact subset_span ⟨g,hg,rfl⟩
  rw [fderiv_pi ha] at hv
  rw [gradient_eval]
  generalize gradientRow g x = u at *
  induction hg' using span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    rw [← gradient_eval]
    exact congrFun hv i
  | zero => simp
  | add u w _ _ hu hw => simp [mul_add,Finset.sum_add_distrib,hu,hw]
  | smul r u _ hu =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (v _) r _,← Finset.mul_sum,hu,mul_zero]

end MovingExceptions
