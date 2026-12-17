import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The common subspace selection argument for analytic observations.
The estimates are nonasymptotic. Tests are arbitrary finite families of
vectors, not necessarily a net or a collection in general position.
-/

noncomputable section
namespace OrbitImages

open Module Submodule MeasureTheory
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An operator sees at most a small multiple of the norm on U. -/
def Quiet (U : Submodule ℝ E) (δ : ℝ) (P : E →ₗ[ℝ] F) : Prop :=
  ∀ x ∈ U, ‖P x‖ ≤ δ * ‖x‖

/-- Distance at least one, without assuming a closest point exists. -/
def Far (U : Submodule ℝ E) (y : E) : Prop :=
  ∀ x ∈ U, 1 ≤ ‖y - x‖

lemma Quiet.mono {P : E →ₗ[ℝ] F} {U : Submodule ℝ E} {δ δ' : ℝ}
    (h : Quiet U δ P) (e : δ ≤ δ') : Quiet U δ' P :=
  fun x hx => (h x hx).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

lemma Far.outside {U : Submodule ℝ E} {y : E} (h : Far U y) : y ∉ U := by
  intro hy
  exact not_le.mpr zero_lt_one (by simpa using h y hy : (1 : ℝ) ≤ 0)

lemma Far.coeff {U : Submodule ℝ E} {y x : E} (h : Far U y)
    (hx : x ∈ U) (a : ℝ) : ‖a‖ ≤ ‖x + a • y‖ := by
  by_cases ha : a = 0
  · simp [ha]
  have h0 := h (-(a⁻¹ • x)) (U.neg_mem (U.smul_mem _ hx))
  have hz := mul_le_mul_of_nonneg_left h0 (norm_nonneg a)
  rw [mul_one, ← norm_smul, sub_neg_eq_add, smul_add, smul_inv_smul₀ ha, add_comm] at hz
  exact hz

/-- A further far, almost invisible vector can be adjoined for a controlled price. -/
lemma Quiet.adjoin {P : E →ₗ[ℝ] F} {U : Submodule ℝ E} {δ R : ℝ}
    {y : E} (h : Quiet U δ P) (hd : 0 ≤ δ) (hy : Far U y)
    (hr : ‖y‖ ≤ R) (hl : ‖P y‖ ≤ δ) :
    Quiet (U ⊔ ℝ ∙ y) ((R+2)*δ) P := by
  intro z hz
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_sup.mp hz
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
  have ha := hy.coeff hx a
  have hb : ‖x‖ ≤ ‖x+a • y‖ + ‖x+a • y‖ * R := by
    have hs := norm_sub_le (x+a • y) (a • y)
    rw [add_sub_cancel_right, norm_smul] at hs
    exact hs.trans (add_le_add le_rfl
      (mul_le_mul ha hr (norm_nonneg _) (norm_nonneg _)))
  rw [map_add, map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  have hx' := (h x hx).trans (mul_le_mul_of_nonneg_left hb hd)
  have ht := mul_le_mul ha hl (norm_nonneg _) (norm_nonneg _)
  exact (add_le_add hx' ht).trans (le_of_eq (by ring))

variable [FiniteDimensional ℝ E] {ι : Type*} [MeasurableSpace ι]

/-- Concentrate a random family of linear observations on one subspace.
On a set of outer probability at least p^dim E this subspace is nearly
invisible. Every fixed vector off its unit tube is then visible outside
at most a p-fraction of the concentrated set. -/
theorem common_focus (μ : Measure ι) [IsProbabilityMeasure μ]
    (P : ι → E →ₗ[ℝ] F) (δ : ℕ → ℝ) (p R : ℝ)
    (hδ : 0 ≤ δ 0) (hm : Monotone δ)
    (hstep : ∀ n, (R+2) * δ n ≤ δ (n+1))
    (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ U : Submodule ℝ E,
      let A := {i | Quiet U (δ (finrank ℝ U)) (P i)}
      p^(finrank ℝ E) ≤ μ.real A ∧
      ∀ y, ‖y‖ ≤ R → Far U y →
        μ.real {i | i ∈ A ∧ ‖P i y‖ ≤ δ 0} ≤ p * μ.real A := by
  let good := fun n : ℕ => ∃ U : Submodule ℝ E,
    finrank ℝ U = n ∧ p^n ≤ μ.real {i | Quiet U (δ n) (P i)}
  have h0 : good 0 := by
    refine ⟨⊥, by simp, ?_⟩
    have he : {i | Quiet (⊥ : Submodule ℝ E) (δ 0) (P i)} = Set.univ := by
      ext i
      simp [Quiet]
    simp [he]
  let n := Nat.findGreatest good (finrank ℝ E)
  have hs : good n := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨U,hu,hA⟩ := hs
  refine ⟨U, ?_⟩
  dsimp only
  rw [hu]
  refine ⟨(pow_le_pow_of_le_one hp.le hp' (hu ▸ U.finrank_le)).trans hA, ?_⟩
  intro y hr hy
  let W := U ⊔ ℝ ∙ y
  have hlt : U < W := lt_of_le_not_ge le_sup_left fun h =>
    hy.outside (h (mem_sup_right (mem_span_singleton_self _)))
  have hdim : n+1 ≤ finrank ℝ W := hu ▸ finrank_lt_finrank_of_lt hlt
  have hnot : ¬good (finrank ℝ W) := fun h =>
    (Nat.not_succ_le_self n) (hdim.trans (Nat.le_findGreatest W.finrank_le h))
  have hbad : μ.real {i | Quiet W (δ (finrank ℝ W)) (P i)} < p^(finrank ℝ W) :=
    lt_of_not_ge fun h => hnot ⟨W,rfl,h⟩
  have hg := hm (Nat.zero_le n)
  apply le_trans _ (le_trans (pow_le_pow_of_le_one hp.le hp' hdim)
    (show p^(n+1) ≤ _ by rw [pow_succ', mul_le_mul_iff_right₀ hp]; exact hA))
  apply le_trans _ hbad.le
  refine measureReal_mono ?_
  intro i hi
  exact ((hi.1.adjoin (hδ.trans hg) hy hr (hi.2.trans hg))).mono
    ((hstep n).trans (hm hdim))

/-- The plane is fixed before the tests, so that different rotations
may use different observers, without changing the conclusion. -/
theorem joint_focus (μ : Measure ι) [IsProbabilityMeasure μ]
    (P : ι → E →ₗ[ℝ] F) (δ : ℕ → ℝ) (p R : ℝ)
    (hδ : 0 ≤ δ 0) (hm : Monotone δ)
    (hstep : ∀ n, (R+2) * δ n ≤ δ (n+1))
    (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ U : Submodule ℝ E,
      let A := {i | Quiet U (δ (finrank ℝ U)) (P i)}
      p^(finrank ℝ E) ≤ μ.real A ∧
      ∀ (J : Type) [Fintype J], Fintype.card J * p < 1 →
      ∀ y : J → E, (∀ j, ‖y j‖ ≤ R) →
      ∃ i ∈ A, ∀ j, ‖P i (y j)‖ ≤ δ 0 → ∃ u ∈ U, ‖y j - u‖ < 1 := by
  obtain ⟨U,hA,hgood⟩ := common_focus μ P δ p R hδ hm hstep hp hp'
  let A := {i | Quiet U (δ (finrank ℝ U)) (P i)}
  have hmA : 0 < μ.real A := (pow_pos hp _).trans_le hA
  refine ⟨U,hA,?_⟩
  intro J _ hJ y hy
  let bad := fun j => {i | i ∈ A ∧ ‖P i (y j)‖ ≤ δ 0 ∧ Far U (y j)}
  have hb (j : J) : μ.real (bad j) ≤ p * μ.real A := by
    by_cases hf : Far U (y j)
    · simpa [bad,hf,A] using hgood _ (hy j) hf
    · simpa [bad,hf] using (mul_nonneg hp.le hmA.le)
  have hs : μ.real (⋃ j, bad j) < μ.real A := by
    apply lt_of_le_of_lt (measureReal_iUnion_fintype_le bad)
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => hb j))
    simpa [mul_assoc] using mul_lt_mul_of_pos_right hJ hmA
  have ht : ¬A ⊆ ⋃ j, bad j := fun h => hs.not_ge (measureReal_mono h)
  rw [Set.not_subset] at ht
  obtain ⟨i,hi,hout⟩ := ht
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra! hf
  exact hout (Set.mem_iUnion.mpr ⟨j,hi,hj,hf⟩)

end OrbitImages
