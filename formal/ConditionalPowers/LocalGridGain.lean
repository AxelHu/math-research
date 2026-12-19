import ConditionalPowers.ProjectionGrid
import ConditionalPowers.SelectBlock

/-! The local block lengths survive variation of the projection on
the compact family, with the length allowed to depend on the law of
the current frame. -/
noncomputable section
namespace ConditionalPowers.ProjectionGrid
open MeasureTheory Filter Topology Set Real
open EntropyLower BlockGridGeometry

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]
  (μ : Measure X) [IsProbabilityMeasure μ]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
  [BorelSpace Z] (E : X → Z) (he : Measurable E) {R : ℝ} (hr : ∀ x, ‖E x‖ ≤ R)
  {K : Set (Z →L[ℝ] (J → ℝ))} {B : ℝ} (hb : ∀ P ∈ K, ∀ x, ‖P (E x)‖ ≤ B)

private theorem absorb {a b m P Q C : ℝ} (h₁ : b*m ≤ P) (h₂ : P ≤ Q+C)
    (h₃ : C ≤ (b-a)*m) : a*m ≤ Q := by linarith

include he hr hb in
theorem local_gain {a d : ℝ} (P : K) (ha : 0 ≤ a) (had : a < d)
    (hd : FibreMeasure.exactLocal ((μ.map E).map P.val) d) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ Q : K in 𝓝 P, a*m ≤ info μ Z E B m Q.val := by
  obtain ⟨b,hab,hbd⟩ := exists_between had
  let C := log ((5:ℝ)^Fintype.card J)
  have hx : ∀ᶠ m : ℕ in atTop, C ≤ (b-a)*m :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (C/(b-a)))).mono fun _ h => (div_le_iff₀' (sub_pos.mpr hab)).mp h
  filter_upwards [pointwise μ E he P.val (hb _ P.property) (ha.trans hab.le) hbd hd,hx]
    with m hm hx
  have hcont : Continuous (fun Q : K => exp (m:ℝ) * (‖P.val-Q.val‖ * R)) := by fun_prop
  have hsmall : exp (m:ℝ) * (‖P.val-P.val‖ * R) < 1 := by simp
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hsmall)] with Q hQ
  have hclose (x : X) : ‖exp (m:ℝ) • P.val (E x) - exp (m:ℝ) • Q.val (E x)‖ ≤ 1 := by
    rw [← smul_sub,← ContinuousLinearMap.sub_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    exact le_trans (mul_le_mul_of_nonneg_left
      (((P.val-Q.val).le_opNorm (E x)).trans
        (mul_le_mul_of_nonneg_left (hr x) (norm_nonneg _))) (exp_pos _).le)
      (le_of_lt hQ)
  have hw : info μ Z E B m P.val ≤ info μ Z E B m Q.val+C :=
    compare μ (fun x => exp (m:ℝ) • P.val (E x)) (fun x => exp (m:ℝ) • Q.val (E x))
      ((P.val.continuous.measurable.comp he).const_smul (exp (m:ℝ)))
      ((Q.val.continuous.measurable.comp he).const_smul (exp (m:ℝ)))
      (gridLimit B m) (gridLimit B m) (box E (hb _ Q.property) m) hclose
  exact absorb hm hw hx

include he hr hb in
theorem choice (hk : IsCompact K) {s a : ℝ} (hs : 0 ≤ s) (hsa : s < a)
    (D : (Z →L[ℝ] (J → ℝ)) → ℝ) (hD : ∀ P ∈ K, a < D P)
    (hex : ∀ P : Z →L[ℝ] (J → ℝ), FibreMeasure.exactLocal ((μ.map E).map P) (D P))
    (C : ℝ) :
    ∃ N : ℕ, ∀ {W : Type*} [Fintype W] (p : W → ℝ), (∀ w, 0 ≤ p w) →
      (∑ w, p w = 1) → ∀ f : W → K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧
        s*m+C ≤ ∑ w, p w * info μ Z E B m (f w).val := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact LawWindows.select_step (fun m (P : K) => info μ Z E B m P.val)
    (fun _ _ => nonneg μ _) hs hsa C
    (fun P => local_gain μ E he hr hb P (hs.trans hsa.le) (hD _ P.property) (hex _))

end ConditionalPowers.ProjectionGrid
