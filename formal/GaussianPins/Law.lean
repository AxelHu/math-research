import GaussianPins.Mask
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Distributions.Uniform

/-!
# The uniform coding law and the pure-type argument

A countable set of possible prefix translations suffices. We apply the
Kolmogorov zero-one law to repeated tail hits of a translated null set.
-/
noncomputable section
open ProbabilityTheory MeasureTheory Measure Set Filter
namespace GaussianPins

abbrev symbol (m : ℕ) [NeZero m] : Measure (Fin m) :=
  (PMF.uniformOfFintype (Fin m)).toMeasure
abbrev productLaw (m : ℕ) [NeZero m] : Measure (ℕ → Fin m) :=
  Measure.infinitePi (fun _ : ℕ => symbol m)

variable {m : ℕ} [NeZero m]

lemma independent (m : ℕ) [NeZero m] :
    iIndepFun (fun i (x : ℕ → Fin m) => x i) (productLaw m) :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

/-- A device for applying the zero-one law. -/
lemma repeat_hits (T : ℕ → Set (ℕ → Fin m))
    (ht : ∀ k, MeasurableSet[⨆ i ≥ k,
      MeasurableSpace.comap (fun x : ℕ → Fin m => x i) inferInstance] (T k)) :
    productLaw m (⋂ l : ℕ, ⋃ k ≥ l, T k) = 0 ∨
    productLaw m (⋂ l : ℕ, ⋃ k ≥ l, T k) = 1 := by
  let M (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → Fin m => x i) inferInstance
  have hi : iIndep M (productLaw m) := independent m
  have le (i : ℕ) : M i ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin m)) := (measurable_pi_apply i).comap_le
  apply measure_zero_or_one_of_measurableSet_limsup_atTop le hi
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  have eq : (⋂ l : ℕ, ⋃ k ≥ l, T k) = (⋂ l : ℕ, ⋃ k ≥ l + n, T k) := by
    ext x
    simp only [Set.mem_iInter,Set.mem_iUnion]
    constructor
    · exact fun h l => h (l+n)
    · intro h l
      obtain ⟨k,hk,hx⟩ := h l
      exact ⟨k,by omega,hx⟩
  rw [eq]
  apply MeasurableSet.iInter
  intro l
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro hk
  have he : (⨆ i ≥ k, M i) ≤ ⨆ i ≥ n, M i :=
    iSup_mono' fun i => ⟨i, iSup_mono' fun h => ⟨by omega,le_rfl⟩⟩
  exact he _ (ht k)

namespace System
variable (S : System m)

/-- The equal-weight self-similar probability. -/
def natural : Measure ℂ := (productLaw m).map S.code

instance : IsProbabilityMeasure S.natural :=
  isProbabilityMeasure_map S.code_continuous.measurable.aemeasurable

lemma projected_law (v : Circle) :
    S.natural.map (project v) = (productLaw m).map (project v ∘ S.code) :=
  Measure.map_map (continuous_project v).measurable S.code_continuous.measurable

/-- A non-absolutely-continuous projection of the lattice law must be
purely singular. -/
theorem pure (hb : lattice S.b) (hd : ∀ a, lattice (S.digit a)) (v : Circle)
    (hn : ¬ S.natural.map (project v) ≪ volume) :
    S.natural.map (project v) ⟂ₘ volume := by
  rw [S.projected_law] at hn ⊢
  let Z := project v ∘ S.code
  have hm : Measurable Z := ((continuous_project v).comp S.code_continuous).measurable
  obtain ⟨A,hA,hnA⟩ : ∃ A : Set ℝ, volume A = 0 ∧ (productLaw m).map Z A ≠ 0 := by
    by_contra! hc
    exact hn fun _ h => hc _ h
  obtain ⟨B,hAB,mB,hB⟩ := exists_measurable_superset_of_null hA
  have hnB : productLaw m (Z ⁻¹' B) ≠ 0 := by
    rw [← Measure.map_apply hm mB]
    exact fun e => hnA (measure_mono_null hAB e)
  let shift (k : ℕ) (p : ℤ × ℤ) :=
    project v ((S.b^k)⁻¹ * (⟨p.1,p.2⟩ : ℂ))
  let Y (k : ℕ) (x : ℕ → Fin m) :=
    project v ((S.b^k)⁻¹ * (S.b⁻¹ * S.code (fun j => x (j+k+1))))
  have he (k : ℕ) (x : ℕ → Fin m) : ∃ p, Z x = shift k p + Y k x := by
    obtain ⟨w,⟨a,b,ha,hb'⟩,eq⟩ := S.prefix_lattice hb hd x k
    have hw : w = (⟨a,b⟩ : ℂ) := Complex.ext ha hb'
    use (a,b)
    have hc := congrArg (fun y => (S.b^k)⁻¹ * y) eq
    dsimp only at hc
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ S.b_ne),mul_add,hw] at hc
    change project v (S.code x) = _
    rw [hc]
    simp only [shift,Y,project,mul_add,Complex.add_re]
  let T (k : ℕ) := ⋃ p : ℤ × ℤ, (fun x => shift k p + Y k x) ⁻¹' B
  have ht (k : ℕ) : MeasurableSet[⨆ i ≥ k,
      MeasurableSpace.comap (fun x : ℕ → Fin m => x i) inferInstance] (T k) := by
    have hcode := S.code_continuous.measurable
    let M := ⨆ i ≥ k, MeasurableSpace.comap (fun x : ℕ → Fin m => x i) inferInstance
    have hx : @Measurable (ℕ → Fin m) (ℕ → Fin m) M MeasurableSpace.pi (fun x : ℕ → Fin m => fun j => x (j+k+1)) := by
      apply measurable_pi_iff.mpr
      intro j
      exact Measurable.of_comap_le (le_iSup₂_of_le (j+k+1) (by omega) le_rfl)
    have hy : Measurable[M] (Y k) := (continuous_project v).measurable.comp
      (measurable_const.mul (measurable_const.mul (hcode.comp hx)))
    exact MeasurableSet.iUnion fun p => mB.preimage (measurable_const.add hy)
  have he' : Z ⁻¹' B ⊆ ⋂ l : ℕ, ⋃ k ≥ l, T k := by
    intro x hx
    apply mem_iInter.mpr
    intro l
    obtain ⟨p,hp⟩ := he l x
    refine mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨le_rfl,mem_iUnion.mpr ⟨p,?_⟩⟩⟩
    change shift l p + Y l x ∈ B
    rwa [← hp]
  have hon := (repeat_hits T ht).resolve_left (fun e => hnB (measure_mono_null he' e))
  let D := ⋃ k, ⋃ p, ⋃ q, (fun x => (shift k p - shift k q) + x) ⁻¹' B
  have md : MeasurableSet D := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      mB.preimage (measurable_const.add measurable_id)
  have hD : volume D = 0 :=
    measure_iUnion_null fun _ => measure_iUnion_null fun _ => measure_iUnion_null fun _ =>
      (measure_preimage_add _ _ _).trans hB
  have hsub : (⋂ l : ℕ, ⋃ k ≥ l, T k) ⊆ Z ⁻¹' D := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
    obtain ⟨_,hk⟩ := mem_iUnion.mp hk
    obtain ⟨p,hp⟩ := mem_iUnion.mp hk
    obtain ⟨q,hq⟩ := he k x
    apply mem_iUnion.mpr
    refine ⟨k,mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨q,?_⟩⟩⟩
    change (shift k p - shift k q) + Z x ∈ B
    rw [hq, ← add_assoc, sub_add_cancel]
    exact hp
  have h1 : (productLaw m).map Z D = 1 := by
    rw [Measure.map_apply hm md]
    exact le_antisymm prob_le_one (hon ▸ measure_mono hsub)
  haveI : IsProbabilityMeasure ((productLaw m).map (project v ∘ S.code)) :=
    isProbabilityMeasure_map hm.aemeasurable
  refine Measure.MutuallySingular.mk (s := Dᶜ) ?_ hD (by simp)
  rw [measure_compl md (measure_ne_top _ _),measure_univ,h1,tsub_self]

end System
end GaussianPins
