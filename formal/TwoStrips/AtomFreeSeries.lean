import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Atomless limits of independent real series

Separate the limit event from finite-coordinate cylinders. For a cylinder
choose a coordinate it does not see. Keeping the rest of the *entire* path
fixed leaves at most one possible value at that coordinate, hence at most
half the probability of the cylinder. Cylinder approximation applied to the
limit event itself forces its probability to be zero.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology symmDiff

namespace TwoStrips.AtomFreeSeries

private abbrev Path := ℕ → ℝ

private def part (x : Path) (k : ℕ) := ∑ j ∈ Finset.range k, x j
-- A measurable total function on path space; its values off the convergence set do not matter.
private noncomputable def val (x : Path) := limsup (part x) atTop

private theorem measVal : Measurable val := by
  unfold val
  apply Measurable.limsup
  intro k
  unfold part
  fun_prop

private def erase (n : ℕ) (x : Path) : Path := fun j ↦ if j = n then 0 else x j

private theorem erase_limit {x : Path} {s : ℝ} (hx : Tendsto (part x) atTop (𝓝 s)) (n : ℕ) :
    val (erase n x) = s - x n := by
  apply Tendsto.limsup_eq
  apply (hx.sub_const (x n)).congr'
  filter_upwards [eventually_gt_atTop n] with k hk
  have hn : n ∈ Finset.range k := Finset.mem_range.mpr hk
  change (∑ j ∈ Finset.range k, x j) - x n = ∑ j ∈ Finset.range k, erase n x j
  rw [← Finset.sum_erase_add _ _ hn, add_sub_cancel_right]
  rw [← Finset.sum_erase_add _ (erase n x) hn]
  simp only [erase, ite_true, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.ne_of_mem_erase hj]

-- Erasing n leaves precisely a function of the other coordinates, even in the infinite tail.
private theorem fresh_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (n : ℕ) :
    IndepFun (fun ω ↦ erase n (fun i ↦ X i ω)) (X n) μ := by
  let M := fun j ↦ MeasurableSpace.comap (X j) inferInstance
  let K := ⨆ j ∈ ({n}ᶜ : Set ℕ), M j
  have h := indep_iSup_of_disjoint (m := M) (fun j ↦ (hm j).comap_le) hi
    (S := ({n}ᶜ : Set ℕ)) (T := {n}) disjoint_compl_left
  have hK : Indep K (M n) μ := by simpa [K] using h
  apply indep_of_indep_of_le_left hK
  apply Measurable.comap_le
  apply measurable_pi_lambda
  intro j
  by_cases e : j = n
  · simp [erase,e]
  · have hj : M j ≤ K := le_iSup_of_le j (le_iSup_of_le (by simpa using e : j ∈ ({n}ᶜ : Set ℕ)) le_rfl)
    simpa [erase,e] using (Measurable.of_comap_le hj : Measurable[K] (X j))

-- If half-domination holds for every cylinder, approximate A to within ν(A)/4.
private theorem cylinder_contradiction (ν : Measure Path) [IsFiniteMeasure ν]
    (A : Set Path) (hA : MeasurableSet A)
    (hC : ∀ C ∈ measurableCylinders (fun _ : ℕ ↦ ℝ), ν (A ∩ C) ≤ (1 / 2 : ℝ≥0∞) * ν C) :
    ν A = 0 := by
  let alg : IsSetAlgebra (measurableCylinders (fun _ : ℕ ↦ ℝ)) :=
    ⟨empty_mem_measurableCylinders _, fun _ ↦ compl_mem_measurableCylinders,
      fun _ _ ↦ union_mem_measurableCylinders⟩
  have dense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν alg
    generateFrom_measurableCylinders.symm
  by_contra h
  have p : 0 < ν.real A := ENNReal.toReal_pos h (measure_ne_top _ _)
  obtain ⟨C,hCmem,hδ⟩ := dense.approx A hA (by finiteness) (ν.real A / 4) (by linarith)
  have hCm := dense.measurable C hCmem
  have hδr : ν.real (A ∆ C) < ν.real A / 4 := by
    exact (ENNReal.toReal_lt_of_lt_ofReal hδ)
  have bound := (ENNReal.toReal_le_toReal (measure_ne_top ν (A ∩ C)) (by finiteness)).2 (hC C hCmem)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ← measureReal_def] at bound
  rw [measureReal_symmDiff_eq hA hCm] at hδr
  have h1 := measureReal_inter_add_diff (μ := ν) (s := A) hCm
  have h2 := measureReal_inter_add_diff (μ := ν) (s := C) hA
  rw [inter_comm C A] at h2
  linarith [measureReal_nonneg (μ := ν) (s := A \ C),
    measureReal_nonneg (μ := ν) (s := C \ A)]

/-- The ordered partial sums need only converge almost surely: no absolute
convergence, identical distributions, or continuity of any summand is used. -/
theorem real_sum_singleton {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (S : Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, X j ω) atTop (𝓝 (S ω)))
    (hb : ∀ i t, μ {ω | X i ω = t} ≤ 1 / 2) (a : ℝ) :
    μ {ω | S ω = a} = 0 := by
  classical
  let path : Ω → Path := fun ω i ↦ X i ω
  have mp : Measurable path := measurable_pi_lambda _ hm
  let ν := μ.map path
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mp.aemeasurable
  let A : Set Path := {x | val x = a}
  have mA : MeasurableSet A := measurableSet_eq_fun measVal measurable_const
  have hc' : ∀ᵐ ω ∂μ, Tendsto (part (path ω)) atTop (𝓝 (S ω)) := hc
  have hA0 : ν A = 0 := by
    apply cylinder_contradiction ν A mA
    intro C hC
    have mC := MeasurableSet.of_mem_measurableCylinders hC
    obtain ⟨I,T,_,hIT⟩ := (mem_measurableCylinders C).1 hC
    obtain ⟨n,hn⟩ := I.exists_nat_subset_range
    have hnI : n ∉ I := fun hi' ↦ Finset.notMem_range_self (hn hi')
    let Y : Ω → Path := fun ω ↦ erase n (path ω)
    have mY : Measurable Y := by
      apply measurable_pi_lambda
      intro j
      by_cases e : j = n
      · simp [Y,erase,e]
      · simpa [Y,erase,e,path] using hm j
    have hYC (ω : Ω) : Y ω ∈ C ↔ path ω ∈ C := by
      rw [hIT, mem_cylinder, mem_cylinder]
      have : I.restrict (Y ω) = I.restrict (path ω) := by
        funext j
        have hne : (j : ℕ) ≠ n := fun e ↦ hnI (e ▸ j.property)
        simp [Y,erase,hne]
      rw [this]
    have hYlaw : μ.map Y C = ν C := by
      rw [Measure.map_apply mY mC, show ν C = μ (path ⁻¹' C) from Measure.map_apply mp mC]
      congr 1
      ext ω
      exact hYC ω
    let B : Set (Path × ℝ) := {p | p.1 ∈ C ∧ p.2 = a - val p.1}
    have mB : MeasurableSet B := (mC.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd (measurable_const.sub (measVal.comp measurable_fst)))
    let Z : Ω → Path × ℝ := fun ω ↦ (Y ω, X n ω)
    have mZ : Measurable Z := mY.prodMk (hm n)
    have ind : IndepFun Y (X n) μ := fresh_indep X hm hi n
    have joint : μ.map Z = (μ.map Y).prod (μ.map (X n)) :=
      (indepFun_iff_map_prod_eq_prod_map_map mY.aemeasurable (hm n).aemeasurable).1 ind
    have hab : ν (A ∩ C) = μ.map Z B := by
      rw [show ν (A ∩ C) = μ (path ⁻¹' (A ∩ C)) from Measure.map_apply mp (mA.inter mC),
        Measure.map_apply mZ mB]
      apply measure_congr
      filter_upwards [hc'] with ω hw
      apply propext
      change (val (path ω) = a ∧ path ω ∈ C) ↔ (Y ω ∈ C ∧ X n ω = a - val (Y ω))
      rw [hYC, show val (path ω) = S ω from hw.limsup_eq, show val (Y ω) = S ω - X n ω from erase_limit hw n]
      constructor <;> rintro ⟨h1,h2⟩
      · exact ⟨h2, by linarith⟩
      · exact ⟨by linarith,h1⟩
    rw [hab,joint,Measure.prod_apply mB,← hYlaw,← lintegral_indicator_const mC]
    apply lintegral_mono
    intro y
    change μ.map (X n) (Prod.mk y ⁻¹' B) ≤ _
    by_cases hy : y ∈ C
    · have he : Prod.mk y ⁻¹' B = {a - val y} := by ext t; simp [B,hy]
      rw [he, Measure.map_apply (hm n) (measurableSet_singleton _), Set.indicator_of_mem hy]
      exact hb n _
    · have he : Prod.mk y ⁻¹' B = ∅ := by ext t; simp [B,hy]
      simp [he,Set.indicator_of_notMem hy]
  rw [Measure.map_apply mp mA] at hA0
  refine Eq.trans (measure_congr ?_) hA0
  filter_upwards [hc'] with ω hw
  apply propext
  change S ω = a ↔ val (path ω) = a
  rw [show val (path ω) = S ω from hw.limsup_eq]

/-- Measurability of a version of the ordered sum follows from the same
almost-sure convergence hypothesis; the user need not choose a measurable version. -/
theorem aemeasurable_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (S : Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, X j ω) atTop (𝓝 (S ω))) :
    AEMeasurable S μ := by
  refine (measVal.comp (measurable_pi_lambda _ hm)).aemeasurable.congr ?_
  filter_upwards [hc] with ω hw
  exact hw.limsup_eq

/-- The law of the real sum has no atoms. -/
theorem real_sum_noAtoms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (S : Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, X j ω) atTop (𝓝 (S ω)))
    (hb : ∀ i t, μ {ω | X i ω = t} ≤ 1 / 2) : NoAtoms (μ.map S) := by
  constructor
  intro a
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_sum μ X S hm hc) (measurableSet_singleton a)]
  exact real_sum_singleton μ X S hm hi hc hb a

/-- Reducing an atomless real law modulo one preserves absence of atoms.
The preimage of each circle point lies in one integer translate orbit. -/
theorem modOne_noAtoms (ν : Measure ℝ) [NoAtoms ν] :
    NoAtoms (ν.map (fun x : ℝ ↦ (x : AddCircle (1 : ℝ)))) := by
  constructor
  intro z
  have mq : Measurable (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  rw [Measure.map_apply mq (measurableSet_singleton z)]
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
  apply Set.Countable.measure_zero _ ν
  refine (Set.countable_range (fun k : ℤ ↦ (k : ℝ) + a)).mono ?_
  intro b hb
  have eq : (b : AddCircle (1 : ℝ)) = a := hb
  have hz : ((b - a : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, eq, sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hz
  refine ⟨k, ?_⟩
  simpa using (eq_sub_iff_add_eq.mp hk)

/-- Circle-valued conclusion at the level of the law of the actual reduced sum. -/
theorem modOne_sum_noAtoms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (S : Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, X j ω) atTop (𝓝 (S ω)))
    (hb : ∀ i t, μ {ω | X i ω = t} ≤ 1 / 2) :
    NoAtoms (μ.map (fun ω ↦ (S ω : AddCircle (1 : ℝ)))) := by
  letI := real_sum_noAtoms μ X S hm hi hc hb
  have mq : Measurable (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  have hmap := AEMeasurable.map_map_of_aemeasurable mq.aemeasurable (aemeasurable_sum μ X S hm hc)
  simpa only [Function.comp_def] using hmap ▸ modOne_noAtoms (μ.map S)

/-- Convenience form for the paper's a.s. absolutely convergent series. -/
theorem tsum_noAtoms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hs : ∀ᵐ ω ∂μ, Summable (fun j ↦ X j ω))
    (hb : ∀ i t, μ {ω | X i ω = t} ≤ 1 / 2) :
    NoAtoms (μ.map (fun ω ↦ ∑' i, X i ω)) ∧
    NoAtoms (μ.map (fun ω ↦ ((∑' i, X i ω : ℝ) : AddCircle (1 : ℝ)))) := by
  have hc := hs.mono (fun _ h ↦ h.hasSum.tendsto_sum_nat)
  exact ⟨real_sum_noAtoms μ X _ hm hi hc hb, modOne_sum_noAtoms μ X _ hm hi hc hb⟩

end TwoStrips.AtomFreeSeries
