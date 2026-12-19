import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! A fixed mass loss at every block of stopped generations gives an
explicit power-law sublevel estimate. No independence among generations
is assumed: the stated uniform conditional mass deficit suffices. -/
noncomputable section
namespace MultiplicativeConvolutions.GeometricSublevelIteration
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

theorem geometric_iteration {r B : ℝ} (hr : 0≤r) {M : ℕ→ℝ}
    (h0 : M 0≤B) (hStep : ∀ n,M (n+1)≤r*M n) :
    ∀ n,M n≤B*r^n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    calc
      M (n+1) ≤ r*M n := hStep _
      _ ≤ r*(B*r^n) := mul_le_mul_of_nonneg_left ih hr
      _ = B*r^(n+1) := by rw [pow_succ]; ring

theorem scale_exponent {q r : ℝ} (hq0 : 0<q) (hq1 : q<1) (hr0 : 0<r) (hr1 : r<1) :
    ∃ a : ℝ,0<a ∧ q^a=r := by
  let a := Real.log r/Real.log q
  have hq := Real.log_neg hq0 hq1
  have hr := Real.log_neg hr0 hr1
  refine ⟨a,div_pos_of_neg_of_neg hr hq,?_⟩
  rw [Real.rpow_def_of_pos hq0]
  have H : Real.log q*a=Real.log r := by dsimp [a]; field_simp [hq.ne]
  rw [H,Real.exp_log hr0]

theorem power_bound_from_geometric_scales {q r c B : ℝ}
    (hq0 : 0<q) (hq1 : q<1) (hr0 : 0<r) (hr1 : r<1) (hc : 0<c) (hB : 0<B)
    {F : ℝ→ℝ} {M : ℕ→ℝ} (h0 : M 0≤B) (hStep : ∀ n,M (n+1)≤r*M n)
    (hSub : ∀ n u,0<u → u<c*q^n → F u≤M n) :
    ∃ a K : ℝ,0<a ∧ 0<K ∧ ∀ u,0<u → u<c → F u≤K*u^a := by
  obtain ⟨a,ha,hEq⟩ := scale_exponent hq0 hq1 hr0 hr1
  let K := B*(1/(c*q))^a
  refine ⟨a,K,ha,by dsimp [K]; positivity,fun u hu huC=>?_⟩
  have ht : Tendsto (fun n : ℕ=>c*q^n) atTop (𝓝 0) := by
    convert (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul c using 1
    simp
  have hex : ∃ n,c*q^n≤u := by obtain ⟨n,hn⟩ := (ht.eventually_lt_const hu).exists; exact ⟨n,hn.le⟩
  let N := Nat.find hex
  have HN : c*q^N≤u := Nat.find_spec hex
  have hN0 : N≠0 := by intro e; simp [e] at HN; linarith
  let n := N-1
  have hnN : n+1=N := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hN0)
  have hPrev : u<c*q^n := lt_of_not_ge (Nat.find_min hex (Nat.pred_lt hN0))
  have hSmall : q^n≤u/(c*q) := by
    apply (le_div_iff₀ (mul_pos hc hq0)).mpr
    rw [←hnN,pow_succ] at HN
    nlinarith only [HN]
  have hPow : r^n=(q^n)^a := by
    rw [←hEq,←Real.rpow_mul_natCast hq0.le, mul_comm,Real.rpow_natCast_mul hq0.le]
  calc
    F u ≤ M n := hSub n u hu hPrev
    _ ≤ B*r^n := geometric_iteration hr0.le h0 hStep n
    _ = B*(q^n)^a := by rw [hPow]
    _ ≤ B*(u/(c*q))^a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hSmall ha.le) hB.le
    _ = K*u^a := by
      have h : u/(c*q)= (1/(c*q))*u := by ring
      rw [h,Real.mul_rpow (by positivity) hu.le]
      exact (mul_assoc _ _ _).symm

/-- The nested retained sets supply the actual sublevel sets' mass
bounds when a constant fraction is lost at each stage. -/
theorem measure_sublevel_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X→ℝ) (K : Set X) (A : ℕ→Set X) {c q r B : ℝ}
    (hq0 : 0<q) (hq1 : q<1) (hr0 : 0<r) (hr1 : r<1) (hc : 0<c) (hB : 0<B)
    (h0 : μ.real (A 0)≤B) (hStep : ∀ n,μ.real (A (n+1))≤r*μ.real (A n))
    (hCover : ∀ n u,0<u → u<c*q^n → {x∈K | |f x|≤u}⊆A n) :
    ∃ a C : ℝ,0<a ∧ 0<C ∧ ∀ u,0<u → u<c → μ.real {x∈K | |f x|≤u}≤C*u^a := by
  apply power_bound_from_geometric_scales (F:=fun u=>μ.real {x∈K | |f x|≤u}) (M:=fun n=>μ.real (A n)) hq0 hq1 hr0 hr1 hc hB h0 hStep
  intro n u hu hnu
  exact measureReal_mono (hCover n u hu hnu)


end MultiplicativeConvolutions.GeometricSublevelIteration
