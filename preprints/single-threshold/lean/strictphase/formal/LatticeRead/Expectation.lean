import LatticeRead.Bernoulli

/-! # The constant term from genuine finite prefix observables -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section PastSum

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]

lemma peel {u : (ℕ → L) → ℝ} (hu : Integrable u (iid p)) :
    ∫ ω, u ω ∂iid p = ∑ i, p.real {i} * ∫ ω, u (Address.prepend i ω) ∂iid p := by
  have h : Integrable u
      ((p.prod (iid p)).map (fun a : L × (ℕ → L) ↦ Address.prepend a.1 a.2)) := by
    rwa [iid_prepend]
  have hh := h.comp_measurable measurable_prepend
  conv_lhs =>
    rw [← iid_prepend p,integral_map measurable_prepend.aemeasurable h.aestronglyMeasurable]
  exact (integral_prod _ hh).trans (integral_fintype hh.integral_prod_left)

def prefixSum (u : L → ℝ) (n : ℕ) (ω : ℕ → L) :=
  ∑ j ∈ Finset.range n, u (ω j)

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma prefix_new (u : L → ℝ) (i : L) (n : ℕ) (ω : ℕ → L) :
    prefixSum u (n+1) (Address.prepend i ω) = prefixSum u n ω + u i := by
  rw [prefixSum,Finset.sum_range_succ']
  rfl

lemma prefix_int (p : Measure L) [IsProbabilityMeasure p] (u : L → ℝ) (n : ℕ) :
    Integrable (prefixSum u n) (iid p) := by
  apply integrable_finset_sum
  intro j _
  have hm := (measurable_of_finite u).comp (measurable_pi_apply (X := fun _ : ℕ ↦ L) j)
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ i, |u i|)
  exact Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
    (Finset.single_le_sum (f := fun i ↦ |u i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))

end PastSum

section Pairing

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {G : X → ℝ} {e : L → X ≃ᵐ X}
    {R h : ℝ} {m : L → ℤ} {f : X → ℝ} {z : X} {Y : (ℕ → L) → X}
    (hy : Measurable Y) (T : Test f)

def paired (p : Measure L) [IsProbabilityMeasure p] (Y : (ℕ → L) → X)
    (u : L → ℝ) (n : ℕ) (f : X → ℝ) :=
  ∫ ω, f (Y ω) * prefixSum u n ω ∂iid p

include hy T

lemma paired_int (p : Measure L) [IsProbabilityMeasure p] (u : L → ℝ) (n : ℕ) :
    Integrable (fun ω ↦ f (Y ω) * prefixSum u n ω) (iid p) := by
  obtain ⟨C,hC⟩ := T.bounded
  exact (prefix_int p u n).bdd_mul (T.meas.comp hy).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC (Y ω)))

omit [Fintype L] [MeasurableSingletonClass L] in
lemma average_of (p : Measure L) [IsProbabilityMeasure p] :
    ∫ ω, f (Y ω) ∂iid p = base ((iid p).map Y) f :=
  (integral_map hy.aemeasurable T.meas.aestronglyMeasurable).symm

theorem pair_recursion (g : Geometry ((iid p).map Y) G (fun i ↦ p.real {i}) e z R)
    (he : ∀ i ω, Y (Address.prepend i ω) = e i (Y ω))
    (u : L → ℝ) (n : ℕ) :
    paired p Y u (n+1) f = ∑ i, p.real {i} *
      (paired p Y u n (pull e i f) / 2 + base ((iid p).map Y) (f ∘ e i) * u i) := by
  rw [paired,peel (paired_int hy T p u (n+1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hy.aemeasurable
  have hc := T.child g i
  have hi : Integrable (fun ω ↦ (f ∘ e i) (Y ω)) (iid p) :=
    (hc.finite ((iid p).map Y)).comp_measurable hy
  have hs : paired p Y u n (pull e i f) =
      2 * paired p Y u n (f ∘ e i) := by
    rw [paired,paired,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
  rw [hs,mul_div_cancel_left₀ _ (by norm_num),← average_of hy hc,paired,
    ← integral_mul_const,← integral_add (paired_int hy hc _ _ _) (hi.mul_const _)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [he,prefix_new,mul_add,Function.comp_apply]

end Pairing

section DerivativeLaw

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {G : X → ℝ} {e : L → X ≃ᵐ X}
    {R h : ℝ} {m : L → ℤ} {f : X → ℝ} {z : X} {Y : (ℕ → L) → X}
    (hy : Measurable Y) (T : Test f)
variable (g : Geometry ((iid p).map Y) G (fun i ↦ p.real {i}) e z R)
    (he : ∀ i ω, Y (Address.prepend i ω) = e i (Y ω))
    (w : Walk (fun i ↦ p.real {i}) m)
    {u : L → ℝ} (hu : ∀ i, u i = m i*h)

include hy T g he w hu

theorem represent (n : ℕ) :
    paired p Y u n f = trial (fun i ↦ p.real {i}) m h ((iid p).map Y) e n f := by
  induction n generalizing f with
  | zero => simp [trial,paired,prefixSum]
  | succ n ih =>
    rw [pair_recursion hy T g he,trial_step w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih (T.next g i),hu]

theorem derivative_law :
    Tendsto (fun n ↦ paired p Y u n f) atTop
      (𝓝 (response (fun i ↦ p.real {i}) m h ((iid p).map Y) e f)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hy.aemeasurable
  simp_rw [represent hy T g he w hu]
  exact responds g T w h

end DerivativeLaw

section ActualWords

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem word_volume (A : L → InvertibleMatrix (Fin r)) {n : ℕ} (v : Word L n) :
    |(matrices A v).val.det| = ∏ i, |(A (v i)).val.det| := by
  induction n with
  | zero => simp [matrices]
  | succ n ih =>
    rw [matrices,Fin.prod_univ_succ,Units.val_mul,Matrix.det_mul,abs_mul,ih]
    rfl

def log_ratio (p : Measure L) (A : L → InvertibleMatrix (Fin r)) (n : ℕ) (ω : ℕ → L) :=
  log (|(matrices A (Escape.initial n ω)).val.det| / BranchLaw.weight p (Escape.initial n ω))

omit [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure p] in
theorem prefix_eq (hp : ∀ i, 0 < p.real {i}) (A : L → InvertibleMatrix (Fin r))
    (n : ℕ) (ω : ℕ → L) :
    log_ratio p A n ω = prefixSum (step p A) n ω := by
  have hw : 0 < BranchLaw.weight p (Escape.initial n ω) :=
    Finset.prod_pos fun _ _ ↦ hp _
  rw [log_ratio,log_div (det_abs _).ne' hw.ne',word_volume,BranchLaw.weight,
    log_prod (fun i _ ↦ (det_abs _).ne'),log_prod (fun i _ ↦ (hp _).ne'),
    ← Finset.sum_sub_distrib,prefixSum,← Fin.sum_univ_eq_sum_range]
  rfl

end ActualWords

section IntegralCost

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}
variable [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 1/2)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
open BranchLaw
variable (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
    (H : Arithmetic p A m h) (μ : Measure (L → Space (Fin r))) [μ.IsAddHaarMeasure]

def wordExpect (p : Measure L) [IsProbabilityMeasure p] (A : L → InvertibleMatrix (Fin r))
    (b : L → Space (Fin r)) (n : ℕ) (f : Space (Fin r) → ℝ) :=
  ∫ ω, f (position A b (axes r) ω) * log_ratio p A n ω ∂iid p

def WordLimit (p : Measure L) [IsProbabilityMeasure p] (A : L → InvertibleMatrix (Fin r))
    (b : L → Space (Fin r)) (m : L → ℤ) (h ρ : ℝ) (J : (Space (Fin r) → ℝ) → ℝ) :=
  ∀ f, Test f →
    Tendsto (fun n ↦ wordExpect p A b n f) atTop (𝓝 (J f)) ∧
    ∀ n, |wordExpect p A b n f - J f| ≤ 4 * radius ρ b * reach m h * (1/2)^n

include hρ hh hA H in
theorem actual (b : L → Space (Fin r)) {G : Space (Fin r) → ℝ}
    (g : Geometry (imageLaw p A b) G (fun i ↦ p.real {i}) (original A b) 0 (radius ρ b)) :
    WordLimit p A b m h ρ
      (response (fun i ↦ p.real {i}) m h (imageLaw p A b) (original A b)) := by
  intro f hf
  haveI := probability hρ hh hA (p := p) b
  have he (n : ℕ) : wordExpect p A b n f =
      trial (fun i ↦ p.real {i}) m h (imageLaw p A b) (original A b) n f := by
    simp only [wordExpect,prefix_eq H.pos]
    exact represent (position_meas hρ (by linarith) hA b (axes r))
      hf g (letter hρ hh hA b) H.walk H.grid n
  simp_rw [he]
  refine ⟨responds g hf H.walk h,fun n ↦ ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto (1/2) _ (by norm_num)
    (geometric g hf H.walk h) (responds g hf H.walk h) n
  rw [Real.dist_eq] at hd
  exact hd.trans_eq (by ring)

end IntegralCost

end LatticeRead
end
