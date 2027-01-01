import Escape.Projections

/-! # Pathwise criticality, proper projections and the full determinant case -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section Cylinders

open Address
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {n : ℕ}

def initial (n : ℕ) (ω : ℕ → L) : Word L n := fun i ↦ ω i

omit [Fintype L] [MeasurableSingletonClass L] in
lemma initial_meas (n : ℕ) : Measurable (initial (L := L) n) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val

omit [Fintype L] in
lemma initial_mass (p : Measure L) [IsProbabilityMeasure p] (w : Word L n) :
    ((iid p).map (initial n)).real {w} = weight p w := by
  let t : ℕ → Set L := fun i ↦ if h : i<n then {w ⟨i,h⟩} else ∅
  have he : initial n ⁻¹' ({w} : Set (Word L n)) = (↑(Finset.range n) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Finset.mem_coe,Finset.mem_range]
    constructor
    · intro hw i hi
      simp only [t,dif_pos hi,Set.mem_singleton_iff]
      exact congrFun hw ⟨i,hi⟩
    · intro hw
      funext i
      simpa only [t,dif_pos i.isLt,Set.mem_singleton_iff] using hw i.val i.isLt
  have hm : ∀ i ∈ Finset.range n, MeasurableSet (t i) := by
    intro i hi
    rw [show t i = {w ⟨i,Finset.mem_range.mp hi⟩} by simp [t,Finset.mem_range.mp hi]]
    exact measurableSet_singleton _
  rw [Measure.real,Measure.map_apply (initial_meas _) (measurableSet_singleton _),he,
    iid,Measure.infinitePi_pi _ hm,Finset.prod_range,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t,i.isLt,Measure.real]

theorem mean_integral (p : Measure L) [IsProbabilityMeasure p] (f : Word L n → ℝ) :
    ∫ ω, f (initial n ω) ∂iid p = mean p f := by
  rw [← integral_map (initial_meas _).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,integral_fintype Integrable.of_finite]
  simp only [initial_mass,smul_eq_mul,mean]

end Cylinders

section GrowthBound

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {L : Type*} {n : ℕ} {T : L → Action V}

lemma word_bounds {c : ℝ} (hc : 1 ≤ c) (h : ∀ i, bound (T i) ≤ c)
    (w : Word L n) (x : V) :
    ‖walk T w x‖ ≤ c^n*‖x‖ ∧ ‖x‖ ≤ c^n*‖walk T w x‖ := by
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    let i := w 0
    let v : Word L n := Fin.tail w
    obtain ⟨h₁,h₂⟩ := ih v (T i x)
    change ‖walk T v (T i x)‖ ≤ _ ∧ ‖x‖ ≤ c^(n+1)*‖walk T v (T i x)‖
    constructor
    · rw [pow_succ,mul_assoc]
      exact h₁.trans (mul_le_mul_of_nonneg_left ((norm_step _ _).trans
        (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))) (by positivity))
    · rw [pow_succ',mul_assoc]
      exact (norm_back (T i) x).trans (mul_le_mul (h i) h₂ (norm_nonneg _) hc₀.le)

variable [Fintype L]

theorem bounded_rate (T : L → Action V) (x : Sphere V) : ∃ K : ℝ, ∀ (n : ℕ) (w : Word L n),
    ‖(n:ℝ)⁻¹ * logOp T w‖ ≤ K := by
  let c := 1 + ∑ i, bound (T i)
  have hc : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (bound_pos _).le)
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hi (i : L) : bound (T i) ≤ c := (Finset.single_le_sum (f := fun j ↦ bound (T j))
    (fun _ _ ↦ (bound_pos _).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨log c,fun n w ↦ ?_⟩
  have h₁ : op (walk T w).toLinearMap ≤ c^n :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ (word_bounds hc hi w y).1
  have h₂ := (word_bounds hc hi w x.val).2
  rw [x.property] at h₂
  have h₃ : (c^n)⁻¹ ≤ op (walk T w).toLinearMap := by
    rw [inv_le_iff_one_le_mul₀ (pow_pos hc₀ n),mul_comm]
    exact h₂.trans (mul_le_mul_of_nonneg_left (unit_le_op _ x.property) (by positivity))
  have hp := Real.log_le_log (by positivity) h₃
  have hu := Real.log_le_log (lt_of_lt_of_le (by positivity) h₃) h₁
  rw [log_inv,log_pow] at hp
  rw [log_pow] at hu
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  by_cases hn : n = 0
  · simpa [hn] using Real.log_nonneg hc
  have hb : |logOp T w| ≤ n * log c := abs_le.mpr ⟨hp,hu⟩
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0) _)

end GrowthBound

section PathLaw

open Address

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {T : L → Action V} {ε : ℝ}
omit [FiniteDimensional ℝ V] in
theorem bounded_means (p : Measure L) [IsProbabilityMeasure p]
    (F : ∀ n, Word L n → ℝ) {K a : ℝ}
    (hb : ∀ n w, ‖F n w‖ ≤ K)
    (ht : ∀ᵐ ω ∂iid p, Tendsto (fun n ↦ F n (initial n ω)) atTop (𝓝 a)) :
    Tendsto (fun n ↦ mean p (F n)) atTop (𝓝 a) := by
  have hm (n : ℕ) : Measurable (fun ω ↦ F n (initial n ω)) :=
    (measurable_of_countable (F n)).comp (initial_meas n)
  have hi := tendsto_integral_of_dominated_convergence
    (μ := iid p) (F := fun n ω ↦ F n (initial n ω)) (f := fun _ ↦ a)
    (fun _ ↦ K) (fun n ↦ (hm n).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ hb n _) ht
  simp only [mean_integral,integral_const,probReal_univ,one_smul] at hi
  exact hi

variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {A : L → InvertibleMatrix I}

theorem critical_of_paths (x : Sphere (Exterior I r))
    (hc : ∀ᵐ ω ∂iid p, Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * log
      (op (forward r (matrices A (initial n ω))))) atTop (𝓝 (cost p))) :
    Critical p A r := by
  obtain ⟨K,hK⟩ := bounded_rate (rowAction r A) x
  simp_rw [log_forward] at hK
  have h := bounded_means p (fun n w ↦ (n:ℝ)⁻¹ * log (op (forward r (matrices A w)))) hK hc
  simp_rw [mean_mul] at h
  exact h

variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]

theorem singular_of_paths
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    (hp : ∀ i, 0 < p.real {i}) (hr : 0 < r) (hu : r < Fintype.card I)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (small : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    (hs : Strong (fun i ↦ forward r (A i)))
    (hprox : ∃ w, Proximal (product (fun i ↦ forward r (A i)) w))
    (hc : ∀ᵐ ω ∂iid p, Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * log
      (op (forward r (matrices A (initial n ω))))) atTop (𝓝 (cost p)))
    (b : L → Space I) (X : Frame I r) :
    ((iid p).map (coded (affine (fun i ↦ (A i).val.toEuclideanLin) b))).map X.read ⟂ₘ ν := by
  exact singular hp hr hu hρ hl small hs hprox (critical_of_paths ⟨X.blade,X.unit⟩ hc) b X

end PathLaw

section SquareFrame

open Matrix
open MeasureTheory FlagRecovery.Barrier
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} {n : ℕ} {A : L → InvertibleMatrix I}
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
open Address Irreducible Projection
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]

theorem full_singular
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    (hp : ∀ i, 0 < p.real {i}) (he : r = Fintype.card I)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (small : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    (hc : ∑ i, p.real {i} * (log |(A i).val.det| - log (p.real {i})) = 0)
    (hn : ∃ i, log |(A i).val.det| - log (p.real {i}) ≠ 0)
    (b : L → Space I) (X : Frame I r) :
    ((iid p).map (coded (affine (fun i ↦ (A i).val.toEuclideanLin) b))).map X.read ⟂ₘ ν := by
  have hs : Function.Surjective X.read := fun x ↦ ⟨_,X.map_back x⟩
  have hd : Module.finrank ℝ (Space I) = Module.finrank ℝ (Space (Fin r)) := by
    simp [Space,finrank_euclideanSpace,he]
  have hi : Function.Injective X.read :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  let e := (LinearEquiv.ofBijective X.read ⟨hi,hs⟩).toContinuousLinearEquiv
  have hA (i : L) : (A i).val.toEuclideanLin.det ≠ 0 := by
    rw [realize_det]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (A i).isUnit)
  simp_rw [← realize_det] at hc hn
  obtain ⟨i,hi⟩ := hn
  have hne : |(A i).val.toEuclideanLin.det| ≠ p.real {i} := fun h ↦ hi (by rw [h,sub_self])
  haveI : (ν.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map _
  have hh := singular_series p hp _ hρ hl small hA hc ⟨i,hne⟩ (ν.map e.symm) b
  have hu := e.toHomeomorph.measurableEmbedding.mutuallySingular_map hh
  change _ ⟂ₘ ((ν.map e.symm).map e) at hu
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
    show e ∘ e.symm = id from funext e.apply_symm_apply,Measure.map_id] at hu
  exact hu

end SquareFrame

end Escape
end
