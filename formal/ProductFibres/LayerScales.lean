import ProductFibres.LayerInduction
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Semicontinuity.Basic

/-! A uniform strict dimension gap pays for rounding, even if some
layers disappear entirely. The grid size is fixed before the radius,
the order and the nonnegative widths of the layers are selected. -/
noncomputable section
namespace ProductFibres.Layers
open MeasureTheory Filter Topology Metric Set Blocks
open scoped ENNReal

variable {I : Type*} [Fintype I]

theorem round_down (u : I → ℝ) {η : ℝ} (hη : 0 < η) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < (m : ℝ) ∧ ∀ width : I → ℝ, (∀ i, 0 ≤ width i) → ρ ≤ (∑ i, width i) → (∑ i, width i) ≤ 1 →
      ∃ n : I → ℕ, (∑ i, n i) ≤ m ∧
        (∀ i, 0 < n i → 0 < width i) ∧
        (∀ order i, (slots order n i : ℝ) ≤ m * elapsed order width i) ∧
        (m : ℝ) * (∑ i, width i * u i) ≤ spent n (fun i => u i + η) := by
  let w : I → ℝ := fun i => u i + η
  obtain ⟨m,hm⟩ := exists_nat_gt ((∑ i, |w i|) / (η * ρ))
  have hpos : 0 ≤ (∑ i, |w i|) / (η * ρ) := div_nonneg (Finset.sum_nonneg
    (fun _ _ => abs_nonneg _)) (mul_pos hη hρ).le
  refine ⟨m,hpos.trans_lt hm,?_⟩
  intro width hwidth hmin hsum
  let n : I → ℕ := fun i => ⌊(m : ℝ)*width i⌋₊
  have hlo (i : I) : (n i : ℝ) ≤ m * width i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hwidth i))
  refine ⟨n,?_,?_,?_,?_⟩
  · have h : (∑ i, (n i : ℝ)) ≤ ∑ i, (m : ℝ)*width i :=
      Finset.sum_le_sum fun i _ => hlo i
    rw [← Finset.mul_sum,← Nat.cast_sum] at h
    have h' := h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hsum)
    exact_mod_cast h'
  · intro i hi
    have hi' := (Nat.cast_pos (α:=ℝ)).mpr hi
    exact pos_of_mul_pos_right (hi'.trans_le (hlo i)) (Nat.cast_nonneg _)
  · intro order i
    unfold slots elapsed
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases e : order j ≤ order i
    · simpa only [if_pos e] using hlo j
    · simp [e]
  · have he (i : I) : (m : ℝ)*width i*w i ≤ (n i : ℝ)*w i + |w i| := by
      have hd : 0 ≤ (m : ℝ)*width i - n i := sub_nonneg.mpr (hlo i)
      have hd' : (m : ℝ)*width i - n i ≤ 1 :=
        sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
      have h := (mul_le_mul_of_nonneg_left (le_abs_self (w i)) hd).trans
        (mul_le_mul_of_nonneg_right hd' (abs_nonneg (w i)))
      linarith
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
    rw [Finset.sum_add_distrib] at h
    have eq : (∑ i, (m : ℝ)*width i*w i) =
        (m : ℝ)*(∑ i, width i*u i) + (m : ℝ)*η*(∑ i, width i) := by
      calc
        _ = ∑ i, ((m : ℝ)*(width i*u i) + (m : ℝ)*η*width i) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold w
          ring
        _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    rw [eq] at h
    change (m : ℝ) * (∑ i, width i * u i) ≤ ∑ i, (n i : ℝ) * w i
    have herr : (∑ i, |w i|) ≤ (m : ℝ)*η*(∑ i, width i) := by
      rw [mul_assoc]
      exact ((div_lt_iff₀ (mul_pos hη hρ)).mp hm).le.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hη.le) (Nat.cast_nonneg _))
    exact le_of_add_le_add_right (h.trans (add_le_add le_rfl herr))

variable [Nonempty I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : I → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

theorem strict_reserve (D : ∀ i, (E →L[ℝ] Y i) → ℝ) (hl : ∀ i, LowerSemicontinuous (D i))
    (u : I → ℝ) {S : ∀ i, Set (E →L[ℝ] Y i)}
    (hS : ∀ i, IsCompact (S i)) (hD : ∀ i, ∀ P ∈ S i, u i < D i P) :
    ∃ η : ℝ, 0 < η ∧ ∀ i, ∀ P ∈ S i, u i + η < D i P := by
  have hs (i : I) : ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ S i, u i + ε < D i P := by
    by_cases he : (S i).Nonempty
    · obtain ⟨Q,hQ,hmin⟩ := ((hl i).lowerSemicontinuousOn (S i)).exists_isMinOn he (hS i)
      have hq := hD i Q hQ
      refine ⟨(D i Q-u i)/2,by linarith,?_⟩
      intro P hP
      exact lt_of_lt_of_le (by linarith : u i + (D i Q-u i)/2 < D i Q) (hmin hP)
    · exact ⟨1,zero_lt_one,fun P hP => (he ⟨P,hP⟩).elim⟩
  choose ε hε good using hs
  refine ⟨Finset.univ.inf' Finset.univ_nonempty ε,
    (Finset.lt_inf'_iff _).mpr fun i _ => hε i,?_⟩
  intro i P hP
  exact lt_of_le_of_lt (add_le_add le_rfl (Finset.inf'_le ε (Finset.mem_univ i))) (good i P hP)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)] {μ : Measure E}
  [IsProbabilityMeasure μ]

def partitions (μ : Measure E) (S : ∀ i, Set (E →L[ℝ] Y i)) (u : I → ℝ) (ρ : ℝ) : Prop :=
  ∃ H B a : ℝ, 0 < H ∧ 0 < B ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
    ∀ P : ∀ i, E →L[ℝ] Y i, (∀ i, P i ∈ S i) →
    ∃ ξ : Measure E, ξ ≤ μ ∧ 1 - ξ.real univ ≤ H*R^(-a) ∧
      ∀ (order : I → ℕ) (width : I → ℝ), (∀ i, 0 ≤ width i) →
        ρ ≤ (∑ i, width i) → (∑ i, width i) ≤ 1 →
        ∀ (y : ∀ i, Y i) (r : I → ℝ),
          (∀ i, 0 < width i → r i ≤ R^(-elapsed order width i)) →
          ξ.real (window P y r) ≤ B*R^(-(∑ i, width i*u i))

theorem continuous_layers
    {K : Set E} (hk : Bornology.IsBounded K) (hK : ∀ᵐ x ∂μ, x ∈ K)
    {G : Set (Frame E)} {L : ℝ} (hL : 0 < L)
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), Splice.stopped μ G L t)
    (D : ∀ i, (E →L[ℝ] Y i) → ℝ) (hl : ∀ i, LowerSemicontinuous (D i))
    (hframe : ∀ i C, C ∈ bounded G L → ∀ P : E →L[ℝ] Y i,
      D i (P.comp C.val) = D i P)
    (u : I → ℝ)
    (hdel : ∀ i (v : ℝ) (A : Set (E →L[ℝ] Y i)), IsCompact A → (∀ P ∈ A, v < D i P) →
      Splice.uniform μ A v)
    {S : ∀ i, Set (E →L[ℝ] Y i)}
    (hS : ∀ i, IsCompact (S i)) (hD : ∀ i, ∀ P ∈ S i, u i < D i P) :
    ∀ ρ : ℝ, 0 < ρ → partitions μ S u ρ := by
  intro ρ hρ
  obtain ⟨η,hη,hgap⟩ := strict_reserve D hl u hS hD
  obtain ⟨m,hm,rounding⟩ := round_down u hη hρ
  obtain ⟨H,B,a,hH,hB,ha,good⟩ := discrete_layers hk hK hL hw D hframe
    (fun i => u i+η) (fun i => hdel i (u i+η)) m hS hgap
  refine ⟨H,B,a/m,hH,hB,by positivity,?_⟩
  have ht : Tendsto (fun R : ℝ => R^(-(1/(m:ℝ)))) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_rpow_neg_atTop (by positivity),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact Real.rpow_pos_of_pos hR _
  filter_upwards [ht.eventually good,eventually_ge_atTop (1:ℝ)] with R hg hR
  intro P hP
  have hpos := zero_lt_one.trans_le hR
  obtain ⟨ξ,hξ,hloss,hcap⟩ := hg P hP
  haveI : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ hξ
  have hp (r : ℝ) : (R^(-(1/(m:ℝ))))^r = R^(-(r/m)) := by
    rw [← Real.rpow_mul hpos.le]
    congr 1
    ring
  rw [hp,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at hloss
  refine ⟨ξ,hξ,sub_le_comm.mp hloss,?_⟩
  intro order width hwidth hmin hsum y r hr
  obtain ⟨n,hn,hsub,hslots,hprice⟩ := rounding width hwidth hmin hsum
  have hr' (i : I) (hi : 0 < n i) : r i ≤ (R^(-(1/(m:ℝ))))^(slots order n i) := by
    refine (hr i (hsub i hi)).trans ?_
    rw [← Real.rpow_mul_natCast hpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hR
    rw [show -(1/(m:ℝ)) * (slots order n i : ℝ) = -((slots order n i : ℝ)/m) by ring]
    exact neg_le_neg ((div_le_iff₀' hm).mpr (hslots order i))
  have h := hcap order n hn y r hr'
  rw [hp] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR
      (neg_le_neg ((le_div_iff₀' hm).mpr hprice))) hB.le)))

end ProductFibres.Layers
