import PeakFlat.FiniteTransferResidual
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform probe error from dropping the late path tail, using its
genuine finite transfer approximation and geometric phase decay. -/
noncomputable section
namespace PeakFlat.TransferProbeTail
open Filter Topology Finset PeakFlat.FiniteTransferResidual PeakFlat.LabeledPhaseTransfer
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem tail_drop_vector_bound (A : ℕ→X→L[ℂ] X) (P : X→L[ℂ] X) (v : X)
    (hA : ∀ n,‖A n‖≤1) (hP : ‖P‖≤1) (hv : ‖v‖≤1) (hPv : P v=v)
    {C q : ℝ} (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1) (N : ℕ)
    (hErr : ∀ j,‖A (N+j)-P‖≤C*q^(N+j)) (r : ℕ) :
    ‖products A 0 (N+r) v-products A 0 N v‖≤C*q^N/(1-q) := by
  have H : products (fun _=>P) N r v=v := by
    clear hErr
    induction r generalizing N with
    | zero => rfl
    | succ r ih => simp only [products,ContinuousLinearMap.comp_apply,ih,hPv]
  have hT (n : ℕ) : ‖A n-P‖≤ if n<N then 2 else C*q^n := by
    split
    · exact (norm_sub_le _ _).trans (by linarith [hA n,hP])
    · have E : N+(n-N)=n := by omega
      simpa only [E] using hErr (n-N)
  have hBound := products_difference A (fun _=>P) hA (fun _=>hP)
    (fun n=>if n<N then 2 else C*q^n) hT N r
  have he (r : ℕ) : (∑ j∈range r, (if N+j<N then 2 else C*q^(N+j))) =
      C*q^N*∑ j∈range r,q^j := by
    rw [mul_sum]
    exact sum_congr rfl (fun j _=>by simp only [if_neg (by omega : ¬N+j<N),pow_add]; ring)
  rw [he] at hBound
  have hGeom := (summable_geometric_of_lt_one hq hq₁).sum_le_tsum (range r) (fun j _=>pow_nonneg hq j)
  rw [tsum_geometric_of_lt_one hq hq₁] at hGeom
  have hDiff : ‖products A N r-products (fun _=>P) N r‖≤C*q^N/(1-q) := by
    refine hBound.trans ((mul_le_mul_of_nonneg_left hGeom (mul_nonneg hC (pow_nonneg hq N))).trans_eq ?_)
    ring
  rw [products_concat,ContinuousLinearMap.comp_apply,zero_add]
  have E : products A 0 N (products A N r v)-products A 0 N v =
      (products A 0 N) ((products A N r-products (fun _=>P) N r) v) := by
    rw [ContinuousLinearMap.sub_apply,H,map_sub]
  rw [E]
  refine ((products A 0 N).le_opNorm _).trans ?_
  apply (mul_le_of_le_one_left (norm_nonneg _) (products_norm_le_one A hA _ _)).trans
  exact ((products A N r-products (fun _=>P) N r).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hDiff)

theorem tail_drop_probe_limit (A : ℕ→X→L[ℂ] X) (P : X→L[ℂ] X) (v z : X)
    (hA : ∀ n,‖A n‖≤1) (hP : ‖P‖≤1) (hv : ‖v‖≤1) (hPv : P v=v)
    {C q : ℝ} (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1) (N : ℕ)
    (hErr : ∀ j,‖A (N+j)-P‖≤C*q^(N+j))
    (hLim : Tendsto (fun r=>products A 0 r v) atTop (𝓝 z)) :
    ‖z-products A 0 N v‖≤C*q^N/(1-q) := by
  have H := ((hLim.comp (tendsto_add_atTop_nat N)).sub_const (products A 0 N v)).norm
  apply le_of_tendsto H
  exact Eventually.of_forall fun r => by
    simpa only [Function.comp_apply,Nat.add_comm] using tail_drop_vector_bound A P v hA hP hv hPv hC hq hq₁ N hErr r

#print axioms tail_drop_probe_limit
end PeakFlat.TransferProbeTail
