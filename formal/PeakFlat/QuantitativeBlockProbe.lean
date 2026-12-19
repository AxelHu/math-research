import PeakFlat.TrueSinglePeakProbe

/-! Quantitative version of the finite-bulk probe comparison, without
dropping the geometric rate available from the original clock. -/
noncomputable section
namespace PeakFlat.QuantitativeBlockProbe
open Filter Topology PeakFlat.LabeledPhaseTransfer PeakFlat.TransferProbeTail PeakFlat.CentralTransferSandwich
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem central_block_true_probe_error (A : ℤ→X→L[ℂ] X) (P : X→L[ℂ] X)
    (v : X) (eval : X→L[ℂ] ℂ) (Z : ℕ→X)
    (hA : ∀ j,‖A j‖≤1) (hP : ‖P‖≤1) (hv : ‖v‖≤1) (hPv : P v=v)
    (hEval : ‖eval‖≤1) (C q : ℝ) (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hD : ∀ j,‖A j-P‖≤C*q^j.natAbs)
    (hLim : ∀ m,Tendsto (fun N=>products (raw A m) 0 N v) atTop (𝓝 (Z m))) (r : ℕ) :
    ‖eval (Z (2*r+1))-eval (products (raw A (2*r+1)) 0 (4*r+3) v)‖≤C*q^(r+1)/(1-q) := by
  let m := 2*r+1
  let N := 4*r+3
  let D := C/q^m
  have hD₀ : 0≤D := div_nonneg hC (pow_nonneg hq.le _)
  have hN : m≤N := by dsimp [m,N]; omega
  have hErr (j : ℕ) : ‖raw A m (N+j)-P‖≤D*q^(N+j) := by
    have hL : (((m:ℤ)-(N+j:ℕ)).natAbs)=N+j-m := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_natAbs,abs_of_nonpos (by omega : (m:ℤ)-(N+j:ℕ)≤0)]
      omega
    have H := hD ((m:ℤ)-(N+j:ℕ))
    rw [hL] at H
    change ‖A ((m:ℤ)-(N+j:ℕ))-P‖≤_
    refine H.trans_eq ?_
    have hp : q^(N+j)=q^m*q^(N+j-m) := by
      rw [←pow_add]
      congr 1
      omega
    dsimp only [D]
    rw [hp]
    field_simp [pow_ne_zero _ hq.ne']
  have H := tail_drop_probe_limit (raw A m) P v (Z m) (fun n=>hA _) hP hv hPv
    hD₀ hq.le hq₁ N hErr (hLim m)
  change ‖eval (Z m)-eval (products (raw A m) 0 N v)‖≤_
  rw [←map_sub]
  refine ((eval.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hEval).trans H)).trans ?_
  have hPwr : D*q^N≤C*q^(r+1) := by
    have hS : N=m+(r+1)+(r+1) := by dsimp [m,N]; omega
    rw [hS,pow_add,pow_add]
    have He : D*(q^m*q^(r+1)*q^(r+1))=(C*q^(r+1))*q^(r+1) := by
      dsimp [D]
      field_simp [pow_ne_zero _ hq.ne']
    rw [He]
    exact mul_le_of_le_one_right (mul_nonneg hC (pow_nonneg hq.le _))
      (pow_le_one₀ hq.le hq₁.le)
  exact div_le_div_of_nonneg_right hPwr (sub_nonneg.mpr hq₁.le)

#print axioms central_block_true_probe_error
end PeakFlat.QuantitativeBlockProbe
