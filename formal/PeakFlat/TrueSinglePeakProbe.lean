import PeakFlat.CentralTransferSandwich

/-! The finite central block probe converges to the genuine peak
height if the infinite localized probe does. -/
noncomputable section
namespace PeakFlat.TrueSinglePeakProbe
open Filter Topology PeakFlat.LabeledPhaseTransfer PeakFlat.TransferProbeTail PeakFlat.CentralTransferSandwich
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem true_central_block_probe_tendsto (A : ℤ→X→L[ℂ] X) (P : X→L[ℂ] X)
    (v : X) (eval : X→L[ℂ] ℂ) (Z : ℕ→X) (θ : ℂ)
    (hA : ∀ j,‖A j‖≤1) (hP : ‖P‖≤1) (hv : ‖v‖≤1) (hPv : P v=v)
    (hEval : ‖eval‖≤1) (C q : ℝ) (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hD : ∀ j,‖A j-P‖≤C*q^j.natAbs)
    (hLim : ∀ m,Tendsto (fun N=>products (raw A m) 0 N v) atTop (𝓝 (Z m)))
    (hProbe : Tendsto (fun m=>eval (Z m)) atTop (𝓝 θ)) :
    Tendsto (fun r=>eval (products (raw A (2*r+1)) 0 (4*r+3) v)) atTop (𝓝 θ) := by
  have hClock : Tendsto (fun r : ℕ=>2*r+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    exact (eventually_ge_atTop m).mono (fun r hr=>by omega)
  have hT := hProbe.comp hClock
  have hE (r : ℕ) : ‖eval (Z (2*r+1))-eval (products (raw A (2*r+1)) 0 (4*r+3) v)‖
      ≤ C*q^(r+1)/(1-q) := by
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
  have Htail := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).comp
    (tendsto_add_atTop_nat 1)).const_mul C
  have Htail' : Tendsto (fun r : ℕ=>C*q^(r+1)/(1-q)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,zero_div] using Htail.div_const (1-q)
  rw [Metric.tendsto_nhds] at hT ⊢
  intro ε hε
  filter_upwards [hT (ε/2) (by positivity),Htail'.eventually_lt_const
    (show 0<ε/2 by positivity)] with r hZ hTail
  have h := dist_triangle (eval (products (raw A (2*r+1)) 0 (4*r+3) v)) (eval (Z (2*r+1))) θ
  have hFirst : dist (eval (products (raw A (2*r+1)) 0 (4*r+3) v)) (eval (Z (2*r+1)))<ε/2 := by
    rw [dist_comm,dist_eq_norm]
    exact (hE r).trans_lt hTail
  simp only [Function.comp_apply] at hZ
  exact h.trans_lt ((add_lt_add hFirst hZ).trans_eq (by ring))

#print axioms true_central_block_probe_tendsto
end PeakFlat.TrueSinglePeakProbe
