import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A stochastic kernel on any nonempty finite state set has a
stationary probability, by genuine Cesàro averages. -/
noncomputable section
namespace PeakFlat.FiniteStationaryProbability
open Finset Filter Topology
variable {S : Type*} [Fintype S]

def evolve (P : S→S→ℝ) (x : S→ℝ) (j : S) := ∑ i,x i*P i j

def traj (P : S→S→ℝ) (x : S→ℝ) : ℕ→S→ℝ
  | 0 => x
  | n+1 => evolve P (traj P x n)

def avg (P : S→S→ℝ) (x : S→ℝ) (n : ℕ) (j : S) : ℝ :=
  (∑ r∈range (n+1),traj P x r j)/(n+1:ℝ)

theorem trajectory_simplex (P : S→S→ℝ) (x : S→ℝ)
    (hP : ∀ i j,0≤P i j) (hRows : ∀ i,∑ j,P i j=1)
    (hx : ∀ i,0≤x i) (hMass : ∑ i,x i=1) :
    ∀ n,(∀ i,0≤traj P x n i) ∧ ∑ i,traj P x n i=1 := by
  intro n
  induction n with
  | zero => exact ⟨hx,hMass⟩
  | succ n ih =>
      refine ⟨fun j=>sum_nonneg (fun i _=>mul_nonneg (ih.1 i) (hP i j)),?_⟩
      simp only [traj,evolve]
      rw [sum_comm]
      simpa only [←mul_sum,hRows,mul_one] using ih.2

theorem avg_simplex (P : S→S→ℝ) (x : S→ℝ)
    (hs : ∀ n,(∀ i,0≤traj P x n i) ∧ ∑ i,traj P x n i=1) (n : ℕ) :
    (∀ i,0≤avg P x n i) ∧ ∑ i,avg P x n i=1 := by
  refine ⟨fun i=>div_nonneg (sum_nonneg (fun r _=>(hs r).1 i)) (by positivity),?_⟩
  simp only [avg,←sum_div]
  rw [sum_comm]
  simp only [hs,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one]
  exact div_self (by positivity)

theorem evolve_avg_difference (P : S→S→ℝ) (x : S→ℝ) (n : ℕ) (i : S) :
    evolve P (avg P x n) i-avg P x n i=
      (traj P x (n+1) i-x i)/(n+1:ℝ) := by
  simp only [evolve,avg,div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [sum_comm]
  rw [←sub_div]
  change ((∑ r∈range (n+1),traj P x (r+1) i)-(∑ r∈range (n+1),traj P x r i))/(n+1:ℝ) = _
  have H := sum_range_sub' (fun r=>traj P x r i) (n+1)
  rw [sum_sub_distrib] at H
  refine congrArg (·/(n+1:ℝ)) ?_
  change (∑ r∈range (n+1),traj P x (r+1) i)-(∑ r∈range (n+1),traj P x r i) = _
  change _ = x i-traj P x (n+1) i at H
  linear_combination -H

theorem finite_stationary_probability [Nonempty S] (P : S→S→ℝ) (hP : ∀ i j,0≤P i j)
    (hRows : ∀ i,∑ j,P i j=1) :
    ∃ π : S→ℝ, (∀ i,0≤π i) ∧ (∑ i,π i=1) ∧ ∀ j,∑ i,π i*P i j=π j := by
  classical
  let i₀ : S := Classical.choice ‹Nonempty S›
  let x : S→ℝ := fun i=>if i=i₀ then 1 else 0
  have hx : ∀ i,0≤x i := fun i=>by dsimp [x]; split <;> norm_num
  have hMass : ∑ i,x i=1 := by simp [x]
  have hT := trajectory_simplex P x hP hRows hx hMass
  have hA := avg_simplex P x hT
  have hCompact : IsCompact (Set.Icc (0:S→ℝ) 1) := isCompact_Icc
  have hInside (n : ℕ) : avg P x n ∈ Set.Icc (0:S→ℝ) 1 := by
    refine ⟨(hA n).1, fun i=>?_⟩
    have H := single_le_sum (fun j _=>(hA n).1 j) (mem_univ i)
    simpa only [(hA n).2,Pi.one_apply] using H
  obtain ⟨π,hπ,f,hf,hLim⟩ := hCompact.tendsto_subseq hInside
  have hl (j : S) : Tendsto (fun n=>avg P x (f n) j) atTop (𝓝 (π j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hLim
  have hSum : ∑ i,π i=1 := by
    have H := tendsto_finset_sum univ (fun i _=>hl i)
    have Hc : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 (∑ i,π i)) := by
      simpa only [(hA _).2] using H
    exact tendsto_nhds_unique Hc tendsto_const_nhds
  refine ⟨π,hπ.1,hSum,fun j=>?_⟩
  have hlim := Tendsto.sub (tendsto_finset_sum univ (fun i _=>(hl i).mul_const (P i j))) (hl j)
  have hD (n : ℕ) : |evolve P (avg P x n) j-avg P x n j|≤(1:ℝ)/(n+1) := by
    rw [evolve_avg_difference,abs_div,abs_of_nonneg (by positivity : 0≤(n+1:ℝ))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have U : traj P x (n+1) j≤1 := by
      have K := single_le_sum (fun i _=>(hT (n+1)).1 i) (mem_univ j)
      simpa only [(hT (n+1)).2] using K
    have X : x j≤1 := by
      have K := single_le_sum (fun i _=>hx i) (mem_univ j)
      simpa only [hMass] using K
    exact abs_le.mpr ⟨by linarith only [X,(hT (n+1)).1 j],by linarith only [U,hx j]⟩
  have hZero : Tendsto (fun n=>evolve P (avg P x n) j-avg P x n j) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n=>?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Real.norm_eq_abs] using hD n
  have hZ := hZero.comp hf.tendsto_atTop
  have HH : (∑ i,π i*P i j)-π j=0 := tendsto_nhds_unique hlim hZ
  exact sub_eq_zero.mp HH

#print axioms finite_stationary_probability
end PeakFlat.FiniteStationaryProbability
