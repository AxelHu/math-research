import MultiplicativeConvolutions.ActualClockRescaling
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! The full original code, including overlapping systems, has
uniformly small image diameter on cylinders of a common finite depth.
No separation is needed for this direction of the estimate. -/
noncomputable section
namespace MultiplicativeConvolutions.CodedCylinderDiameters
open Set Filter Topology Metric Finset
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling

variable {m : ℕ} {E : Set ℝ}

theorem wordMap_same_prefix (C : CodingData E m) (n : ℕ) {w v : ℕ→Fin m}
    (h : ∀ i<n,w i=v i) : wordMap C.S n w=wordMap C.S n v := by
  induction n generalizing w v with
  | zero => rfl
  | succ n ih =>
    funext y
    rw [wordMap,wordMap,h 0 (Nat.zero_lt_succ _),
      ih (w:=tail w) (v:=tail v) (fun j hj=>h (j+1) (Nat.succ_lt_succ hj))]

theorem code_close_in_prefix (C : CodingData E m) (n : ℕ) {w v : ℕ→Fin m}
    (h : ∀ i<n,w i=v i) :
    dist (C.code w) (C.code v)≤C.β^n*C.D := by
  rw [code_at_prefix C w n, code_at_prefix C v n, wordMap_same_prefix C n h]
  refine (prefix_dist_upper C.S C.β_nonneg C.ratio_bounds n v _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (C.diameter_bound _ (C.code_mem _) _ (C.code_mem _))
    (pow_nonneg C.β_nonneg n)

theorem common_prefix_depth (C : CodingData E m) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ,∀ n≥N,∀ w v : ℕ→Fin m,
      (∀ i<n,w i=v i) → dist (C.code w) (C.code v)<ε := by
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one C.β_nonneg C.β_lt_one).mul_const C.D
  rw [zero_mul] at H
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.eventually_lt_const hε)
  exact ⟨N,fun n hn w v h=> (code_close_in_prefix C n h).trans_lt (hN n hn)⟩

variable {I : Type*} [Fintype I]

theorem product_prefix_depth (E : I→Set ℝ) (C : ∀ i,CodingData (E i) m) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ,∀ n≥N,∀ w v : I→ℕ→Fin m,
      (∀ j i,i<n → w j i=v j i) →
      dist (fun j=>(C j).code (w j)-(C j).center) (fun j=>(C j).code (v j)-(C j).center)<ε := by
  classical
  choose N hN using fun j=>common_prefix_depth (C j) hε
  refine ⟨Finset.univ.sup N,fun n hn w v h=>?_⟩
  apply (dist_pi_lt_iff hε).mpr
  intro j
  have Hj : N j≤n := (Finset.le_sup (f:=N) (Finset.mem_univ j)).trans hn
  simpa only [dist_sub_right] using hN j n Hj (w j) (v j) (h j)

end MultiplicativeConvolutions.CodedCylinderDiameters
