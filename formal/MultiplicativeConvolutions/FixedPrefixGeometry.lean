import MultiplicativeConvolutions.ActualAffineCalendarCoding
import MultiplicativeConvolutions.BlockedAffineCoding
import MultiplicativeConvolutions.ClockMatrixObservations

/-! The error of using a fixed rather than stopped prefix is already
bounded in grid units after K blocks if t <= K times the minimum block
duration, uniformly in the physical signed starting state. -/
noncomputable section
namespace MultiplicativeConvolutions.FixedPrefixGeometry
open Set Metric
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.BlockedAffineCoding
variable {I : Type*} {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}

theorem full_to_fixed (C : ∀ i,CodingData (E i) (m i)) (b s : ∀ i,Fin (m i)→ℝ)
    (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z) (hs : ∀ i j,0 < abs (s i j))
    {a : ℝ} (ha : ∀ i j,a≤clockDuration (s i) j) (K : ℕ) (t : ℝ) (ht : t≤(K:ℝ)*a)
    (v₀ : State I) (hv : ∀ i,|(v₀ i).2|≤1) (x : Letters m) (i : I) :
    |Real.exp t*centeredObserved C v₀ x i-Real.exp t*centerFromWord C v₀ (pre (fun _=>K) x) i|≤(C i).D := by
  let w (j : ℕ) := x (i,j)
  let z := (C i).code (fun j=>w (K+j))
  have he₀ : (C i).code w=wordMap (C i).S K w (C i).center+prefixSlope (s i) w K*(z-(C i).center) :=
    (code_at_prefix (C i) w K).trans (prefix_affine (C i) (b i) (s i) (hC i) w K z (C i).center)
  have he := wordMap_prefix_congr (C i).S (u:=w) (w:=extendCutWord (pre (fun _ : I=>K) x) i) (n:=K)
    (fun j hj=>by simp [extendCutWord,pre,hj,w]) (C i).center
  have hd : |z-(C i).center|≤(C i).D := (Real.dist_eq z (C i).center) ▸
    (C i).diameter_bound z ((C i).code_mem _) (C i).center (C i).center_mem
  have hp : Real.exp t*|prefixSlope (s i) w K|≤1 := by
    rw [prefix_abs_slope _ (hs i),←Real.exp_add,Real.exp_le_one_iff]
    linarith only [ht,elapsed_lower _ (ha i) w K]
  change |Real.exp t*((v₀ i).2*((C i).code w-(C i).center))-
    Real.exp t*((v₀ i).2*(wordMap (C i).S K _ (C i).center-(C i).center))|≤_
  rw [←he,he₀]
  rw [show Real.exp t*((v₀ i).2*(wordMap (C i).S K w (C i).center+prefixSlope (s i) w K*(z-(C i).center)-(C i).center))-
    Real.exp t*((v₀ i).2*(wordMap (C i).S K w (C i).center-(C i).center))=
    (Real.exp t*prefixSlope (s i) w K)*(v₀ i).2*(z-(C i).center) by ring]
  simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (hv i)).trans hp)
    (abs_nonneg _)).trans ((one_mul _).le.trans hd)
end MultiplicativeConvolutions.FixedPrefixGeometry
