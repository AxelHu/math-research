import MultiplicativeConvolutions.FiniteClockStateCounts
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic

/-! The actual signed renewal model in its closed additive group:
real delay and sign parity on each arm, with one common elapsed time. -/
noncomputable section
namespace MultiplicativeConvolutions.SignedClockGroup
open Set Finset
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open scoped Classical

def signBit (s : ℝ) : ZMod 2 := if s<0 then 1 else 0

def signValue (z : ZMod 2) : ℝ := if z=0 then 1 else -1

theorem signValue_add (z w : ZMod 2) : signValue (z+w)=signValue z*signValue w := by
  have h11 : (1:ZMod 2)+1=0 := by exact ZMod.natCast_self 2
  fin_cases z <;> fin_cases w
  · change signValue ((0:ZMod 2)+0)=signValue 0*signValue 0
    simp [signValue]
  · change signValue ((0:ZMod 2)+1)=signValue 0*signValue 1
    simp [signValue]
  · change signValue ((1:ZMod 2)+0)=signValue 1*signValue 0
    simp [signValue]
  · change signValue ((1:ZMod 2)+1)=signValue 1*signValue 1
    simp [signValue,h11,one_ne_zero]

theorem signValue_bit (s : ℝ) : signValue (signBit s)*|s|=s := by
  by_cases h : s<0
  · rw [signBit,if_pos h,signValue,if_neg (one_ne_zero : (1:ZMod 2)≠0),abs_of_neg h]
    ring
  · rw [signBit,if_neg h,signValue,if_pos rfl,abs_of_nonneg (le_of_not_gt h),one_mul]

theorem signValue_sum {J : Type*} (T : Finset J) (b : J→ZMod 2) :
    signValue (∑ j∈T,b j)=∏ j∈T,signValue (b j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [signValue]
  | @insert j T hj ht => rw [Finset.sum_insert hj,Finset.prod_insert hj,signValue_add,ht]

abbrev ClockGroup (I : Type*) := I→ℝ×ZMod 2

variable {I : Type*} [Fintype I] {n : I→ℕ}

def diagonal (t : ℝ) : ClockGroup I := fun _=>(t,0)

def increment (s : ∀ i,Fin (n i)→ℝ) (a : Σ i,Fin (n i)) : ClockGroup I :=
  Pi.single a.1 (clockDuration (s a.1) a.2,signBit (s a.1 a.2))

def clockGroup (s : ∀ i,Fin (n i)→ℝ) : AddSubgroup (ClockGroup I) :=
  (AddSubgroup.closure (Set.range diagonal∪Set.range (increment s))).topologicalClosure

omit [Fintype I] in
theorem diagonal_mem_clockGroup (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) :
    diagonal t∈clockGroup s :=
  AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure (Or.inl (mem_range_self t)))

omit [Fintype I] in
theorem increment_mem_clockGroup (s : ∀ i,Fin (n i)→ℝ) (a : Σ i,Fin (n i)) :
    increment s a∈clockGroup s :=
  AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure (Or.inr (mem_range_self a)))

omit [Fintype I] in
theorem isClosed_clockGroup (s : ∀ i,Fin (n i)→ℝ) :
    IsClosed ((clockGroup s : AddSubgroup (ClockGroup I)) : Set (ClockGroup I)) :=
  AddSubgroup.isClosed_topologicalClosure _

def embedState (v : ClockGroup I) : State I :=
  fun i=>((v i).1,signValue (v i).2*Real.exp (-(v i).1))

def shiftByWords (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (v : ClockGroup I)
    (x : Path n) (N : I→ℕ) : ClockGroup I :=
  v + (∑ i,∑ j∈Finset.range (N i),increment s ⟨i,x i j⟩) - diagonal t

theorem shiftByWords_mem (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (v : ClockGroup I)
    (hv : v∈clockGroup s) (x : Path n) (N : I→ℕ) :
    shiftByWords s t v x N∈clockGroup s :=
  (clockGroup s).sub_mem ((clockGroup s).add_mem hv
    ((clockGroup s).sum_mem (fun _ _=>(clockGroup s).sum_mem
      (fun _ _=>increment_mem_clockGroup s _)))) (diagonal_mem_clockGroup s t)

theorem shiftByWords_coordinate (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (v : ClockGroup I)
    (x : Path n) (N : I→ℕ) (i : I) :
    shiftByWords s t v x N i =
      ((v i).1+elapsed (clockDuration (s i)) (x i) (N i)-t,
       (v i).2+∑ j∈Finset.range (N i),signBit (s i (x i j))) := by
  classical
  have H : (∑ k,∑ j∈Finset.range (N k),increment s ⟨k,x k j⟩) i =
      ∑ j∈Finset.range (N i),(clockDuration (s i) (x i j),signBit (s i (x i j))) := by
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp only [increment,Pi.single_eq_same]
    · intro k _ hk
      have h (j : ℕ) : increment s ⟨k,x k j⟩ i=0 := by
        simp [increment,Pi.single_eq_of_ne (Ne.symm hk)]
      simp [h]
    · simp
  have hF := map_sum (AddMonoidHom.fst ℝ (ZMod 2))
    (fun j : ℕ => (clockDuration (s i) (x i j),signBit (s i (x i j)))) (Finset.range (N i))
  have hS := map_sum (AddMonoidHom.snd ℝ (ZMod 2))
    (fun j : ℕ => (clockDuration (s i) (x i j),signBit (s i (x i j)))) (Finset.range (N i))
  change (∑ j∈Finset.range (N i), (clockDuration (s i) (x i j),signBit (s i (x i j)))).1 =
    ∑ j∈Finset.range (N i), clockDuration (s i) (x i j) at hF
  change (∑ j∈Finset.range (N i), (clockDuration (s i) (x i j),signBit (s i (x i j)))).2 =
    ∑ j∈Finset.range (N i), signBit (s i (x i j)) at hS
  apply Prod.ext <;> simp [shiftByWords,Pi.add_apply,Pi.sub_apply,H,diagonal,elapsed,hF,hS]

theorem sign_prefix_slope {m : ℕ} (s : Fin m→ℝ) (x : ℕ→Fin m) (N : ℕ) :
    signValue (∑ j∈Finset.range N,signBit (s (x j)))*|prefixSlope s x N|=prefixSlope s x N := by
  rw [signValue_sum,prefixSlope]
  simp only [Finset.abs_prod,←Finset.prod_mul_distrib,signValue_bit]

theorem actual_clockGroup_advance (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0< |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (t : ℝ)
    (v : ClockGroup I) (x : Path n) :
    let N (i : I) := stateCut s ha hA t (embedState v) x i
    advance s ha hA t (embedState v) x=embedState (shiftByWords s t v x N) := by
  intro N
  funext i
  rw [show embedState (shiftByWords s t v x N) i =
    (((shiftByWords s t v x N) i).1,
      signValue ((shiftByWords s t v x N) i).2*Real.exp (-((shiftByWords s t v x N) i).1)) from rfl,
    shiftByWords_coordinate]
  apply Prod.ext
  · rfl
  · change Real.exp t*(signValue (v i).2*Real.exp (-(v i).1))*prefixSlope (s i) (x i) (N i) =
      signValue ((v i).2+∑ j∈Finset.range (N i),signBit (s i (x i j)))*
        Real.exp (-((v i).1+elapsed (clockDuration (s i)) (x i) (N i)-t))
    have he : -((v i).1+elapsed (clockDuration (s i)) (x i) (N i)-t)=
        t+(-(v i).1)+(-elapsed (clockDuration (s i)) (x i) (N i)) := by ring
    rw [←sign_prefix_slope (s i) (x i) (N i),he,Real.exp_add,Real.exp_add,signValue_add,
      ←prefix_abs_slope (s i) (hs i)]
    ring

end MultiplicativeConvolutions.SignedClockGroup
