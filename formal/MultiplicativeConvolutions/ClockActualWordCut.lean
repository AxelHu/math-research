import MultiplicativeConvolutions.NormalizedClockStationarity
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-! The exact finite transition chooses the true stopped words in the
original infinite Bernoulli paths, including all delay boundary cases. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockActualWordCut

open MeasureTheory Set
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.RenewalIncomingBalance
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockOutgoingWeights
open scoped Classical ENNReal BigOperators

def prefixList {J : Type*} (x : ℕ→J) (k : ℕ) : List J :=
  List.ofFn fun j : Fin k => x j

theorem length_prefixList {J : Type*} (x : ℕ→J) (k : ℕ) : (prefixList x k).length=k :=
  List.length_ofFn

theorem duration_prefixList {J : Type*} (d : J→ℝ) (x : ℕ→J) (k : ℕ) :
    duration d (prefixList x k)=elapsed d x k := by
  rw [duration,prefixList,List.map_ofFn,List.sum_ofFn,elapsed]
  exact Fin.sum_univ_eq_sum_range (d ∘ x) k

theorem last_prefixList_succ {J : Type*} (x : ℕ→J) (k : ℕ) :
    (prefixList x (k+1)).reverse.head?=some (x k) := by
  rw [prefixList,List.ofFn_succ_last,List.reverse_append]
  rfl

theorem guard_prefix_iff_cut {J : Type*} (d : J→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤d j)
    (x : ℕ→J) (k : ℕ) (c t : ℝ) :
    cutGuard d c t (prefixList x k) ↔ firstCut d ha hA x (t-c)=k := by
  cases k with
  | zero =>
    have h₀ : firstCut d ha hA x (t-c)=0 ↔ t-c≤0 := by
      constructor
      · intro h
        simpa [h,elapsed] using firstCut_reaches d ha hA x (t-c)
      · intro h
        have he : t-c≤elapsed d x 0 := by simpa [elapsed] using h
        exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_cut d ha hA x (t-c)) he)
    have he : elapsed d x 0=0 := by simp [elapsed]
    rw [h₀,cutGuard,duration_prefixList,he,add_zero]
    constructor
    · intro h
      exact sub_nonpos.mpr h.1
    · intro h
      refine ⟨sub_nonpos.mp h,fun j hj=>?_⟩
      simp [prefixList] at hj
  | succ k =>
    rw [cut_eq_succ_iff,cutGuard,duration_prefixList,last_prefixList_succ]
    simp only [Option.some.injEq,forall_eq']
    rw [elapsed_succ]
    constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩

variable {I : Type*} [Fintype I] {n : I→ℕ}

def actualWords (s : ∀ i,Fin (n i)→ℝ)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (v : clockGroup s) (x : Path n)
    (hK : ∀ i,stateCut s ha hA t (embedState v.val) x i≤K) : Words n K :=
  fun i => ⟨prefixList (x i) (stateCut s ha hA t (embedState v.val) x i),
    boundedWords_mem.mpr (by simpa only [length_prefixList] using hK i)⟩

omit [Fintype I] in
theorem actualCut_bound (s : ∀ i,Fin (n i)→ℝ)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (v : clockGroup s) (x : Path n)
    (hv : ∀ i,0≤delay s i v) (hK : t≤(K:ℝ)*a) :
    ∀ i,stateCut s ha hA t (embedState v.val) x i≤K := by
  intro i
  change firstCut (clockDuration (s i)) ha (hA i) (x i) (t-delay s i v)≤K
  exact Nat.find_min' (exists_cut _ ha (hA i) _ _) <|
    (sub_le_self _ (hv i)).trans (hK.trans (elapsed_lower _ (hA i) _ _))

theorem actualWords_translation (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (v : clockGroup s) (x : Path n)
    (hK : ∀ i,stateCut s ha hA t (embedState v.val) x i≤K) :
    advance s ha hA t (embedState v.val) x =
      embedState (v+wordShift s t (actualWords s ha hA K t v x hK)).val := by
  rw [actual_clockGroup_advance s hs ha hA]
  congr 1
  let M (i : I) := stateCut s ha hA t (embedState v.val) x i
  let F (i : I) := ((actualWords s ha hA K t v x hK i).val.map (incrementOnArm s i)).sum
  have hF (i : I) : (F i).val=∑ j∈Finset.range (M i),increment s ⟨i,x i j⟩ := by
    simp only [F,actualWords,prefixList,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    change (clockGroup s).subtype (∑ j : Fin (M i),incrementOnArm s i (x i j))=_
    rw [map_sum]
    exact Fin.sum_univ_eq_sum_range (fun j=>increment s ⟨i,x i j⟩) (M i)
  have hsum : (∑ i,F i : clockGroup s).val =
      ∑ i,∑ j∈Finset.range (M i),increment s ⟨i,x i j⟩ := by
    change (clockGroup s).subtype (∑ i,F i)=_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _=>hF i
  change v.val+(∑ i,∑ j∈Finset.range (M i),increment s ⟨i,x i j⟩)-SignedClockGroup.diagonal t =
    v.val+((∑ i,F i : clockGroup s).val-SignedClockGroup.diagonal t)
  rw [hsum]
  abel

end MultiplicativeConvolutions.ClockActualWordCut
