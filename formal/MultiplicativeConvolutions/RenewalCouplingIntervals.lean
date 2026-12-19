import MultiplicativeConvolutions.RenewalCutSemigroup
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A pathwise bound on the set of exceptional coupling times for two
starting delays. This is the exact continuous-time first-cut coupling,
not a discretization of the original renewal process. -/
noncomputable section
namespace MultiplicativeConvolutions.RenewalCouplingIntervals

open MeasureTheory Set
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RenewalCutSemigroup
open scoped Classical ENNReal BigOperators

variable {J : Type*}

def badTimes (d : J→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤d j)
    (x : ℕ→J) (c c' T : ℝ) : Set ℝ :=
  {t | t∈Icc 0 T ∧ firstCut d ha hA x (t-c)≠firstCut d ha hA x (t-c')}

theorem unequal_cut_belongs_interval (d : J→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤d j)
    (x : ℕ→J) (c c' t : ℝ)
    (hne : firstCut d ha hA x (t-c)≠firstCut d ha hA x (t-c')) :
    let k := firstCut d ha hA x (t-max c c')
    t∈Icc (elapsed d x k+min c c') (elapsed d x k+max c c') := by
  by_cases hcc : c≤c'
  · simp only [max_eq_right hcc,min_eq_left hcc,mem_Icc]
    have hle : firstCut d ha hA x (t-c')≤firstCut d ha hA x (t-c) :=
      cut_mono d ha hA x (by linarith)
    have hp := firstCut_earlier d ha hA x (t-c) (lt_of_le_of_ne hle (Ne.symm hne))
    have hh := firstCut_reaches d ha hA x (t-c')
    exact ⟨by linarith,by linarith⟩
  · have hcc' : c'≤c := le_of_not_ge hcc
    simp only [max_eq_left hcc',min_eq_right hcc',mem_Icc]
    have hle : firstCut d ha hA x (t-c)≤firstCut d ha hA x (t-c') :=
      cut_mono d ha hA x (by linarith)
    have hp := firstCut_earlier d ha hA x (t-c') (lt_of_le_of_ne hle hne)
    have hh := firstCut_reaches d ha hA x (t-c)
    exact ⟨by linarith,by linarith⟩

theorem badTimes_cover (d : J→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤d j)
    (x : ℕ→J) (c c' T : ℝ) (hc : 0≤c) (N : ℕ) (hT : T≤(N:ℝ)*a) :
    badTimes d ha hA x c c' T ⊆ ⋃ k : Fin (N+1),
      Icc (elapsed d x k+min c c') (elapsed d x k+max c c') := by
  intro t ht
  let k := firstCut d ha hA x (t-max c c')
  have hm : 0≤max c c' := hc.trans (le_max_left _ _)
  have hk : k≤N := Nat.find_min' (exists_cut d ha hA x _)
    ((sub_le_self _ hm).trans (ht.1.2.trans (hT.trans (elapsed_lower _ hA _ _))))
  exact Set.mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_of_le hk⟩,unequal_cut_belongs_interval d ha hA x c c' t ht.2⟩

theorem volume_badTimes_le (d : J→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤d j)
    (x : ℕ→J) (c c' T : ℝ) (hc : 0≤c) (N : ℕ) (hT : T≤(N:ℝ)*a) :
    volume (badTimes d ha hA x c c' T) ≤
      (N+1:ℕ)*ENNReal.ofReal |c-c'| := by
  refine (measure_mono (badTimes_cover d ha hA x c c' T hc N hT)).trans ?_
  apply (measure_iUnion_le _).trans
  have hlen : max c c'-min c c'=|c-c'| := by
    by_cases h : c≤c'
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' := le_of_not_ge h
      rw [max_eq_left h',min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
  have hcst (k : Fin (N+1)) :
      volume (Icc (elapsed d x k+min c c') (elapsed d x k+max c c')) =
        ENNReal.ofReal |c-c'| := by
    rw [Real.volume_Icc,←hlen]
    congr 1
    ring
  simp only [hcst,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

end MultiplicativeConvolutions.RenewalCouplingIntervals
