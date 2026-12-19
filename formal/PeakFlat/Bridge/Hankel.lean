import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! A leading-minor form of the Hankel criterion for a real sequence.
If all sufficiently large leading Hankel determinants vanish, the last
invertible one determines a recurrence for the entire sequence. -/

noncomputable section
namespace PeakBridge
open Finset Matrix Filter

def hankel (f : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => f (i.val + j.val)

def combine (f : ℕ → ℝ) {d : ℕ} (c : Fin d → ℝ) (n : ℕ) : ℝ :=
  ∑ i, f (n+i.val) * c i

theorem combine_kernel {f : ℕ → ℝ} {d : ℕ} {x : Fin d → ℝ} :
    hankel f d *ᵥ x = 0 ↔ ∀ n < d, combine f x n = 0 := by
  constructor
  · intro hx n hn
    exact congrFun hx ⟨n,hn⟩
  · intro h
    exact funext (fun i => h i.val i.isLt)

theorem combine_comm (f : ℕ → ℝ) {d m : ℕ} (c : Fin d → ℝ) (v : Fin m → ℝ) (n : ℕ) :
    combine (combine f c) v n = combine (combine f v) c n := by
  unfold combine
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
    rw [show n+j.val+i.val=n+i.val+j.val by omega]
    ring))

def defect (f : ℕ → ℝ) {d : ℕ} (c : Fin d → ℝ) (n : ℕ) : ℝ :=
  f (n+d)-combine f c n

theorem combine_defect (f : ℕ → ℝ) {d m : ℕ} (c : Fin d → ℝ) (v : Fin m → ℝ) (n : ℕ) :
    combine (defect f c) v n = defect (combine f v) c n := by
  unfold defect
  rw [← combine_comm]
  unfold combine
  simp only [sub_mul,sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [show n+i.val+d=n+d+i.val by omega])

/-- An invertible leading minor forces a nonzero kernel vector of a
larger minor to have a nonzero coordinate outside the smaller one. -/
theorem high_coordinate {f : ℕ → ℝ} {d n : ℕ} (hd : (hankel f d).det ≠ 0)
    (hle : d ≤ n) (x : Fin n → ℝ) (hx : x ≠ 0) (h : ∀ k < n, combine f x k = 0) :
    ∃ j, d ≤ (j:Fin n).val ∧ x j ≠ 0 := by
  by_contra! h0
  let y (i : Fin d) := x (i.castLE hle)
  have hy : hankel f d *ᵥ y = 0 := by
    rw [combine_kernel]
    intro k hk
    rw [← h k (hk.trans_le hle)]
    apply Fintype.sum_of_injective (Fin.castLE hle) (Fin.castLE_injective hle)
    · intro i hi
      have hc : d ≤ i.val := by
        by_contra! hc
        exact hi ⟨⟨i.val,hc⟩,rfl⟩
      rw [h0 i hc,mul_zero]
    · intro i
      rfl
  have hy0 : y = 0 := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hd))
    rw [hy,mulVec_zero]
  apply hx
  funext i
  by_cases hi : d ≤ i.val
  · exact h0 i hi
  · exact congrFun hy0 ⟨i.val,lt_of_not_ge hi⟩

/-- A first failure at position s would make the leading minor of size
s+1 nonsingular.  Pair the residual with a kernel vector at its last
nonzero coordinate to avoid block matrix permutations. -/
theorem first_failure {f : ℕ → ℝ} {d s : ℕ} (hd : (hankel f d).det ≠ 0)
    (c : Fin d → ℝ) (hle : d ≤ s)
    (hzero : ∀ i < s, defect f c i = 0) (hne : defect f c s ≠ 0) :
    (hankel f (s+1)).det ≠ 0 := by
  intro hdet
  obtain ⟨x,hx,hkernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h := combine_kernel.mp hkernel
  obtain ⟨j,hj,hxj⟩ := high_coordinate hd (by omega : d ≤ s+1) x hx h
  let S := univ.filter (fun i => x i ≠ 0)
  have hS : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hxj⟩⟩
  let k := S.max' hS
  have hk : x k ≠ 0 := (mem_filter.mp (S.max'_mem hS)).2
  have hk' : d ≤ k.val := hj.trans (S.le_max' j (mem_filter.mpr ⟨mem_univ _,hxj⟩))
  let r := s-k.val
  have hr : r+k.val = s := by unfold r; omega
  have hh : combine (defect f c) x r = 0 := by
    rw [combine_defect,defect,h (r+d) (by omega),combine]
    have hz : (∑ i : Fin d, combine f x (r+i.val) * c i) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [h _ (by omega),zero_mul]
    rw [hz,sub_zero]
  unfold combine at hh
  rw [sum_eq_single k,hr] at hh
  · exact (mul_ne_zero hne hk) hh
  · intro i _ hne'
    by_cases hi : x i=0
    · rw [hi,mul_zero]
    have hik : i ≤ k := S.le_max' i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rw [hzero _ (by omega),zero_mul]
  · simp

def fit (f : ℕ → ℝ) (d k : ℕ) : Fin d → ℝ :=
  (hankel f d)⁻¹ *ᵥ (fun i : Fin d => f (i.val+k))

theorem fit_initial {f : ℕ → ℝ} {d : ℕ} (hd : (hankel f d).det ≠ 0)
    (k : ℕ) (n : ℕ) (hn : n < d) : combine f (fit f d k) n = f (n+k) := by
  have h : hankel f d *ᵥ (fit f d k) = (fun i : Fin d => f (i.val+k)) := by
    rw [fit, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  exact congrFun h ⟨n,hn⟩

theorem hankel_recurrence {f : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (hankel f n).det = 0) :
    ∃ d : ℕ, (hankel f d).det ≠ 0 ∧
      (LinearRecurrence.mk d (fit f d d)).IsSolution f := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let P := fun n : ℕ => (hankel f n).det ≠ 0
  have hp : P 0 := by simp [P, Matrix.det_isEmpty]
  let d := Nat.findGreatest P N
  have hd : (hankel f d).det ≠ 0 := Nat.findGreatest_spec (Nat.zero_le N) hp
  let c := fit f d d
  have hall : ∀ n, defect f c n = 0 := by
    by_contra! hf
    let s := Nat.find hf
    have hs : defect f c s ≠ 0 := Nat.find_spec hf
    have hd' : d ≤ s := by
      by_contra! hsd
      exact hs (sub_eq_zero.mpr (fit_initial hd d s hsd).symm)
    have h' : P (s+1) := first_failure hd c hd' (fun _ hi => by
      exact not_not.mp (Nat.find_min hf hi)) hs
    rcases le_total (s+1) N with hle|hle
    · exact Nat.findGreatest_is_greatest (P:=P) (by change d < s+1; omega) hle h'
    · exact h' (hN _ hle)
  refine ⟨d,hd,fun n => ?_⟩
  change f (n+d) = ∑ i, c i*f (n+i.val)
  rw [sub_eq_zero.mp (hall n)]
  exact sum_congr rfl (fun i _ => mul_comm _ _)

end PeakBridge
