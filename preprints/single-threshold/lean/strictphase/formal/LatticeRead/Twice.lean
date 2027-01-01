import BranchLaw.Application

/-! # The nonnegative average obtained from a centred integer walk -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Steps

open Finset

def diff (a : ℤ → ℝ) (n : ℤ) := a (n+1) - a n

def stretch (j : ℤ) := Finset.Ico (min 0 j) (max 0 j)

def triangle (m : ℤ) := (stretch m).sigma stretch

def lag (a : ℤ → ℝ) (m n : ℤ) := ∑ w ∈ triangle m, a (n+w.2)

lemma telescope (a : ℤ → ℝ) {u v : ℤ} (h : u ≤ v) (n : ℤ) :
    ∑ j ∈ Finset.Ico u v, diff a (n+j) = a (n+v) - a (n+u) := by
  induction v, h using Int.le_induction with
  | base => simp
  | succ v h ih =>
    have he : Finset.Ico u (v+1) = insert v (Finset.Ico u v) := by
      ext j
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    rw [he,Finset.sum_insert (by simp),ih,diff]
    rw [add_assoc]
    ring

lemma count {u v : ℤ} (h : u ≤ v) (x : ℝ) :
    (∑ _j ∈ Finset.Ico u v, x) = ((v:ℝ)-u)*x := by
  rw [Finset.sum_const,Int.card_Ico,nsmul_eq_mul]
  congr 1
  have ht : ((v-u).toNat : ℤ) = v-u := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  exact_mod_cast ht

lemma lag_diff (a : ℤ → ℝ) (m : ℤ) :
    diff (lag a m) = lag (diff a) m := by
  ext n
  rw [diff,lag,lag,lag,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [diff,add_right_comm n 1]

end Steps

section Triangle

open Finset

lemma second (a : ℤ → ℝ) (m n : ℤ) :
    diff (diff (lag a m)) n =
      a (n+m) - a n - (m:ℝ) * diff a n := by
  rw [lag_diff,lag_diff,lag,triangle,sum_sigma]
  dsimp only
  rcases le_total 0 m with hm|hm
  · rw [stretch,min_eq_left hm,max_eq_right hm]
    have he (j : ℤ) (hj : j ∈ Finset.Ico 0 m) :
        ∑ k ∈ stretch j, diff (diff a) (n+k) = diff a (n+j) - diff a n := by
      have h := (Finset.mem_Ico.mp hj).1
      rw [stretch,min_eq_left h,max_eq_right h,telescope _ h,add_zero]
    rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,telescope a hm,count hm,add_zero,
      Int.cast_zero,sub_zero]
  · rw [stretch,min_eq_right hm,max_eq_left hm]
    have he (j : ℤ) (hj : j ∈ Finset.Ico m 0) :
        ∑ k ∈ stretch j, diff (diff a) (n+k) = diff a n - diff a (n+j) := by
      have h := (Finset.mem_Ico.mp hj).2.le
      rw [stretch,min_eq_right h,max_eq_left h,telescope _ h,add_zero]
    rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,telescope a hm,count hm,add_zero,
      Int.cast_zero]
    ring

lemma member {m : ℤ} (hm : m < 0) :
    (⟨-1,-1⟩ : Σ _ : ℤ, ℤ) ∈ triangle m := by
  rw [triangle,Finset.mem_sigma]
  simp only [stretch,Finset.mem_Ico]
  omega

end Triangle

section Rule

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {a : ℤ → ℝ}

structure Walk (p : L → ℝ) (m : L → ℤ) : Prop where
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  mean : ∑ i, p i * (m i : ℝ) = 0
  up : ∃ i, 0 < m i
  down : ∃ i, m i < 0
  span : AddSubgroup.closure (range m) = ⊤

def Submean (p : L → ℝ) (m : L → ℤ) (a : ℤ → ℝ) :=
  ∀ n, a n ≤ ∑ i, p i * a (n + m i)

def taps (m : L → ℤ) :=
  Finset.univ.sigma (fun i ↦ triangle (m i))

def smooth (p : L → ℝ) (m : L → ℤ) (a : ℤ → ℝ) (n : ℤ) :=
  ∑ w ∈ taps m, p w.1 * a (n + w.2.2)

def width (p : L → ℝ) (m : L → ℤ) := ∑ w ∈ taps m, p w.1

lemma smooth_eq (p : L → ℝ) (m : L → ℤ) (a : ℤ → ℝ) (n : ℤ) :
    smooth p m a n = ∑ i, p i * lag a (m i) n := by
  rw [smooth,taps,Finset.sum_sigma]
  simp only [lag,Finset.mul_sum]

variable (w : Walk p m)
include w

lemma width_pos : 0 < width p m := by
  obtain ⟨i,hi⟩ := w.down
  have hn : (taps m).Nonempty := ⟨⟨i,⟨-1,-1⟩⟩,Finset.mem_sigma.mpr
    ⟨Finset.mem_univ i,member hi⟩⟩
  exact Finset.sum_pos (fun _ _ ↦ w.pos _) hn

lemma difference (a : ℤ → ℝ) (n : ℤ) :
    diff (diff (smooth p m a)) n = (∑ i, p i * a (n+m i)) - a n := by
  calc
    _ = ∑ i, p i * diff (diff (lag a (m i))) n := by
      simp only [diff,smooth_eq,← Finset.sum_sub_distrib,mul_sub]
    _ = _ := by
      simp_rw [second,mul_sub,Finset.sum_sub_distrib]
      have ht : ∑ i, p i * ((m i:ℝ) * diff a n) = 0 := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul,w.mean,zero_mul]
      rw [ht,sub_zero,← Finset.sum_mul,w.total,one_mul]

lemma convex (h : Submean p m a) (n : ℤ) :
    0 ≤ diff (diff (smooth p m a)) n := by
  rw [difference w]
  exact sub_nonneg.mpr (h n)

end Rule

end LatticeRead
end
