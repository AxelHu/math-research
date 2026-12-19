import PeakFlat.MarkovMinorization
import Mathlib.Data.Fintype.Sigma

/-! Turn a finite renewal chain into a one-tick Markov chain using
distinct labeled transit states. Parallel launches are aggregated in
the kernel, while their individual probabilities remain exact. -/
noncomputable section
namespace PeakFlat.TransitMarkovKernel
open Finset PeakFlat.MarkovMinorization
variable {I K : Type*}

abbrev State (K : Type*) (d : I→ℕ) := Sum K (Σ i : I, K×Fin (d i-1))

def launch (d : I→ℕ) (R : I→Equiv.Perm K) (k : K) (i : I) : State K d :=
    if h : 2≤d i then Sum.inr ⟨i,k,⟨d i-2,by omega⟩⟩ else Sum.inl (R i k)

def advance (d : I→ℕ) (R : I→Equiv.Perm K) (t : Σ i : I, K×Fin (d i-1)) : State K d :=
    if h : 0<t.2.2.val then
      Sum.inr ⟨t.1,t.2.1,⟨t.2.2.val-1,by have := t.2.2.isLt; omega⟩⟩
    else Sum.inl (R t.1 t.2.1)

def timed (d : I→ℕ) (R : I→Equiv.Perm K) (z : ℤ→K→ℂ) (n : ℤ) : State K d→ℂ
  | .inl k => z n k
  | .inr ⟨i,k,t⟩ => z (n-(t.val+1:ℕ)) (R i k)

theorem timed_launch (d : I→ℕ) (R : I→Equiv.Perm K) (z : ℤ→K→ℂ)
    (hd : ∀ i,0<d i) (n : ℤ) (k : K) (i : I) :
    timed d R z n (launch d R k i)=z (n+1-d i) (R i k) := by
  unfold launch
  split
  · rename_i h
    change z (n-((d i-2+1:ℕ):ℤ)) (R i k)=z (n+1-(d i:ℤ)) (R i k)
    congr 1; omega
  · rename_i h
    change z n (R i k)=z (n+1-(d i:ℤ)) (R i k)
    have := hd i
    congr 1; omega

theorem timed_advance (d : I→ℕ) (R : I→Equiv.Perm K) (z : ℤ→K→ℂ)
    (n : ℤ) (t : Σ i : I, K×Fin (d i-1)) :
    timed d R z n (advance d R t)=timed d R z (n+1) (Sum.inr t) := by
  obtain ⟨i,k,t⟩ := t
  unfold advance
  split
  · rename_i h
    change 0<t.val at h
    change z (n-((t.val-1+1:ℕ):ℤ)) (R i k)=
      z (n+1-((t.val+1:ℕ):ℤ)) (R i k)
    congr 1; omega
  · rename_i h
    change ¬ 0<t.val at h
    change z n (R i k)=z (n+1-((t.val+1:ℕ):ℤ)) (R i k)
    congr 1; omega

variable [Fintype I] [Fintype K]

noncomputable def kernel (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ) : State K d → State K d → ℝ :=
    by
      classical
      exact fun s t => match s with
      | .inl k => ∑ i, if launch d R k i=t then p i else 0
      | .inr a => if advance d R a=t then 1 else 0

omit [Fintype K] in
theorem kernel_nonneg (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ) (hp : ∀ i,0≤p i) :
    ∀ s t,kernel d R p s t≥0 := by
  classical
  intro s t
  cases s with
  | inl k =>
      change 0 ≤ ∑ i, if launch d R k i=t then p i else 0
      exact sum_nonneg fun i _=> by split <;> simp [hp]
  | inr a =>
      change 0 ≤ if advance d R a=t then (1:ℝ) else 0
      split <;> norm_num

theorem kernel_row_mass (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ) (hp : ∑ i,p i=1) :
    ∀ s,∑ t,kernel d R p s t=1 := by
  classical
  intro s
  cases s with
  | inl k =>
      change ∑ t,∑ i, (if launch d R k i=t then p i else 0) = 1
      rw [sum_comm]
      simpa using hp
  | inr a =>
      change ∑ t, (if advance d R a=t then (1:ℝ) else 0) = 1
      simp

theorem step_kernel_base (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ)
    (v : State K d→ℂ) (k : K) :
    step (kernel d R p) v (Sum.inl k)=∑ i,(p i:ℂ)*v (launch d R k i) := by
  classical
  unfold step weighted kernel
  push_cast
  simp only [sum_mul, apply_ite (Complex.ofReal), Complex.ofReal_zero, ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem step_kernel_transit (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ)
    (v : State K d→ℂ) (t : Σ i : I, K×Fin (d i-1)) :
    step (kernel d R p) v (Sum.inr t)=v (advance d R t) := by
  classical
  simp only [step,weighted,kernel, apply_ite (Complex.ofReal),Complex.ofReal_one,
    Complex.ofReal_zero,ite_mul,zero_mul,one_mul]
  simp

theorem timed_forcing_bound (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ) (z : ℤ→K→ℂ)
    (hd : ∀ i,0<d i) (n : ℤ) (ε : ℝ) (hε : 0≤ε)
    (h : ∀ k,‖z (n+1) k-∑ i,(p i:ℂ)*z (n+1-d i) (R i k)‖≤ε) :
    ‖timed d R z (n+1)-step (kernel d R p) (timed d R z n)‖≤ε := by
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro s
  cases s with
  | inl k =>
      simp only [Pi.sub_apply,step_kernel_base,timed_launch _ _ _ hd]
      exact h k
  | inr t =>
      simp only [Pi.sub_apply,step_kernel_transit,timed_advance,sub_self,norm_zero]
      exact hε

#print axioms timed_forcing_bound
end PeakFlat.TransitMarkovKernel
