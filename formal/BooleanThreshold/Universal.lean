import BooleanThreshold.LogClock
import BooleanThreshold.Pairs

/-! A simultaneous upper estimate from a single deterministic profile.
The starting time is chosen before the coordinate type and the two laws. -/

noncomputable section
namespace BooleanThreshold

open Finset Real
universe u

structure Profile (h : ℕ → ℝ) : Prop where
  mono : Monotone h
  large : ∀ z : ℝ, ∃ K : ℕ, ∀ k ≥ K, z ≤ h k
  slow : ∃ K : ℕ, ∀ k ≥ K, ∀ j ≤ k, k ≤ 2*j → 4*(h k)^2*(h k - h j) ≤ 1

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

structure Represents (ν : Weights ι) (q : ℝ) (h : ℕ → ℝ) : Prop extends Reference ν q where
  symmetry : mirror ν = ν
  realization : ∀ A, A.Nonempty → excess ν q A = h A.card

structure Start (h : ℕ → ℝ) (p t : ℝ) (N : ℕ) : Prop where
  positive : 0 < t
  small : t ≤ 1/4
  bias : t ≤ p
  cutoff : ∃ K : ℕ, (K:ℝ) ≤ t*N ∧ ∀ k ≥ K, 1 ≤ t*h k
  variation : ∀ s : ℝ, 0 < s → s ≤ t → ∀ k, 1/2 < s*h k →
    ∀ j ≤ k, k ≤ 2*j → h k - h j ≤ s^2

variable {μ ν : Weights ι} {p q t : ℝ} {N : ℕ} {h : ℕ → ℝ}

theorem Profile.start (ph : Profile h) (hp : 0 < p) :
    ∃ (t : ℝ) (N : ℕ), Start h p t N := by
  obtain ⟨K₀,hslow⟩ := ph.slow
  let z := 2*(|h K₀|+1)
  have hz : 0 < z := by unfold z; positivity
  let t := min (1/4) (min p (1/z))
  have ht : 0 < t := lt_min (by norm_num) (lt_min hp (one_div_pos.mpr hz))
  have htz : t*z ≤ 1 := (le_div_iff₀ hz).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K,hlarge⟩ := ph.large (1/t)
  obtain ⟨N,hN⟩ := exists_nat_gt ((K:ℝ)/t)
  refine ⟨t, N, ht, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  · refine ⟨K, ?_, fun k hk => ?_⟩
    · rw [mul_comm]
      exact ((div_lt_iff₀ ht).mp hN).le
    · rw [mul_comm]
      exact (div_le_iff₀ ht).mp (hlarge k hk)
  · intro s hs hst k hk j hj hjk
    have hbig : K₀ ≤ k := by
      by_contra! hk'
      have h₁ : 2*h k ≤ z := by
        unfold z
        linarith only [ph.mono hk'.le, le_abs_self (h K₀)]
      have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
      have h₃ := mul_le_mul_of_nonneg_right hst hz.le
      linarith only [h₂,h₃,hk,htz]
    have h₁ : 0 < h k := pos_of_mul_pos_right (by linarith only [hk]) hs.le
    have h₂ : 1 ≤ 4*(h k)^2 * s^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hk)
        (show 0 < s*h k + 1/2 by linarith only [hk])]
    exact le_of_mul_le_mul_left ((hslow k hbig j hj hjk).trans h₂) (by positivity)

theorem Start.initial (st : Start h p t N) (hμ : Marginals μ p)
    (hν : Represents ν q h) : Dominated (orbit μ N) p ν q t := by
  intro A ha
  obtain ⟨K,hK,hhigh⟩ := st.cutoff
  rcases le_or_gt K A.card with hk|hk
  · rw [hν.realization A ha]
    exact ((hμ.iterate N).ceiling A).trans
      ((show 1-p ≤ 1 by linarith only [st.positive,st.bias]).trans (hhigh _ hk))
  rcases hν.floor A ha with ⟨i,rfl⟩|hl
  · rw [(hμ.iterate N).zero_singleton, hν.base, mul_zero]
  have hi : (A.card:ℝ) ≤ (K:ℝ) := by exact_mod_cast hk.le
  apply (hμ.crude N ha).trans
  apply le_trans _ (show t ≤ t * excess ν q A from le_mul_of_one_le_right st.positive.le hl)
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)+2)).mpr
  linarith only [hi,hK,st.positive]

theorem Start.propagate (st : Start h p t N) (hp : p < 1)
    (hμ : Marginals μ p) (hν : Represents ν q h) (m : ℕ) :
    Dominated (orbit μ (N+m)) p ν q (multiplier t m) := by
  induction m with
  | zero => exact st.initial hμ hν
  | succ m ih =>
    have hb := multiplier_bounds st.positive st.small m
    apply hν.toReference.clock_step (hμ.iterate (N+m)) hν.symmetry hb.1 (hb.2.trans st.bias) hp ih
    intro A ha hbig B hba hB hhalf
    rw [hν.realization A ha] at hbig ⊢
    rw [hν.realization B hB]
    exact st.variation _ hb.1 hb.2 _ hbig _ (card_le_card hba) hhalf

theorem Start.bound (st : Start h p t N) (hp : p < 1)
    (hμ : Marginals μ p) (hν : Represents ν q h) (n : ℕ) (hn : 2*N+2 ≤ n)
    (A : Finset ι) (ha : A.Nonempty) :
    excess (orbit μ n) p A ≤ h A.card / ((n:ℝ)+log n - ((N:ℝ)+log 2)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ n)
  have hm : 1 ≤ m := by omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmin : (2:ℝ) ≤ ((N+m:ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N+m)
  have hmax : ((N+m:ℕ):ℝ) ≤ (m:ℝ)*2 := by exact_mod_cast (by omega : N+m ≤ m*2)
  have h₁ := log_le_log (by norm_num : (0:ℝ)<2) hmin
  have h₂ := log_le_log (by positivity) hmax
  rw [log_mul hm'.ne' (by norm_num : (2:ℝ) ≠ 0)] at h₂
  have h₃ := multiplier_log st.positive st.small m hm
  have ht := (multiplier_bounds st.positive st.small m).1
  have hi := st.propagate hp hμ hν m A ha
  rw [hν.realization A ha] at hi
  have hx := nonneg_of_mul_nonneg_right (((hμ.iterate (N+m)).nonnegative ha).trans hi) ht
  apply hi.trans
  rw [Nat.cast_add] at h₁ h₂ ⊢
  have hd : 0 < (N:ℝ)+m+log ((N:ℝ)+m) - (N+log 2) := by linarith only [hm',h₁]
  have hb : (N:ℝ)+m+log ((N:ℝ)+m) - (N+log 2) ≤ 1 / multiplier t m := by
    linarith only [h₂,h₃]
  apply (le_div_iff₀ hd).mpr
  have hc := (le_div_iff₀ ht).mp hb
  nlinarith only [mul_le_mul_of_nonneg_right hc hx]

theorem Profile.common_clock (ph : Profile h) (hp₀ : 0 < p) (hp : p < 1) :
    ∃ N : ℕ, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (μ ν : Weights ι) {q : ℝ},
      Marginals μ p → Represents ν q h → ∀ n ≥ 2*N+2, ∀ A, A.Nonempty →
        excess (orbit μ n) p A ≤ h A.card / ((n:ℝ)+log n - ((N:ℝ)+log 2)) := by
  obtain ⟨t,N,st⟩ := ph.start hp₀
  refine ⟨N, ?_⟩
  intro ι _ _ μ ν q hμ hν
  exact st.bound hp hμ hν

end BooleanThreshold
