import LatticeRead.Scalar

/-! # A finite real inverse estimate for the walk average -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase

variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ}

/-- A quantitative version of propagation from a near maximum. -/
lemma propagate_bound (w : Walk p m) {C : ℝ} (j : ℤ) :
    ∃ K : ℝ, ∀ (v : ℤ → ℝ) (n : ℤ) (U : ℝ),
      (∀ r, |smooth p m v r| ≤ C) → (∀ r, v r ≤ U) → U ≤ v n + 1 →
        U - v (n+j) ≤ K := by
  apply propagate w (P := fun j ↦ ∃ K : ℝ, ∀ (v : ℤ → ℝ) (n : ℤ) (U : ℝ),
      (∀ r, |smooth p m v r| ≤ C) → (∀ r, v r ≤ U) → U ≤ v n + 1 →
        U - v (n+j) ≤ K) _ _ j
  · refine ⟨1,fun v n U _ _ he ↦ ?_⟩
    rw [add_zero]
    linarith only [he]
  intro k hk i
  obtain ⟨K,hK⟩ := hk
  refine ⟨(K+4*C)/p i,?_⟩
  intro v n U hq hu he
  have h0 := hK v n U hq hu he
  have h1 := difference w v (n+k)
  simp only [diff] at h1
  have hd : U - ∑ l, p l * v (n+k+m l) ≤ K+4*C := by
    linarith only [h0,h1,(abs_le.mp (hq (n+k))).1,
      (abs_le.mp (hq (n+k+1))).2,(abs_le.mp (hq (n+k+1+1))).1]
  rw [le_div_iff₀ (w.pos i),mul_comm,← add_assoc]
  have hu' : p i * (U-v (n+k+m i)) ≤ ∑ l, p l * (U-v (n+k+m l)) :=
    Finset.single_le_sum (f := fun l ↦ p l * (U-v (n+k+m l)))
      (fun l _ ↦ mul_nonneg (w.pos l).le (sub_nonneg.mpr (hu _))) (Finset.mem_univ i)
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,w.total,one_mul] at hu'
  rw [mul_sub]
  exact hu'.trans hd

theorem inverse_upper (w : Walk p m) (C : ℝ) :
    ∃ K : ℝ, ∀ v : ℤ → ℝ, BddAbove (range v) →
      (∀ r, |smooth p m v r| ≤ C) → ∀ n, v n ≤ K := by
  choose K hK using fun j ↦ propagate_bound w (C := C) j
  let A := ∑ u ∈ taps m, p u.1 * K u.2.2
  refine ⟨(A+C)/width p m,?_⟩
  intro v hb hq j
  let U := sSup (range v)
  have hu (n) : v n ≤ U := le_csSup hb (mem_range_self _)
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_lt_csSup (range_nonempty v) (show U - 1 < U by linarith)
  have he : U ≤ v n + 1 := by linarith only [hn]
  have ha : width p m * U - smooth p m v n ≤ A := by
    rw [width,Finset.sum_mul,smooth,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun u _ ↦ by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hK _ v n U hq hu he) (w.pos _).le
  refine (hu j).trans ?_
  rw [le_div_iff₀ (width_pos w),mul_comm]
  linarith only [ha,(abs_le.mp (hq n)).2]

/-- A real, two-sided sup norm estimate for the inverse of the walk average.
The constant is independent of the old bound on the input. -/
theorem inverse_bound (w : Walk p m) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℤ → ℝ, (∃ M, ∀ r, |v r| ≤ M) →
      (∀ r, |smooth p m v r| ≤ C) → ∀ n, |v n| ≤ K := by
  obtain ⟨K,hK⟩ := inverse_upper w C
  refine ⟨|K|,abs_nonneg _,?_⟩
  rintro v ⟨M,hM⟩ hq n
  have hb : BddAbove (range v) := by
    refine ⟨M,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (abs_le.mp (hM i)).2
  have hb' : BddAbove (range fun r ↦ -v r) := by
    refine ⟨M,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (neg_le.mp (abs_le.mp (hM i)).1)
  have hq' (r) : |smooth p m (fun i ↦ -v i) r| ≤ C := by
    simpa only [smooth,mul_neg,Finset.sum_neg_distrib,abs_neg] using hq r
  exact abs_le.mpr ⟨neg_le.mp ((hK _ hb' hq' n).trans (le_abs_self K)),
    (hK _ hb hq n).trans (le_abs_self K)⟩

end LatticeRead.RightPhase
end
