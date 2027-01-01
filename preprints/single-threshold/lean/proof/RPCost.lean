import RPJumps

/-! # From scalar lattice differences to the spatial forcing term -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase

variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ}

variable {h : ℝ} {F : ℝ → ℝ} {A : ℝ}

lemma gap_le (w : Walk p m) (F : ℝ → ℝ) (t h : ℝ) :
    gap p m h F t ≤ ∑ i, |excess F t (m i*h)| := by
  have he : ∑ i, p i * (m i *h) = 0 := by
    simp_rw [← mul_assoc,← Finset.sum_mul,w.mean,zero_mul]
  have hv : ∑ i, p i * excess F t (m i*h) = gap p m h F t := by
    simp only [excess,mul_sub,Finset.sum_sub_distrib]
    rw [he,sub_zero,← Finset.sum_mul,w.total,one_mul,gap]
  rw [← hv]
  refine (le_abs_self _).trans (weighted_abs w fun i ↦ ?_)
  exact Finset.single_le_sum (f := fun j ↦ |excess F t (m j *h)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

theorem local_cost (w : Walk p m) (hh : 0 < h) (c : Controlled p m h F)
    (e : Envelope F A) (S : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ S → ∀ n : ℤ, 0 ≤ n →
      (n:ℝ) * cost p m h F R (x+n*h) ≤ K := by
  choose J hj hJ using fun i ↦ each_jump w hh c e S (m i)
  refine ⟨4*R*(∑ i, J i),mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ hj i),?_⟩
  intro x hx n hn
  let t := x+n*h
  let u := ∑ i, |excess F t (m i*h)|
  have ht : cost p m h F R t ≤ 4*R*u := by
    have he : gap p m h F t ≤ u := gap_le w F t h
    have hz := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*R)
    change 2*R*u + 2*R*gap p m h F t ≤ 4*R*u
    linarith only [hz]
  have hs : (n:ℝ)*u ≤ ∑ i, J i := by
    unfold u
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hJ i x hx n hn
  calc
    _ ≤ (n:ℝ)*(4*R*u) := mul_le_mul_of_nonneg_left ht (by exact_mod_cast hn)
    _ = 4*R*((n:ℝ)*u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end LatticeRead.RightPhase
end
