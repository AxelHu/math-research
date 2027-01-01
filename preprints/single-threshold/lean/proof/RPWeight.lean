import RPPeak

/-! # A bounded commutator for a clipped linear weight -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase

variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ}

/-- We cap the multiplier at a finite height, apply the same estimate at
every cap, and then choose the cap beyond the desired time. -/
def weight (K : ℝ) (n : ℤ) : ℝ := min K (max 0 (n:ℝ))

lemma weight_nn {K : ℝ} (hk : 0 ≤ K) (n : ℤ) : 0 ≤ weight K n :=
  le_min hk (le_max_left _ _)

lemma weight_move (K : ℝ) (n j : ℤ) :
    |weight K (n+j)-weight K n| ≤ |(j:ℝ)| := by
  simp only [weight,Int.cast_add]
  have hp := le_abs_self (j:ℝ)
  have hn := neg_le_abs (j:ℝ)
  have hz := abs_nonneg (j:ℝ)
  rw [abs_le]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

lemma smooth_difference (p : L → ℝ) (m : L → ℤ) (a : ℤ → ℝ) (n : ℤ) :
    smooth p m (diff a) n = diff (smooth p m a) n := by
  simp only [diff,smooth,mul_sub,Finset.sum_sub_distrib]
  simp_rw [add_right_comm n _ (1:ℤ)]

def travel (p : L → ℝ) (m : L → ℤ) :=
  ∑ u ∈ taps m, p u.1 * |(u.2.2:ℝ)|

lemma commutes (w : Walk p m) {v : ℤ → ℝ} {A : ℝ} (ha : ∀ i, |v i| ≤ A)
    (K : ℝ) (n : ℤ) :
    |smooth p m (fun i ↦ weight K i * v i) n -
      weight K n * smooth p m v n| ≤ travel p m * A := by
  rw [smooth,smooth,Finset.mul_sum,← Finset.sum_sub_distrib,travel,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  have eq : p u.1 * (weight K (n+u.2.2) * v (n+u.2.2)) -
        weight K n * (p u.1 * v (n+u.2.2)) =
      p u.1 * ((weight K (n+u.2.2)-weight K n) * v (n+u.2.2)) := by ring
  rw [eq,abs_mul,abs_of_pos (w.pos _),abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (weight_move K _ _) (ha _) (abs_nonneg _) (abs_nonneg _)) (w.pos _).le

lemma slope_bound {y : ℤ → ℝ} {B : ℝ} (hc : ∀ i, 0 ≤ diff (diff y) i)
    (hd : Antitone y) (hb : ∀ i ≥ 0, y 0 - y i ≤ B) (K : ℝ)
    (hk : 0 ≤ K) (n : ℤ) : |weight K n * diff y n| ≤ B := by
  rcases le_total 0 n with hn|hn
  · have hm : Monotone (diff y) :=
      monotone_int_of_le_succ fun i ↦ sub_nonneg.mp (hc i)
    have hs : ∑ i ∈ Finset.Ico (0:ℤ) n, diff y (0+i) ≤
        ∑ _i ∈ Finset.Ico (0:ℤ) n, diff y n :=
      Finset.sum_le_sum fun i hi ↦ hm (by
        rw [zero_add]
        exact (Finset.mem_Ico.mp hi).2.le)
    rw [telescope y hn,count hn,zero_add,zero_add,Int.cast_zero,sub_zero] at hs
    have hu : diff y n ≤ 0 := sub_nonpos.mpr (hd (by omega))
    have hw : weight K n ≤ (n:ℝ) := by
      rw [weight,max_eq_right (by exact_mod_cast hn : (0:ℝ) ≤ n)]
      exact min_le_right _ _
    rw [abs_mul,abs_of_nonneg (weight_nn hk _),abs_of_nonpos hu]
    linarith only [hb n hn,hs,mul_le_mul_of_nonpos_right hw hu]
  · rw [weight,max_eq_left (by exact_mod_cast hn : (n:ℝ) ≤ 0),min_eq_right hk,
      zero_mul,abs_zero]
    simpa only [sub_self] using hb 0 le_rfl

/-- The first differences of any bounded, submean residue profile satisfy
the same inverse time bound, with constants uniform in the profile. -/
theorem inverse_time (w : Walk p m) (A B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℤ → ℝ, Submean p m a → Bounded a →
      (∀ n, |diff a n| ≤ A) →
      (∀ n ≥ 0, smooth p m a 0 - smooth p m a n ≤ B) →
      ∀ n : ℤ, 0 ≤ n → (n:ℝ) * |diff a n| ≤ K := by
  obtain ⟨K,hk,hK⟩ := inverse_bound w (travel p m * A + B)
  refine ⟨K,hk,?_⟩
  intro a hm hb hv hr n hn
  have hn' : (0:ℝ) ≤ n := by exact_mod_cast hn
  let g := fun i ↦ weight n i * diff a i
  have h1 : ∃ M, ∀ r, |g r| ≤ M := by
    refine ⟨n*A,fun i ↦ ?_⟩
    unfold g
    rw [abs_mul,abs_of_nonneg (weight_nn hn' i)]
    exact mul_le_mul (min_le_left _ _) (hv i) (abs_nonneg _) hn'
  have h2 (i) : |smooth p m g i| ≤ travel p m * A + B := by
    have h3 := commutes w hv n i
    rw [smooth_difference] at h3
    have h4 := slope_bound (convex w hm) (falling w hm hb).1 hr _ hn' i
    unfold g
    have ha := abs_sub_le (smooth p m g i) (weight n i * diff (smooth p m a) i) 0
    rw [sub_zero,sub_zero] at ha
    exact ha.trans (add_le_add h3 h4)
  have ht := hK g h1 h2 n
  simpa only [g,weight,max_eq_right hn',min_self,abs_mul,abs_of_nonneg hn'] using ht

end LatticeRead.RightPhase
end
