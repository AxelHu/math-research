import PNLeading

/-! # Sparse rows for coefficients after a fixed digit prefix -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

namespace Pair
variable (p : Pair)

theorem tall {i k : ℕ} (h : p.b*k ≤ i) : k ≤ p.top i := by
  have hc : 0 < p.c := Nat.zero_lt_of_lt p.hc
  apply Nat.le_log_of_pow_le p.hb
  have base : p.b ≤ p.c^p.b := by
    apply le_trans (Nat.lt_two_pow_self).le
    exact Nat.pow_le_pow_left p.hc _
  calc
    p.b^k ≤ (p.c^p.b)^k := Nat.pow_le_pow_left base _
    _ = p.c^(p.b*k) := (pow_mul _ _ _).symm
    _ ≤ p.c^i := Nat.pow_le_pow_right hc h
    _ ≤ p.h*p.c^i := Nat.le_mul_of_pos_left _ p.hh

theorem shifted {i j d : ℕ} (h : d ≤ p.top i) (hji : j ≤ i) :
    (p.gap i j:ℝ) / (p.b:ℝ)^d = (p.b:ℝ)^(p.top i-d)*p.relative i j := by
  apply (div_eq_iff (pow_pos p.base_pos d).ne').mpr
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h, p.height_identity hji]

end Pair

/-- All displacements of the base point, all convolution factors of
modulus at most one, and all allowed choices of the later digit laws
can use a common exceptional row set. -/
theorem majorant (p : Pair) (D : Noise p.b) {e : ℝ} (he : 0 < e) :
    ∃ C J : ℕ, ∀ N d : ℕ, ∃ s : Finset ℕ,
      (s.card:ℝ) ≤ e*N + C + p.b*(d:ℝ) ∧
      ∀ i < N, i ∉ s → ∀ j < i, j+J ≤ i →
        ∀ G : ℕ → ℝ → ℝ, (∀ l t, G l t ≤ 1) →
          (∀ l t, G l (p.b*t) ≤ D.phi t * G (l+1) t) →
          G 0 ((p.gap i j:ℝ) / (p.b:ℝ)^d) < e := by
  obtain ⟨K,C,r,hr,ok⟩ := detection p D he
  obtain ⟨J,hJ⟩ := p.close_relative hr
  refine ⟨C+p.b*K,J,fun N d => ?_⟩
  obtain ⟨s,hs,hrest⟩ := ok N
  refine ⟨s ∪ range (p.b*(d+K)), ?_,?_⟩
  · have hb := card_union_le s (range (p.b*(d+K)))
    rw [card_range] at hb
    have bound := Nat.cast_le (α := ℝ) |>.mpr hb
    push_cast at bound ⊢
    linarith
  intro i hi miss j hj hj' G unit loss
  have notin := not_or.mp (mt mem_union.mpr miss)
  have h : d+K ≤ p.top i := p.tall (le_of_not_gt (mt mem_range.mpr notin.2))
  let w : p.Space := ⟨p.relative i j,p.relative_mem hj⟩
  have hw : dist (p.z i) w < r := by
    rw [Subtype.dist_eq,Real.dist_eq]
    exact hJ i j hj'
  rw [p.shifted (by omega : d ≤ p.top i) hj.le]
  exact lt_of_le_of_lt (D.mixed G unit loss 0 (p.top i-d) (p.relative i j))
    (lt_of_le_of_lt (D.test_mono (p.relative i j) (by omega : K ≤ p.top i-d))
      (hrest i hi notin.1 w hw))

end Normality
