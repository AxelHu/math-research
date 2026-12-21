import BooleanLayers.Candidates
import BooleanLayers.Rearrange

/-! Rounding on either side of the straddling atom. The old prefix
changes only through the reciprocal clip, while the last atom retains
its own weight. This gives a factor of four over one-sided rounding. -/

noncomputable section
namespace BooleanLayers.Table

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι) {i : ι} {P : ℝ}

theorem clip_drop {U : ℝ} (hp : 0 < P) (h : P ≤ U) (w : ℝ) :
    min (1/P) w - min (1/U) w ≤ 1/P - 1/U := by
  rcases le_total (1/U) w with hw|hw
  · rw [min_eq_left hw]
    exact sub_le_sub (min_le_left _ _) le_rfl
  · rw [min_eq_right hw]
    exact (sub_nonpos.mpr (min_le_right _ _)).trans
      (sub_nonneg.mpr (one_div_le_one_div_of_le hp h))

theorem score_left (h₀ : 0 < T.before i) (hl : T.before i ≤ P)
    (hu : P ≤ T.ending i) :
    T.score P - T.score (T.before i) ≤ (P-T.before i)*T.w i := by
  have h₁ : (∑ j, (if j < i then T.p j else 0) * min (1/P) (T.w j)) ≤
      (∑ j, (if j < i then T.p j else 0) * min (1/T.before i) (T.w j)) := by
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left (min_le_min (one_div_le_one_div_of_le h₀ hl) le_rfl)
    split
    · exact (T.pos j).le
    · exact le_rfl
  rw [T.score_formula hl hu,T.score_formula (le_refl (T.before i)) (hl.trans hu),sub_self,
    zero_mul,add_zero,min_eq_right (T.endpoint_ratio (h₀.trans_le hl) hu).le]
  linarith only [h₁]

theorem score_right_fine (hp : 0 < P) (hl : T.before i ≤ P) (hu : P ≤ T.ending i) :
    T.score P - T.score (T.ending i) ≤ (T.ending i-P)*(1/(P+T.p i)-T.w i) := by
  have hz := T.ending_pos i
  have h₁ : (∑ j, (if j < i then T.p j else 0) * min (1/P) (T.w j)) -
      (∑ j, (if j < i then T.p j else 0) * min (1/T.ending i) (T.w j)) ≤
      T.before i * (1/P - 1/T.ending i) := by
    unfold before
    rw [← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro j _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left (clip_drop hp hu (T.w j))
    split
    · exact (T.pos j).le
    · exact le_rfl
  have hd := T.pos i
  have h₂ : T.before i/(T.ending i*P) ≤ 1/(P+T.p i) := by
    rw [div_le_div_iff₀ (mul_pos hz hp) (add_pos hp hd),ending]
    linarith only [mul_le_mul_of_nonneg_right hl hd.le]
  have h₃ : T.before i * (1/P - 1/T.ending i) =
      (T.ending i-P) * (T.before i/(T.ending i*P)) := by
    field_simp
  rw [h₃] at h₁
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu))
  rw [T.score_formula hl hu,T.score_formula (hl.trans hu) (le_refl (T.ending i)),
    min_eq_right (T.endpoint_ratio hp hu).le,min_eq_right (T.endpoint_ratio hz le_rfl).le]
  linarith only [h₄]

theorem score_right (hp : 0 < P) (hl : T.before i ≤ P) (hu : P ≤ T.ending i) :
    T.score P - T.score (T.ending i) ≤ (T.ending i-P)*(1/P-T.w i) := by
  apply (T.score_right_fine hp hl hu).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu)
  exact sub_le_sub (one_div_le_one_div_of_le hp (le_add_of_nonneg_right (T.pos i).le)) le_rfl

theorem rounded_atom (h₀ : 0 < T.before i) (hl : T.before i ≤ P) (hu : P ≤ T.ending i) :
    ∃ j, T.delta (initial j) ≤ T.risk P + T.p i*T.w i*(1-P*T.w i) := by
  have hp := h₀.trans_le hl
  have hw := T.positive i
  have hlow := T.score_left h₀ hl hu
  have hhigh := T.score_right hp hl hu
  rcases le_or_gt (P-T.before i) (T.p i*(1-P*T.w i)) with h|h
  · rcases T.before_cases i with he|⟨j,_,he⟩
    · exact (h₀.ne' he).elim
    refine ⟨j,?_⟩
    rw [T.delta_initial,he,risk,risk]
    linarith only [hlow,mul_le_mul_of_nonneg_right h hw.le]
  · refine ⟨i,?_⟩
    rw [T.delta_initial,risk,risk]
    have he : T.ending i - P ≤ T.p i * (P*T.w i) := by
      unfold ending
      linarith only [h]
    have hm := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (T.endpoint_ratio hp hu).le)
    have hid : T.p i * (P*T.w i)*(1/P-T.w i) = T.p i*T.w i*(1-P*T.w i) := by
      field_simp
    linarith only [hhigh,hm,hid]

theorem quarter_bound {d w : ℝ} (hd : 0 < d) (hp : 0 < P) :
    d*w*(1-P*w) ≤ d*(1/P)/4 := by
  have h : P*(d*(1/P)/4) = d/4 := by field_simp
  apply le_of_mul_le_mul_left _ hp
  rw [h]
  nlinarith only [mul_nonneg hd.le (sq_nonneg (P*w-1/2))]

end BooleanLayers.Table
