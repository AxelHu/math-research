import TangentChains.BallNormal
import TangentChains.LiftAdd

/-! The normalized projection is exactly the homogeneous ball and
rotated-cone lift, including the zero-scale fiber. -/

noncomputable section
namespace TangentChains.Marked

variable {n : ℕ} {k : Fin n} {p : Space n} {b : Rows n}

def rawPosition (s : ℝ) (x : Rows n) (j : Fin n) : ℝ := s * center j + ∑ i, x.1 i j

def rawDefect (s : ℝ) (x : Rows n) : ℝ := x.2 + ∑ i, (s - orientation i * x.1 i i)

def Raw (k : Fin n) (p : Space n) (x : Rows n) : Prop :=
  0 ≤ p.2.1 ∧ p.2.2 = rawPosition p.2.1 x ∧
  (∀ i, sq (x.1 i) ≤ p.2.1^2 ∧ ∀ j, i < j → x.1 i j = 0) ∧
  sq (x.1 k) + x.2^2 ≤ p.2.1^2 ∧
  0 ≤ p.1 ∧ 0 ≤ rawDefect p.2.1 x ∧ p.2.1^2 ≤ p.1 * rawDefect p.2.1 x

theorem rotated_iff (a s d : ℝ) :
    (0 ≤ a ∧ 0 ≤ d ∧ s^2 ≤ a*d) ↔
    (0 ≤ a + d ∧ (2*s)^2 + (a-d)^2 ≤ (a+d)^2) := by
  constructor
  · rintro ⟨ha,hd,hu⟩
    exact ⟨add_nonneg ha hd,by linarith only [hu]⟩
  rintro ⟨hp,hu⟩
  have h : s^2 ≤ a*d := by linarith only [hu]
  refine ⟨?_,?_,h⟩
  · by_contra! hn
    have hd : 0 < d := by linarith only [hp,hn]
    exact (mul_neg_of_neg_of_pos hn hd).not_ge ((sq_nonneg _).trans h)
  by_contra! hn
  have ha : 0 < a := by linarith only [hp,hn]
  exact (mul_neg_of_pos_of_neg ha hn).not_ge ((sq_nonneg _).trans h)

theorem rawPosition_scale (s : ℝ) (b : Rows n) : rawPosition s (s • b) = s • position b := by
  ext j
  simp [rawPosition,position,mul_add,Finset.mul_sum]

theorem rawDefect_scale (s : ℝ) (b : Rows n) : rawDefect s (s • b) = s * defect b := by
  simp only [rawDefect,defect,Prod.smul_fst,Pi.smul_apply,Prod.smul_snd,smul_eq_mul,
    mul_add,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring)

theorem raw_of_normal (hb : b ∈ rows k) (hp : Fits p b) : Raw k p (p.2.1 • b) := by
  obtain ⟨ha,hs,hd,hu,hy⟩ := hp
  rw [Raw,rawDefect_scale,rawPosition_scale]
  refine ⟨hs,hy,?_,?_,ha,mul_nonneg hs hd,?_⟩
  · intro i
    change sq (p.2.1 • b.1 i) ≤ p.2.1^2 ∧ _
    rw [sq_scale]
    refine ⟨mul_le_of_le_one_right (sq_nonneg _) (hb.1 i).1,?_⟩
    intro j hj
    change p.2.1 * b.1 i j = 0
    rw [(hb.1 i).2 j hj,mul_zero]
  · change sq (p.2.1 • b.1 k) + (p.2.1 * b.2)^2 ≤ p.2.1^2
    rw [sq_scale,mul_pow,← mul_add]
    exact mul_le_of_le_one_right (sq_nonneg _) hb.2
  rw [pow_two,mul_left_comm p.1]
  exact mul_le_mul_of_nonneg_left hu hs

theorem normal_of_raw (h : Raw k p (p.2.1 • b)) (hs : 0 < p.2.1) :
    b ∈ rows k ∧ Fits p b := by
  rw [Raw,rawDefect_scale,rawPosition_scale] at h
  obtain ⟨_,hy,hg,hk,ha,hd,hu⟩ := h
  refine ⟨⟨?_,?_⟩,ha,hs.le,nonneg_of_mul_nonneg_right hd hs,?_,hy⟩
  · intro i
    obtain ⟨hi,hj⟩ := hg i
    change sq (p.2.1 • b.1 i) ≤ p.2.1^2 at hi
    rw [sq_scale] at hi
    constructor
    · apply le_of_mul_le_mul_left _ (pow_pos hs 2)
      rwa [mul_one]
    intro j hj'
    exact (mul_eq_zero.mp (show p.2.1 * b.1 i j = 0 from hj j hj')).resolve_left hs.ne'
  · change sq (p.2.1 • b.1 k) + (p.2.1 * b.2)^2 ≤ p.2.1^2 at hk
    rw [sq_scale,mul_pow,← mul_add] at hk
    apply le_of_mul_le_mul_left _ (pow_pos hs 2)
    rwa [mul_one]
  rw [pow_two,mul_left_comm p.1] at hu
  exact le_of_mul_le_mul_left hu hs

theorem raw_iff (k : Fin n) (p : Space n) : p ∈ lifted k ↔ ∃ x, Raw k p x := by
  constructor
  · rintro ⟨b,hb,hp⟩
    exact ⟨_,raw_of_normal hb hp⟩
  rintro ⟨x,h⟩
  rcases h.1.eq_or_lt with hs|hs
  · have hx (i j : Fin n) : x.1 i j = 0 := by
      have hh : (x.1 i j)^2 ≤ p.2.1^2 :=
        (Finset.single_le_sum (f := fun l => (x.1 i l)^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)).trans (h.2.2.1 i).1
      rw [← hs] at hh
      exact sq_eq_zero_iff.mp (by linarith only [hh,sq_nonneg (x.1 i j)])
    have hy : p.2.2 = 0 := by
      rw [h.2.1]
      ext j
      simp [rawPosition,hx,← hs]
    change (p.1,p.2.1,p.2.2) ∈ lifted k
    rw [← hs,hy]
    exact axis_mem k h.2.2.2.2.1
  let b := p.2.1⁻¹ • x
  have hh : Raw k p (p.2.1 • b) := by
    rwa [show p.2.1 • b = x from smul_inv_smul₀ hs.ne' x]
  exact ⟨b,normal_of_raw hh hs⟩

end TangentChains.Marked
