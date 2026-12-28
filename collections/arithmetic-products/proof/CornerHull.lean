import CornerLevels

/-! Uniform spacing of left endpoints, including common endpoints. -/
noncomputable section
namespace CornerProjection.Ratio
open Filter Set MeasureTheory Metric Topology
open scoped ENNReal NNReal MeasureTheory
open MultiplicativeConvolutions CompactSubsystemCoding CompactSubsystemDimension

variable (p : Ratio)

def Hulls (t : ℝ) : Prop :=
  ∀ i j : Fin 4, i ≠ j → (1+t)*p.d ≤ |p.offset t i - p.offset t j|

theorem folded_hulls {t : ℝ} (hl : p.d/(1-2*p.d) ≤ t) (hu : t ≤ 1-2*p.d) :
    p.Hulls t := by
  have hd : 0 < 1-2*p.d := by linarith [p.small]
  have ht := (div_pos p.pos hd).trans_le hl
  have h₁ := (div_le_iff₀ hd).mp hl
  have h₂ := mul_pos (sub_pos.mpr p.lt_one) ht
  have h₃ := mul_pos (sub_pos.mpr p.lt_one) (show 0 < 1-t by linarith [p.pos])
  intro i j hne
  have h := digits.injective.ne hne
  unfold offset
  generalize digits i = x at h ⊢
  generalize digits j = y at h ⊢
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,e⟩
  rw [le_abs]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e
  all_goals simp at h
  all_goals norm_num [bit]
  all_goals first | (left; linarith [p.small]) | (right; linarith [p.small])

theorem unfolded_hulls {t : ℝ} (h : p.Hulls t) (ht : 0 < t) : p.Hulls t⁻¹ := by
  intro i j hij
  let swap (a : Fin 4) := digits.symm (digits a).swap
  have hinj : Function.Injective swap := by
    intro a b he
    exact digits.injective (Prod.swap_injective (digits.symm.injective he))
  have he (a) : p.offset t (swap a) = t * p.offset t⁻¹ a := by
    simp only [swap,offset, Equiv.apply_symm_apply, Prod.fst_swap, Prod.snd_swap]
    field_simp
    ring
  have hb := h _ _ (hinj.ne hij)
  rw [he,he,← mul_sub, abs_mul,abs_of_pos ht] at hb
  apply le_of_mul_le_mul_left _ ht
  refine le_trans (le_of_eq ?_) hb
  field_simp
  ring

theorem image_bounds {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ p.image t) :
    0 ≤ x ∧ x ≤ 1+t := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨ha,hb⟩ := p.bound hz.1
  obtain ⟨hc,hd⟩ := p.bound hz.2
  exact ⟨add_nonneg ha (mul_nonneg ht hc),add_le_add hb (mul_le_of_le_one_right ht hd)⟩

theorem start_range {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (w : Word n) :
    0 ≤ p.start t n w ∧ p.start t n w ≤ (1+t)*(1-p.d^n) := by
  have h₁ := (p.image_bounds ht (p.level_mem t w (p.image_zero t))).1
  have htop : 1+t ∈ p.image t :=
    ⟨(1,1),⟨p.one_mem,p.one_mem⟩,by simp [proj]⟩
  have h₂ := (p.image_bounds ht (p.level_mem t w htop)).2
  unfold atLevel at h₁ h₂
  exact ⟨by simpa using h₁,by linarith⟩

theorem spacing {t : ℝ} (ht : 0 ≤ t) (h : p.Hulls t) (n : ℕ)
    (u v : Word n) (hne : u ≠ v) :
    (1+t)*p.d^n ≤ |p.start t n u - p.start t n v| := by
  induction n with
  | zero => exact (hne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    let a : Word n := fun i => u i.succ
    let b : Word n := fun i => v i.succ
    rw [start,start]
    change (1+t)*p.d^(n+1) ≤ |p.piece t (u 0) (p.start t n a) -
      p.piece t (v 0) (p.start t n b)|
    unfold piece
    by_cases he : u 0 = v 0
    · have hn : a ≠ b := by
        intro he'
        apply hne
        exact funext (Fin.cases he (fun i => congrFun he' i))
      rw [he,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos p.pos,pow_succ']
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ih a b hn) p.pos.le)
      ring
    · have ha := p.start_range ht a
      have hb := p.start_range ht b
      have hd := mul_le_mul_of_nonneg_left
        (show p.start t n a - p.start t n b ≤ (1+t)*(1-p.d^n) by linarith [ha.2,hb.1]) p.pos.le
      have hd' := mul_le_mul_of_nonneg_left
        (show p.start t n b - p.start t n a ≤ (1+t)*(1-p.d^n) by linarith [hb.2,ha.1]) p.pos.le
      rw [le_abs,pow_succ']
      rcases le_abs.mp (h _ _ he) with h₀|h₀
      · left; linarith
      · right; linarith

end CornerProjection.Ratio
