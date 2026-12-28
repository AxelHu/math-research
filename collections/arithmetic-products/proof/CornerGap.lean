import CornerPositive

/-! An explicit band of injectivity, and the contact direction. -/
noncomputable section
namespace CornerProjection.Ratio
open Set Filter MeasureTheory Metric Topology
open MultiplicativeConvolutions CompactSubsystemCoding

variable (p : Ratio)

theorem boundF {x : ℝ} (hx : x ∈ p.F) : |x| ≤ 1 := by
  obtain ⟨w,rfl⟩ := hx
  exact abs_le.mpr (p.model.code_mem w)

theorem central {x : ℝ} (hx : x ∈ p.F) (h : |x| < 1 - 2*p.d) :
    ∃ y ∈ p.F, x = p.d*y := by
  obtain ⟨w,rfl⟩ := hx
  have hy := p.model.code_mem (tail w)
  have hlo := mul_le_mul_of_nonneg_left hy.1 p.pos.le
  have hhi := mul_le_mul_of_nonneg_left hy.2 p.pos.le
  rw [p.diff_step,abs_lt] at h
  have hz : p.digit (w 0) = 0 := by
    generalize w 0 = i at h ⊢
    fin_cases i <;> norm_num [digit] at h ⊢ <;> linarith [h.1,h.2]
  exact ⟨_,⟨tail w,rfl⟩,by rw [p.diff_step,hz,zero_add]⟩

def gapBand : Set ℝ := {t | p.d / (1 - 2*p.d) < |t| ∧ |t| < 1 - 2*p.d}

theorem descent {t : ℝ} (ht : t ∈ p.gapBand) {x : ℝ} (hx : x ∈ p.F)
    (htx : t*x ∈ p.F) (n : ℕ) : |x| ≤ p.d ^ n := by
  induction n generalizing x with
  | zero => simpa using p.boundF hx
  | succ n ih =>
    have hd : 0 < 1 - 2*p.d := by linarith [p.small]
    have htop : |t*x| < 1 - 2*p.d := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (p.boundF hx)).trans_lt ht.2
    obtain ⟨z,hz,he⟩ := p.central htx htop
    have hsmall : |t| * |x| ≤ p.d := by
      rw [← abs_mul, he, abs_mul, abs_of_pos p.pos]
      exact mul_le_of_le_one_right p.pos.le (p.boundF hz)
    have hlt : |x| < 1 - 2*p.d :=
      lt_of_mul_lt_mul_left (hsmall.trans_lt ((div_lt_iff₀ hd).mp ht.1)) (abs_nonneg _)
    obtain ⟨y,hy,he'⟩ := p.central hx hlt
    have he'' : t*y = z := by
      apply mul_left_cancel₀ p.pos.ne'
      rw [← he,he']
      ring
    rw [he',abs_mul,abs_of_pos p.pos,pow_succ']
    exact mul_le_mul_of_nonneg_left (ih hy (he''.symm ▸ hz)) p.pos.le

theorem band_injective {t : ℝ} (ht : t ∈ p.gapBand) : t ∉ p.collisions := by
  intro hc
  obtain ⟨x,hx,hne,htx⟩ := (p.collision_iff _).mp hc
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one
  exact (abs_pos.mpr hne).not_ge (ge_of_tendsto' hpow (p.descent ht hx htx))

theorem band_positive {t : ℝ} (ht : t ∈ p.gapBand) : 0 < p.critical t :=
  p.injective_positive (p.band_injective ht)

theorem positive_interval (hd : p.d < 1 / 4) :
    0 < volume {t : ℝ | 0 < p.critical t} := by
  have h₀ : 0 < 1 - 2*p.d := by linarith
  have h₁ : p.d / (1 - 2*p.d) < 1 - 2*p.d := by
    rw [div_lt_iff₀ h₀]
    nlinarith [mul_pos (sub_pos.mpr p.lt_one) (show 0 < 1-4*p.d by linarith)]
  refine lt_of_lt_of_le (show 0 < volume (Ioo (p.d / (1 - 2*p.d)) (1 - 2*p.d))
    by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h₁)) (measure_mono ?_)
  intro t ht
  apply p.band_positive
  have ht₀ := (div_pos p.pos h₀).trans ht.1
  simpa only [gapBand,Set.mem_setOf_eq,abs_of_pos ht₀] using ht

theorem contact : (1 - 2*p.d)/p.d ∈ p.collisions := by
  have hm : p.d ∈ p.K := by
    simpa [letter,bit] using p.letter_mem 0 p.one_mem
  have hn : 1-p.d ∈ p.K := by
    simpa [letter,bit] using p.letter_mem 1 p.zero_mem
  refine (p.collision_iff _).mpr ⟨p.d,(p.mem_difference _).mpr
    ⟨p.d,hm,0,p.zero_mem,(sub_zero _).symm⟩,p.pos.ne',?_⟩
  rw [div_mul_cancel₀ _ p.pos.ne']
  exact (p.mem_difference _).mpr ⟨1-p.d,hn,p.d,hm,by ring⟩

end CornerProjection.Ratio
