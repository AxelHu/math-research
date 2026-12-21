import CutOverlaps.AngleThreshold

/-! Choose the true-test probability and the entropy losses before
sampling any words. The angle exponent includes the dimension
factor in the cost of a single derivative list. -/

noncomputable section
namespace CutOverlaps.Angles

structure Exponents (D d₀ : ℝ) where
  d : ℝ
  β : ℝ
  a : ℝ
  τ : ℝ
  δ : ℝ
  dpos : 0 < d
  hit : 0 < β
  small : β ≤ 1
  slope : 0 < τ
  loss : 0 < δ
  sparse : D < (1-2*β)*d
  gap : d+τ < a
  below : a < d₀
  rich : d₀+δ+δ-β*(d₀+δ-a) ≤ d₀-δ

theorem choose_exponents {D d₀ : ℝ} (nn : 0 ≤ D) (lt : D < d₀) :
    Nonempty (Exponents D d₀) := by
  let d := (D+d₀)/2
  let τ := (d₀-d)/3
  let a := d+2*τ
  have hd : D < d := by unfold d; linarith
  have pos := nn.trans_lt hd
  have right : d < d₀ := by unfold d; linarith
  have hτ : 0 < τ := by unfold τ; linarith
  have ha : a < d₀ := by unfold a τ; linarith
  let β := (d-D)/(4*d)
  have hβ : 0 < β := div_pos (sub_pos.mpr hd) (by positivity)
  have βd : β*(4*d) = d-D := div_mul_cancel₀ _ (by positivity)
  have small : β ≤ 1 := by
    exact (div_le_iff₀ (show 0 < 4*d by positivity)).mpr (by linarith)
  let δ := β*(d₀-a)/4
  have hδ : 0 < δ := div_pos (mul_pos hβ (sub_pos.mpr ha)) (by norm_num)
  refine ⟨⟨d,β,a,τ,δ,pos,hβ,small,hτ,hδ,?_,?_,ha,?_⟩⟩
  · linarith only [βd,hd]
  · unfold a
    linarith
  have eq : β*(d₀-a) = 4*δ := by unfold δ; ring
  linarith only [eq,mul_pos hβ hδ,hδ]

variable {D d₀ : ℝ} (e : Exponents D d₀)

def Exponents.margin := (e.a - (e.d+e.τ))/2

theorem Exponents.margin_pos : 0 < e.margin := half_pos (sub_pos.mpr e.gap)

theorem Exponents.angle_budget (L : ℕ) (large : 1 ≤ e.δ * L) :
    (d₀+e.δ)*L + 1 - e.β*((d₀+e.δ)*L-e.a*L) ≤ (d₀-e.δ)*L := by
  linarith only [large,mul_le_mul_of_nonneg_right e.rich (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

end CutOverlaps.Angles
