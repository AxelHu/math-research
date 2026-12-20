import TangentChains.Gauge
import ChainOptima.Obstruction.Weights

/-! From instability to admissible perturbations with a single
nonnegative geometric envelope. Indices start at zero. -/

noncomputable section
namespace TangentChains

open ChainOptima.Obstruction
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ}

structure Witness (K : Set E) (R : E → ℝ) where
  h : E →ₗ[ℝ] ℝ
  change : ℕ → E →ₗ[ℝ] ℝ
  point : ℕ → E
  base : ∀ p ∈ K, 0 ≤ R p
  face : h ∈ DualFace K R
  bound : ∀ j, ∀ p ∈ K, |change j p| ≤ r j * h p
  lower : ∀ j, ∀ p ∈ K, 0 ≤ R p + change j p
  mem : ∀ j, point j ∈ K
  pos : ∀ j, 0 < R (point j)
  contact : ∀ j, R (point j) + change j (point j) = 0

theorem Witness.pos_at (w : Witness K R) (j : ℕ) : 0 < w.h (w.point j) := by
  apply lt_of_le_of_ne (w.face _ (w.mem j)).1
  intro hz
  have hb := w.bound j _ (w.mem j)
  rw [← hz,mul_zero] at hb
  have hh := abs_nonpos_iff.mp hb
  have hc := w.contact j
  rw [hh,add_zero] at hc
  exact (w.pos j).ne' hc

variable [FiniteDimensional ℝ E]

theorem witness_of_unstable (hn : ∀ p ∈ K, 0 ≤ R p) (hs : ¬Stable K R) :
    Nonempty (Witness K R) := by
  obtain ⟨h,hf,hb⟩ := face_gauge K R
  have ha (j : ℕ) : ∃ (f : E →ₗ[ℝ] ℝ) (p : E),
      (∀ q ∈ K, |f q| ≤ r j * h q) ∧ (∀ q ∈ K, 0 ≤ R q + f q) ∧
      p ∈ K ∧ 0 < R p ∧ R p + f p = 0 := by
    by_contra hc
    apply hs
    refine ⟨r j,r_pos j,?_⟩
    intro f hface hsmall hnonneg p hp
    constructor
    · intro he
      by_contra hz
      exact hc ⟨f,p,fun q hq => (hb f hface q hq).trans
        (mul_le_mul_of_nonneg_right hsmall.le (hf q hq).1),hnonneg,hp,
        lt_of_le_of_ne (hn p hp) (Ne.symm hz),he⟩
    intro hz
    rw [face_span_zero hface hp hz,hz,add_zero]
  choose f p hbound hl hm hp hc using ha
  exact ⟨⟨h,f,p,hn,hf,hbound,hl,hm,hp,hc⟩⟩

end TangentChains
