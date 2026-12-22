import CutOverlaps.PairCurveGenerate
import CutOverlaps.PairCurveModel

/-! Compress the entire real slice into the chosen component at
the origin. No condition is needed on the other real
components. -/

noncomputable section
open Set Metric Filter Topology Function HolomorphicOverlaps AnalyticOverlaps.Field
namespace CutOverlaps.Curve.Model

variable {A : Type*} {Ω : Set ℂ} {f : A → ℂ → ℂ} (m : Model Ω f)

theorem linear_branch : Branch Ω (f m.ref) := by
  have h := m.family.letter m.ref
  refine ⟨h.hol,h.maps,m.family.regular _,?_⟩
  intro x hx
  rw [m.linear _ hx,←Complex.ofReal_mul,Complex.ofReal_im]

theorem padded_real :
    ∃ n : ℕ, ∀ w : List A, RealOn Ω (word f (List.replicate n m.ref ++ w)) := by
  obtain ⟨r,hr,room⟩ := Metric.mem_nhds_iff.mp (m.openE.mem_nhds m.origin)
  obtain ⟨R,hR,outer⟩ := m.bounded.subset_closedBall_lt 0 (0:ℂ)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hr hR) m.size.2
  have small := (lt_div_iff₀ hR).mp hn
  have stable (w : List A) : MapsTo (word f w) m.locus m.locus := by
    induction w with
    | nil => exact mapsTo_id _
    | cons i w ih => exact ih.comp (m.stable i)
  refine ⟨n,?_⟩
  intro w x hx
  have bx : |x| ≤ R := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (outer hx)
  have near : m.ratio^n*x ∈ m.E := by
    apply room
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_mul,abs_pow]
    exact (mul_le_mul_of_nonneg_left bx (pow_nonneg m.size.1.le n)).trans_lt small
  rw [word_append,comp_apply,word_linear m.linear_branch m.linear _ hx,
    ←Complex.ofReal_pow,←Complex.ofReal_mul]
  exact m.real _ (stable w (mem_image_of_mem _ near))

end CutOverlaps.Curve.Model