import RealMultipliers.Ratios

/-! Simultaneous control of periodic multipliers and derivative ratios.
The prefix and suffix are arbitrary, including the empty words. -/
noncomputable section
open Set
namespace RealMultipliers

variable {ι : Type*} {Ω U K : Set ℂ} {φ ψ : ι → ℂ → ℂ} {h k : ℂ → ℂ}
  {u v : List ι} {x ξ : ℂ} {d B ε M : ℝ}

theorem Bounds.periodic_ratio (H : Bounds U ψ k x K d B) (F : Family U ψ)
    (A : RowApprox U ψ x u v ξ ε) (hε : 0 ≤ ε) (ht : ε ≤ min d 1 / errorScale B)
    (hξ : ‖ξ‖ ≤ M) (p q : List ι) {y z : ℂ} (hy : y ∈ U) (hz : z ∈ U)
    (ey : word ψ (p ++ u ++ q) y = y) (ez : word ψ (p ++ v ++ q) z = z) :
    ‖deriv (word ψ (p ++ u ++ q)) y / deriv (word ψ (p ++ v ++ q)) z - ξ‖ ≤
      exteriorCost M B * ε := by
  have hh := H.outputs hε ht p (A.top _ (F.maps q hy)) (A.bottom _ (F.maps q hz))
  simp only [word_append, Function.comp_apply] at ey ez
  rw [ey, ez] at hh
  have e := H.compare_scale hε ht q hh.1 hh.2
  rw [F.append_deriv _ _ hy, F.append_deriv _ _ hz, mul_div_mul_comm]
  exact H.prefix_ratio F A hε ht hξ p (F.maps q hy) (F.maps q hz) e

namespace Chart
variable (C : Chart Ω U h k)
include C

theorem restore (F : Family Ω φ) (w : List ι) {z : ℂ} (hz : z ∈ Ω) :
    deriv (word φ w) z = deriv k (word (conjugate h k φ) w (h z)) *
      deriv (word (conjugate h k φ) w) (h z) * deriv h z := by
  rw [C.conjugate_product F w hz, mul_assoc, C.conjugate_deriv F w hz, ← mul_assoc,
    C.inverse_deriv (F.maps w hz), one_mul]

theorem derivative_ratio (F : Family Ω φ) (G : Family U (conjugate h k φ))
    (H : Bounds U (conjugate h k φ) k x K d B)
    (A : RowApprox U (conjugate h k φ) x u v ξ ε)
    (hε : 0 ≤ ε) (ht : ε ≤ min d 1 / errorScale B) (hξ : ‖ξ‖ ≤ M)
    (p q : List ι) {z : ℂ} (hz : z ∈ Ω) :
    ‖deriv (word φ (p ++ u ++ q)) z / deriv (word φ (p ++ v ++ q)) z - ξ‖ ≤
      exteriorCost M B * ε := by
  let ψ := conjugate h k φ
  have hq := G.maps q (C.forward hz)
  have hout := H.outputs hε ht p (A.top _ hq) (A.bottom _ hq)
  have hfull : word ψ (p ++ v ++ q) (h z) ∈ K ∧
      dist (word ψ (p ++ u ++ q) (h z)) (word ψ (p ++ v ++ q) (h z)) ≤ 2 * B * ε := by
    simpa only [word_append, Function.comp_apply, ψ] using hout
  have e := H.inverse_scale hε ht hfull.1 hfull.2
  rw [C.restore F _ hz, C.restore F (p ++ v ++ q) hz, mul_div_mul_right _ _ (C.nonzero hz),
    mul_div_mul_comm, G.append_deriv _ q (C.forward hz), G.append_deriv (p ++ v) q (C.forward hz),
    mul_div_mul_right _ _ (G.word_regular q (C.forward hz)), mul_comm]
  exact H.prefix_ratio G A hε ht hξ p hq hq e

/-- The common exterior words do not enter the constants. The two fixed points
are those of the completed words in the original domain, and the second
estimate holds at every point of that domain. -/
theorem exterior [Finite ι] (F : Family Ω φ) (hb : Bornology.IsBounded U)
    (hx : x ∈ U) (hM : 0 ≤ M) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ ξ : ℂ, ‖ξ‖ ≤ M → ∀ u v,
      RowApprox U (conjugate h k φ) x u v ξ ε → ∀ p q : List ι,
      (∀ y ∈ Ω, ∀ z ∈ Ω, word φ (p ++ u ++ q) y = y → word φ (p ++ v ++ q) z = z →
        ‖deriv (word φ (p ++ u ++ q)) y / deriv (word φ (p ++ v ++ q)) z - ξ‖ ≤ L * ε) ∧
      (∀ z ∈ Ω, ‖deriv (word φ (p ++ u ++ q)) z / deriv (word φ (p ++ v ++ q)) z - ξ‖ ≤
        L * ε) := by
  have G := C.preserves_family F hb
  obtain ⟨K, d, B, H⟩ := C.bounds G hx
  have hd := H.pos
  have hs := H.scale_bounds.1
  refine ⟨min d 1 / errorScale B, exteriorCost M B, by positivity,
    by unfold exteriorCost; positivity, ?_⟩
  intro ε hε ht ξ hξ u v A p q
  refine ⟨?_, fun _ hz => C.derivative_ratio F G H A hε ht hξ p q hz⟩
  intro y hy z hz ey ez
  rw [← C.multiplier_eq F _ hy ey, ← C.multiplier_eq F _ hz ez]
  exact H.periodic_ratio G A hε ht hξ p q (C.forward hy) (C.forward hz)
    ((C.conjugate_product F _ hy).trans (congrArg h ey))
    ((C.conjugate_product F _ hz).trans (congrArg h ez))

end Chart
end RealMultipliers
