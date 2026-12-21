import CutOverlaps.ConnectedAmplitude
import CutOverlaps.LocalizedWords

/-! One constant controls the amplitudes and the variation of
all localized differences, on the same compact carrier. -/

noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Amplitude
open Components Geometric

variable {𝕜 : Type*} [RCLike 𝕜] {I J T Z : Set 𝕜} {x : 𝕜} {F : 𝕜 → 𝕜} {M R : ℝ}

structure Estimates (T : Set 𝕜) (x : 𝕜) (F : 𝕜 → 𝕜) (M : ℝ) : Prop where
  upper : ∀ y ∈ T, ‖F y‖ ≤ M * ‖F x‖
  lower : ∀ y ∈ T, ‖F x‖ ≤ M * ‖F y‖
  variation : ∀ y ∈ T, ∀ z ∈ T, ‖F z - F y‖ ≤ M * dist z y * ‖F x‖

theorem Estimates.mono (h : Estimates T x F M) (sub : Z ⊆ T) (le : M ≤ R) :
    Estimates Z x F R where
  upper y hy := (h.upper y (sub hy)).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  lower y hy := (h.lower y (sub hy)).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  variation y hy z hz := (h.variation y (sub hy) z (sub hz)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le dist_nonneg) (norm_nonneg _))

theorem bounded (compact : IsCompact T) (conn : IsPreconnected T) (hx : x ∈ T)
    (inside : T ⊆ interior J) (outer : IsCompact J) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ F : 𝕜 → 𝕜, Controlled J F → Estimates T x F M := by
  obtain ⟨d,pos,small,balls⟩ := uniform_ball compact inside
  have near (y) (hy : y ∈ T) : ∀ᶠ z in 𝓝 y, Ratio J y z 2 := by
    filter_upwards [closedBall_mem_nhds y pos] with z hz
    exact fun _ h => h.adjacent outer pos small (balls y hy) (mem_closedBall.mp hz)
  obtain ⟨a,big,ratio⟩ := uniform compact conn hx near
  let M := max (2*a) (2*a/d)
  have high : 2*a ≤ M := le_max_left _ _
  have h : a ≤ M := by linarith only [big,high]
  refine ⟨M,big.trans h,fun F hf => ?_⟩
  refine ⟨fun y hy => ((ratio y hy).mono h F hf).1,
    fun y hy => ((ratio y hy).mono h F hf).2,?_⟩
  intro y hy z hz
  have p := (ratio y hy F hf).1
  by_cases close : dist z y ≤ d
  · refine (hf.ball outer pos small (balls y hy) close).trans ?_
    refine (mul_le_mul_of_nonneg_left p (mul_nonneg (by norm_num) dist_nonneg)).trans ?_
    rw [show 2 * dist z y * (a * ‖F x‖) = 2*a*dist z y*‖F x‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right high dist_nonneg)
      (norm_nonneg _)
  have q := (ratio z hz F hf).1
  have pre : 2*a ≤ M*d := (div_le_iff₀ pos).mp (le_max_right _ _)
  have lower := pre.trans (mul_le_mul_of_nonneg_left (not_le.mp close).le
    (zero_le_one.trans (big.trans h)))
  exact (norm_sub_le _ _).trans ((add_le_add q p).trans
    (by rw [←add_mul,←two_mul]; exact mul_le_mul_of_nonneg_right lower (norm_nonneg _)))

variable {A : Type*} [Nonempty A] {g : A → 𝕜 → 𝕜} {r : RegularSystem g I J}
    [CompactSpace I] [CompactSpace J] {m b B N : ℕ} {H : Word A m} {L : ℝ}

theorem controlled (loc : Localized r B N b L H) {u v : Word A b} (rel : Relevant r B N u v) :
    Controlled J (contrast g u v ∘ composeMaps g m (extend H)) := by
  constructor
  · intro z hz
    exact (contrast_diff r u v (r.stays _ _ hz)).comp z (r.word_diff _ _ hz)
  intro z hz
  obtain ⟨nz,err,_⟩ := loc _ _ rel z hz
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr nz),one_mul] at err
  exact err

end CutOverlaps.Amplitude
