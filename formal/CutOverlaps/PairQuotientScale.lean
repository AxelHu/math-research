import CutOverlaps.HistorySimNormalize
import CutOverlaps.PairQuotientInduced

/-! Any prescribed real homothety chart can be used. A common
positive dilation normalizes the maps and induces a bijection on
every real quotient. The entropy partition is unchanged at each
length, not merely in the limit. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts RealMultipliers
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer Module
variable {A : Type*} {Ω : Set ℂ} {φ : A → ℂ → ℂ}

def onQuotient (a : A → ℝ) (b : A → ℂ) (W : Submodule ℝ ℂ) (i : A) :
    Function.End (ℂ ⧸ W) := fun x => a i • x + W.mkQ (b i)

theorem prescribed [Fintype A] [Nonempty A] (F : OpenFamily Ω φ) {h : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ h Ω) (inj : InjOn h Ω) (a : A → ℝ) (b : A → ℂ)
    (eq : ∀ i, ∀ z ∈ Ω, h (φ i z) = (a i:ℂ) * h z + b i) :
    ∃ (m : Model Ω φ) (B : ℝ), 0 < B ∧ m.q.real ∧
      (∀ i, m.q.factor i = a i) ∧ (∀ i, B • m.q.b i = b i) := by
  have sizes := fun i => slope F hol inj i (eq i)
  obtain ⟨B,pos,bd⟩ := scaled b sizes
  let q : Frame A := ⟨fun i => (a i:ℂ),fun i => b i / (B : ℂ),sizes,bd⟩
  let H (z : ℂ) := h z / (B : ℂ)
  have nz := Complex.ofReal_ne_zero.mpr pos.ne'
  have an : AnalyticOnNhd ℂ H Ω := fun z hz => (hol z hz).div_const
  have one : InjOn H Ω := fun _ hx _ hy e => inj hx hy ((div_left_inj' nz).mp e)
  have chart := OpenFamily.chart F.op an one
  have action (i : A) (z : ℂ) (hz : z ∈ Ω) : q.map i (H z) = H (φ i z) := by
    change (a i:ℂ) * (h z / (B : ℂ)) + b i / (B : ℂ) = h (φ i z) / (B : ℂ)
    rw [eq i z hz,add_div,mul_div_assoc]
  refine ⟨⟨q,_,_,_,chart,transported F chart action,action⟩,B,pos,fun _ => rfl,fun _ => rfl,?_⟩
  intro i
  change B • (b i / (B:ℂ)) = b i
  rw [Complex.real_smul,mul_div_cancel₀ _ nz]

variable (a : A → ℝ) (b : A → ℂ)
    (m : Model Ω φ) {B : ℝ} (pos : 0 < B)
    (slope_eq : ∀ i, m.q.factor i = a i)
    (scale_eq : ∀ i, B • m.q.b i = b i) (W : Submodule ℝ ℂ)

include slope_eq scale_eq in
theorem scaled_word (n : ℕ) (w : Path A) (x : ℂ ⧸ W) :
    B • multiply (m.q.induced W) n w x =
      multiply (onQuotient a b W) n w (B • x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change B • multiply (m.q.induced W) n w (m.q.induced W (w n) x) =
      multiply (onQuotient a b W) n w (onQuotient a b W (w n) (B • x))
    rw [ih]
    apply congrArg (fun t : ℂ ⧸ W => multiply (onQuotient a b W) n w t)
    change B • (m.q.factor (w n) • x + W.mkQ (m.q.b (w n))) =
      a (w n) • (B • x) + W.mkQ (b (w n))
    rw [smul_add,slope_eq,smul_comm B,←map_smul,scale_eq]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

include pos slope_eq scale_eq

theorem scaled_labels :
    productLabel (onQuotient a b W) = productLabel (m.q.induced W) := by
  funext n
  apply Cells.ext
  intro w
  ext v
  rw [product_eq,product_eq]
  have eq := scaled_word a b m slope_eq scale_eq W n
  constructor
  · intro same
    funext x
    apply smul_right_injective _ pos.ne'
    dsimp only
    rw [eq,eq,same]
  intro same
  funext x
  have back : B • (B⁻¹ • x) = x := smul_inv_smul₀ pos.ne' x
  rw [←back,←eq,←eq,same]

theorem scaled_rate (real : m.q.real) :
    rateOf (onQuotient a b W) p = m.q.quotientRate p (Frame.plane W) := by
  have lim := rate_limit (onQuotient a b W) p
  rw [scaled_labels a b m pos slope_eq scale_eq W] at lim
  exact (tendsto_nhds_unique lim (rate_limit _ _)).trans (m.q.induced_rate real W p)

end CutOverlaps.History.Sim
