import EntropySubgroups.Circle.Joint
import EntropySubgroups.Heat.Entropy
import EntropySubgroups.Window.Envelope
import EntropyIncrements.Simultaneous

/-! Overlapping blocks use one common circular noise variable. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

open Correlated EntropyIncrements

variable {Υ : Type*} [Fintype Υ]

def noiseResidual (w Y : Υ → ℝ) (t : ℝ) : ℝ :=
  norm2 (residual (avg w (signalScore w Y t)))

theorem noiseResidual_eq {w : Υ → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (Y : Υ → ℝ) (t : ℝ) :
    noiseResidual w Y t = norm2 (avg w (signalScore w Y t)) - (J w Y t)^2 := by
  rw [noiseResidual, norm2_residual (avg_mem w (signal_mem w Y hw hs t)),
    avg_noise w Y hw hs, neg_sq]

def profile (w Y : Υ → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) : Curve :=
  ⟨fun t => 1-J w Y t, continuous_const.sub (J_continuous w Y hw hs)⟩

theorem profile_unit (w Y : Υ → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (t : ℝ) : profile w Y hw hs t ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := J_unit w Y hw hs t
  exact ⟨sub_nonneg.mpr h₂, sub_le_self _ h₁⟩

theorem profile_area (w Y : Υ → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (a b : ℝ) : area a b (profile w Y hw hs) = b-a + h w Y b - h w Y a := by
  have hd (t : ℝ) : HasDerivAt (fun u => u + h w Y u) (profile w Y hw hs t) t := by
    exact (hasDerivAt_id' t).add (h_derivative w Y hw hs t)
  rw [area_eval hd]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}

theorem block_depends (w : ∀ i, Ω i → ℝ) (X : ∀ i, Ω i → ℝ) (s : Finset I)
    (r : ℝ) (a b : ∀ i, Ω i) (hab : ∀ i ∈ s, a i = b i) :
    signalScore (weight w) (blockSum X s) r a = signalScore (weight w) (blockSum X s) r b := by
  have he : blockSum X s a = blockSum X s b :=
    sum_congr rfl fun i hi => congrArg (X i) (hab i hi)
  funext x
  unfold signalScore
  rw [he]

theorem block_bound (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → ℝ) (s : Finset I) (t q : ℝ) (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    q * J (weight w) (blockSum X univ) t ^ 2 *
        (1 - J (weight w) (blockSum X s) (t - log q / 2)) ≤
      J (weight w) (blockSum X s) (t - log q / 2) *
        (projectedVar w s (signalScore (weight w) (blockSum X univ) t) +
          q^2 * noiseResidual (weight w) (blockSum X univ) t) := by
  let r := t - log q / 2
  let B := correlatedPair q hq
  have hρ : B.ρ^2 = q := sq_sqrt hq.1.le
  have hw' := weight_pos hw
  have hs' := weight_sum hs
  have h := project_refined B (contracts_pair B) hw hs s
    (signal_mem _ (blockSum X s) hw' hs' r)
    (signal_mem _ (blockSum X univ) hw' hs' t)
    (avg_zero _ _ hw' hs' t) (block_depends w X s r)
  rw [circle_joint B hw' hs' (blockSum_independent hs X s) (blockSum_split X s) r t
      (shifted_time hq t), signal_energy _ _ hw' hs',
      avg_noise _ _ hw' hs', neg_sq, mul_pow, hρ] at h
  unfold noiseResidual
  dsimp only [r] at h
  linarith only [h]

variable {B : Type*} [Fintype B]

theorem block_budget (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (X : ∀ i, Ω i → ℝ) (block : B → Finset I) (lam : B → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    (t : ℝ) :
    let Y := blockSum X univ
    let s := signalScore (weight w) Y t
    let x := J (weight w) Y t
    (∑ j, lam j * projectedVar w (block j) s) + noiseResidual (weight w) Y t
      ≤ x * (1-x) := by
  have hw' := weight_pos hw
  have hs' := weight_sum hs
  have hb := projectedVar_packing hw hs block lam hlam hpack
    (signal_mem _ (blockSum X univ) hw' hs' t)
  rw [signal_energy _ _ hw' hs'] at hb
  dsimp only
  rw [noiseResidual_eq hw' hs']
  linarith only [hb]

end EntropySubgroups.Circle
