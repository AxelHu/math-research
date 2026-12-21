import EntropyIncrements.GaussAverage
import EntropyIncrements.Product.Packing

/-!
# Conditional projection at fixed Gaussian noise

The label functions can depend on the Gaussian coordinate. All integrals
of the finite sums are identified before applying variance drop.
-/

noncomputable section
open MeasureTheory Finset
namespace EntropyIncrements.Gauss.Correlated

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}

def project (w : ∀ i, Ω i → ℝ) (s : Finset I) (g : (∀ i, Ω i) → ℝ → ℝ)
    (a : ∀ i, Ω i) (x : ℝ) := proj w s (fun b => g b x) a

def projectedVar (w : ∀ i, Ω i → ℝ) (s : Finset I) (g : (∀ i, Ω i) → ℝ → ℝ) :=
  energy (weight w) (centered (weight w) (project w s g))

theorem projectedVar_nonneg (hw : ∀ i x, 0 < w i x)
    (s : Finset I) (g : (∀ i, Ω i) → ℝ → ℝ) : 0 ≤ projectedVar w s g :=
  energy_nonneg (weight_pos hw) _

variable {f g : (∀ i, Ω i) → ℝ → ℝ}

theorem project_mem (w : ∀ i, Ω i → ℝ) (s : Finset I) (hg : ∀ i, MemLp (g i) 2 std)
    (a : ∀ i, Ω i) : MemLp (project w s g a) 2 std :=
  avg_mem (weight w) (fun b => hg (s.piecewise a b))

theorem project_avg (hs : ∀ i, ∑ x, w i x = 1) (s : Finset I)
    (g : (∀ i, Ω i) → ℝ → ℝ) :
    avg (weight w) (project w s g) = avg (weight w) g := by
  funext x
  simpa only [project, avg, mul_one] using
    proj_test hs s (fun a => g a x) (fun _ => 1) (fun _ _ _ => rfl)

theorem project_joint (B : Pair) (hs : ∀ i, ∑ x, w i x = 1) (s : Finset I)
    (hf : ∀ i, MemLp (f i) 2 std) (hg : ∀ i, MemLp (g i) 2 std)
    (ht : ∀ a b, (∀ i ∈ s, a i = b i) → f a = f b) :
    joint B (weight w) f (project w s g) = joint B (weight w) f g := by
  rw [← integral_joint _ B hf (project_mem _ _ hg), ← integral_joint _ B hf hg]
  apply integral_congr_ae
  filter_upwards with z
  have hp := proj_test hs s (fun a => g a (B.ρ*z.1+B.τ*z.2)) (fun a => f a z.1)
    (fun a b h => congrFun (ht a b h) z.1)
  simpa only [project, mul_assoc, mul_comm (f _ z.1)] using hp

theorem projectedVar_integral (hs : ∀ i, ∑ x, w i x = 1) (s : Finset I)
    (hg : ∀ i, MemLp (g i) 2 std) :
    (∫ x, ∑ a, weight w a * (project w s g a x - avg (weight w) g x)^2 ∂std) =
      projectedVar w s g := by
  have h := integral_energy (weight w) (centered_mem (weight w) (project_mem w s hg))
  unfold projectedVar
  rw [← h]
  simp only [centered, project_avg hs]

theorem projectedVar_packing {J : Type*} [Fintype J] (hw : ∀ i x, 0 < w i x)
    (hs : ∀ i, ∑ x, w i x = 1) (block : J → Finset I) (lam : J → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    (hg : ∀ i, MemLp (g i) 2 std) :
    (∑ j, lam j * projectedVar w (block j) g) ≤
      energy (weight w) g - norm2 (avg (weight w) g) := by
  let v := fun j x => ∑ a, weight w a *
      (project w (block j) g a x - avg (weight w) g x)^2
  have hv (j : J) : Integrable (v j) std := by
    have h := energy_int (weight w) (centered_mem (weight w) (project_mem w (block j) hg))
    simpa only [centered, project_avg hs, v] using h
  calc
    _ = ∫ x, avg lam v x ∂std := by
      rw [integral_avg lam hv]
      exact sum_congr rfl fun j _ => congrArg (lam j * ·)
        (projectedVar_integral hs (block j) hg).symm
    _ ≤ ∫ x, (∑ a, weight w a * g a x ^ 2) - (avg (weight w) g x)^2 ∂std :=
      integral_mono (avg_int lam hv)
        ((energy_int (weight w) hg).sub (avg_mem _ hg).integrable_sq)
        (fun x => proj_variance_packing hw hs block lam hlam hpack (fun a => g a x))
    _ = _ := by
      rw [integral_sub (energy_int (weight w) hg) (avg_mem _ hg).integrable_sq,
        integral_energy _ hg]
      rfl

theorem project_refined (B : Pair) (hB : Contracts B) (hw : ∀ i x, 0 < w i x)
    (hs : ∀ i, ∑ x, w i x = 1) (s : Finset I) (hf : ∀ i, MemLp (f i) 2 std)
    (hg : ∀ i, MemLp (g i) 2 std) (h0 : (∫ x, avg (weight w) g x ∂std) = 0)
    (ht : ∀ a b, (∀ i ∈ s, a i = b i) → f a = f b) :
    joint B (weight w) f g ^ 2 ≤ energy (weight w) f *
      (projectedVar w s g + ((B.ρ^2)^2 * norm2 (residual (avg (weight w) g)) +
        B.ρ^2 * mom (avg (weight w) g) ^ 2)) := by
  have ha := project_avg hs s g
  have hz : (∫ x, avg (weight w) (project w s g) x ∂std) = 0 := by rwa [ha]
  have h := joint_refined B hB (weight_pos hw) (weight_sum hs) hf (project_mem w s hg) hz
  rwa [ha, project_joint B hs s hf hg ht] at h

end EntropyIncrements.Gauss.Correlated
