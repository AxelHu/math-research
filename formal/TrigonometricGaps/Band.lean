import TrigonometricGaps.Contrast
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
A first-order proof of the spectral step. A primitive on an open arc
is determined up to one homogeneous wave. Its coefficient need not
be controlled. The frequency to be deleted is killed exactly.
-/

noncomputable section
open Set

namespace TrigonometricGaps.Exchange

def wave (n x : ℝ) : ℂ := Complex.exp (pole n * x)

@[simp] theorem wave_zero (n : ℝ) : wave n 0 = 1 := by simp [wave]

@[simp] theorem wave_cancel (n x : ℝ) : wave n x * wave (-n) x = 1 := by
  simp [wave, ← Complex.exp_add]

theorem wave_add (m n x : ℝ) : wave (m + n) x = wave m x * wave n x := by
  simp [wave, pole, add_mul, Complex.exp_add]

theorem wave_deriv (n x : ℝ) :
    HasDerivAt (wave n) (wave n x * pole n) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  simpa only [wave, mul_one] using (h.const_mul (pole n)).cexp

/-- Finite exponential sums. The positive half-spectrum is specified by A. -/
inductive Band (A : Set ℝ) : (ℝ → ℂ) → Prop
  | zero : Band A (fun _ => 0)
  | term (n : ℝ) (c : ℂ) (hn : |n| ∈ A) : Band A (fun x => c * wave n x)
  | add {f g : ℝ → ℂ} (hf : Band A f) (hg : Band A g) : Band A (fun x => f x + g x)

variable {A : Set ℝ} {f g h k : ℝ → ℂ} {b j s n : ℝ}

theorem Band.continuous (hf : Band A f) : Continuous f := by
  induction hf with
  | zero => exact continuous_const
  | term n c _ => exact continuous_const.mul (continuous_iff_continuousAt.mpr
      fun x => (wave_deriv n x).continuousAt)
  | add _ _ ih ik => exact ih.add ik

theorem Band.sum {ι : Type*} (r : Finset ι) (p : ι → ℝ → ℂ)
    (hp : ∀ i ∈ r, Band A (p i)) : Band A (fun x => ∑ i ∈ r, p i x) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa using (Band.zero (A := A))
  | @insert i r hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i (Finset.mem_insert_self i r)).add (ih fun k hk => hp k (Finset.mem_insert_of_mem hk))

theorem Band.mono {B : Set ℝ} (hf : Band A f) (hAB : A ⊆ B) : Band B f := by
  induction hf with
  | zero => exact .zero
  | term n c hn => exact .term n c (hAB hn)
  | add _ _ ih ik => exact ih.add ik

/-- A solution of (∂ - in)g = f on the open interval, using an integrating factor. -/
def Resolves (b n : ℝ) (f g : ℝ → ℂ) : Prop :=
  ∀ x ∈ Ioo (-b) b,
    HasDerivAt (fun t => wave (-n) t * g t) (wave (-n) x * f x) x

theorem Resolves.add (ha : Resolves b n f g) (hb : Resolves b n h k) :
    Resolves b n (fun x => f x + h x) (fun x => g x + k x) := by
  intro x hx
  simp only [mul_add]
  exact (ha x hx).add (hb x hx)

theorem Resolves.mul (ha : Resolves b n f g) (c : ℂ) :
    Resolves b n (fun x => c * f x) (fun x => c * g x) := by
  intro x hx
  simp only [mul_left_comm (wave _ _) c]
  exact (ha x hx).const_mul c

theorem Resolves.replace (ha : Resolves b n f g) (he : EqOn f h (Ioo (-b) b)) :
    Resolves b n h g := by
  intro x hx
  rw [← he hx]
  exact ha x hx

theorem Resolves.unique (hb : 0 < b) (hg : Resolves b n f g) (hh : Resolves b n f h) :
    ∃ c : ℂ, ∀ x ∈ Ioo (-b) b, g x = h x + c * wave n x := by
  let D := fun t => wave (-n) t * g t - wave (-n) t * h t
  have hd : ∀ x ∈ Ioo (-b) b, HasDerivAt D 0 x := by
    intro x hx
    simpa [D] using (hg x hx).sub (hh x hx)
  refine ⟨D 0, fun x hx => ?_⟩
  have hD : D x = D 0 := by
    apply (convex_Ioo (-b) b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) _ hx
      (show (0 : ℝ) ∈ Ioo (-b) b from ⟨by linarith, hb⟩)
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_Ioo hy, (hd y hy).hasFDerivAt.fderiv]
    simp
  rw [← hD]
  dsimp [D]
  linear_combination (h x - g x) * wave_cancel n x

theorem resolves_term (c : ℂ) (hn : n ≠ j) :
    Resolves b j (fun x => c * wave n x)
      (fun x => c / (pole n - pole j) * wave n x) := by
  intro x _
  have hd := sub_ne_zero.mpr (mt pole_inj hn)
  have hw (y : ℝ) : wave (-j) y * wave n y = wave (n-j) y := by
    rw [sub_eq_add_neg, wave_add, mul_comm]
  have h₁ (y : ℝ) (a : ℂ) : wave (-j) y * (a * wave n y) = a * wave (n-j) y := by
    rw [mul_left_comm, hw]
  simp only [h₁]
  convert (wave_deriv (n-j) x).const_mul (c / (pole n - pole j)) using 1
  rw [show pole (n-j) = pole n - pole j by simp [pole, sub_mul]]
  field_simp

private theorem particular (hf : Band A f) (hj : 0 < j) (ha : j ∉ A) :
    ∃ p m, Resolves b j f p ∧ Resolves b (-j) f m ∧
      Band (A \ {s}) (fun x => f x + residue j s * (p x - m x)) := by
  induction hf with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
    · intro x _
      simpa using hasDerivAt_const x (0 : ℂ)
    · intro x _
      simpa using hasDerivAt_const x (0 : ℂ)
    · simpa using (Band.zero (A := A \ {s}))
  | term n c hn =>
    have h₁ : n ≠ j := fun he => ha (by simpa [he, abs_of_pos hj] using hn)
    have h₂ : n ≠ -j := fun he => ha (by simpa [he, abs_of_pos hj] using hn)
    refine ⟨_, _, resolves_term c h₁, resolves_term c h₂, ?_⟩
    have hfac (x : ℝ) :
        c * wave n x + residue j s * (c / (pole n - pole j) * wave n x -
          c / (pole n - pole (-j)) * wave n x) =
            move j s (fun _ => c) (pole n) * wave n x := by
      unfold move fraction
      ring
    simp only [hfac]
    by_cases he : |n| = s
    · have hz : move j s (fun _ => c) (pole n) = 0 := by
        rw [move_eq hj (mt pole_inj h₁) (mt pole_inj h₂), pole_sq, ← he]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
        simp
      simp only [hz, zero_mul]
      exact .zero
    · exact .term _ _ ⟨hn, he⟩
  | @add f g _ _ ih ik =>
    obtain ⟨p, m, hp, hm, he⟩ := ih
    obtain ⟨q, r, hq, hr, hd⟩ := ik
    refine ⟨_, _, hp.add hq, hm.add hr, ?_⟩
    convert he.add hd using 1
    funext x
    ring

/-- Both first-order resolvents can be chosen by integration. The homogeneous
errors have absolute frequency j and introduce no other frequencies. -/
theorem exchange (hb : 0 < b) (hj : 0 < j) (ha : j ∉ A)
    (hf : Band A f) (hg : Resolves b j f g) (hh : Resolves b (-j) f h) :
    ∃ q, Band (insert j (A \ {s})) q ∧
      EqOn (fun x => f x + residue j s * (g x - h x)) q (Ioo (-b) b) := by
  obtain ⟨p, m, hp, hm, he⟩ := particular (b := b) (s := s) hf hj ha
  obtain ⟨a, hp'⟩ := hg.unique hb hp
  obtain ⟨c, hm'⟩ := hh.unique hb hm
  have h₁ : |j| ∈ insert j (A \ {s}) := by simp [abs_of_pos hj]
  have h₂ : |-j| ∈ insert j (A \ {s}) := by simp [abs_of_pos hj]
  refine ⟨_, (he.mono (subset_insert _ _)).add
    ((Band.term j (residue j s * a) h₁).add (Band.term (-j) (-residue j s * c) h₂)), ?_⟩
  intro x hx
  dsimp only
  rw [hp' x hx, hm' x hx]
  ring

end TrigonometricGaps.Exchange
