import HolomorphicOverlaps.PlaneBend

/-!
# Complex directions from a real space of comparison velocities

We keep all complex multiples of every pullback as an invariant
of the construction. This is stronger than just maintaining membership
of the field itself. No complex-linearity or Lie closure is assumed.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Topology

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {μ u : ℂ}
  {G : Space} {F H : ℂ → ℂ}

def Carries (φ : ι → ℂ → ℂ) (G : Space) (F : ℂ → ℂ) : Prop :=
  ∀ (w : List ι) (c : ℂ), (fun z => c * F (word φ w z) * inverseDerivative (word φ w) z) ∈ G

lemma Carries.mem (h : Carries φ G F) : F ∈ G := by
  simpa [word, inverseDerivative] using h [] 1

lemma Carries.scale (h : Carries φ G F) (a : ℂ) :
    Carries φ G (fun z => a * F z) := by
  intro w c
  simpa only [mul_assoc] using h w (c*a)

lemma Carries.add (h : Carries φ G F) (g : Carries φ G H) :
    Carries φ G (fun z => F z + H z) := by
  intro w c
  have he : (fun z => c * (F (word φ w z) + H (word φ w z)) * inverseDerivative (word φ w) z) =
      (fun z => c * F (word φ w z) * inverseDerivative (word φ w) z) +
      (fun z => c * H (word φ w z) * inverseDerivative (word φ w) z) := by
    funext z
    rw [Pi.add_apply, mul_add, add_mul]
  rw [he]
  exact G.add_mem (h w c) (g w c)

lemma Carries.sub (h : Carries φ G F) (g : Carries φ G H) :
    Carries φ G (fun z => F z - H z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (g.scale (-1))

lemma Carries.congr (h : Carries φ G F) (hG : CompactClosed Ω G)
    (hr : ∀ i, Regular Ω (φ i)) (he : EqOn F H Ω) : Carries φ G H := by
  intro w c
  refine hG.congr (h w c) ?_
  intro z hz
  simp only [he ((Regular.words hr w).maps hz)]

lemma Carries.by_word (h : Carries φ G F) (hG : CompactClosed Ω G)
    (hr : ∀ i, Regular Ω (φ i)) (v : List ι) :
    Carries φ G (pullback (word φ v) F) := by
  intro w c
  refine hG.congr (h (w ++ v) c) ?_
  intro z hz
  have he := (Regular.words hr v).reciprocal_comp (Regular.words hr w) hz
  simp only [word_append, he, Function.comp_apply]
  simp only [pullback, inverseDerivative]
  ring

lemma directions (hμ : μ.im ≠ 0) (hu : u ≠ 0) (c : ℂ) :
    ∃ a b : ℝ, c = a * u + b * (u * μ⁻¹) := by
  have hμ' : μ ≠ 0 := fun he => hμ (by rw [he, Complex.zero_im])
  let z := c / u * μ
  let a := z.im / μ.im
  let b := z.re - a * μ.re
  have he : z = a * μ + b := by
    apply Complex.ext
    · simp [b]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact (div_mul_cancel₀ z.im hμ).symm
  refine ⟨a, b, ?_⟩
  calc
    c = z * u * μ⁻¹ := by unfold z; field_simp
    _ = _ := by rw [he]; field_simp

def Directions (φ : ι → ℂ → ℂ) (G : Space) (u : ℂ) : Prop :=
  ∀ w : List ι, (fun z => u * inverseDerivative (word φ w) z) ∈ G

theorem Chart.constants (h : Chart Ω φ f μ) (hG : CompactClosed Ω G)
    (hu : u ≠ 0) (hg : Directions φ G u) (a : ℂ) :
    Carries φ G (fun _ => a) := by
  intro w c
  obtain ⟨r, s, hrs⟩ := directions h.nonreal hu (c*a)
  refine hG.congr (G.add_mem (G.smul_mem r (hg w)) (G.smul_mem s (hg (w ++ f)))) ?_
  intro z hz
  simp only [Pi.add_apply, Pi.smul_apply, word_append, inverseDerivative,
    (h.regular f).deriv_comp (h.regular w) hz, h.linear_deriv ((h.regular w).maps hz),
    mul_inv_rev, hrs]
  erw [Complex.real_smul, Complex.real_smul]
  ring

end HolomorphicOverlaps
