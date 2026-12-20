import TwoLines.System

/-!
# Affine span and exclusion of circles

One level has two distinct points even in the binary example. Applying
an injective branch to the resulting triangle gives three different
points on a horizontal line, excluding a circle as well.
-/

namespace TwoLines

noncomputable section

variable {N : ℕ} [NeZero N] {K : Set ℂ}

theorem triangle (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty) :
    ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, x.im = y.im ∧ x.re ≠ y.re ∧ x.im ≠ z.im := by
  obtain ⟨u, hu⟩ := hne
  let v := f (plus N) u
  let w := f (minus N) u
  have hv : v ∈ K := hi.mapsTo _ hu
  have hw : w ∈ K := hi.mapsTo _ hu
  have hvw : v ≠ w := by
    intro h
    exact H_f_ne (show plus N ≠ minus N by simp [plus, minus]) (hK hu) (hK hu)
      (congrArg H h)
  have hxy := (f_im_on hK hi (plus N) hv).trans (f_im_on hK hi (plus N) hw).symm
  refine ⟨f (plus N) v, hi.mapsTo _ hv, f (plus N) w, hi.mapsTo _ hw, w, hw,
    hxy, fun hre => hvw (f_injOn _ (hK hv) (hK hw) (Complex.ext hre hxy)), ?_⟩
  rw [f_im_on hK hi _ hv, height_plus, show w = f (minus N) u from rfl,
      f_im_on hK hi _ hu, height_minus]
  linarith [Real.pi_pos]

theorem no_affine_line (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty)
    {a b c : ℝ} (h : ∀ z ∈ K, a*z.re + b*z.im = c) : a = 0 ∧ b = 0 := by
  obtain ⟨x, hx, y, hy, z, hz, hi₁, hr, hi₂⟩ := triangle hK hi hne
  have hx' := h x hx
  have hy' := h y hy
  rw [← hi₁] at hy'
  have ha : a = 0 := (mul_eq_zero.mp
    (show a * (x.re - y.re) = 0 by linarith)).resolve_right (sub_ne_zero.mpr hr)
  refine ⟨ha, ?_⟩
  have hz' := h z hz
  rw [ha] at hx' hz'
  exact (mul_eq_zero.mp (show b * (x.im - z.im) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr hi₂)

theorem affine_functional_constant (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty)
    (A : ℂ →ₗ[ℝ] ℝ) {c : ℝ} (h : ∀ z ∈ K, A z = c) : A = 0 := by
  have he (z : ℂ) : A z = A 1*z.re + A Complex.I*z.im := by
    have ho : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    calc
      A z = A (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg A ho
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨ha, hb⟩ := no_affine_line hK hi hne (a := A 1) (b := A Complex.I)
    (fun z hz => (he z).symm.trans (h z hz))
  ext z
  simp [he z, ha, hb]

private theorem circle_pair {x y c : ℂ} (hne : x ≠ y) (hi : x.im = y.im)
    (h : dist x c = dist y c) : x.re + y.re = 2*c.re := by
  have hr : x.re ≠ y.re := fun he => hne (Complex.ext he hi)
  have hs := congrArg (fun t : ℝ => t^2) h
  simp only [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, hi] at hs
  have he : (x.re - y.re) * (x.re + y.re - 2*c.re) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hr))

theorem no_circle (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty)
    (c : ℂ) (r : ℝ) : ¬ ∀ z ∈ K, dist z c = r := by
  intro h
  obtain ⟨x, hx, y, hy, z, hz, hi₁, hr, hi₂⟩ := triangle hK hi hne
  let i := plus N
  have h₁ : f i x ≠ f i y := fun he =>
    hr (congrArg Complex.re (f_injOn i (hK hx) (hK hy) he))
  have h₂ : f i x ≠ f i z := fun he =>
    hi₂ (congrArg Complex.im (f_injOn i (hK hx) (hK hz) he))
  have hp (t : ℂ) (ht : t ∈ K) (hne : f i x ≠ f i t) :
      (f i x).re + (f i t).re = 2*c.re :=
    circle_pair hne ((f_im_on hK hi i hx).trans (f_im_on hK hi i ht).symm)
      ((h _ (hi.mapsTo i hx)).trans (h _ (hi.mapsTo i ht)).symm)
  have he : f i y = f i z :=
    Complex.ext (by linarith [hp y hy h₁, hp z hz h₂])
      ((f_im_on hK hi i hy).trans (f_im_on hK hi i hz).symm)
  exact hi₂ (hi₁.trans (congrArg Complex.im (f_injOn i (hK hy) (hK hz) he)))

end
end TwoLines
