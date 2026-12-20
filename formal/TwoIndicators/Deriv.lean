import TwoIndicators.Paths
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Differentiating the two support norms. The gradient of each
norm is exactly the exposing vector used to construct the model. -/

noncomputable section
namespace TwoIndicators

variable {p q c d x y R S t : ℝ}

def profileAt (p q c d t : ℝ) : ℝ :=
  profile p c d (t^q⁻¹) ((1-t)^q⁻¹)

def horizontal (p c d R S : ℝ) : ℝ :=
  face p (c*R) (d*(1-S)) - face p (c*(1-R)) (d*S)

def vertical (p c d R S : ℝ) : ℝ :=
  face p (d*S) (c*(1-R)) - face p (d*(1-S)) (c*R)

def delta (p q c d R S : ℝ) : ℝ :=
  c * horizontal p c d R S / (q * R^(q-1)) -
  d * vertical p c d R S / (q * S^(q-1))

theorem face_formula (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) :
    face p x y = x^(p-1) * (x^p+y^p)^(p⁻¹-1) := by
  have h₀ := gauge_pos p hx hy
  rw [face,Real.div_rpow hx.le h₀.le,gauge,← Real.rpow_mul (by positivity),
    show p⁻¹*(p-1) = -(p⁻¹-1) by field_simp; ring,
    Real.rpow_neg (by positivity),div_inv_eq_mul]

theorem gauge_deriv {f g : ℝ → ℝ} {f' g' : ℝ}
    (hp : 0 < p) (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hx : 0 < f t) (hy : 0 < g t) :
    HasDerivAt (fun u => gauge p (f u) (g u))
      (f' * face p (f t) (g t) + g' * face p (g t) (f t)) t := by
  have h₁ := hf.rpow_const (p := p) (Or.inl hx.ne')
  have h₂ := hg.rpow_const (p := p) (Or.inl hy.ne')
  have hs : 0 < f t ^ p + g t ^ p := by positivity
  have hh := (h₁.add h₂).rpow_const (p := p⁻¹) (Or.inl hs.ne')
  convert hh using 1
  simp only [Pi.add_apply]
  rw [face_formula hp hx hy,face_formula hp hy hx,add_comm (g t^p) (f t^p)]
  field_simp

theorem parameter_arc (hq : 1 < q) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Arc q (t^q⁻¹) ((1-t)^q⁻¹) :=
  weights_arc (by linarith) ht.1 (sub_pos.mpr ht.2) (by ring)

theorem root_deriv {f : ℝ → ℝ} {f' : ℝ} (hq : 0 < q) (h : HasDerivAt f f' t)
    (ht : 0 < f t) :
    HasDerivAt (fun u => f u ^ q⁻¹) (f' / (q * (f t ^ q⁻¹)^(q-1))) t := by
  convert h.rpow_const (p := q⁻¹) (Or.inl ht.ne') using 1
  rw [← Real.rpow_mul ht.le, show q⁻¹*(q-1) = -(q⁻¹-1) by field_simp; ring,
    Real.rpow_neg ht.le]
  field_simp

theorem profile_deriv (hpq : p.HolderConjugate q) (w : Arc p c d)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (profileAt p q c d)
      (delta p q c d (t^q⁻¹) ((1-t)^q⁻¹)) t := by
  have h := parameter_arc hpq.symm.lt ht
  have hR := root_deriv hpq.symm.pos (hasDerivAt_id' t) ht.1
  have hS := root_deriv hpq.symm.pos ((hasDerivAt_id' t).const_sub 1) (sub_pos.mpr ht.2)
  have hX := gauge_deriv hpq.pos (hR.const_mul c) ((hS.const_sub 1).const_mul d)
    (mul_pos w.1 h.1) (mul_pos w.2.1 (sub_pos.mpr (h.swap.left_lt hpq.symm.lt)))
  have hY := gauge_deriv hpq.pos ((hR.const_sub 1).const_mul c) (hS.const_mul d)
    (mul_pos w.1 (sub_pos.mpr (h.left_lt hpq.symm.lt))) (mul_pos w.2.1 h.2.1)
  convert hX.add hY using 1
  dsimp [delta,horizontal,vertical]
  ring

end TwoIndicators
