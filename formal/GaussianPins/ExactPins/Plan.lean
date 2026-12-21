import GaussianPins.ExactPins.Geometry

/-! One choice of inverse base, four thin rectangles and any admissible
number of central digits. Both sides use the very same labels. -/
noncomputable section
namespace ExactPins
open GaussianPins GaussianPins.Thin Complex Metric

abbrev scale : ℕ := 250000000001

structure Plan where
  m : ℕ
  r : ℕ
  n : ℕ
  b : ℂ
  wide : 4*(H+1) ≤ m
  small : scale*r ≤ m
  fit : n ≤ capacity r
  many : 2*count m H < n
  base : ‖b‖ = 25*(m:ℝ)
  lat : lattice b
  rot : residue b

namespace Plan
variable (p : Plan)

abbrev size := count p.m H+p.n
def N : ℝ := 25*(p.m:ℝ)

lemma room : H+2*p.r+1≤p.m := by
  have h := p.wide
  have e := p.small
  unfold scale at e
  omega

lemma m_two : 2≤p.m := by have := p.wide; omega
lemma narrow : 2*H≤p.m := by have := p.wide; omega

lemma large : 1<p.N := by
  have h := p.m_two
  unfold N
  exact_mod_cast (show 1<25*p.m by omega)

lemma size_two : 1<p.size := by
  have := p.many
  unfold size
  rw [count_eq] at *
  unfold H at *
  omega

def digit (B : Bool) (i : Fin p.size) :=
  (factor B:ℂ)*layout B p.m p.r p.fit i

lemma digit_bank (B : Bool) (i : Fin (count p.m H)) :
    p.digit B (Fin.castAdd p.n i)=Thin.digit B p.m H i := by
  simp only [digit,layout,Fin.append_left,Thin.digit]

lemma digit_center (B : Bool) (i : Fin p.n) :
    p.digit B (Fin.natAdd (count p.m H) i)=(factor B:ℂ)*core p.r p.fit i := by
  simp only [digit,layout,Fin.append_right]

lemma digit_lattice (B : Bool) (i : Fin p.size) : lattice (p.digit B i) := by
  induction i using Fin.addCases with
  | left j =>
    rw [digit_bank]
    exact digit_lat _ _ _ _
  | right j =>
    have hf : lattice (factor B:ℂ) := by
      cases B
      · exact ⟨1,0,by simp [factor],by simp⟩
      · exact ⟨250000000001,0,by simp [factor,denom],by simp⟩
    rw [digit_center]
    exact hf.mul (grid_lattice _ _)

def sys (B : Bool) : System p.size where
  b := p.b
  N := p.N
  digit := p.digit B
  C := factor B*(6*(p.m:ℝ))
  hN := p.large
  hb := p.base
  hC := mul_nonneg (factor_pos _).le (by positivity)
  bd := fun i => by
    rw [digit,norm_mul,norm_real,Real.norm_of_nonneg (factor_pos _).le]
    exact mul_le_mul_of_nonneg_left (layout_bd B p.fit p.room i) (factor_pos _).le

lemma budget : 6*(p.m:ℝ)/(p.N-1)<1/4 := by
  have hm : (2:ℝ)≤p.m := by exact_mod_cast p.m_two
  apply (div_lt_iff₀ (sub_pos.mpr p.large)).mpr
  unfold N
  linarith

lemma spaced (B : Bool) : (p.sys B).Spaced (factor B/4) := by
  have hpos := factor_pos B
  refine ⟨by positivity,fun i j hij => ?_⟩
  have gap := layout_gap B p.fit p.room p.narrow hij
  change factor B/4+2*(factor B*(6*(p.m:ℝ))/(p.N-1))≤
    dist ((factor B:ℂ)*_) ((factor B:ℂ)*_)
  rw [Complex.dist_eq,←mul_sub,norm_mul,norm_real,Real.norm_of_nonneg hpos.le]
  have h := mul_le_mul_of_nonneg_left p.budget.le hpos.le
  rw [←mul_div_assoc] at h
  linarith only [h,mul_le_mul_of_nonneg_left gap hpos.le,hpos]

end Plan
end ExactPins
