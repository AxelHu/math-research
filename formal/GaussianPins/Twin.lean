import GaussianPins.Aligned
import GaussianPins.Interval

/-!
# An explicit twin pair

The base is (3+4i)^16. Both systems have two square banks of radius 5^14,
with and without a small extra turn of the second bank.
-/
noncomputable section
open Complex Set
namespace GaussianPins.Twin

def m : ℕ := 5 ^ 14
def size := bankSize m
instance : NeZero size := ⟨by norm_num [size,bankSize,m]⟩

def base : ℂ := (⟨3,4⟩ : ℂ) ^ 16

lemma base_norm : ‖base‖ = (5:ℝ)^16 := by
  have e : ‖(⟨3,4⟩ : ℂ)‖^2 = (5:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num
  rw [base,norm_pow, show ‖(⟨3,4⟩ : ℂ)‖ = 5 by
    nlinarith [norm_nonneg (⟨3,4⟩ : ℂ)]]

lemma base_residue : residue base :=
  (show residue (⟨3,4⟩ : ℂ) from ⟨0,0,by norm_num,by norm_num⟩).pow 16 (by norm_num)

lemma base_lattice : lattice base :=
  (show lattice (⟨3,4⟩ : ℂ) from ⟨3,4,by norm_num,by norm_num⟩).pow 16

def dark : System size where
  b := base
  N := 5^16
  digit := flat m
  C := 5*(m:ℝ)
  hN := by norm_num
  hb := base_norm
  hC := by positivity
  bd := fun _ => flat_bd _ _

def bright : System size where
  b := base
  N := 5^16
  digit := digits m
  C := denom*(7*(m:ℝ))
  hN := by norm_num
  hb := base_norm
  hC := mul_nonneg denom_pos.le (by positivity)
  bd := fun _ => bank_bd _ _

lemma dark_spaced : dark.Spaced (1/4) := by
  refine ⟨by norm_num,fun a b h => ?_⟩
  exact le_trans (by norm_num [dark,m]) (flat_gap (m := m) (by norm_num [m]) a b h)

lemma bright_spaced : bright.Spaced (denom/4) := by
  refine ⟨by norm_num [denom],fun a b h => ?_⟩
  exact le_trans (by norm_num [bright,m,denom]) (bank_gap (m := m) (by norm_num [m]) a b h)

lemma bright_net : bright.Net (denom*(m/2:ℝ)) := by
  intro v
  obtain ⟨i,hi⟩ := two_turns v
  obtain ⟨j,hj⟩ := grid_surj (m := m) (a := 0) (b := 0) (by simp) (by simp)
  have hj' : grid m j = 0 := hj.trans (by apply Complex.ext <;> simp)
  refine ⟨(unpack m).symm (i,j),?_⟩
  intro t ht
  have h : |t/denom| ≤ m/2 := by
    rw [abs_div,abs_of_pos denom_pos,div_le_iff₀ denom_pos,mul_comm]
    exact ht
  obtain ⟨k,hk⟩ := hi.cover (m := m) (by norm_num [m]) h
  refine ⟨(unpack m).symm (i,k),?_⟩
  change |t - (project v (digits m _) - project v (digits m _))| ≤ _
  rw [pack_bank,pack_bank,bank_project,bank_project,hj',
    show project (v*turn i) 0 = 0 by simp [project], mul_zero,add_zero,add_sub_cancel_left]
  rw [show t - denom*project _ (grid m k) =
      denom * (t/denom - project (v*turn i) (grid m k)) by
      rw [mul_sub,mul_div_cancel₀ _ denom_pos.ne'],
    abs_mul,abs_of_pos denom_pos]
  exact (mul_le_mul_of_nonneg_left hk denom_pos.le).trans_eq (by norm_num [bright,m,denom])

end GaussianPins.Twin
