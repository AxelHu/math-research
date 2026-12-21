import GaussianPins.ExactPins.Range

/-! Integer inequalities for n = 2qk and radius 5^(pk).
A single threshold on k works simultaneously for all q < p < 2q. -/
noncomputable section
namespace ExactPins
open GaussianPins GaussianPins.Thin Complex

variable {p q k m r : ℕ}

lemma square_fits (hw : 4*(H+1)≤m) (hs : scale*r≤m) (hc : 5^18*m≤r^2) :
    Fits m r (r^2) := by
  refine ⟨hw,hs,?_,?_⟩
  · rw [count_eq]
    unfold H at hw ⊢
    omega
  · unfold capacity
    nlinarith

lemma width_of_pow {e : ℕ} (he : 18≤e) : 4*(H+1)≤5^e :=
  (by decide : 4*(H+1)≤5^18).trans (Nat.pow_le_pow_right (by decide) he)

lemma fit_powers {d e : ℕ} (h₁ : 18+d≤e) (h₂ : 18+e≤2*d) :
    Fits (5^e) (5^d) (5^(2*d)) := by
  rw [mul_comm 2 d,pow_mul]
  refine square_fits (width_of_pow (by omega)) ?_ ?_
  · refine le_trans (Nat.mul_le_mul_right _ (by decide : scale≤5^18)) ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) h₁
  · rw [←pow_mul,←pow_add,mul_comm d]
    exact Nat.pow_le_pow_right (by decide) h₂

lemma ratio_fits (h₁ : q<p) (h₂ : p<2*q) (hk : 20≤k) :
    Fits (5^(2*q*k-2)) (5^(p*k)) (5^(2*p*k)) := by
  have ha := Nat.mul_le_mul_right k (show q+1≤p from h₁)
  have hb := Nat.mul_le_mul_right k (show p+1≤2*q from h₂)
  rw [Nat.add_mul,one_mul] at ha hb
  rw [mul_assoc 2 q k] at hb
  rw [mul_assoc 2 q k,mul_assoc 2 p k]
  apply fit_powers <;> omega

def baseOf (t : ℕ) := (⟨3,4⟩:ℂ)^t

lemma base_norm (t : ℕ) : ‖baseOf t‖=(5:ℝ)^t := by
  have hz : ‖(⟨3,4⟩:ℂ)‖ = 5 := by
    have he : ‖(⟨3,4⟩:ℂ)‖^2 = (5:ℝ)^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (⟨3,4⟩:ℂ)]
  rw [baseOf,norm_pow,hz]

lemma base_lattice (t : ℕ) : lattice (baseOf t) :=
  (show lattice (⟨3,4⟩:ℂ) from ⟨3,4,rfl,rfl⟩).pow _

lemma base_residue {t : ℕ} (ht : 0<t) : residue (baseOf t) :=
  (show residue (⟨3,4⟩:ℂ) from ⟨0,0,by norm_num,by norm_num⟩).pow _ ht

lemma power_norm {t : ℕ} (ht : 2≤t) : ‖baseOf t‖=25*↑((5:ℕ)^(t-2)) := by
  rw [base_norm]
  push_cast
  rw [show (25:ℝ)=5^2 by norm_num,←pow_add,Nat.add_sub_of_le ht]

end ExactPins
