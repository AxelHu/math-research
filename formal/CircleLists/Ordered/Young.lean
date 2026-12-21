import CircleLists.Ordered.Boxes

/-! A support-sensitive completed square. The estimate is simultaneous and does not commute the listed terms. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z I : Type*} [Fintype Z] [DecidableEq Z]

theorem young_single {S : Finset Z} {F : Matrix Z Z ℂ}
    (h : F.IsHermitian) (hs : Supported S F) (r : ℝ) :
    (2*r) • F ≤ box S + r^2 • (F * F) := by
  have hh := squared_psd ((box_hermitian S).sub (hermitian_scale h r))
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,box_square,square_smul] at hh
  erw [Matrix.mul_smul,Matrix.smul_mul,hs.left,hs.right] at hh
  rw [Matrix.le_iff,two_mul]
  erw [add_smul]
  convert hh using 1
  abel

variable [Fintype I]

theorem young_sum {G : I → Matrix Z Z ℂ} {S : I → Finset Z} {r : ℝ}
    (h : ∀ i, (G i).IsHermitian) (hs : ∀ i, Supported (S i) (G i))
    (hk : ∀ z, (hits S z:ℝ) ≤ r^2) :
    (2*r) • (∑ i, G i) ≤ r^2 • (1+squares G) := by
  have h' := sum_le_sum (s:=univ) (fun i _ => young_single (h i) (hs i) r)
  rw [sum_add_distrib] at h'
  erw [Finset.smul_sum,smul_add]
  have ht : (∑ i, r^2 • (G i * G i)) = r^2 • squares G :=
    (Finset.smul_sum (s:=univ) (f:=fun i => G i * G i) (r:=r^2)).symm
  exact h'.trans (add_le_add (boxes_le hk) ht.le)

theorem linear_sum {G : I → Matrix Z Z ℂ} {S : I → Finset Z} {r : ℝ}
    (h : ∀ i, (G i).IsHermitian) (hs : ∀ i, Supported (S i) (G i))
    (hk : ∀ z, (hits S z:ℝ) ≤ r^2) (hr : 0 < r) :
    (∑ i, G i) ≤ (r/2) • (1+squares G) := by
  have hu := order_scale (young_sum h hs hk) (by positivity : 0 ≤ (2*r)⁻¹)
  have he : (2*r)⁻¹*r^2 = r/2 := by field_simp
  erw [inv_smul_smul₀ (by positivity : 2*r ≠ 0),smul_smul,he] at hu
  exact hu

end CircleLists.Ordered
