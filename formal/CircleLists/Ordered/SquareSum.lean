import CircleLists.Ordered.Resolvent

/-! A finite family of Hermitian terms and its normalized square sum. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z I : Type*} [Fintype Z] [Fintype I]

def normal (r : ℝ) (F : I → Matrix Z Z ℂ) (i : I) := r⁻¹ • F i
def squares (F : I → Matrix Z Z ℂ) := ∑ i, F i * F i

omit [Fintype Z] in
theorem hermitian_scale {F : Matrix Z Z ℂ} (h : F.IsHermitian) (r : ℝ) :
    (r • F).IsHermitian := by
  change (r • F)ᴴ = r • F
  rw [conjTranspose_smul,star_trivial,h.eq]

theorem squared_psd {F : Matrix Z Z ℂ} (h : F.IsHermitian) : (F * F).PosSemidef := by
  convert gram_psd F using 1
  rw [gram,h.eq]

theorem square_smul (r : ℝ) (F : Matrix Z Z ℂ) :
    (r • F) * (r • F) = r^2 • (F * F) := by
  erw [Matrix.smul_mul,Matrix.mul_smul]
  exact (smul_smul r r (F * F)).trans (by rw [pow_two]; rfl)

variable {F : I → Matrix Z Z ℂ}

theorem squares_psd (h : ∀ i, (F i).IsHermitian) : (squares F).PosSemidef :=
  posSemidef_sum _ (fun i _ => squared_psd (h i))

omit [Fintype Z] [Fintype I] in
theorem normal_hermitian (h : ∀ i, (F i).IsHermitian) (r : ℝ) (i : I) :
    (normal r F i).IsHermitian := hermitian_scale (h i) r⁻¹

theorem normal_sq (r : ℝ) (F : I → Matrix Z Z ℂ) :
    squares (normal r F) = (r⁻¹)^2 • squares F := by
  unfold squares normal
  erw [Finset.smul_sum]
  exact sum_congr rfl (fun i _ => square_smul _ _)

omit [Fintype Z] in
theorem normal_sum {r : ℝ} (hr : r ≠ 0) (F : I → Matrix Z Z ℂ) :
    r • (∑ i, normal r F i) = ∑ i, F i := by
  erw [Finset.smul_sum]
  exact sum_congr rfl (fun i _ => smul_inv_smul₀ hr (F i))

variable [DecidableEq Z]

def damp (r : ℝ) (F : I → Matrix Z Z ℂ) := resolvent (squares (normal r F))

theorem damp_form (r : ℝ) (F : I → Matrix Z Z ℂ) :
    damp r F = (1+(r⁻¹)^2 • ∑ i, F i * F i)⁻¹ := by
  rw [damp,normal_sq]
  rfl

theorem damp_pos (h : ∀ i, (F i).IsHermitian) (r : ℝ) : (damp r F).PosDef :=
  Resolvent.inverse_pos (squares_psd (normal_hermitian h r))

theorem damp_le_one (h : ∀ i, (F i).IsHermitian) (r : ℝ) : damp r F ≤ 1 :=
  Resolvent.contraction (squares_psd (normal_hermitian h r))

end CircleLists.Ordered
