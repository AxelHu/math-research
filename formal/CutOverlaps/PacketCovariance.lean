import CutOverlaps.PacketAddition
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The covariance of the independent sum, built from the actual
finite summands, and its orthogonal diagonalisation. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {K : Type*} [Fintype K] {m : ℕ} (p : Fin m → Law (Space K))

def zeroMean := ∀ i, ∑ a, (p i).weight a • (p i).value a = 0

def energy := ∑ i, ∑ a, (p i).weight a * ‖(p i).value a‖^2

def short (M : ℕ) := ∀ i a, 2 * (extent K * M) * ‖(p i).value a‖ ≤ 1

def covariance : Space K →ₗ[ℝ] Space K where
  toFun x := ∑ i, ∑ a, ((p i).weight a * ⟪(p i).value a,x⟫) • (p i).value a
  map_add' x y := by
    simp only [inner_add_right,mul_add,add_smul,sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right,RingHom.id_apply,smul_sum,smul_smul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by rw [mul_left_comm]

theorem symmetric : (covariance p).IsSymmetric := by
  intro x y
  change ⟪∑ i, ∑ a, ((p i).weight a * ⟪(p i).value a,x⟫) • (p i).value a,y⟫ =
    ⟪x,∑ i, ∑ a, ((p i).weight a * ⟪(p i).value a,y⟫) • (p i).value a⟫
  simp only [sum_inner,inner_sum,real_inner_smul_left,inner_smul_right]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  rw [real_inner_comm x ((p i).value a)]
  ring

theorem quadratic (x : Space K) : ⟪covariance p x,x⟫ =
    ∑ i, ∑ a, (p i).weight a * ⟪x,(p i).value a⟫^2 := by
  change ⟪∑ i, ∑ a, ((p i).weight a * ⟪(p i).value a,x⟫) • (p i).value a,x⟫ = _
  simp only [sum_inner,real_inner_smul_left]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  rw [real_inner_comm x ((p i).value a)]
  ring

variable {I : Type*} [Fintype I]

def aligned (U : Space K ≃ₗᵢ[ℝ] Space I) (r : I → ℝ) :=
  ∀ (x : Space K) (j : I), U (covariance p x) j = r j * U x j

theorem spectral :
    ∃ (U : Space K ≃ₗᵢ[ℝ] Space (Fin (Fintype.card K))) (r : Fin (Fintype.card K) → ℝ),
      aligned p U r ∧ Antitone r := by
  have hn : Module.finrank ℝ (Space K) = Fintype.card K := finrank_euclideanSpace
  exact ⟨((symmetric p).eigenvectorBasis hn).repr,(symmetric p).eigenvalues hn,
    (symmetric p).eigenvectorBasis_apply_self_apply hn,
    (symmetric p).eigenvalues_antitone hn⟩

end CutOverlaps.Dictionary.Packet
