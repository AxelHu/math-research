import CutOverlaps.QuotientFinal
import CutOverlaps.AbsoluteEquality
import CutOverlaps.PrefixMarkers

/-! A complex similarity is recorded in the Euclidean coordinates of
the dictionary. The two invariant-subspace tests use the same frame. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer

abbrev embed : ℂ ≃ₗᵢ[ℝ] Space (Fin 2) := Complex.orthonormalBasisOneI.repr

structure Frame (A : Type*) where
  a : A → ℂ
  b : A → ℂ
  size : ∀ i, 0 < ‖a i‖ ∧ ‖a i‖ < 1
  bound : ∀ i, ‖b i‖ + ‖a i‖ ≤ 1

namespace Frame
variable {A : Type*} (q : Frame A)

def map (i : A) (z : ℂ) := q.a i * z + q.b i

def real : Prop := ∀ i, (q.a i).im = 0

def translation (i : A) := embed (q.b i)

def center (i : A) := (1 - (q.a i).re)⁻¹ • q.translation i

def Spanning : Prop :=
  ∀ V : Submodule ℝ (Space (Fin 2)), Module.finrank ℝ V = 1 →
    ∃ i j, q.center i - q.center j ∉ V

def radius (i : A) := ‖q.a i‖

theorem positive (i : A) : 0 < q.radius i := (q.size i).1

theorem contract (i : A) : q.radius i < 1 := (q.size i).2

def phase (i : A) : ℂ := q.a i / (q.radius i : ℂ)

def orthogonal (i : A) : Module.End ℝ (Space (Fin 2)) where
  toFun x := embed (q.phase i * embed.symm x)
  map_add' x y := by simp only [map_add,mul_add]
  map_smul' r x := by simp only [map_smul,mul_smul_comm,RingHom.id_apply]

theorem isometry (i : A) (x : Space (Fin 2)) : ‖q.orthogonal i x‖ = ‖x‖ := by
  change ‖embed (q.phase i * embed.symm x)‖ = _
  rw [embed.norm_map,norm_mul,embed.symm.norm_map,phase,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (q.positive i).le,
    show ‖q.a i‖ = q.radius i from rfl,div_self (q.positive i).ne',one_mul]

def marker := RatioMark.maps q.radius q.orthogonal q.positive q.contract q.isometry

theorem bounded : Layout.normalized q.marker q.translation := by
  intro i
  change ‖embed (q.b i)‖ + ‖q.a i‖ ≤ 1
  rw [embed.norm_map]
  exact q.bound i

def letter := Affine.letter (RatioMark.linear q.marker) q.translation

def clock [Fintype A] [Nonempty A] := ClockRange.make q.marker q.contract

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

abbrev image (p : Process A) := Natural.image q.clock q.bounded p

end Frame
end CutOverlaps.History.Sim
