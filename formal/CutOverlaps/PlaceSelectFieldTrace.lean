import CutOverlaps.PlaceSelectFieldExtend
import CutOverlaps.PlaceSelectFieldRecover
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Perfect

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Module Algebra

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Countable K] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]

/-- Write a trace-dual coordinate as a controlled function on the
ambient complex numbers. No integrally closedness is used. -/
theorem project (u : L →+* ℂ) (b : Basis ι K L) (i : ι) :
    ∃ f : ℂ → ℂ, Controlled f ∧
      ∀ x : L, f (u x) = u (algebraMap K L (b.traceDual.coord i x)) := by
  letI : Countable L := b.equivFun.injective.countable
  let j := u.comp (algebraMap K L)
  letI : Algebra K ℂ := j.toAlgebra
  choose σ e using fun t : L →ₐ[K] ℂ =>
    extend Cardinal.mk_complex.ge u t.toRingHom u.injective t.injective
  let k (t : L →ₐ[K] ℂ) (x : ℂ) := t (b i) * σ t x
  refine ⟨_,Controlled.sum Finset.univ k (fun _ => (Controlled.hom _).scale _),?_⟩
  intro x
  rw [Basis.coord_apply,Basis.traceDual_repr_apply,traceForm_apply]
  change _ = algebraMap K ℂ (trace K L _)
  rw [trace_eq_sum_embeddings]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [k]
  rw [e,map_mul,mul_comm]
  rfl

end CutOverlaps.PlaceSelect.FieldTools
