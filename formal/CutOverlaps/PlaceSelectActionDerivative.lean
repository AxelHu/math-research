import CutOverlaps.PlaceSelectActionColumn
import CutOverlaps.HistorySetsCore

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

theorem Lift.fixed (l : Lift M a) (hx : x ∈ Ω) (e : act a x = x) : Sends M x x := by
  rw [at_point _ hx] at e
  have h := l.sends ⟨x,hx⟩
  rw [e] at h
  exact h

theorem Lift.derivative (l : Lift M a) (op : IsOpen Ω) (hx : x ∈ Ω) :
    deriv (act a) x = factor M x := by
  have eq : act a =ᶠ[𝓝 x] (num M / den M) := by
    filter_upwards [op.mem_nhds hx] with z hz
    rw [at_point _ hz,Pi.div_apply]
    exact (l.sends ⟨z,hz⟩).point.symm
  have z := (sends_iff.mp (l.sends ⟨x,hx⟩)).1
  have h (u v : ℂ) : HasDerivAt (fun z => u*z+v) u x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul u).add_const v
  have hu : HasDerivAt (num M) (M 0 0) x := h _ _
  have hv : HasDerivAt (den M) (M 1 0) x := h _ _
  rw [eq.deriv_eq, (hu.div hv z).deriv]
  have ident : M 0 0 * den M x - num M x * M 1 0 = 1 := by
    rw [← l.one,det_fin_two]
    unfold den num
    ring
  rw [ident,one_div]
  rfl

theorem Lift.fixed_iff (l : Lift M a) (hx : x ∈ Ω) : Sends M x x ↔ act a x = x := by
  refine ⟨fun h => ?_,l.fixed hx⟩
  rw [at_point _ hx]
  exact (l.sends ⟨x,hx⟩).unique h

theorem Lift.coefficient (l : Lift M a) (hx : x ∈ Ω) (f : act a x = x) :
    M.mulVec (ray x) = den M x • ray x := (l.fixed hx f).eigen

end Projective

end CutOverlaps.PlaceSelect
