import MultiplicativeConvolutions.DyadicShiftPermutation

/-! Each refinement reveals at most one bit per coordinate in the
compatible shifted grids, even for negative locations and signed carries. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicChildBits
open MultiplicativeConvolutions.DyadicShiftPermutation
open MultiplicativeConvolutions.ExchangeShiftGeometry
open scoped Classical

def parity (z : ℤ) : Bool := decide (z%2=0)

theorem scalar_child_fibers (q : ℕ) (hq : Odd q) (i : Fin q) (x y : ℝ) :
    let j := doubleShift q hq i
    let u := ⌊2*x+(j.val:ℝ)/q⌋
    let v := ⌊2*y+(j.val:ℝ)/q⌋
    u=v ↔ ⌊x+(i.val:ℝ)/q⌋=⌊y+(i.val:ℝ)/q⌋ ∧ parity u=parity v := by
  intro j u v
  have hx := doubling_floor q hq i x
  have hy := doubling_floor q hq i y
  change u+_= _ at hx
  change v+_= _ at hy
  have hx' := two_child_options (x+(i.val:ℝ)/q)
  have hy' := two_child_options (y+(i.val:ℝ)/q)
  constructor
  · intro h
    exact ⟨by omega,congrArg parity h⟩
  · rintro ⟨h,hp⟩
    have hr : u%2=0 ↔ v%2=0 := by
      by_cases hu : u%2=0 <;> by_cases hv : v%2=0 <;> simp [parity,hu,hv] at *
    omega

theorem vector_child_fibers {J : Type*} (q : ℕ) (hq : Odd q) (i : Fin q) (x y : J→ℝ) :
    let j := doubleShift q hq i
    let u := shiftLabel q j (fun k=>2*x k)
    let v := shiftLabel q j (fun k=>2*y k)
    u=v ↔ shiftLabel q i x=shiftLabel q i y ∧ (fun k=>parity (u k))=(fun k=>parity (v k)) := by
  intro j u v
  constructor
  · intro h
    exact ⟨funext fun k=>((scalar_child_fibers q hq i (x k) (y k)).mp (congrFun h k)).1,by rw [h]⟩
  · rintro ⟨h,hp⟩
    exact funext fun k=>(scalar_child_fibers q hq i (x k) (y k)).mpr ⟨congrFun h k,congrFun hp k⟩

end MultiplicativeConvolutions.DyadicChildBits
