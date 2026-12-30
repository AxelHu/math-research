module

public import PhaseRigidity.Polar

@[expose] public section

/-!
# Quadratic phases and their local quotient

A phase stores its unique field-valued polarization. The quotient by
arbitrary column functions is recognized by ordinary field coordinates.
-/

noncomputable section

namespace PhaseRigidity

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [AddCommGroup A]

structure Phase (ι : ZMod p →+ A) (X : Type*) [AddCommGroup X] [Module (ZMod p) X] where
  value : X → A
  form : X →ₗ[ZMod p] X →ₗ[ZMod p] ZMod p
  law : HasPolar ι value form

namespace Phase

variable {ι : ZMod p →+ A}
variable {X Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup Y] [Module (ZMod p) Y]
variable (q r : Phase ι X)

theorem origin : q.value 0 = 0 := q.law.zero

theorem eval (x y : X) : polar q.value x y = ι (q.form x y) := q.law x y

theorem add_right (x y z : X) :
    polar q.value x (y+z) = polar q.value x y + polar q.value x z := by
  simp only [eval,map_add]

def pull (u : Y →ₗ[ZMod p] X) : Phase ι Y where
  value y := q.value (u y)
  form := q.form.compl₁₂ u u
  law x y := by simpa only [polar, map_add, LinearMap.compl₁₂_apply] using q.eval (u x) (u y)

def diff : Phase ι X where
  value x := q.value x - r.value x
  form := q.form - r.form
  law x y := by rw [polar_sub,eval,eval]; simp

/-- Lift a field scalar using its ordinary representative. The result is
independent of this choice modulo characters. -/
def scale (a : ZMod p) : Phase ι X where
  value x := a.val • q.value x
  form := a • q.form
  law x y := by
    change a.val • q.value (x+y) - a.val • q.value x - a.val • q.value y =
      ι (a * q.form x y)
    rw [← smul_sub,← smul_sub]
    change a.val • polar q.value x y = _
    rw [eval,← map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

def copies (I : Type*) [Fintype I] : Phase ι (I → X) where
  value x := ∑ i, q.value (x i)
  form := ∑ i : I, q.form.compl₁₂ (LinearMap.proj i) (LinearMap.proj i)
  law x y := by
    change (∑ i, q.value (x i + y i)) - (∑ i, q.value (x i)) - (∑ i, q.value (y i)) = _
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    simp only [LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl (fun i _ => q.eval (x i) (y i))

theorem copies_form {I : Type*} [Fintype I] (x y : I → X) :
    (q.copies I).form x y = ∑ i, q.form (x i) (y i) := by
  simp only [copies,LinearMap.sum_apply]
  rfl

variable {J : Type*} [Fintype X] (L : J → X →ₗ[ZMod p] ZMod p)

abbrev Index (L : J → X →ₗ[ZMod p] ZMod p) := Tests (pairs (readout L))

def coordinates (z : Index L) := entry (pairs (readout L)) (fun t => q.form t.1 t.2) z

variable [Fintype J] [IsDivisibleBy A ℕ]

theorem local_iff (hi : Function.Injective ι) (hs : Function.Injective (fun x j => L j x)) :
    Factors (readout L) q.value ↔ ∀ z, q.coordinates L z = 0 := by
  rw [q.law.factors_iff hi L hs]
  simp only [eval]
  exact factors_iff_entry _ ι hi _

theorem ratio_iff (hi : Function.Injective ι) (hs : Function.Injective (fun x j => L j x))
    (a : ZMod p) :
    Factors (readout L) (fun x => q.value x - a.val • r.value x) ↔
      ∀ z, q.coordinates L z = a * r.coordinates L z := by
  rw [show (fun x => q.value x - a.val • r.value x) = (q.diff (r.scale a)).value from rfl,
      local_iff _ _ hi hs]
  refine forall_congr' fun z => ?_
  have h := entry_sub (pairs (readout L)) 1 a (fun t => q.form t.1 t.2)
    (fun t => r.form t.1 t.2) z
  simp only [one_mul] at h
  exact (iff_of_eq (congrArg (· = 0) h)).trans sub_eq_zero

end Phase

end PhaseRigidity
