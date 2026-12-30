module

public import PhaseRigidity.Local
public import PhaseRigidity.Data

@[expose] public section

/-!
# Integral tests for quotient coordinates

A test is an integer relation among the readout incidence vectors. Its
evaluation is linear over the prime field on field-valued functions.
-/

namespace PhaseRigidity

open PhaseDetection.Local

variable {A J X Y F : Type*} [AddCommGroup A] [Fintype J] [Fintype X]
variable [DecidableEq Y] (L : J → X → Y)

/-- One pulse in the measured bin of each column. -/
def incidence (x : X) (j : J) : Y → ℤ := Pi.single (L j x) 1

abbrev Tests := {z : X → ℤ // weighted (incidence L) z = 0}

theorem test_zero [Fintype Y] {f : X → A} (h : Factors L f) (z : Tests L) :
    weighted f z.val = 0 := by
  obtain ⟨a,ha⟩ := h
  simp only [weighted_apply,ha,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : ∑ x, z.val x • incidence L x j = 0 := by
    simpa only [weighted_apply,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using
      congrFun z.property j
  have hsum := congrArg (weighted (a j)) hj
  simpa only [map_sum,map_zsmul,map_zero,incidence,weighted_single] using hsum

theorem factors_of_tests [IsDivisibleBy A ℕ] (f : X → A)
    (h : ∀ z : Tests L, weighted f z.val = 0) : Factors L f := by
  classical
  obtain ⟨g,hg⟩ := factor (incidence L) f (fun z hz => h ⟨z,hz⟩)
  refine ⟨fun j y => g (Pi.single j (Pi.single y 1)), fun x => ?_⟩
  change f x = ∑ j, g (Pi.single j (incidence L x j))
  rw [← map_sum,Finset.univ_sum_single,hg]

variable [Field F]

/-- Coordinates in the dual of the quotient by local phases. -/
def entry (b : X → F) (z : Tests L) : F := weighted b z.val

omit [Fintype J] in
theorem entry_sub (a c : F) (b d : X → F) (z : Tests L) :
    entry L (fun x => a*b x - c*d x) z = a*entry L b z - c*entry L d z := by
  simp only [entry,weighted_apply,smul_sub,← mul_smul_comm,Finset.mul_sum,Finset.sum_sub_distrib]

theorem factors_iff_entry [Fintype Y] [IsDivisibleBy A ℕ] (ι : F →+ A)
    (hi : Function.Injective ι) (b : X → F) :
    Factors L (fun x => ι (b x)) ↔ ∀ z : Tests L, entry L b z = 0 := by
  have hh (z : Tests L) : weighted (fun x => ι (b x)) z.val = ι (entry L b z) := by
    simp only [entry,weighted_apply,map_sum,map_zsmul]
  constructor
  · intro h z
    apply hi
    rw [map_zero,← hh]
    exact test_zero L h z
  intro h
  exact factors_of_tests L _ (fun z => by rw [hh,h,map_zero])

end PhaseRigidity
