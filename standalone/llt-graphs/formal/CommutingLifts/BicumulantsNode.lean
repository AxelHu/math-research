module
public import CommutingLifts.BicumulantsCover

/-!
# Separating the colors at a prime for the root-orbit substitution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate MvPolynomial
namespace Node
variable {s : ℕ} {K : Type*} [Field K]

def value : Clr s → Pol K s
  | none => 0
  | some i => X i

def loc (p : Clr s) (z : K) := C z * value p

theorem distinguishes {a b : Clr s} {z w : K} (hz : z ≠ 0) (hw : w ≠ 0) (h : a ≠ b) :
    loc a z - loc b w ≠ 0 := by
  apply sub_ne_zero.mpr
  cases a with
  | none =>
    cases b with
    | none => contradiction
    | some j => simpa [loc,value] using (mul_ne_zero (C_ne_zero.mpr hw : (C w : Pol K s) ≠ 0) (X_ne_zero j)).symm
  | some i =>
    cases b with
    | none => simpa [loc,value] using mul_ne_zero (C_ne_zero.mpr hz : (C z : Pol K s) ≠ 0) (X_ne_zero i)
    | some j =>
      intro he
      have hn : j ≠ i := by rintro rfl; contradiction
      have ht := congrArg (eval (fun k : Fin s => if k = i then (1 : K) else 0)) he
      simp [loc,value,hn,hz] at ht

variable (P : Ideal (Pol K s))

@[instance_reducible] def cut : Part s := Setoid.ker (fun i : Clr s => value i ∈ P)

theorem proper (i : Fin s) (hi : X i ∉ P) : cut P ≠ ⊤ := by
  intro h
  have he : (value (some i) ∈ P) = (value none ∈ P) :=
    Setoid.eq_top_iff.mp h (some i) none
  exact hi (he.symm ▸ P.zero_mem)

theorem mem {a : Clr s} {z : K} (hz : z ≠ 0) : loc a z ∈ P ↔ value a ∈ P := by
  constructor
  · intro h
    have he := P.mul_mem_left (C z⁻¹) h
    rwa [loc,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at he
  · exact P.mul_mem_left _

theorem outside {a b : Clr s} {z w : K} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ¬cut P a b) : loc a z - loc b w ∉ P := by
  intro hd
  apply h
  apply propext
  change value a ∈ P ↔ value b ∈ P
  rw [← mem P (a := a) hz,← mem P (a := b) hw]
  constructor
  · intro ha
    simpa using P.sub_mem ha hd
  · intro hb
    simpa using P.add_mem hd hb

end Node

end Bicumulants

end
end CommutingLifts
