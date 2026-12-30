module
public import CommutingLifts.EndpointFusionRestriction

/-!
# Truncated polynomial modules and the last-power exact sequence
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace LastPower

variable (K : Type*) [Field K] (u : ℕ)

abbrev Jets (K : Type*) (u : ℕ) := Fin u → K

def project : Jets K (u+1) →ₗ[K] Jets K u where
  toFun f i := f i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extend : Jets K u →ₗ[K] Jets K (u+1) where
  toFun f i := if h : i.val < u then f ⟨i.val, h⟩ else 0
  map_add' f g := by ext i; by_cases h : i.val < u <;> simp [h]
  map_smul' a f := by ext i; by_cases h : i.val < u <;> simp [h]

def last : Jets K (u+1) := fun i => if i.val = u then 1 else 0

def topCoeff : Module.Dual K (Jets K (u+1)) :=
  LinearMap.proj (Fin.last u)

/-- Multiplication by 1 - zT on K[T]/T^u. -/
def pencil (z : K) : Jets K u →ₗ[K] Jets K u where
  toFun f i := f i - z * (if i.val = 0 then 0 else f ⟨i.val-1, by omega⟩)
  map_add' f g := by
    ext i
    by_cases h : i.val = 0 <;> simp [h]
    ring
  map_smul' a f := by
    ext i
    by_cases h : i.val = 0 <;> simp [h]
    ring

theorem retract : (project K u).comp (extend K u) = .id := by
  ext f i
  simp [project, extend, i.isLt]

theorem project_last : project K u (last K u) = 0 := by
  ext i
  simp [project, last, ne_of_lt i.isLt]

theorem coeff_last : topCoeff K u (last K u) = 1 := by
  simp [topCoeff, last]

theorem recover (x : Jets K (u+1)) :
    x = extend K u (project K u x) + topCoeff K u x • last K u := by
  ext i
  by_cases h : i.val < u
  · simp [extend, project, last, h, ne_of_lt h]
  · have he : i = Fin.last u := Fin.ext (by simp; omega)
    subst i
    simp [extend, last, topCoeff]

def insertPower (j : ℕ) :=
  Insert.push j (extend K u) (last K u)

theorem injective (j : ℕ) : Function.Injective (insertPower K u j) :=
  Insert.injective j (project K u) _ _ (topCoeff K u)
    (retract K u) (project_last K u) (coeff_last K u)

theorem exact (j : ℕ) :
    LinearMap.range (insertPower K u j) =
      LinearMap.ker (exteriorPower.map (j+1) (project K u)) := by
  apply Insert.exact j (project K u) _ _ (topCoeff K u)
    (retract K u) (project_last K u) (coeff_last K u)
  simp [Jets]

theorem selector (j : ℕ) (z : K) (x : ⋀[K]^j (Jets K u)) :
    exteriorPower.map (j+1) (pencil K (u+1) z) (insertPower K u j x) =
      insertPower K u j (exteriorPower.map j (pencil K u z) x) := by
  apply Insert.intertwines
  · ext i
    have hn : i.val-1 ≠ u ∨ i.val = 0 := by omega
    rcases hn with h | h
    · simp [pencil, last, h]
    · have he : i = 0 := Fin.ext h
      subst i
      by_cases hu : 0 = u <;> simp [pencil, last, hu]
  · intro f
    have hp : project K u (pencil K (u+1) z (extend K u f)) = pencil K u z f := by
      ext i
      have h : i.val - 1 < u := by omega
      simp only [project, pencil, extend, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.val_castSucc, dite_eq_left i.isLt, dite_eq_left h]
    refine ⟨topCoeff K u (pencil K (u+1) z (extend K u f)), ?_⟩
    simpa only [hp] using recover K u (pencil K (u+1) z (extend K u f))

end LastPower

end EndpointFusion

end
end CommutingLifts
