module
public import CommutingLifts.DoublePassRuns

/-!
# Shifts and truncations of vector-valued series
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TiedBlocks

open scoped Classical

open Module LinearMap
open DoublePass

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- Multiplication by the series parameter. -/
def v : End K (ℕ → V) where
  toFun f i := Nat.casesOn (motive := fun _ => V) i 0 f
  map_add' _ _ := by ext n; cases n <;> simp
  map_smul' _ _ := by ext n; cases n <;> simp

def skip (j : ℕ) : End K (ℕ → V) where
  toFun f i := f (i+j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def front (j : ℕ) : (ℕ → V) →ₗ[K] (Fin j → V) where
  toFun f i := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lift (f : V →ₗ[K] W) : (ℕ → V) →ₗ[K] (ℕ → W) where
  toFun g i := f (g i)
  map_add' _ _ := by ext i; exact map_add f _ _
  map_smul' _ _ := by ext i; exact map_smul f _ _

def headOnly : V →ₗ[K] (ℕ → V) where
  toFun x i := if i = 0 then x else 0
  map_add' _ _ := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' _ _ := by ext i; by_cases hi : i = 0 <;> simp [hi]

@[simp] theorem v_zero (f : ℕ → V) : v (K := K) f 0 = 0 := rfl
@[simp] theorem v_succ (f : ℕ → V) (i : ℕ) : v (K := K) f (i+1) = f i := rfl
@[simp] theorem headOnly_zero (x : V) : headOnly (K := K) x 0 = x := rfl
@[simp] theorem headOnly_succ (x : V) (i : ℕ) : headOnly (K := K) x (i+1) = 0 := rfl

@[simp] theorem skip_apply (j : ℕ) (f : ℕ → V) (i : ℕ) :
    skip (K := K) j f i = f (i+j) := rfl

@[simp] theorem lift_apply (f : V →ₗ[K] W) (a : ℕ → V) (j : ℕ) :
    lift f a j = f (a j) := rfl

@[simp] theorem skip_zero (f : ℕ → V) : skip (K := K) 0 f = f := rfl

@[simp] theorem skip_head (i : ℕ) (f : ℕ → V) :
    skip (K := K) i f 0 = f i := by simp

theorem skip_skip (i j : ℕ) (f : ℕ → V) :
    skip (K := K) i (skip (K := K) j f) = skip (K := K) (i+j) f := by
  ext
  simp [add_assoc]

theorem lift_v (f : V →ₗ[K] W) (a : ℕ → V) : lift f (v (K := K) a) = v (K := K) (lift f a) := by
  ext i
  cases i <;> simp

theorem lift_pow (f : V →ₗ[K] W) (j : ℕ) (a : ℕ → V) :
    lift f ((v (K := K)^j) a) = (v (K := K)^j) (lift f a) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ' (v (K := K) (V := W)), mul_apply_eq_comp,
      mul_apply_eq_comp, lift_v, ih]

theorem skip_shift (j : ℕ) (f : ℕ → V) :
    skip (K := K) j ((v (K := K)^j) f) = f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    ext i
    simpa [← add_assoc] using congrFun ih i

theorem v_low (j : ℕ) (f : ℕ → V) {i : ℕ} (h : i < j) :
    (v (K := K)^j) f i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases i with
    | zero => rfl
    | succ i => exact ih (i := i) (by omega)

theorem front_zero {j : ℕ} {f : ℕ → V} :
    front (K := K) j f = 0 ↔ ∀ i < j, f i = 0 :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext (fun i => h i.val i.isLt)⟩

theorem front_surj (j : ℕ) : Function.Surjective (front (K := K) (V := V) j) := by
  intro f
  refine ⟨fun i => if h : i < j then f ⟨i,h⟩ else 0, ?_⟩
  ext i
  simp [front, i.isLt]

@[simp] theorem front_shift (j : ℕ) (f : ℕ → V) :
    front (K := K) j ((v (K := K)^j) f) = 0 :=
  front_zero.mpr (fun _ hi => v_low _ _ hi)

theorem shift_skip {j : ℕ} {f : ℕ → V} (h : front (K := K) j f = 0) :
    (v (K := K)^j) (skip (K := K) j f) = f := by
  ext i
  by_cases hi : i < j
  · rw [v_low _ _ hi, front_zero.mp h _ hi]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  rw [hk, add_comm j k]
  exact congrFun (skip_shift (K := K) j (skip (K := K) j f)) k

end TiedBlocks

end
end CommutingLifts
