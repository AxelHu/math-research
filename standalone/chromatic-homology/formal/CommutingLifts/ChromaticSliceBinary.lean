module
public import CommutingLifts.ChromaticSliceMiddle
public import Mathlib.Data.Fintype.Powerset

/-!
# Assembling binary coordinates in an integral cokernel
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticSlice

open Finset
open scoped Classical

variable {W C : Type*} [Fintype W] [AddCommGroup C]

/-- Extend a list of two-torsion elements from a binary coordinate basis. -/
def binaryMap (v : W → C) (h : ∀ a, v a + v a = 0) : (W → ZMod 2) →ₗ[ℤ] C :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun f ↦ ∑ a, (f a).val • v a
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Pi.add_apply, ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← add_smul, ZMod.val_add]
      exact parity_smul (h a) (by omega)
  }

theorem binaryMap_one (v : W → C) (h : ∀ a, v a + v a = 0) (a : W) :
    binaryMap v h (Pi.single a 1) = v a := by
  change (∑ i, (Pi.single (M := fun _ ↦ ZMod 2) a 1 i).val • v i) = v a
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · simp [show (1 : ZMod 2).val = 1 by decide]
  · intro b _ hb
    simp [hb]

theorem binaryMap_section (v : W → C) (h : ∀ a, v a + v a = 0)
    (d : C →ₗ[ℤ] (W → ZMod 2)) (hd : ∀ a, d (v a) = Pi.single a 1)
    (f : W → ZMod 2) : d (binaryMap v h f) = f := by
  change d (∑ a, (f a).val • v a) = f
  ext i
  rw [map_sum]
  rw [Finset.sum_apply i univ (fun x ↦ d ((f x).val • v x)),
    sum_eq_single_of_mem i (mem_univ i)]
  · rw [map_nsmul, hd, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val]
  · intro j _ hj
    rw [map_nsmul, hd, Pi.smul_apply, Pi.single_apply, ite_eq_right (Ne.symm hj), smul_zero]

def binaryEquiv (v : W → C) (h : ∀ a, v a + v a = 0)
    (d : C →ₗ[ℤ] (W → ZMod 2)) (hd : ∀ a, d (v a) = Pi.single a 1)
    (hgen : ∀ f : C →ₗ[ℤ] C, (∀ a, f (v a) = 0) → f = 0) :
    C ≃+ (W → ZMod 2) where
  toFun := d
  invFun := binaryMap v h
  left_inv := by
    have he : (binaryMap v h).comp d - LinearMap.id = 0 := by
      apply hgen
      intro a
      simp [hd, binaryMap_one]
    intro x
    exact LinearMap.congr_fun (sub_eq_zero.mp he) x
  right_inv := binaryMap_section v h d hd
  map_add' := map_add d

variable {V P : Type*} [Fintype V] [LinearOrder V] [AddCommGroup P]
variable {N r : ℕ} {u : V → V → (V → ℕ) → P}
variable {G : Graph V}

/-- In all degrees under consideration, the next cochain group is zero. -/
abbrev Coker (G : Graph V) (N r : ℕ) :=
  (Target G N r →₀ ℤ) ⧸ (first G N r).range

theorem Descends.ker {f : Test G N r P} (hf : Descends f) :
    (first G N r).range ≤ f.ker := by
  rintro x ⟨c, rfl⟩
  exact hf c

def Descends.onCoker {f : Test G N r P} (hf : Descends f) :
    Coker G N r →ₗ[ℤ] P := (first G N r).range.liftQ f hf.ker

theorem Descends.onCoker_cls {f : Test G N r P} (hf : Descends f) (i j : V) (a : V → ℕ) :
    hf.onCoker (cls G N r i j a) = readPair f i j a := by
  rw [cls, Submodule.mkQ_apply, onCoker, Submodule.liftQ_apply, readPair]

theorem coker_ext_zero (f : Coker G N r →ₗ[ℤ] P)
    (he : ∀ a : Target G N r, f (cls G N r a.i a.j a.b) = 0) : f = 0 := by
  have h0 := test_zero (f := f.comp (first G N r).range.mkQ) he
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y,rfl⟩ := (first G N r).range.mkQ_surjective x
  exact LinearMap.congr_fun h0 y

theorem post_relations (f : Coker G N r →ₗ[ℤ] P) :
    Relations N r (fun i j a ↦ f (cls G N r i j a)) := by
  apply (descends_iff (f.comp (first G N r).range.mkQ)).mp
  intro c
  rw [LinearMap.comp_apply, descends_mkQ G N r c, map_zero]

end ChromaticSlice

end
end CommutingLifts
