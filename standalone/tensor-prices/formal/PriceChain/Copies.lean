module
public import PriceChain.Regular

@[expose] public section

/-!
# Repetition and scalar multiplication

A power is represented by an orthogonal family of independent
copies indexed by an arbitrary finite type.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {A : Series K E} {P : End K E} {n : ℕ}

def copies (I : Type*) [Fintype I] (A : Series K E) : Series K (I → E) :=
  fun j => LinearMap.mk₂ K (fun x y : I → E => ∑ i, A j (x i) (y i))
    (fun _ _ _ => by simp [sum_add_distrib])
    (fun _ _ _ => by simp [mul_sum])
    (fun _ _ _ => by simp [sum_add_distrib])
    (fun _ _ _ => by simp [mul_sum])

lemma copies_apply {I : Type*} [Fintype I] (A : Series K E) (j : ℕ) (x y : I → E) :
    copies I A j x y = ∑ i, A j (x i) (y i) := rfl

def copiesOp (I : Type*) (P : End K E) : End K (I → E) :=
  LinearMap.pi (fun i => P.comp (LinearMap.proj i))

lemma copiesOp_apply {I : Type*} (P : End K E) (x : I → E) (i : I) :
    copiesOp I P x i = P (x i) := rfl

theorem Regular.copies (h : Regular A P n) (I : Type*) [Fintype I] :
    Regular (Chain.copies I A) (copiesOp I P) n where
  symm := ⟨fun x y => sum_congr rfl fun i _ => h.symm.eq (x i) (y i)⟩
  sep x hx := by
    classical
    funext i
    apply h.sep
    intro y
    have he := hx (Pi.single i y)
    rw [copies_apply,sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same] at he
    · exact he
    intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  left j x y := sum_congr rfl (fun i _ => h.left j (x i) (y i))
  right j x y := sum_congr rfl (fun i _ => h.right j (x i) (y i))
  stop j hj := LinearMap.ext fun _ => LinearMap.ext fun _ =>
    sum_eq_zero (fun _ _ => by rw [h.stop j hj]; rfl)

theorem Regular.scale (h : Regular A P n) {ν : K} (hn : ν ≠ 0) :
    Regular (ν • A) P n where
  symm := ⟨fun x y => congrArg (ν * ·) (h.symm.eq x y)⟩
  sep x hx := h.sep x fun y => (mul_eq_zero.mp (show ν * A 0 x y = 0 from hx y)).resolve_left hn
  left j x y := congrArg (ν * ·) (h.left j x y)
  right j x y := congrArg (ν * ·) (h.right j x y)
  stop j hj := by rw [Pi.smul_apply,h.stop j hj,smul_zero]

lemma copies_scale (I : Type*) [Fintype I] (ν : K) (A : Series K E) :
    copies I (ν • A) = ν • copies I A := by
  funext j
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  change ∑ i, ν * A j (x i) (y i) = ν * ∑ i, A j (x i) (y i)
  rw [mul_sum]

lemma base_top (hn : 0 < n) (x y : Vec K n) : base K n (n-1) x y =
    x ⟨n-1,by omega⟩ * y ⟨n-1,by omega⟩ := by
  let r : Fin n := ⟨n-1,by omega⟩
  have hr : r.val = n-1 := rfl
  simp only [base,LinearMap.mk₂_apply]
  rw [sum_eq_single_of_mem r (mem_univ _),sum_eq_single_of_mem r (mem_univ _),
    ite_eq_left (by omega)]
  · intro j _ hj
    exact ite_eq_right (fun h => hj (Fin.ext (by omega)))
  intro i _ hi
  exact sum_eq_zero fun j _ => ite_eq_right (fun h => hi (Fin.ext (by omega)))

def finalCoordinate (K : Type*) [Field K] (hn : 0 < n) : Vec K n →ₗ[K] K :=
  LinearMap.proj (⟨n-1,by omega⟩ : Fin n)

def dot (K I : Type*) [Field K] [Fintype I] : Form K (I → K) :=
  LinearMap.mk₂ K (fun x y : I → K => ∑ i, x i * y i)
    (fun _ _ _ => by simp [add_mul,sum_add_distrib])
    (fun _ _ _ => by simp [mul_sum,mul_assoc])
    (fun _ _ _ => by simp [mul_add,sum_add_distrib])
    (fun _ _ _ => by simp [mul_sum,mul_left_comm])

lemma dot_nondegenerate (K I : Type*) [Field K] [Fintype I] :
    (dot K I).Nondegenerate := by
  classical
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  funext i
  have h := hx (Pi.single i 1)
  simp only [dot,LinearMap.mk₂_apply] at h
  rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same,mul_one] at h
  · exact h
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,mul_zero]

end
end PhasePrices.Chain
