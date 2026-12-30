module

public import FourGame.Diagonal
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

abbrev I := Fin 4

section Products

variable {S : Type*} [Group S] {f g h : I → S}

def joint (f : I → S) := f 0 * f 1 * f 2 * f 3

def Apart (f g : I → S) : Prop :=
  ∀ i j, i ≠ j → Commute (f i) (g j)

lemma Apart.symm (hf : Apart f g) : Apart g f :=
  fun i j h => (hf j i h.symm).symm

lemma Apart.mul_left (hf : Apart f h) (hg : Apart g h) : Apart (f*g) h :=
  fun i j hij => (hf i j hij).mul_left (hg i j hij)

lemma Apart.mul_right (hg : Apart f g) (hh : Apart f h) : Apart f (g*h) :=
  fun i j hij => (hg i j hij).mul_right (hh i j hij)

lemma Apart.inv_left (hf : Apart f g) : Apart f⁻¹ g :=
  fun i j h => (hf i j h).inv_left

lemma Apart.inv_right (hf : Apart f g) : Apart f g⁻¹ :=
  fun i j h => (hf i j h).inv_right

lemma joint_one : joint (1 : I → S) = 1 := by simp [joint]

lemma joint_commute {a : S} (ha : ∀ i, Commute a (f i)) : Commute a (joint f) :=
  (((ha 0).mul_right (ha 1)).mul_right (ha 2)).mul_right (ha 3)

lemma joint_mul (hfg : Apart f g) : joint (f*g) = joint f * joint g := by
  have h₃ : Commute (f 3) (g 0 * g 1 * g 2) :=
    ((hfg 3 0 (by decide)).mul_right (hfg 3 1 (by decide))).mul_right (hfg 3 2 (by decide))
  have h₂ : Commute (f 2) (g 0 * g 1) :=
    (hfg 2 0 (by decide)).mul_right (hfg 2 1 (by decide))
  simp only [joint, Pi.mul_apply]
  rw [h₃.mul_mul_mul_comm, h₂.mul_mul_mul_comm,
    (hfg 1 0 (by decide)).mul_mul_mul_comm]

lemma joint_inv (hf : Apart f f) : joint f⁻¹ = (joint f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← joint_mul hf.inv_left, inv_mul_cancel, joint_one]

lemma joint_single (i : I) (h : ∀ j, j ≠ i → f j = 1) : joint f = f i := by
  fin_cases i
  · simp [joint, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  · simp [joint, h 0 (by decide), h 2 (by decide), h 3 (by decide)]
  · simp [joint, h 0 (by decide), h 1 (by decide), h 3 (by decide)]
  · simp [joint, h 0 (by decide), h 1 (by decide), h 2 (by decide)]

def defect (f g h : S) := f * g * h⁻¹

def bracket (a b : S) := a * b * a⁻¹ * b⁻¹

lemma bracket_eq_one {a b : S} : bracket a b = 1 ↔ Commute a b := by
  change a * b * a⁻¹ * b⁻¹ = 1 ↔ a * b = b * a
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

lemma bracket_joint (hf : Apart f f) (hg : Apart g g) (h : Apart f g) :
    bracket (joint f) (joint g) = joint (fun i => bracket (f i) (g i)) := by
  unfold bracket
  rw [← joint_inv hf, ← joint_inv hg, ← joint_mul h,
    ← joint_mul ((hf.mul_left h.symm).inv_right),
    ← joint_mul ((h.mul_left hg).mul_left h.inv_left).inv_right]
  rfl

end Products

end FourReverse
