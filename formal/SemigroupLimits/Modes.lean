import SemigroupLimits.CircleAverage

/-!
# Finite spectra without a choice of enumeration

All sums in this definition are finite. A cutoff may be a real number.
We use integer cutoffs after taking the floor.
-/

namespace SemigroupLimits

noncomputable section

open Set
open scoped ComplexConjugate

inductive Modes (S : Set ℤ) : Wave → Prop
  | zero : Modes S 0
  | mode {n : ℤ} (h : n ∈ S) (z : ℂ) : Modes S (z • (fourier n : Wave))
  | add {f g : Wave} (hf : Modes S f) (hg : Modes S g) : Modes S (f+g)

variable {S T U : Set ℤ} {f g : Wave}

theorem Modes.single {n : ℤ} (hn : n ∈ S) : Modes S (fourier n) := by
  simpa using Modes.mode hn (1:ℂ)

theorem Modes.one (h : (0:ℤ) ∈ S) : Modes S 1 := by
  rw [← char_zero]
  exact single h

theorem Modes.mono (hf : Modes S f) (h : S ⊆ T) : Modes T f := by
  induction hf with
  | zero => exact .zero
  | mode hn z => exact .mode (h hn) z
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

theorem Modes.smul (hf : Modes S f) (a : ℂ) : Modes S (a • f) := by
  induction hf with
  | zero =>
    rw [show a • (0 : Wave) = 0 by ext t; exact mul_zero a]
    exact .zero
  | mode hn z => rw [smul_smul]; exact .mode hn _
  | @add x y _ _ ih₁ ih₂ =>
    rw [show a • (x + y) = a • x + a • y by ext t; exact mul_add a (x t) (y t)]
    exact .add ih₁ ih₂

theorem Modes.mul (hf : Modes S f) (hg : Modes T g)
    (h : ∀ i ∈ S, ∀ j ∈ T, i+j ∈ U) : Modes U (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih₁ ih₂ => rw [add_mul]; exact .add ih₁ ih₂
  | @mode i hi a =>
    induction hg with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact .add ih₁ ih₂
    | @mode j hj b =>
      rw [smul_mul_assoc, mul_smul_comm, fourier_mul]
      exact (Modes.mode (h i hi j hj) b).smul a

theorem Modes.conjugate (hf : Modes S f) (h : ∀ i ∈ S, -i ∈ T) : Modes T (star f) := by
  induction hf with
  | zero => rw [star_zero]; exact .zero
  | add _ _ ih₁ ih₂ => rw [star_add]; exact .add ih₁ ih₂
  | @mode i hi a =>
    rw [star_smul, star_fourier]
    exact .mode (h i hi) _

theorem Modes.avg_eq_zero (hf : Modes S f) (h : (0:ℤ) ∉ S) : avg f = 0 := by
  induction hf with
  | zero => exact avg_zero
  | add _ _ ih₁ ih₂ => rw [avg_add, ih₁, ih₂, add_zero]
  | @mode i hi _ =>
    have hn : i ≠ 0 := by rintro rfl; exact h hi
    rw [avg_smul, avg_fourier, if_neg hn, mul_zero]

theorem Modes.nonnegative_pow (hf : Modes (Ici 0) f) (n : ℕ) : Modes (Ici 0) (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one (mem_Ici.mpr le_rfl)
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hf fun _ hi _ hj =>
      mem_Ici.mpr (add_nonneg (mem_Ici.mp hi) (mem_Ici.mp hj))

theorem Modes.mean_mul (hf : Modes (Ici 0) f) (hg : Modes (Ici 0) g) :
    avg (f*g) = avg f * avg g := by
  induction hf with
  | zero => rw [zero_mul, avg_zero, zero_mul]
  | add _ _ ih₁ ih₂ => rw [add_mul, avg_add, ih₁, ih₂, avg_add, add_mul]
  | @mode i hi a =>
    by_cases hi0 : i = 0
    · subst i
      rw [char_zero, smul_mul_assoc, one_mul, avg_smul, avg_smul, avg_one, mul_one]
    · have hp : 0 < i := lt_of_le_of_ne hi (Ne.symm hi0)
      have ht : Modes (Ioi 0) (a • (fourier i : Wave)) := .mode hp _
      have hr : Modes (Ioi 0) ((a • (fourier i : Wave)) * g) :=
        ht.mul hg fun _ hj _ hk =>
          mem_Ioi.mpr (add_pos_of_pos_of_nonneg (mem_Ioi.mp hj) (mem_Ici.mp hk))
      rw [hr.avg_eq_zero (by simp), ht.avg_eq_zero (by simp), zero_mul]

end
end SemigroupLimits
