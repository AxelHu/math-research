module

public import PriceRecordArity.Action

/-! Original duplicated states, without whole-word registers. Inverting
one block of sites forces the product support of the other to be inside
the output code. A code detected after deleting any one position has
no nontrivial Cartesian subsets. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

variable {J A B C D : Type*} [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {r : A → J → C} {s : B → J → D} {f : A → UnitAddCircle} {g : B → UnitAddCircle}
  {M N : J → Gate C D}

def Erasure (s : B → J → D) : Prop :=
  ∀ j y z, (∀ i, i ≠ j → s y i = s z i) → y = z

/-- Unscaled coefficient matrix, grouped by first and second copies. -/
def diagonal (r : A → J → C) (f : A → UnitAddCircle) : Matrix (J → C) (J → C) ℂ :=
  Matrix.of (fun p q => ∑ x, if r x = p ∧ r x = q then wave (f x) else 0)

def Plain (r : A → J → C) (s : B → J → D)
    (f : A → UnitAddCircle) (g : B → UnitAddCircle) (M N : J → Gate C D) : Prop :=
  (tensor M).M * diagonal r f * (tensor N).Mᵀ = diagonal s g

omit [DecidableEq J] [Fintype C] in
theorem diagonal_at (hr : Function.Injective r) (f : A → UnitAddCircle)
    (x : A) (q : J → C) :
    diagonal r f (r x) q = if r x = q then wave (f x) else 0 := by
  rw [diagonal,Matrix.of_apply,sum_eq_single_of_mem x (mem_univ _)]
  · simp
  · intro y _ hy
    exact ite_eq_right fun h => hy (hr h.1)

omit [DecidableEq J] [Fintype C] in
theorem diagonal_symm (r : A → J → C) (f : A → UnitAddCircle) :
    (diagonal r f)ᵀ = diagonal r f := by
  apply Matrix.ext
  intro p q
  simp only [Matrix.transpose_apply,diagonal,Matrix.of_apply]
  exact sum_congr rfl fun x _ => by simp only [and_comm]

theorem Plain.swap (h : Plain r s f g M N) : Plain r s f g N M := by
  unfold Plain at *
  have he := congrArg Matrix.transpose h
  rwa [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    diagonal_symm,diagonal_symm,← Matrix.mul_assoc] at he

theorem undo (U : Gate A B) (X : Matrix A A ℂ) (Y : Matrix B A ℂ) (Z : Matrix B B ℂ)
    (h : U.M * X * Yᵀ = Z) : X * Yᵀ = U.Mᴴ * Z := by
  rw [← h,← Matrix.mul_assoc,← Matrix.mul_assoc,U.col,Matrix.one_mul]

theorem Plain.in_code (h : Plain r s f g M N) (hr : Function.Injective r)
    (x : A) (q : J → D) (hq : ∀ j, (N j).M (q j) (r x j) ≠ 0) : ∃ y, s y = q := by
  by_contra! hn
  have hz (p) : diagonal s g p q = 0 :=
    sum_eq_zero fun y _ => ite_eq_right fun he => hn y he.2
  have he := undo (tensor M) (diagonal r f) (tensor N).M (diagonal s g) h
  have hv := congrArg (fun T : Matrix (J → C) (J → D) ℂ => T (r x) q) he
  simp only [Matrix.mul_apply,Matrix.transpose_apply,hz,mul_zero,sum_const_zero,
    diagonal_at hr] at hv
  rw [sum_eq_single_of_mem (r x) (mem_univ _),ite_eq_left rfl] at hv
  · exact mul_ne_zero (wave_ne_zero _) ((tensor_ne ..).mpr hq) hv
  · intro a _ ha
    rw [ite_eq_right (Ne.symm ha),zero_mul]

theorem Plain.frozen (h : Plain r s f g M N) (hr : Function.Injective r)
    (hs : Erasure s) (x : A) (j : J) (a b : D)
    (ha : (N j).M a (r x j) ≠ 0) (hb : (N j).M b (r x j) ≠ 0) : a = b := by
  obtain ⟨p,hp⟩ := (tensor N).support.forward (r x)
  have pick (d : D) (hd : (N j).M d (r x j) ≠ 0) :
      ∃ y, s y = Function.update p j d := by
    apply h.in_code hr x
    intro i
    by_cases hi : i = j
    · subst i
      rwa [Function.update_self]
    rw [Function.update_of_ne hi]
    exact (tensor_ne ..).mp hp i
  obtain ⟨y,hy⟩ := pick a ha
  obtain ⟨z,hz⟩ := pick b hb
  have he : y = z := hs j y z fun i hi => by
    rw [hy,hz,Function.update_of_ne hi,Function.update_of_ne hi]
  have he' := congrFun (hy.symm.trans (he ▸ hz)) j
  simpa only [Function.update_self] using he'

end PhasePrices.RecordArity
