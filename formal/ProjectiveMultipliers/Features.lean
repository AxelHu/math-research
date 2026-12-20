import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A test space of bidegrees (4,0) and (2,2) in four entries
and four additional coordinates, which may be the conjugate entries. -/

noncomputable section

namespace ProjectiveMultipliers

open scoped Pointwise

abbrev Entry := Fin 2 × Fin 2

variable {G : Type*}

/-- A homogeneous monomial, indexed by a multiset of entries. -/
def monomial (X : Entry → G → ℂ) {n : ℕ} (a : Sym Entry n) : G → ℂ :=
  ((a : Multiset Entry).map X).prod

def forms (X : Entry → G → ℂ) (n : ℕ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range (monomial X (n := n)))

theorem entry_mem (X : Entry → G → ℂ) (i : Entry) : X i ∈ forms X 1 := by
  apply Submodule.subset_span
  refine ⟨Sym.mk {i} (by simp), ?_⟩
  simp [monomial]

theorem forms_mul (X : Entry → G → ℂ) (n m : ℕ) :
    forms X n * forms X m ≤ forms X (n+m) := by
  unfold forms
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  intro u hu
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Set.mem_mul.mp hu
  refine ⟨Sym.mk ((a : Multiset Entry) + (b : Multiset Entry)) (by simp), ?_⟩
  simp [monomial, Multiset.map_add, Multiset.prod_add]

theorem mul_forms {X : Entry → G → ℂ} {n m : ℕ} {f g : G → ℂ}
    (hf : f ∈ forms X n) (hg : g ∈ forms X m) : f * g ∈ forms X (n+m) :=
  forms_mul X n m (Submodule.mul_mem_mul hf hg)

abbrev Feature := Sym Entry 4 ⊕ (Sym Entry 2 × Sym Entry 2)

def features (X Y : Entry → G → ℂ) : Feature → G → ℂ
  | .inl a => monomial X a
  | .inr (a,b) => monomial X a * monomial Y b

/-- The ambient space doesn't depend on the pair of matrices being tested. -/
def testSpace (X Y : Entry → G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range (features X Y))

instance finite_testSpace (X Y : Entry → G → ℂ) :
    FiniteDimensional ℂ (testSpace X Y) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem testSpace_bound (X Y : Entry → G → ℂ) :
    Module.finrank ℂ (testSpace X Y) ≤ 135 := by
  classical
  have h := finrank_span_le_card (R := ℂ) (Set.range (features X Y))
  rw [Set.toFinset_card] at h
  refine h.trans ((Fintype.card_range_le _).trans ?_)
  simp only [Feature, Fintype.card_sum, Fintype.card_prod, Sym.card_sym_eq_choose,
    Entry, Fintype.card_fin]
  decide

theorem pure_le (X Y : Entry → G → ℂ) : forms X 4 ≤ testSpace X Y := by
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨Sum.inl a, rfl⟩

theorem mixed_le (X Y : Entry → G → ℂ) : forms X 2 * forms Y 2 ≤ testSpace X Y := by
  unfold forms
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  intro u hu
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Set.mem_mul.mp hu
  exact ⟨Sum.inr (a,b), rfl⟩

/-- A quadratic difference times two linear factors is in the fixed space. -/
theorem test_mem {X Y : Entry → G → ℂ} {t u v w : G → ℂ}
    (ht : t ∈ forms X 1) (hu : u ∈ forms Y 1)
    (hv : v ∈ forms X 1) (hw : w ∈ forms X 1) :
    (t*t-u*u) * (v*w) ∈ testSpace X Y := by
  rw [sub_mul, mul_comm (u*u)]
  have h₁ := mul_forms ht ht
  have h₂ := mul_forms hu hu
  have h₃ := mul_forms hv hw
  have h₄ := mul_forms h₁ h₃
  have h₅ := Submodule.mul_mem_mul h₃ h₂
  exact (testSpace X Y).sub_mem (pure_le X Y h₄) (mixed_le X Y h₅)

end ProjectiveMultipliers
