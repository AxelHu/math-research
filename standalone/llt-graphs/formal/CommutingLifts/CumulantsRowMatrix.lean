module
public import CommutingLifts.CumulantsTop

/-!
# Normalized restriction from the separate diagram variables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace RowMatrix

open Matrix Restrictions Coordinate
variable {S K I : Type*} [CommRing S] [IsDomain S] [DecompositionMonoid S]
  [LinearOrder I] [Fintype I] {s : ℕ}

omit [IsDomain S] [DecompositionMonoid S] in
theorem leading (A B : Matrix I I S) (h : A.IsLowerTriangular)
    (i j : I) (hb : ∀ k, k < i → B k j = 0) :
    (A * B) i j = A i i * B i j := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro k _ hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [hb _ hl, mul_zero]
    · rw [h hl, zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

omit [DecompositionMonoid S] in
theorem comparison {A B U : Matrix I I S} (ha : A.IsLowerTriangular)
    (hb : B.IsLowerTriangular) (hdiag : ∀ i, A i i ≠ 0) {p : S} (hp : p ≠ 0)
    (he : B = p • (A * U)) :
    U.IsLowerTriangular ∧ ∀ i, B i i = p * (A i i * U i i) := by
  have hz (i : I) : ∀ j, i < j → U i j = 0 := by
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      intro j hij
      have h₀ : B i j = 0 := hb hij
      rw [he, Matrix.smul_apply, smul_eq_mul,
        leading A U ha i j (fun k hk => ih k hk j (hk.trans hij))] at h₀
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hp)).resolve_left (hdiag i)
  refine ⟨fun i j hij => hz i j hij, ?_⟩
  intro i
  rw [he, Matrix.smul_apply, smul_eq_mul, leading A U ha i i (fun k hk => hz k i hk)]

/-- Data over the ring with one variable per diagram, before identification
by color. Columns are the lifted basis restricted to the good rows. -/
structure Display (S : Type*) [CommRing S] (s : ℕ) (I : Type*) [LinearOrder I] [Fintype I] where
  L : Part s → Matrix I I S
  P : Part s → Part s → S
  lower : ∀ b, (L b).IsLowerTriangular
  nonzero : ∀ b i, L b i i ≠ 0
  inc : ∀ b a, a ≤ b → ∃ U, L b = L a * U
  unit : ∀ a, P a a = 1
  nonvanish : ∀ b a, a ≤ b → P b a ≠ 0
  cocycle : ∀ b a c, a ≤ b → c ≤ a → P b c = P b a * P a c
  content : ∀ b a, a ≤ b → ∀ i j, P b a ∣ L b i j
  relprime : ∀ b a, a ≤ b → IsRelPrime (P b a) (L a).det

namespace Display

variable (D : Display S s I)

omit [IsDomain S] in
theorem exists_matrix (b a : Part s) (h : a ≤ b) :
    ∃ T, D.L b = D.P b a • (D.L a * T) := by
  obtain ⟨U, hU⟩ := D.inc b a h
  have hval := D.content b a h
  rw [hU] at hval
  obtain ⟨T, hT⟩ := Division.transition _ U _ (D.relprime b a h) hval
  exact ⟨T, by rw [hU, hT, Matrix.mul_smul]⟩

def step (b a : Part s) (h : a ≤ b) : Matrix I I S := (D.exists_matrix b a h).choose


omit [IsDomain S] in
theorem spec (b a : Part s) (h : a ≤ b) :
    D.L b = D.P b a • (D.L a * D.step b a h) :=
  (D.exists_matrix b a h).choose_spec

theorem unique (b a : Part s) (h : a ≤ b) (U : Matrix I I S)
    (hU : D.L b = D.P b a • (D.L a * U)) : U = D.step b a h := by
  have he := hU.symm.trans (D.spec b a h)
  have he' : D.L a * U = D.L a * D.step b a h := by
    ext i j
    exact mul_left_cancel₀ (D.nonvanish b a h) (congrFun (congrFun he i) j)
  have hn : (D.L a).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ (D.lower a)]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => D.nonzero a i)
  apply Matrix.ext_of_mulVec_single
  intro i
  apply Matrix.mulVec_injective_of_det_ne_zero hn
  rw [mulVec_mulVec, mulVec_mulVec, he']

theorem identity (a : Part s) : D.step a a le_rfl = 1 :=
  (D.unique a a le_rfl _ (by rw [D.unit, one_smul, Matrix.mul_one])).symm

theorem composition (b a c : Part s) (h : a ≤ b) (g : c ≤ a) :
    D.step a c g * D.step b a h = D.step b c (g.trans h) := by
  apply D.unique
  rw [D.spec b a h, D.spec a c g, Matrix.smul_mul, Matrix.mul_assoc,
    smul_smul, D.cocycle b a c h g]

theorem triangular (b a : Part s) (h : a ≤ b) : (D.step b a h).IsLowerTriangular :=
  (comparison (D.lower a) (D.lower b) (D.nonzero a) (D.nonvanish b a h)
    (D.spec b a h)).1

theorem diagonal (b a : Part s) (h : a ≤ b) (i : I) (u : S)
    (hu : D.L b i i = D.P b a * (D.L a i i * u)) : D.step b a h i i = u := by
  have he := (comparison (D.lower a) (D.lower b) (D.nonzero a)
    (D.nonvanish b a h) (D.spec b a h)).2 i
  exact mul_left_cancel₀ (D.nonzero a i)
    (mul_left_cancel₀ (D.nonvanish b a h) (he.symm.trans hu))


variable [CommRing K] (φ : S →+* Pol K s)

/-- A ratio is supplied only for the diagonal entries over S. After
applying φ it must factor along the color pairs broken by the restriction.
No assumption is made on the determinant of φ(L). -/
def Ratios : Prop :=
  ∀ b a, a ≤ b → ∀ i, ∃ u, D.L b i i = D.P b a * (D.L a i i * u) ∧
    Factored color (Split b a) (φ u)

def specialize (h : D.Ratios φ) : System K s I where
  T b a g := φ.mapMatrix (D.step b a g)
  unit a := by rw [D.identity, map_one]
  comp b a c g j := by rw [← map_mul, D.composition]
  lower b a g := by
    intro i j hj
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, D.triangular b a g hj, map_zero]
  diag b a g i := by
    obtain ⟨u, hu, hf⟩ := h b a g i
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, D.diagonal b a g i u hu]
    exact hf

variable [IsDomain K]

/-- This is the map from a table on good rows, with separate parameters
and unequal shifts, to the exactness theorem over color variables. -/
theorem exact (h : D.Ratios φ) (i : ℕ) (hi : i ≠ s)
    (v : (D.specialize φ h).diagram.Vec (i+1))
    (hv : (D.specialize φ h).diagram.boundary (i+1) v = 0) :
    ∃ u, v = (D.specialize φ h).diagram.boundary i u :=
  (D.specialize φ h).outside_top _ hi v hv


end Display
end RowMatrix

end Cumulants

end
end CommutingLifts
