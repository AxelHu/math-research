module

public import PhaseDetection.RefinementBasic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Row witnesses for two elementary wiring operations

A family of functions on readout values need only respect a finite set
of sample vectors. Later each sample will be realized by an identity
row, imposing no quadratic defect. The zero row will be supplied by
the anchor of the first test.
-/

namespace PhaseDetection.Glue

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Vanishing on S forces vanishing on j. -/
def Forces (L : J → V →ₗ[F] F) (j : J) (S : Set J) : Prop :=
  ∀ x, (∀ i ∈ S, L i x = 0) → L j x = 0

/-- Removing k from S destroys the implication. -/
def Essential (L : J → V →ₗ[F] F) (j : J) (S : Set J) (k : J) : Prop :=
  ∃ x, L j x ≠ 0 ∧ ∀ i ∈ S, i ≠ k → L i x = 0

/-- S may be taken as a circuit through j with j removed, of size at least
two after removal. Only the two displayed deletion witnesses are needed. -/
def AddColumn (L : J → V →ₗ[F] F) (j : J) : Prop :=
  ∃ S : Set J, Forces L j S ∧ ∃ k l, k ≠ l ∧ Essential L j S k ∧ Essential L j S l

/-- An implication in which k is essential. Parallel readouts are allowed. -/
def Link (L : J → V →ₗ[F] F) (j k : J) : Prop :=
  ∃ S : Set J, Forces L j S ∧ Essential L j S k

/-- Linear-algebra hypotheses for wiring in a connected component. -/
def Wiring (L : J → V →ₗ[F] F) : Prop :=
  (∀ j, AddColumn L j) ∧ (∀ j k, j ≠ k → Link L j k)

/-- Each column has its own arbitrary, zero-preserving relabeling. The
relabeled readouts have to be realizable on each listed row. -/
def Respects (L : J → V →ₗ[F] F) (R : Finset V) (g : J → F → F) : Prop :=
  (∀ j, g j 0 = 0) ∧ ∀ x ∈ R, ∃ y, ∀ j, L j y = g j (L j x)

variable {L : J → V →ₗ[F] F} {j k : J}

theorem Respects.mono {R T : Finset V} {g : J → F → F}
    (h : Respects L T g) (sub : R ⊆ T) : Respects L R g :=
  ⟨h.1, fun x hx => h.2 x (sub hx)⟩

theorem Essential.unit {S : Set J} (h : Essential L j S k) :
    ∃ x, L j x = 1 ∧ ∀ i ∈ S, i ≠ k → L i x = 0 := by
  obtain ⟨x, hx, hz⟩ := h
  refine ⟨(L j x)⁻¹ • x, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
  · intro i hi hne
    rw [map_smul, hz i hi hne, smul_zero]

/-- Three identity rows force the addition relation at a specified pair
of field elements. No assumption on the other values of g is made. -/
theorem AddColumn.add_rows (h : AddColumn L j) (a b : F) :
    ∃ R : Finset V, R.card ≤ 3 ∧
      ∀ g, Respects L R g → g j (a + b) = g j a + g j b := by
  classical
  obtain ⟨S, force, k, l, hkl, hk, hl⟩ := h
  obtain ⟨x, hx, hx0⟩ := hk.unit
  obtain ⟨y, hy, hy0⟩ := hl.unit
  let u := a • x
  let v := b • y
  refine ⟨{u, v, u+v}, ?_, ?_⟩
  · have h₁ := Finset.card_insert_le u {v, u+v}
    have h₂ := Finset.card_insert_le v {u+v}
    rw [Finset.card_singleton] at h₂
    omega
  intro g hg
  obtain ⟨U, hu⟩ := hg.2 u (by simp)
  obtain ⟨V', hv⟩ := hg.2 v (by simp)
  obtain ⟨W, hw⟩ := hg.2 (u+v) (by simp)
  have hzero : L j (W - (U + V')) = 0 := by
    apply force
    intro i hi
    rw [map_sub, map_add, hw, hu, hv, map_add]
    by_cases hik : i = k
    · have hz : L i v = 0 := by
        rw [show v = b • y from rfl, map_smul, hy0 i hi (hik ▸ hkl), smul_zero]
      rw [hz, hg.1, add_zero, add_zero, sub_self]
    · have hz : L i u = 0 := by
        rw [show u = a • x from rfl, map_smul, hx0 i hi hik, smul_zero]
      rw [hz, hg.1, zero_add, zero_add, sub_self]
  have huj : L j u = a := by simp [u, hx]
  have hvj : L j v = b := by simp [v, hy]
  rw [map_sub, map_add, sub_eq_zero, hw, hu, hv, map_add, huj, hvj] at hzero
  exact hzero

/-- A single row transfers an arbitrary value from j to k. The gain is
chosen before the value, and is nonzero. -/
theorem Link.transfer (h : Link L j k) :
    ∃ r : F, r ≠ 0 ∧ ∀ a : F, ∃ x : V, ∀ g, Respects L {x} g →
      g k (r * a) = r * g j a := by
  obtain ⟨S, force, hk⟩ := h
  obtain ⟨x, hx, hx0⟩ := hk.unit
  have ne : L k x ≠ 0 := by
    intro hkx
    have hzero := force x (by
      intro i hi
      by_cases he : i = k
      · rw [he, hkx]
      · exact hx0 i hi he)
    exact one_ne_zero (hx.symm.trans hzero)
  refine ⟨L k x, ne, fun a => ⟨a • x, ?_⟩⟩
  intro g hg
  obtain ⟨w, hw⟩ := hg.2 (a • x) (Finset.mem_singleton_self _)
  have hz : L j (L k x • w - L k w • x) = 0 := by
    apply force
    intro i hi
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hik : i = k
    · rw [hik, mul_comm, sub_self]
    · rw [hw i, map_smul, hx0 i hi hik, smul_zero, hg.1, mul_zero, mul_zero, sub_self]
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, mul_one,
    sub_eq_zero, hw j, hw k, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hx, mul_one, mul_comm a] at hz
  exact hz.symm

end PhaseDetection.Glue
