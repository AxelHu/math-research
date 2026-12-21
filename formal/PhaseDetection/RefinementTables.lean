import PhaseDetection.RefinementBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Linear matching spaces and the defect quadratic form

A common translation leaves the phase defect unchanged, since each
readout sees the same column on the two sides up to permutation. Fixing
one input row to zero is therefore an exact choice of representatives.
-/

namespace PhaseDetection.Refinement

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A table consists of one input word and one output word per row. -/
abbrev Tables (I V : Type*) := (I → V) × (I → V)

/-- Translate all rows by the same vector. -/
def translate (w : V) (X : I → V) : I → V := fun i => w + X i

variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I} {X Y : I → V}

theorem Match.translate_rows (hm : Match L π τ X Y) (w : V) :
    Match L π τ (translate w X) (translate w Y) := by
  intro j i
  simp only [translate, map_add, (hm j i).1, (hm j i).1.symm.trans (hm j i).2,
    and_self]

theorem Match.scale_rows (hm : Match L π τ X Y) (t : K) :
    Match L π τ (t • X) (t • Y) := by
  intro j i
  simp only [Pi.smul_apply, map_smul, (hm j i).1, (hm j i).1.symm.trans (hm j i).2,
    and_self]

/-- The linear subspace defined by the two sets of matching constraints. -/
def matchingSpace (L : J → V →ₗ[K] K) (π τ : J → Equiv.Perm I) :
    Submodule K (Tables I V) where
  carrier := {z | Match L π τ z.1 z.2}
  zero_mem' := fun _ _ => ⟨rfl, rfl⟩
  add_mem' := by
    change ∀ ⦃u v : Tables I V⦄, Match L π τ u.1 u.2 → Match L π τ v.1 v.2 →
      Match L π τ (u.1 + v.1) (u.2 + v.2)
    intro u v hu hv j i
    simp only [Pi.add_apply, map_add]
    exact ⟨congrArg₂ (· + ·) (hu j i).1 (hv j i).1, congrArg₂ (· + ·) (hu j i).2 (hv j i).2⟩
  smul_mem' := by
    intro t u h
    exact Match.scale_rows h t

/-- The common-translation representative with input row i₀ equal to zero. -/
def centeredSpace (L : J → V →ₗ[K] K) (π τ : J → Equiv.Perm I) (i₀ : I) :
    Submodule K (Tables I V) :=
  matchingSpace L π τ ⊓
    LinearMap.ker ((LinearMap.proj i₀).comp (LinearMap.fst K (I → V) (I → V)))

theorem mem_centeredSpace {z : Tables I V} {i₀ : I} :
    z ∈ centeredSpace L π τ i₀ ↔ Match L π τ z.1 z.2 ∧ z.1 i₀ = 0 := Iff.rfl

/-- On centered tables a single entry is a within-column difference. -/
def entry (L : J → V →ₗ[K] K) (a : J × I) : Tables I V →ₗ[K] K :=
  (L a.1).comp ((LinearMap.proj a.2).comp (LinearMap.fst K (I → V) (I → V)))

theorem entry_apply (a : J × I) (z : Tables I V) : entry L a z = L a.1 (z.1 a.2) := rfl

/-- The input readouts determine the whole matched pair. -/
theorem entry_separates (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hm : Match L π τ X Y) (h0 : ∀ a : J × I, entry L a (X,Y) = 0) :
    (X,Y) = (0 : Tables I V) := by
  apply Prod.ext
  · funext i
    exact hinj _ 0 (fun j => (h0 (j,i)).trans (map_zero (L j)).symm)
  · funext i
    exact hinj _ 0 (fun j => (hm j i).1.trans
      ((h0 (j,π j i)).trans (map_zero (L j)).symm))

section Defect

variable [Fintype I]

/-- Realize the phase defect as an actual quadratic form on tables. -/
def defectForm (I : Type*) [Fintype I] (Q : QuadraticForm K V) :
    QuadraticForm K (Tables I V) :=
  (∑ i, Q.comp ((LinearMap.proj i).comp (LinearMap.fst K (I → V) (I → V)))) -
  (∑ i, Q.comp ((LinearMap.proj i).comp (LinearMap.snd K (I → V) (I → V))))

theorem defectForm_apply (Q : QuadraticForm K V) (z : Tables I V) :
    defectForm I Q z = defect Q z.1 z.2 := by
  simp only [defectForm, defect, QuadraticMap.sub_apply, QuadraticMap.sum_apply,
    QuadraticMap.comp_apply, LinearMap.comp_apply]
  rfl

/-- Equal row sums ensure that no linear term survives translation. -/
theorem Match.sum_eq (hm : Match L π τ X Y)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y) :
    ∑ i, X i = ∑ i, Y i := by
  apply hinj
  intro j
  rw [map_sum, map_sum]
  exact (Fintype.sum_equiv (π j) (fun i => L j (Y i))
    (fun i => L j (X i)) (fun i => (hm j i).1)).symm

theorem Match.defect_translate (hm : Match L π τ X Y)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (Q : QuadraticForm K V) (w : V) :
    defect Q (translate w X) (translate w Y) = defect Q X Y := by
  obtain ⟨B, add⟩ := Q.exists_companion
  simp only [defect, translate, add, Finset.sum_add_distrib, ← map_sum, hm.sum_eq hinj]
  abel

theorem defect_scale (Q : QuadraticForm K V) (X Y : I → V) (t : K) :
    defect Q (t • X) (t • Y) = defect Q X Y * t ^ 2 := by
  simp only [defect, Pi.smul_apply, Q.map_smul, smul_eq_mul, ← Finset.mul_sum,
    ← mul_sub, sq]
  exact mul_comm _ _

/-- Disjointness on the input coordinates implies disjointness on the
output coordinates, since each column permutation is fixed. -/
theorem defect_disjoint (Q : QuadraticForm K V)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    {u v : Tables I V} (hu : Match L π τ u.1 u.2) (hv : Match L π τ v.1 v.2)
    (h : ∀ a : J × I, entry L a u * entry L a v = 0) :
    defectForm I Q (u - v) = defectForm I Q u + defectForm I Q v := by
  have row (x y : V) (hd : ∀ j, L j x * L j y = 0) : Q (x - y) = Q x + Q y := by
    have hn : ∀ j, L j x * L j (-y) = 0 := by
      intro j
      rw [map_neg, mul_neg, hd, neg_zero]
    rw [sub_eq_add_neg, hsep _ _ hn, Q.map_neg]
  have hx (i : I) : Q (u.1 i - v.1 i) = Q (u.1 i) + Q (v.1 i) :=
    row _ _ (fun j => h (j,i))
  have hy (i : I) : Q (u.2 i - v.2 i) = Q (u.2 i) + Q (v.2 i) := by
    apply row
    intro j
    rw [(hu j i).1, (hv j i).1]
    exact h (j,π j i)
  simp only [defectForm_apply, defect, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    hx, hy, Finset.sum_add_distrib]
  abel

end Defect

end PhaseDetection.Refinement
