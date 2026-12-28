module
public import CommutingLifts.CommonGraphsPrepend
public import CommutingLifts.CommonGraphsRename
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Conditioning on a present edge shortens both rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

variable {n k : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem toggle (G : Multi (n+2)) (c : Labels n) (a : R) (h : G.edge 0 1 ≤ 1) :
    C a * X ^ G.score (cut c true) - C a * X ^ G.score (cut c false) =
      (X - 1) * (if G.edge 0 1 = 1 then C a * X ^ G.tail.score c else 0) := by
  rcases show G.edge 0 1 = 0 ∨ G.edge 0 1 = 1 by omega with h0|h1
  · simp [Multi.score_cut,h0]
  rw [Multi.score_cut,Multi.score_cut,ite_eq_left h1]
  simp only [ite_true,Bool.false_eq_true,ite_false,zero_add,h1,pow_add,pow_one]
  ring

def Multi.reindex (G : Multi n) (σ : Perm (Fin n)) : Multi n :=
  ⟨G.loops,fun i j => edgeValue G.edge (σ i) (σ j)⟩

theorem Multi.score_reindex (G : Multi n) (σ : Perm (Fin n)) (c : Labels n) :
    G.score (rename σ c) = (G.reindex σ).score c := by
  rw [score,internal_rename]
  rfl

/-- First extract the ordered pair, then list the remaining vertices in
their original order. Relative positions between the two parts do not matter. -/
def Extract (σ : Perm (Fin (n+2))) : Prop :=
  σ 0 < σ 1 ∧ StrictMono (fun i : Fin n => σ i.succ.succ)

def rest (A : Attacks (n+2)) (σ : Perm (Fin (n+2))) : Attacks n :=
  tail (fun i j => A (σ i) (σ j))

theorem Extract.ordered {σ : Perm (Fin (n+2))} (h : Extract σ)
    (c : Labels n) (b : Bool) : OrderedWithin (cut c b) σ := by
  intro i j hij he
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (lt_irrefl _ hij)
    | succ j =>
      cases j using Fin.cases with
      | zero => exact h.1
      | succ j => simp [cut,addTwo] at he
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ hij)
    | succ j =>
      have h' := Fin.succ_lt_succ_iff.mp hij
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ h')
      | succ j =>
        cases i using Fin.cases with
        | zero => cases b <;> simp [cut,addTwo] at he
        | succ i => exact h.2 (Fin.succ_lt_succ_iff.mp h')

/-- Use the two partitions that differ only by joining the first two
singleton labels. No new assumption of independence is involved. -/
theorem Expansion.at_pair {A : Attacks (n+2)} {σ : Perm (Fin (n+2))}
    (hσ : Extract σ) (ha : A (σ 0) (σ 1) = true)
    (hk : k ≠ 0) (h : Expansion R (profile A (k+1))) :
    Expansion R (profile (rest A σ) k) := by
  obtain ⟨ι,inst,B,a,hw,hB⟩ := h
  let G := fun i => (B i).reindex σ
  let D : Attacks (n+2) := fun i j => A (σ i) (σ j)
  have he (c : Labels n) (b : Bool) :
      (profile D (k+1) (cut c b)).map (Int.castRingHom R) =
        ∑ i, C (a i) * X ^ (G i).score (cut c b) := by
    have ht := hB (rename σ (cut c b))
    simp only [profile_transport A _ (cut c b) (hσ.ordered c b),Multi.score_reindex] at ht
    exact ht
  let P (i : ι) := (G i).edge 0 1 = 1
  classical
  refine ⟨Subtype P,inferInstance,fun i => (G i.val).tail,
    fun i => a i.val,fun i => hw i.val,?_⟩
  intro c
  have hX : (X - 1 : R[X]) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:R))
  apply mul_left_cancel₀ hX
  have hstep := congrArg (Polynomial.map (Int.castRingHom R)) (profile_step D ha c k hk)
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_one,he,he,← sum_sub_distrib] at hstep
  change (X-1) * (profile (CommonGraphs.tail D) k c).map _ = _
  rw [← hstep]
  have hj (i : ι) := toggle (G i) c (a i)
    (by
      change edgeValue (B i).edge (σ 0) (σ 1) ≤ 1
      rw [edge_of_lt _ hσ.1]
      exact (fits hw hB i).simple hσ.1)
  simp only [hj]
  rw [← mul_sum,← sum_filter]
  congr 1
  exact sum_subtype _ (fun i => mem_filter.trans (and_iff_right (mem_univ i))) _

theorem Expansion.condition {A : Attacks (n+2)} (ha : A 0 1 = true)
    (hk : k ≠ 0) (h : Expansion R (profile A (k+1))) :
    Expansion R (profile (tail A) k) := by
  have hσ : Extract (Equiv.refl (Fin (n+2))) :=
    ⟨by simp,fun _ _ hij => Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hij)⟩
  have hr : rest A (Equiv.refl _) = tail A := rfl
  rw [← hr]
  exact Expansion.at_pair (A:=A) (σ:=Equiv.refl _) hσ ha hk h

end CommonGraphs

end
end CommutingLifts
