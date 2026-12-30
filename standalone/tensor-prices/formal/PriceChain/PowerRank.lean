module
public import PriceChain.Trim
public import PriceChain.Operator
public import PriceChain.Rank

@[expose] public section

/-!
# Power ranks on the reduced space

Shift the series by j and remove the radical of its new initial
form. Its available dimension is the rank of the j-th power.
The same triangular argument can now be applied to every j.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X Y U V : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {A B : Series K E} {P Q : End K E} {C D : Form K X} {G H : Form K Y} {n : ℕ}

theorem Trim.transport [FiniteDimensional K E] [FiniteDimensional K U]
    [FiniteDimensional K V] (s : Trim C D n U) (t : Trim G H n V)
    (r : Regular A P n) (u : Regular B Q n)
    (he : Congruent (block (A 0) C) (block (A 1) D)
      (block (B 0) G) (block (B 1) H)) :
    Equivalent (join A s.series) (join B t.series) :=
  (s.reduction.adjoin r).some.transport (t.reduction.adjoin u).some (extract_pencil r u he)

theorem Trim.nonzero (s : Trim C D n U) {k : ℕ} (h : moments C D n k ≠ 0) :
    s.series k ≠ 0 := by
  intro hz
  apply h
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [← s.reduction.pairing,hz]
  rfl

lemma Regular.adjoint (r : Regular A P n) : LinearMap.IsSelfAdjoint (A 0) P :=
  fun x y => (r.left 0 x y).trans (r.right 0 x y).symm

lemma Regular.shift_pair (r : Regular A P n) (j a b : ℕ) (x y : E) :
    A j ((P ^ a) x) ((P ^ b) y) = A (j+(a+b)) x y := by
  have hl (k i : ℕ) (u v : E) : A k ((P ^ i) u) v = A (k+i) u v := by
    rw [← r.trajectory,← mul_apply_eq_comp,← pow_add,r.trajectory]
  rw [hl,(r.symm_at _).eq,hl,(r.symm_at _).eq,Nat.add_assoc]

variable [FiniteDimensional K E]

lemma Regular.record_rank (r : Regular A P n) (j : ℕ) :
    ∃ (L : Submodule K E), finrank K L = finrank K (LinearMap.range (P ^ j : End K E)) ∧
      Nonempty (Record (fun i => A (j+i)) ((A j).restrict L)) := by
  obtain ⟨L,hL⟩ := (LinearMap.ker (A j)).exists_isCompl
  have hp := (residual_complement (r.symm_at j) hL.symm).2
  let q := L.projectionOnto _ hL.symm
  refine ⟨L,?_,⟨⟨fun i x => q ((P ^ i) x),
    fun a b x y => (hp _ _).trans (r.shift_pair j a b x y),?_⟩⟩⟩
  · have hk : LinearMap.ker (A j) = LinearMap.ker (P ^ j : End K E) := by
      ext x
      rw [LinearMap.mem_ker,LinearMap.mem_ker]
      constructor
      · intro h
        exact r.sep _ (fun y => (r.trajectory x y j).trans (LinearMap.congr_fun h y))
      intro h
      refine LinearMap.ext fun y => ?_
      rw [← r.trajectory,h,map_zero]
    have hh := Submodule.finrank_add_eq_of_isCompl hL.symm
    rw [hk] at hh
    exact Nat.add_right_cancel
      (hh.trans (LinearMap.finrank_range_add_finrank_ker (P ^ j : End K E)).symm)
  exact fun y => ⟨P y,fun i => by rw [pow_succ,mul_apply_eq_comp]⟩

theorem Regular.rank_staircase (r : Regular A P n)
    (hw : ∀ k, k+2 ≤ n → Witness A k) (j : ℕ) :
    (n-j) * (n-j-1) / 2 ≤ finrank K (LinearMap.range (P ^ j : End K E)) := by
  obtain ⟨L,hd,⟨R⟩⟩ := r.record_rank j
  rw [← hd]
  refine R.total (fun i => r.symm_at (j+i)) (fun k hk => ?_)
  simpa only [Witness, Nat.add_assoc] using hw (j+k) (by omega)

theorem Regular.rank_chain (r : Regular A P n) {k : ℕ} (hn : A k ≠ 0) (j : ℕ) :
    k+1-j ≤ finrank K (LinearMap.range (P ^ j : End K E)) := by
  obtain ⟨L,hd,⟨R⟩⟩ := r.record_rank j
  by_cases hj : j ≤ k
  · rw [← hd, show k+1-j = (k-j)+1 by omega]
    exact R.nonzero (j := k-j) (by rw [Nat.add_sub_of_le hj]; exact hn)
      (n := n) (fun i hi => r.stop _ (by omega))
  omega

end
end PhasePrices.Chain
