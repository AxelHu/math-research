module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Linear observations of fair independent coins

We count a cube section by choosing output coordinates and then
input coordinates. Neither choice requires a bound on the field size.
-/

namespace PhasePrices.SquareRepair

noncomputable section
open Finset Module

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A small list of coordinates distinguishing the points of a subspace. -/
lemma pick_coords [FiniteDimensional K V] (A : V →ₗ[K] (J → K))
    (hA : Function.Injective A) (U : Submodule K V) :
    ∃ S : Finset J, S.card ≤ finrank K U ∧
      ∀ x ∈ U, (∀ j ∈ S, A x j = 0) → x = 0 := by
  classical
  by_cases h : U = ⊥
  · exact ⟨∅, by simp, fun x hx _ => by simpa [h] using hx⟩
  obtain ⟨z, hz, hn⟩ := U.exists_mem_ne_zero_of_ne_bot h
  have he : ∃ j, A z j ≠ 0 := by
    by_contra! hzero
    exact hn (hA (by rw [map_zero]; exact funext hzero))
  obtain ⟨j, hj⟩ := he
  let L : V →ₗ[K] K := (LinearMap.proj j).comp A
  let W := U ⊓ LinearMap.ker L
  have hlt : W < U := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hz' : z ∈ W := heq.symm ▸ hz
    exact hj (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz').2)
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨S, hS, hsep⟩ := pick_coords A hA W
  refine ⟨insert j S, (card_insert_le _ _).trans (by omega), ?_⟩
  intro x hx hx'
  exact hsep x (Submodule.mem_inf.mpr ⟨hx, LinearMap.mem_ker.mpr
    (hx' j (mem_insert_self _ _))⟩) fun k hk => hx' k (mem_insert_of_mem hk)
termination_by finrank K U

def coords (A : V →ₗ[K] (J → K)) (S : Finset J) : V →ₗ[K] (S → K) :=
  LinearMap.pi fun j : S => (LinearMap.proj (j : J)).comp A

lemma dim_coords [FiniteDimensional K V] (A : V →ₗ[K] (J → K))
    (S : Finset J) (U : Submodule K V)
    (h : ∀ x ∈ U, (∀ j ∈ S, A x j = 0) → x = 0) :
    finrank K U ≤ S.card := by
  let M := (coords A S).comp U.subtype
  have hm : Function.Injective M := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (U.sub_mem x.property y.property)
    intro j hj
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact congrFun he ⟨j, hj⟩
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective (f := M) hm

variable [Fintype I]

/-- The selected rows and any residual set of equations. -/
theorem pivot_rows (A : (I → K) →ₗ[K] (J → K)) (hA : Function.Injective A) :
    ∃ S : Finset J, S.card = Fintype.card I ∧
      ∀ T ⊆ S, finrank K (LinearMap.ker (coords A T)) ≤ S.card - T.card := by
  classical
  obtain ⟨S, hS, hsep⟩ := pick_coords A hA ⊤
  have he := le_antisymm hS (dim_coords A S ⊤ hsep)
  rw [finrank_top, finrank_pi] at he
  refine ⟨S, he, fun T hT => ?_⟩
  rw [← card_sdiff_of_subset hT]
  apply dim_coords A
  intro x hx hx'
  refine hsep x (Submodule.mem_top) ?_
  intro j hj
  by_cases h : j ∈ T
  · exact congrFun (LinearMap.mem_ker.mp hx) ⟨j, h⟩
  exact hx' j (mem_sdiff.mpr ⟨hj,h⟩)

/-- The binary alphabet, also in characteristic two. -/
def bits (x : I → Bool) (i : I) : K := if x i then 1 else 0

omit [Fintype I] in
lemma bits_detect {x y : I → Bool} {i : I} (h : bits (K := K) x i = bits y i) :
    x i = y i := by
  unfold bits at h
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem cube_fibre (A : (I → K) →ₗ[K] (J → K)) (S : Finset J)
    (z : J → K) (D : Finset (I → Bool))
    (hD : ∀ x ∈ D, ∀ j ∈ S, A (bits x) j = z j) :
    D.card ≤ 2 ^ finrank K (LinearMap.ker (coords A S)) := by
  classical
  let U := LinearMap.ker (coords A S)
  obtain ⟨P,hP,hsep⟩ := pick_coords (LinearMap.id : (I → K) →ₗ[K] (I → K))
    (fun _ _ h => h) U
  let f (x : D) (i : P) := x.val i.val
  have hf : Function.Injective f := by
    intro x y he
    have hs : bits (K := K) x.val - bits y.val ∈ U := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, sub_eq_zero]
      funext j
      exact (hD _ x.property j j.property).trans (hD _ y.property j j.property).symm
    have hzero := hsep _ hs fun i hi => by
      have hi' : x.val i = y.val i := congrFun he ⟨i,hi⟩
      change bits (K := K) x.val i - bits y.val i = 0
      simp [bits, hi']
    exact Subtype.ext (funext fun i => bits_detect (congrFun (sub_eq_zero.mp hzero) i))
  have ht := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at ht
  exact ht.trans (Nat.pow_le_pow_right (by decide) hP)

end
end PhasePrices.SquareRepair
