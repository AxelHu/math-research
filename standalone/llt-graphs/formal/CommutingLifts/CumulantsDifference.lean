module
public import CommutingLifts.CumulantsContractColors
public import CommutingLifts.CumulantsLLTCumulant

/-!
# Iterated differences on individual fillings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cube
open Vertex
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Iterate the differences in the convention old minus new. -/
def difference : ∀ {n : ℕ}, (Vertex n → M) → M
  | 0, f => f nil
  | _+1, f => difference (fun x => f (bit false x) - f (bit true x))

theorem difference_map (g : M →+ N) (f : Vertex n → M) :
    difference (fun x => g (f x)) = g (difference f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [difference,difference]
    simp only [← map_sub]
    exact ih _

theorem difference_sum {I : Type*} [Fintype I] (f : Vertex n → I → M) :
    difference (fun x => ∑ i, f x i) = ∑ i, difference (fun x => f x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [difference]
    simp only [← Finset.sum_sub_distrib]
    exact ih (fun x i => f (bit false x) i - f (bit true x) i)

theorem difference_zero : difference (fun _ : Vertex n => (0 : M)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [difference]; simp only [sub_self]; exact ih

end Cube


namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

open Polynomial Stock Alternant Finset
attribute [local instance] ChainWeight.partType
variable {l : ℕ}

namespace Setting.Rise
variable {D B : g.Setting s} {e : Pairs T} (h : D.Rise B e)

include h in
theorem value_change (π : Part s) (u : V → Fin l) :
    D.value π u - B.value π u =
    if D.joined e π then (X-1) * B.value π u else 0 := by
  by_cases hv : g.Valid u
  · let A := inventory u
    let a : g.Tableau A := ⟨label u 1, hv⟩
    have ht (P : g.Setting s) : P.total π u = P.w A π a := by
      unfold total w exponent
      refine sum_congr rfl fun t _ => ?_
      rw [g.inv_eq]
      rfl
    rw [value,value,ite_eq_left hv,ite_eq_left hv,ht,ht,h.weights A]
    by_cases hj : D.joined e π
    · rw [ite_eq_left hj,ite_eq_left hj,pow_succ,sub_mul,one_mul,mul_comm]
    · rw [ite_eq_right hj,ite_eq_right hj,add_zero,sub_self]
  · simp [value,hv]

end Setting.Rise

namespace Plan
variable (P : g.Plan s n) (π : Part s) (u : V → Fin l)

omit [Fintype T] in
theorem contains_tail (Q : g.Plan s (n+1)) :
    Q.connected_blocks π ↔ (Q.atV (final (n+1))).joined Q.first π ∧
      (Q.tail true).connected_blocks π := by
  constructor
  · intro h
    exact ⟨h 0,fun i => h i.succ⟩
  · rintro ⟨h,k⟩ i
    cases i using Fin.cases with
    | zero => exact h
    | succ j => exact k j

theorem difference_value :
    difference (fun x => (P.atV x).value π u) =
      if P.connected_blocks π then (X-1)^n * (P.atV (final n)).value π u else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_left (show P.connected_blocks π from fun i => Fin.elim0 i),pow_zero,one_mul]
    rfl
  | succ n ih =>
    rw [difference,contains_tail]
    have he : (fun x : Vertex n => (P.atV (bit false x)).value π u -
        (P.atV (bit true x)).value π u) = (fun x =>
        if (P.atV (final (n+1))).joined P.first π then
          (X-1) * ((P.tail true).atV x).value π u else 0) :=
      funext fun x => (P.rise (.head x)).value_change π u
    rw [he]
    by_cases hj : (P.atV (final (n+1))).joined P.first π
    · simp only [hj,ite_eq_left, true_and]
      have hmap := difference_map (AddMonoidHom.mulLeft (X-1 : ℤ[X]))
        (fun x => ((P.tail true).atV x).value π u)
      rw [ih] at hmap
      refine hmap.trans ?_
      rw [pow_succ']
      split
      · exact (mul_assoc _ _ _).symm
      · exact map_zero _
    · simp [hj,difference_zero]

end Plan
end Grid

end Cumulants

end
end CommutingLifts
