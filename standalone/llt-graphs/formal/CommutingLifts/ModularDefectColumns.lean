module
public import CommutingLifts.ModularDefectBoard

/-!
# Power substitution and the leading terms of weighted comparison splines
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
namespace Board

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [Field K]
    (A : Stock V L) (W : Board V)

open Cumulants.Differences Cumulants.Degree

omit [LinearOrder L] in
theorem take_degree {f : A.Word → Pol V K} (hf : f ∈ W.spl A K) (k : ℕ) :
    (fun w => homogeneousComponent k (f w)) ∈ W.spl A K := by
  rw [test] at hf ⊢
  intro i j hij w
  obtain ⟨v,hv⟩ := hf i j hij w
  rw [← map_sub,hv,← at_zero,times (root_power _ _ _)]
  exact dvd_mul_right _ _

variable [Fintype V]

theorem necessary {f : A.Word → Pol V K} (hf : f ∈ W.spl A K)
    (w : A.Word) (hz : ∀ u, u < w → f u = 0) :
    W.lead K (A.read w) ∣ f w := by
  rw [lead, Stock.pivot,← Finset.prod_filter]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hn
    have h : p.1 < p.2 := (mem_filter.mp hp).2.1
    have t : q.1 < q.2 := (mem_filter.mp hq).2.1
    exact (separate p.2 p.1 q.2 q.1 h.ne' t.ne' (by grind) (by grind)).pow
  · intro p hp
    obtain ⟨h,hi⟩ := (mem_filter.mp hp).2
    have e := (W.test A).mp hf p.1 p.2 h w
    rwa [hz _ (A.swap_lt h hi),sub_zero] at e

variable {W} (R : W.Realization K)

theorem lead_substitute (v : V → L) :
    aeval R.value (Stock.pivot (Stock.α K) R.E v) = W.lead K v := by
  rw [Stock.pivot,map_prod,lead,Stock.pivot]
  apply prod_congr rfl
  rintro ⟨i,j⟩ _
  by_cases he : R.E i j
  · have hi := R.good.forward he
    by_cases h : v j < v i <;>
      simp [Stock.active,he,hi,h,Stock.α,R.used i j he]
  by_cases hi : i < j
  · simp [Stock.active,he,hi,R.zero i j hi he]
  · simp [Stock.active,he,hi]

omit [Fintype V] [LinearOrder L] in
theorem substitute {f : A.Word → Pol V K} (hf : A.Spl R.E f) :
    (fun w => aeval R.value (f w)) ∈ W.spl A K := by
  rw [test]
  intro i j hij w
  by_cases h : R.E i j
  · have e := map_dvd (aeval R.value) (hf i j h w)
    rwa [map_sub,aeval_X,aeval_X,R.used i j h,map_sub] at e
  simp [R.zero _ _ hij h]

variable [Fintype L]
structure Column (K : Type*) [Field K] (W : Board V) (w : A.Word)
    (f : A.Word → Pol V K) : Prop where
  good : f ∈ W.spl A K
  zero : ∀ u, u < w → f u = 0
  principal : f w = W.lead K (A.read w)
  degree : ∀ u, (f u).IsHomogeneous (W.deg A w)

include R in
theorem column (w : A.Word) : ∃ f, Column A K W w f := by
  obtain ⟨f,hf,he,hl⟩ := A.lift R.good w (Stock.α K) (fun _ => dvd_rfl)
  refine ⟨_,W.take_degree A (substitute A R hf) (W.deg A w),?_,?_,?_⟩
  · intro u hu
    rw [he u hu,map_zero,map_zero]
  · rw [hl,lead_substitute,deg,homogeneousComponent_eq_self (W.lead_degree _)]
  · intro u
    exact homogeneousComponent_isHomogeneous _ _

end Board

end ModularDefect

end
end CommutingLifts
