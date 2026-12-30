module

public import PriceFiber.Moves

/-! Induction on products with a lower bound on the total degree. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {I R V : Type*} [AddCommMonoid I] [CommRing R] [AddCommGroup V]
variable {m n r : ℕ}


/-- The index counts which generators occur in a product. -/
structure Products (R V I : Type*) [CommRing R] [AddCommGroup V] [AddCommMonoid I] where
  degree : I →+ ℕ
  holds : I → Table R V → Prop
  empty : holds 0 1
  mul : ∀ {i j x y}, holds i x → holds j y → holds (i + j) (x * y)

namespace Products

variable (A : Products R V I) {x y : Table R V}

def span (n : ℕ) : Submodule R (Table R V) :=
  Submodule.span R {z | ∃ i, n ≤ A.degree i ∧ A.holds i z}

theorem mem_span {i : I} (h : A.holds i x) (hn : n ≤ A.degree i) :
    x ∈ A.span n :=
  Submodule.subset_span ⟨i,hn,h⟩

theorem mono (hn : n ≤ r) : A.span r ≤ A.span n := by
  refine Submodule.span_mono ?_
  rintro z ⟨i,hi,hz⟩
  exact ⟨i,hn.trans hi,hz⟩

theorem times (hx : x ∈ A.span n) (hy : y ∈ A.span r) :
    x*y ∈ A.span (n+r) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem x hx =>
    obtain ⟨i,hi,ha⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hc hd => rw [mul_add]; exact add_mem hc hd
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem y hy =>
      obtain ⟨j,hj,hb⟩ := hy
      exact A.mem_span (A.mul ha hb) (by rw [map_add]; exact Nat.add_le_add hi hj)

theorem times_one (hx : x ∈ A.span 1) (hy : y ∈ A.span 1) : x*y ∈ A.span 1 :=
  A.mono (by decide : 1 ≤ 1+1) (A.times hx hy)

theorem all_steps (h : ∀ v, step R v ∈ A.span 1)
    (hn : 0 < n) (hx : x ∈ aug R V ^ n) : x ∈ A.span n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine power_ind d (P := fun z => z ∈ A.span (d+1)) (fun _ _ => add_mem)
    (fun c _ => Submodule.smul_mem _ c) (fun v => ?_) hx
  suffices t : ∀ s : Finset (Fin (d+1)), (∏ i ∈ s, step R (v i)) ∈ A.span s.card by
    simpa using t univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty]
    exact A.mem_span A.empty (Nat.zero_le _)
  | insert j s hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,add_comm]
    exact A.times (h _) ih

end Products

end PhasePrices.Fiber
