module

public import PriceWitt.Arrays

/-! Integral point expansions on the joint alphabet and extraction of a minimum slice. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

open scoped Classical

variable {I J H : Type*} [Fintype I] [Fintype J] [Monoid H]

namespace DigitArray

/-- Multiply all basis letters in a single group algebra. The freely chosen
column scalars implement the column projections before any reduction. -/
def product (p : ℕ) [Fact p.Prime] [CharP K p] (e : DigitArray K I J) :
    Table (WittVector p K) K :=
  ∏ u, letter p K (e u).val

def test (p : ℕ) [Fact p.Prime] (s : J → K) (y : J → K) :
    Table (WittVector p K) K :=
  pt (WittVector p K) (∑ j, s j * y j)

omit [Fintype K] [CharP K p] in
private theorem pt_sum_finset {U : Type*} (f : U → K) (s : Finset U) :
    pt O (∑ u ∈ s, f u) = ∏ u ∈ s, pt O (f u) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, pt_sum, ih]

theorem point_expansion (c : I → H →* K) (t : H × (J → K)) (z : J → I → K) :
    test p t.2 (joint c t.1 z) =
      ∑ e : DigitArray K I J, χ (e.symbol c t) • χ (e.value z) • e.product p := by
  have h : (∑ j, t.2 j * joint c t.1 z j) =
      ∑ u : I × J, (c u.1 t.1 * t.2 u.2) * z u.2 u.1 := by
    simp only [joint_apply, mul_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [test, h, pt_sum_finset]
  simp_rw [pt_expansion, Finset.sum_range]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro e _
  rw [Finset.prod_smul, smul_smul]
  simp only [product, symbol, MonoidHom.coe_mk, OneHom.coe_mk, value, map_prod,
    map_pow, map_mul, mul_pow, prod_mul_distrib]

/-- Teichmüller moment of the input table. -/
def momentOf (p : ℕ) [Fact p.Prime] (e : DigitArray K I J) (x : Table ℤ (J → I → K)) :
    WittVector p K :=
  eval (fun z => WittVector.teichmuller p (e.value z)) x

theorem table_expansion (c : I → H →* K) (t : H × (J → K)) (x : Table ℤ (J → I → K)) :
    eval (test p t.2) (push ℤ (joint c t.1) x) =
      ∑ e : DigitArray K I J, χ (e.symbol c t) • e.momentOf p x • e.product p := by
  unfold momentOf
  induction x using table_ind with
  | point z => simp only [push_pt, eval_pt, point_expansion]
  | add x y hx hy => simp only [map_add, hx, hy, add_smul, smul_add, sum_add_distrib]
  | smul a x hx =>
    simp only [push_scale, map_smul, hx, Finset.smul_sum]
    apply sum_congr rfl
    intro e _
    rw [smul_assoc, smul_comm a]

variable (c : I → H →* K) (τ : H →* K) (k : J → ℕ)

theorem projected (x : Table ℤ (J → I → K)) (hx : ∀ h, push ℤ (joint c h) x = 0) :
    ∑ e ∈ selected c τ k, e.momentOf p x • e.product p = 0 := by
  rw [selected, filter_congr (fun e _ => (e.symbol_eq_iff c τ k).symm)]
  apply isolate
  intro t
  rw [← table_expansion, hx, map_zero]

theorem evaluated_leading {a : ℕ} (ha : Fintype.card K = p^a)
    (e : DigitArray K I J) (x : Table ℤ (J → I → K)) :
    Leading p K e.total (e.length p a) (e.momentOf p x • e.product p)
      (ρ (e.momentOf p x) * e.reciprocal p a) := by
  apply Leading.smul
  apply Leading.prod
  intro i _
  exact Leading.letter ha (e i).isLt

/-- The value of the weighted polynomial on the requested slice. -/
def polynomial (p a n : ℕ) (z : J → I → K) : K :=
  ∑ e ∈ shortest c τ k p a n, e.value z * e.reciprocal p a

omit [CharP K p] in
private theorem polynomial_eval (a n : ℕ) (x : Table ℤ (J → I → K)) :
    eval (polynomial c τ k p a n) x =
      ∑ e ∈ shortest c τ k p a n, ρ (e.momentOf p x) * e.reciprocal p a := by
  unfold momentOf
  induction x using table_ind with
  | point z => simp [polynomial]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul, sum_add_distrib]
  | smul b x hx =>
    simp only [map_smul, hx, Finset.smul_sum, map_zsmul, smul_mul_assoc]

/-- Integral relations balanced in all joint readouts annihilate the leading
slice. No assumption on the digits in the leading slice is required. -/
theorem shortest_sum {a n : ℕ} (ha : Fintype.card K = p^a)
    (hl : ∀ e : DigitArray K I J, e.Admissible c τ k → n ≤ e.length p a)
    (x : Table ℤ (J → I → K)) (hx : ∀ h, push ℤ (joint c h) x = 0) :
    eval (polynomial c τ k p a n) x = 0 := by
  rw [polynomial_eval, shortest]
  refine leading_relation ha (n := fun e => e.total) (fun e _ => evaluated_leading ha e x)
    ?_ ?_ (projected c τ k x hx)
  · intro e he f hf
    exact e.total_character c τ k ((e.mem_selected c τ k).mp he) ((f.mem_selected c τ k).mp hf)
  intro e he
  exact hl e ((e.mem_selected c τ k).mp he)

end DigitArray

end PhasePrices.Witt
