import PinnedFourier.RecordsChain

/-! The ball bound is needed only for one terminal coordinate. It need
not hold for the nominal mass of the whole terminal class. -/

open Finset
noncomputable section
namespace PinnedFourier.Records.Chain

variable {α V β : Type*} (L : Chain α V β)

def tupleMass (n : ℕ) (z : Octet α) : ℝ :=
  L.weight n z.1 * ∏ i, L.weight n (z.2 i)

def finalMass (n : ℕ) : ℝ := ∑ z ∈ L.active n, L.tupleMass n z

structure Terminal (n : ℕ) (D : ℝ) : Prop where
  first : ∀ z ∈ L.active n, 0 ≤ L.weight n z.1 ∧ L.weight n z.1 ≤ L.mass n
  rest : ∀ z ∈ L.active n, ∀ i, 0 ≤ L.weight n (z.2 i) ∧ L.weight n (z.2 i) ≤ L.mass n
  ball : ∀ z ∈ L.active n, L.weight n z.1 ≤ D

theorem finalMass_nonneg {n : ℕ} {D : ℝ} (h : L.Terminal n D) : 0 ≤ L.finalMass n :=
  sum_nonneg fun z hz => mul_nonneg (h.first z hz).1
    (prod_nonneg fun i _ => (h.rest z hz i).1)

theorem finalMass_le {n : ℕ} {D : ℝ} (h : L.Terminal n D) :
    L.finalMass n ≤ ((L.active n).card : ℝ) * (min (L.mass n) D * L.mass n ^ 7) := by
  rw [finalMass,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  have hfirst := le_min (h.first z hz).2 (h.ball z hz)
  have hrest : ∏ i, L.weight n (z.2 i) ≤ L.mass n ^ 7 := by
    simpa using (prod_le_prod (s := (univ : Finset (Fin 7)))
      (f := fun i => L.weight n (z.2 i)) (g := fun _ => L.mass n)
      (fun i _ => (h.rest z hz i).1) (fun i _ => (h.rest z hz i).2))
  exact mul_le_mul hfirst hrest (prod_nonneg fun i _ => (h.rest z hz i).1)
    ((h.first z hz).1.trans hfirst)

theorem terminal_four {n : ℕ} {D : ℝ} (h : L.Terminal n D)
    (hp : 0 ≤ L.mass n) (hd : 0 ≤ D) :
    L.finalMass n ^ 4 ≤ L.potential n * D := by
  have hm := le_min hp hd
  calc
    _ ≤ (((L.active n).card : ℝ) * (min (L.mass n) D * L.mass n ^ 7))^4 :=
      pow_le_pow_left₀ (L.finalMass_nonneg h) (L.finalMass_le h) 4
    _ = ((L.active n).card : ℝ)^4 * L.mass n ^ 28 *
        (min (L.mass n) D ^ 3 * min (L.mass n) D) := by ring
    _ ≤ ((L.active n).card : ℝ)^4 * L.mass n ^ 28 * (L.mass n ^ 3 * D) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ hm (min_le_left _ _) 3) (min_le_right _ _) hm
        (pow_nonneg hp 3)
    _ = _ := by unfold potential; ring

end PinnedFourier.Records.Chain
