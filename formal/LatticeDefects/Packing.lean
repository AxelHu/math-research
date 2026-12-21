import LatticeDefects.Orbit

/-!
One scale of the disjoint-square construction is geometric input.
Iterate it for arbitrarily many levels, and count the southwest
quarters by the exact far-point test from ReturnEntropy.
-/

noncomputable section

namespace LatticeDefects

open Finset Real

/-- One generation only. The starting scale and center are arbitrary.
No lower bound on the total number of marks is part of this input. -/
def Packing (z : ArrayLaw) (u : ℝ) (B P : ℕ) : Prop :=
  ∀ c : Site, u ≤ ‖z c‖ → ∀ K : ℕ, 0 < K →
    ∃ C : Finset Site, C.card = P ∧
      (∀ a ∈ C, u ≤ ‖z a‖ ∧ box a K ⊆ box c (B*K)) ∧
      (C : Set Site).PairwiseDisjoint (fun a => box a K)

variable {p q K B P : ℕ} {z : ArrayLaw} {u : ℝ}

def quarter (c : Site) (K : ℕ) : Finset Site :=
  Icc (c.1-K) c.1 ×ˢ Icc (c.2-K) c.2

theorem quarter_subset (c : Site) (K : ℕ) : quarter c K ⊆ box c K := by
  intro a ha
  simp only [quarter, mem_product, mem_Icc] at ha
  rw [mem_box]
  omega

theorem card_quarter (c : Site) (K : ℕ) : (quarter c K).card = (K+1)^2 := by
  simp only [quarter, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

def depthRate (p q : ℕ) (u : ℝ) := 1 + log ((p : ℝ)*q) - log u

theorem depthRate_ge_one (hp : 1 ≤ p) (hq : 1 ≤ q) (hu : u ≤ 1) (hu₀ : 0 < u) :
    1 ≤ depthRate p q u := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold depthRate
  linarith [log_nonneg (one_le_mul_of_one_le_of_one_le hp' hq'), log_nonpos hu₀.le hu]

theorem depth_bound (hp : 1 ≤ p) (hq : 1 ≤ q) (hu : u ≤ 1) (hu₀ : 0 < u)
    (hK : 0 < K) :
    ((p : ℝ)*q)^K * exp (-(depthRate p q u * K)) ≤ u := by
  have hpq : (0 : ℝ) < p * (q : ℝ) := by positivity
  calc
    _ = exp (K * log ((p : ℝ)*q) + -(depthRate p q u * K)) := by
      rw [exp_add, exp_nat_mul, exp_log hpq]
    _ ≤ exp (log u) := by
      apply exp_le_exp.mpr
      have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
      unfold depthRate
      nlinarith [log_nonpos hu₀.le hu]
    _ = u := exp_log hu₀

theorem southwest (hz : Orbit p q z) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : u ≤ 1) (hu₀ : 0 < u) (hK : 0 < K)
    {c a : Site} (hc : u ≤ ‖z c‖) (ha : a ∈ quarter c K) :
    exp (-(depthRate p q u * K)) ≤ ‖z a‖ := by
  simp only [quarter, mem_product, mem_Icc] at ha
  let i := (c.1-a.1).toNat
  let j := (c.2-a.2).toNat
  have hi : i ≤ K := by unfold i; omega
  have hj : j ≤ K := by unfold j; omega
  have heq : (a.1+i,a.2+j) = c := by
    unfold i j
    apply Prod.ext <;> dsimp <;> omega
  have hv := hz.forward a.1 a.2 i j
  rw [heq] at hv
  have hpow : p^i * q^j ≤ (p*q)^K := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp hi) (Nat.pow_le_pow_right hq hj)
  have hb : ((p^i * q^j : ℕ) : ℝ) ≤ ((p : ℝ)*q)^K := by exact_mod_cast hpow
  have hw : u ≤ ((p : ℝ)*q)^K * ‖z a‖ := by
    rw [hv] at hc
    exact hc.trans (norm_nsmul_le.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  exact le_of_mul_le_mul_left ((depth_bound hp hq hu hu₀ hK).trans hw) (by positivity)

/-- Each disjoint square contributes its entire southwest quarter.
The height of the far-point test stays fixed during the induction. -/
theorem packing_count (hz : Orbit p q z) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : u ≤ 1) (hu₀ : 0 < u) (hB : 0 < B) (hK : 0 < K)
    (pack : Packing z u B P) (j : ℕ) (c : Site) (hc : u ≤ ‖z c‖) :
    (P : ℝ)^j * ((K : ℝ)+1)^2 ≤
      ∑ a ∈ box c (B^j*K), ReturnEntropy.far (depthRate p q u * K) (z a) := by
  let f (a : Site) := ReturnEntropy.far (depthRate p q u * K) (z a)
  have hf (a : Site) : 0 ≤ f a := by
    unfold f ReturnEntropy.far
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  change _ ≤ ∑ a ∈ box c (B^j*K), f a
  induction j generalizing c with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, one_mul]
    calc
      _ = ∑ _a ∈ quarter c K, (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_quarter]
        push_cast
        rfl
      _ ≤ ∑ a ∈ quarter c K, f a := by
        refine sum_le_sum fun a ha => ?_
        unfold f ReturnEntropy.far
        have hit : z a ∈ {x : UnitAddCircle | exp (-(depthRate p q u * K)) ≤ ‖x‖} :=
          southwest hz hp hq hu hu₀ hK hc ha
        rw [Set.indicator_of_mem hit]
        exact le_rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (quarter_subset c K) fun a _ _ => hf a
  | succ j ih =>
    obtain ⟨C, card, inside, sep⟩ := pack c hc (B^j*K) (by positivity)
    have sub : C.biUnion (fun a => box a (B^j*K)) ⊆ box c (B^(j+1)*K) := by
      intro a ha
      obtain ⟨b,hb,hab⟩ := mem_biUnion.mp ha
      rw [pow_succ', mul_assoc]
      exact (inside b hb).2 hab
    calc
      _ = ∑ _a ∈ C, (P : ℝ)^j * ((K : ℝ)+1)^2 := by
        rw [sum_const, nsmul_eq_mul, card, pow_succ', mul_assoc]
      _ ≤ ∑ b ∈ C, ∑ a ∈ box b (B^j*K), f a :=
        sum_le_sum fun b hb => ih b (inside b hb).1
      _ = ∑ a ∈ C.biUnion (fun b => box b (B^j*K)), f a := (sum_biUnion sep).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun a _ _ => hf a

end LatticeDefects
