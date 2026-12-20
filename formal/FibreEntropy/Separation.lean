import FibreEntropy.Reading
import TwoStrips.Capture

/-!
# Carry equality on one record separates every fibre, with a perturbation

The integers below are the roundoff terms in the three-point relation.
All real inputs are allowed. In particular the statement does not reduce
a pair of numerators before choosing its sites.
-/

open TwoStrips Real

namespace FibreEntropy
noncomputable section

variable {P a d N : ℕ} {x y θ : ℝ} {B : Sites}

def raw (P a : ℕ) (x : ℝ) : GridValues :=
  fun i j => (-(P : ℝ))^i * (-((a*P+1 : ℕ) : ℝ))^j * x

def carry (P a : ℕ) (x : ℝ) (q : ℕ × ℕ) : ℤ :=
  let Y := raw P a x
  round (Y q.1 q.2) + round (Y q.1 (q.2+1)) - (a : ℤ)*round (Y (q.1+1) q.2)

theorem raw_heat (P a : ℕ) (x : ℝ) (i j : ℕ) : Heat a (raw P a x) i j := by
  unfold Heat raw
  rw [pow_succ, pow_succ]
  push_cast
  ring

theorem carry_identity (P a : ℕ) (x : ℝ) (i j : ℕ) :
    (carry P a x (i,j) : ℝ) =
      (a : ℝ)*orbitGrid P (a*P+1) x (i+1) j -
      (orbitGrid P (a*P+1) x i j + orbitGrid P (a*P+1) x i (j+1)) := by
  have h := raw_heat P a x i j
  simp only [carry, orbitGrid, centered, raw, Heat, Int.cast_sub,
    Int.cast_add, Int.cast_mul, Int.cast_natCast] at h ⊢
  linarith

def difference (P a : ℕ) (x y θ : ℝ) : GridValues :=
  fun i j => orbitGrid P (a*P+1) x i j - orbitGrid P (a*P+1) y i j - raw P a θ i j

theorem difference_lifts (P a : ℕ) (x y θ : ℝ) :
    Lifts (-(P : ℤ)) (-((a*P+1 : ℕ) : ℤ)) (x-y-θ) (difference P a x y θ) := by
  intro i j
  obtain ⟨m,hm⟩ := orbit_lifts P (a*P+1) x i j
  obtain ⟨n,hn⟩ := orbit_lifts P (a*P+1) y i j
  refine ⟨m-n, ?_⟩
  rw [Int.cast_sub, ← hm, ← hn]
  simp only [difference, raw, Int.cast_neg, Int.cast_natCast]
  ring

theorem difference_heat {i j : ℕ} (h : carry P a x (i,j) = carry P a y (i,j)) :
    Heat a (difference P a x y θ) i j := by
  have he := congrArg (fun m : ℤ => (m : ℝ)) h
  dsimp only at he
  rw [carry_identity, carry_identity] at he
  have hr := raw_heat P a θ i j
  unfold Heat at hr ⊢
  unfold difference
  linarith

theorem difference_bound (ha : 2 ≤ a) {i j : ℕ} (hij : i+j ≤ N)
    (ht : ((a*P+1 : ℕ) : ℝ)^N * |θ| ≤ 1) :
    |difference P a x y θ i j| ≤ 2 := by
  have hu := iterate_le (show P ≤ a*P+1 by nlinarith) (by omega)
    (ij := (i,j)) hij
  have hu' : (P : ℝ)^i * ((a*P+1 : ℕ) : ℝ)^j ≤ ((a*P+1 : ℕ) : ℝ)^N := by
    exact_mod_cast hu
  have hraw : |raw P a θ i j| ≤ 1 := by
    rw [raw, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_neg, Nat.abs_cast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hu' (abs_nonneg _)).trans ht
  unfold difference
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hraw).trans ?_)
  unfold orbitGrid
  exact (add_le_add (add_le_add (abs_centered _) (abs_centered _)) le_rfl).trans
    (by norm_num)

def Separates (P a d : ℕ) (B : Sites) : Prop :=
  ∀ (x y θ : ℝ) (N : ℕ), (∀ q ∈ B, q.1+q.2 ≤ N) →
    ((a*P+1 : ℕ) : ℝ)^N * |θ| ≤ 1 →
    IntegralReal ((d : ℝ)*(x-y-θ)) →
    (∀ q ∈ B, carry P a x q = carry P a y q) → IntegralReal (x-y-θ)

theorem separating_record (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hU : d.Coprime P) (hcrit : a = 2 → d.Coprime (P+1)) :
    ∃ B : Sites, (B.card : ℝ) ≤ 100000000000*side a d^2 ∧
      (∀ p ∈ B, ((p.1+p.2+1 : ℕ) : ℝ) ≤ 40000000*side a d^2) ∧
      Separates P a d B := by
  obtain ⟨B,hc,ho,h⟩ := universal_record ha hd hU hcrit
  refine ⟨B,hc,ho,?_⟩
  intro x y θ N hN ht hz he
  apply h _ _ (difference_lifts P a x y θ) hz
  intro q hq
  exact ⟨difference_heat (he q hq), difference_bound ha (hN q hq) ht⟩

theorem Separates.exact (h : Separates P a d B)
    (hz : IntegralReal ((d : ℝ)*(x-y)))
    (he : ∀ q ∈ B, carry P a x q = carry P a y q) : IntegralReal (x-y) := by
  let f : ℕ × ℕ → ℕ := fun q => q.1+q.2
  simpa using h x y 0 (B.sup f) (fun q hq => Finset.le_sup (f := f) hq)
    (by simp) (by simpa using hz) he

end
end FibreEntropy
