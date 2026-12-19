import ConditionalPowers.GPCollisionBlocks
import ConditionalPowers.GPDirectionGrid
import ConditionalPowers.GPWordWeights

/-! A finite directional average at each scale with offsets independent
of the initial direction. Dense powers supply all the probes. -/

noncomputable section
namespace ConditionalPowers.GPGridAverage

open GaussianPins (project)
open Finset GPWords GPWordWeights GPDirectionGrid GPCollisionBlocks GPCollisions

variable {n : ℕ}

def Probes (q : Index n → ℕ) : Prop :=
  ∀ (j : Index n) (z : ℂ), ‖z‖ ≤ 50 → |scale n * project (spin (q j)) z| ≤ 100 →
    |scale n * z.re - index j * z.im| ≤ 250

theorem probes (n : ℕ) : ∃ q : Index n → ℕ, Probes q := by
  choose q h using (probe (n:=n))
  exact ⟨q,h⟩

theorem packing (S : Finset (Index n)) (w : ℕ)
    (h : ∀ j ∈ S, ∀ k ∈ S, |index j - index k| ≤ 2500 * (w : ℝ)) :
    S.card ≤ 2500*w + 1 := by
  rcases S.eq_empty_or_nonempty with e | non
  · simp [e]
  let j := S.min' non
  have jm : j ∈ S := S.min'_mem non
  have least (k : Index n) (hk : k ∈ S) : j.val ≤ k.val := S.min'_le k hk
  rw [← card_range (2500*w + 1)]
  apply card_le_card_of_injOn (fun k => k.val - j.val)
  · intro k hk
    have bound : index k ≤ index j + 2500 * (w : ℝ) := by
      linarith [abs_le.mp (h k hk j jm)]
    have le : k.val ≤ j.val + 2500*w := by
      unfold index at bound
      exact_mod_cast bound
    exact mem_range.mpr (show k.val - j.val < 2500*w + 1 by omega)
  intro k hk l hl e
  change k.val - j.val = l.val - j.val at e
  have hk' := least k hk
  have hl' := least l hl
  exact Fin.ext (by omega)

private theorem success {q : Index n → ℕ} (hq : Probes q) (v : Circle)
    (x y : Word n) (j : Index n)
    (h : |value (v * spin (q j)) x - value (v * spin (q j)) y| ≤ 100) :
    let z := (v : ℂ) * (point x - point y)
    |scale n * z.re - index j * z.im| ≤ 250 := by
  intro z
  apply hq j
  · unfold z
    rw [norm_mul,Circle.norm_coe,one_mul]
    exact (norm_sub_le _ _).trans (by linarith [bounded x,bounded y])
  have e : project (spin (q j)) z = project (v * spin (q j)) (point x - point y) := by
    unfold project z
    rw [Circle.coe_mul]
    congr 1
    ring
  rw [e,difference,mul_sub]
  exact h

theorem pair {q : Index n → ℕ} (hq : Probes q) (v : Circle) (x y : Word n) :
    (∑ j, near (v * spin (q j)) x y) ≤ 2501 * (weight n x y : ℝ) := by
  classical
  let S := univ.filter (fun j => |value (v * spin (q j)) x - value (v * spin (q j)) y| ≤ 100)
  have size : (∑ j, near (v * spin (q j)) x y) = (S.card : ℝ) := by
    unfold S
    rw [natCast_card_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : |value (v * spin (q j)) x - value (v * spin (q j)) y| ≤ 100 <;>
      simp [near,mark,h]
  rw [size]
  by_cases eq : x = y
  · subst y
    have h : (S.card : ℝ) ≤ scale n := by
      have c : S.card ≤ 125^n := by simpa [Index] using S.card_le_univ
      unfold scale
      exact_mod_cast c
    rw [diagonal,Nat.cast_pow,Nat.cast_ofNat]
    unfold scale at h
    linarith [pow_pos (show (0 : ℝ) < 125 by norm_num) n]
  have wide (j : Index n) (hj : j ∈ S) (k : Index n) (hk : k ∈ S) :
      |index j - index k| ≤ 2500 * (weight n x y : ℝ) := by
    let z := (v : ℂ) * (point x - point y)
    have nearj := success hq v x y j (mem_filter.mp hj).2
    have neark := success hq v x y k (mem_filter.mp hk).2
    have bound := diameter j k z nearj neark
    have hz : ‖z‖ = ‖point x - point y‖ := by
      unfold z
      rw [norm_mul,Circle.norm_coe,one_mul]
    rw [hz] at bound
    have a := mul_le_mul_of_nonneg_left (separated n x y eq) (abs_nonneg (index j - index k))
    have b := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) (weight n x y))
    linarith
  have card := packing S (weight n x y) wide
  exact_mod_cast (show S.card ≤ 2501 * weight n x y by have := positive n x y; omega)

theorem total {q : Index n → ℕ} (hq : Probes q) (v : Circle) :
    (∑ j, count n (v * spin (q j))) ≤ 10004 * ((169 : ℝ)^n)^2 := by
  have H (x : Word n) :
      (∑ j, ∑ y : Word n, near (v * spin (q j)) x y) ≤ 10004 * (169 : ℝ)^n := by
    rw [sum_comm]
    refine (sum_le_sum fun y _ => pair hq v x y).trans ?_
    rw [← mul_sum]
    linarith [budget n x]
  unfold count
  rw [sum_comm]
  refine (sum_le_sum fun x _ => H x).trans_eq ?_
  rw [sum_const,card_univ,GPWords.size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem uniform (n : ℕ) :
    ∃ q : Index n → ℕ, ∀ v : Circle, (∑ j, factor n (v * spin (q j))) ≤ 40016 := by
  obtain ⟨q,hq⟩ := probes n
  refine ⟨q,?_⟩
  intro v
  unfold factor
  rw [← sum_div,← mul_sum,div_le_iff₀ (by positivity)]
  linarith [total hq v]

end ConditionalPowers.GPGridAverage
