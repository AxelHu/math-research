import TrigonometricGaps.WeightsFormula

/-!
# Positive weights and uniqueness on the prescribed nodes

Consecutive zero moments determine a vector up to scale. We prove this by
eliminating one node at a time and then use the prescribed total mass.
-/

noncomputable section

open TrigonometricGaps.Exchange

namespace TrigonometricGaps.Grid

/-- Unnormalized weight on a retained node. -/
def rawWeight (N k : ℕ) (l : Fin (N - k + 1)) : ℝ :=
  cosineWeight N k (node N k l.val)

/-- Normalization of W on the retained grid. -/
def weights (N k : ℕ) (l : Fin (N - k + 1)) : ℝ :=
  rawWeight N k l / ∑ i, rawWeight N k i

variable {N k : ℕ}

theorem rawWeight_pos (h : k < N) (l : Fin (N - k + 1)) :
    0 < rawWeight N k l :=
  cosineWeight_pos h (Nat.lt_succ_iff.mp l.isLt)

theorem totalWeight_pos (h : k < N) : 0 < ∑ i, rawWeight N k i :=
  Finset.sum_pos (fun i _ => rawWeight_pos h i) ⟨0, Finset.mem_univ _⟩

theorem weights_pos (h : k < N) (l : Fin (N - k + 1)) : 0 < weights N k l :=
  div_pos (rawWeight_pos h l) (totalWeight_pos h)

theorem weights_valid (h : k < N) : Valid N k (weights N k) := by
  refine ⟨fun l => (weights_pos h l).le, ?_, ?_⟩
  · simp only [weights, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (totalWeight_pos h).ne'
  · intro n hn hu
    let M : ℂ := ↑(∑ i, rawWeight N k i)
    calc
      (∑ l, (weights N k l : ℂ) * wave n (node N k l.val)) =
          (∑ l, (rawWeight N k l : ℂ) * wave n (node N k l.val)) * M⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold weights
        rw [Complex.ofReal_div, div_eq_mul_inv, mul_right_comm]
      _ = 0 := by
        unfold rawWeight
        rw [cosineWeight_zero h hn hu, zero_mul]

/-- Vanishing of the first card(s) moments at distinct points forces
every coefficient to vanish. Subtract z(j) times one row from the next
to remove point j, then recover its coefficient from the zeroth moment. -/
private theorem eliminate_moments {ι : Type*} [DecidableEq ι]
    (z : ι → ℂ) (hz : Function.Injective z) (s : Finset ι) (d : ι → ℂ)
    (mom : ∀ m < s.card, (∑ i ∈ s, d i * z i ^ m) = 0) :
    ∀ i ∈ s, d i = 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at mom
    let e : ι → ℂ := fun i => d i * (z i - z j)
    have smaller (m : ℕ) (hm : m < s.card) : (∑ i ∈ s, e i * z i ^ m) = 0 := by
      calc
        (∑ i ∈ s, e i * z i ^ m) =
            ∑ i ∈ insert j s, e i * z i ^ m := by
          rw [Finset.sum_insert hj]
          simp only [e, sub_self, mul_zero, zero_mul, zero_add]
        _ = (∑ i ∈ insert j s, d i * z i ^ (m + 1)) -
            (∑ i ∈ insert j s, d i * z i ^ m) * z j := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold e
          ring
        _ = 0 := by rw [mom (m + 1) (by omega), mom m (by omega), zero_mul, sub_zero]
    have rest (i : ι) (hi : i ∈ s) : d i = 0 := by
      have hne : z i ≠ z j := fun he => hj ((hz he) ▸ hi)
      exact (mul_eq_zero.mp (ih e smaller i hi)).resolve_right (sub_ne_zero.mpr hne)
    have key := mom 0 (Nat.zero_lt_succ _)
    simp only [Finset.sum_insert hj, pow_zero, mul_one, Finset.sum_eq_zero rest, add_zero] at key
    intro i hi
    rcases Finset.mem_insert.mp hi with he | hs
    · exact he ▸ key
    · exact rest i hs

/-- A pivot j need not have positive mass. Cross multiplication cancels it,
leaving exactly N-k nodes and the same number of consecutive moments. -/
theorem valid_cross {v w : Fin (N - k + 1) → ℝ} (hv : Valid N k v) (hw : Valid N k w)
    (j i : Fin (N - k + 1)) : v i * w j = w i * v j := by
  let x := fun l : Fin (N - k + 1) => node N k l.val
  let z := fun l => wave 1 (x l)
  let d := fun l =>
    ((v l : ℂ) * w j - (w l : ℂ) * v j) * wave (↑(k + 1 : ℕ)) (x l)
  let s := Finset.univ.erase j
  have hdj : d j = 0 := by simp [d, mul_comm (v j : ℂ)]
  have hcard : s.card = N - k := by
    rw [show s = Finset.univ.erase j from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]
  have mom (m : ℕ) (hm : m < s.card) : (∑ l ∈ s, d l * z l ^ m) = 0 := by
    rw [hcard] at hm
    have hn : k < k + 1 + m := by omega
    have hu : k + 1 + m ≤ N := by omega
    have he (l : Fin (N - k + 1)) :
        wave (↑(k + 1 + m : ℕ)) (x l) = wave (↑(k + 1 : ℕ)) (x l) * z l ^ m := by
      rw [Nat.cast_add, wave_add, wave_nat_eq_pow m]
    unfold s
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), hdj, zero_mul, sub_zero]
    calc
      (∑ l, d l * z l ^ m) =
          (∑ l, (v l : ℂ) * wave (↑(k + 1 + m : ℕ)) (x l)) * w j -
          (∑ l, (w l : ℂ) * wave (↑(k + 1 + m : ℕ)) (x l)) * v j := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [he]
        unfold d
        ring
      _ = 0 := by
        unfold x
        rw [hv.2.2 _ hn hu, hw.2.2 _ hn hu, zero_mul, zero_mul, sub_zero]
  have hdi : d i = 0 := by
    by_cases hij : i = j
    · exact hij ▸ hdj
    · exact eliminate_moments z (retained_waves_injective N k) s d mom i
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
  have hne : wave (↑(k + 1 : ℕ)) (x i) ≠ 0 := Complex.exp_ne_zero _
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdi).resolve_right hne)

/-- Summing the cross identities uses only the common mass one. -/
theorem valid_unique {v w : Fin (N - k + 1) → ℝ} (hv : Valid N k v) (hw : Valid N k w) :
    v = w := by
  funext j
  have h : (∑ i, v i * w j) = ∑ i, w i * v j :=
    Finset.sum_congr rfl fun i _ => valid_cross hv hw j i
  rw [← Finset.sum_mul, ← Finset.sum_mul, hv.2.1, hw.2.1, one_mul, one_mul] at h
  exact h.symm

/-- The positive, normalized nodal solution of the final-block equations.
This includes the empty product k = 0. -/
theorem weights_exist_unique (h : k < N) :
    ∃ w : Fin (N - k + 1) → ℝ, Valid N k w ∧ (∀ l, 0 < w l) ∧
      ∀ v, Valid N k v → v = w :=
  ⟨weights N k, weights_valid h, weights_pos h, fun _ hv => valid_unique hv (weights_valid h)⟩

end TrigonometricGaps.Grid
