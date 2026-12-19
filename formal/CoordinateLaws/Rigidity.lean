import CoordinateLaws.TangentScore

/-! At any maximizer, each retained count is the unique integer maximizer
of the corresponding one-variable gain. This does not assert uniqueness
of the optimal table when two score lines cross. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι]

def Feasible (c d : ι → ℕ) : Prop := (∀ i, d i ≤ c i) ∧ 0 < mass d

def Maximizes (q : ℝ) (c d : ι → ℕ) : Prop :=
  Feasible c d ∧ ∀ e, Feasible c e → score q c e ≤ score q c d

theorem improve_strict {q : ℝ} (hq : 0 ≤ q) (c : ι → ℕ) {d e : ι → ℕ}
    (hd : 0 < mass d) (hne : mass d ≠ mass e)
    (h : ∀ i, gain q (meanLog d) (d i) ≤ gain q (meanLog d) (e i)) :
    score q c d < score q c e := by
  have he := (improve hq c hd h).1
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_gain q _ hd, sub_self, mul_zero, add_zero, mul_one,
    sum_gain q _ he, mul_comm (mass e)] at hs
  have hratio := (div_le_iff₀ he).mpr hs
  have hlog := log_lt_sub_one_of_pos (div_pos hd he) (div_ne_one_of_ne hne)
  rw [log_div hd.ne' he.ne'] at hlog
  rw [score_eq, score_eq]
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 1 + q)).mpr
  linarith only [hratio, hlog]

theorem strict_gain {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ}
    (hd : Maximizes q c d) (i : ι) {n : ℕ} (hn : n ≤ c i) (hne : n ≠ d i) :
    gain q (meanLog d) n < gain q (meanLog d) (d i) := by
  classical
  by_contra! h
  let e : ι → ℕ := fun j => if j = i then n else d j
  have he : ∀ j, e j ≤ c j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [e] using hn
    · simpa [e, hji] using hd.1.1 j
  have hstep : ∀ j, gain q (meanLog d) (d j) ≤ gain q (meanLog d) (e j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [e] using h
    · simp [e, hji]
  have hmass : mass d ≠ mass e := by
    have hrest : (∑ j ∈ univ.erase i, (e j : ℝ)) =
        ∑ j ∈ univ.erase i, (d j : ℝ) := by
      apply sum_congr rfl
      intro j hj
      simp [e, (mem_erase.mp hj).1]
    unfold mass
    rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ (fun j => (e j : ℝ)) (mem_univ i), hrest]
    simpa only [e, if_pos rfl, ne_eq, add_right_inj, Nat.cast_inj] using Ne.symm hne
  have hpos := (improve hq c hd.1.2 hstep).1
  exact (not_lt_of_ge (hd.2 e ⟨he, hpos⟩)) (improve_strict hq c hd.1.2 hmass hstep)

theorem unique_step {q : ℝ} (hq : 0 ≤ q) {c d e : ι → ℕ}
    (hd : Maximizes q c d) (he : ∀ i, e i ≤ c i)
    (h : ∀ i, gain q (meanLog d) (d i) ≤ gain q (meanLog d) (e i)) :
    d = e := by
  funext i
  by_contra hne
  exact (not_lt_of_ge (h i)) (strict_gain hq hd i (he i) (Ne.symm hne))

end CoordinateLaws.Optimal
