import EntropyIncidence.Bounds

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A table of incidences. Rows may be empty and an admissible law need not
charge every permitted entry. -/
def Fits (R : ι → Finset κ) (w : ι → κ → ℝ) : Prop :=
  ∀ i, active (w i) ⊆ R i

variable {R : ι → Finset κ} {i : ι}

def singleRow (R : ι → Finset κ) (i : ι) (a : ι) (b : κ) : ℝ :=
  if a = i then (if b ∈ R i then ((R i).card : ℝ)⁻¹ else 0) else 0

omit [Fintype ι] in
theorem row_single (hi : (R i).Nonempty) (a : ι) :
    rows (singleRow R i) a = if a = i then 1 else 0 := by
  have hn : ((R i).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hi).ne'
  by_cases ha : a = i
  · simp only [rows, singleRow, ha, if_true, ← Finset.sum_filter]
    have he : Finset.univ.filter (fun b => b ∈ R i) = R i := by ext; simp
    rw [he, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn]
  simp [rows, singleRow, ha]

omit [Fintype ι] in
theorem single_fits (R : ι → Finset κ) (i : ι) : Fits R (singleRow R i) := by
  intro a b hb
  rw [mem_active] at hb
  by_cases h : a = i
  · subst a
    by_contra hh
    simp [singleRow, hh] at hb
  simp [singleRow, h] at hb

theorem single_law (hi : (R i).Nonempty) : Joint (singleRow R i) := by
  refine ⟨fun a b => ?_, ?_⟩
  · unfold singleRow
    split_ifs <;> positivity
  change ∑ a, rows (singleRow R i) a = 1
  simp [row_single hi]

theorem single_gain (hi : (R i).Nonempty) {o : Option ℝ} (ho : Allowed o) :
    log ((R i).card : ℝ) ≤
        entropy o (cols (singleRow R i)) - entropy o (rows (singleRow R i)) := by
  have h := single_law hi
  have hc (j : κ) : cols (singleRow R i) j ≤ ((R i).card : ℝ)⁻¹ := by
    simp only [cols, singleRow, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split <;> first | exact le_rfl | positivity
  have hr : active (rows (singleRow R i)) ⊆ {i} := by
    intro a ha
    rw [mem_active, row_single hi] at ha
    by_contra he
    simp only [Finset.mem_singleton] at he
    simp [he] at ha
  have hr' : ((active (rows (singleRow R i))).card : ℝ) ≤ 1 := by
    have hh := Finset.card_le_card hr
    rw [Finset.card_singleton] at hh
    exact_mod_cast hh
  have hu := h.rowLaw.support_bound zero_lt_one hr' ho
  have hl := h.colLaw.entropy_floor hc o
  rw [log_one] at hu
  rw [log_inv, neg_neg] at hl
  linarith only [hl, hu]

/-- One maximizing law and the sharp upper bound, simultaneously for every order. -/
theorem one_time (R : ι → Finset κ) (h : ∃ i, (R i).Nonempty) :
    ∃ i : ι, (R i).Nonempty ∧ (∀ a, (R a).card ≤ (R i).card) ∧
      ∃ w : ι → κ → ℝ, Joint w ∧ Fits R w ∧
        ∀ o : Option ℝ, Allowed o →
        entropy o (cols w) - entropy o (rows w) = log ((R i).card : ℝ) ∧
        ∀ v : ι → κ → ℝ, Joint v → Fits R v →
          entropy o (cols v) - entropy o (rows v) ≤ log ((R i).card : ℝ) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun x => (R x).card)
    ⟨a, Finset.mem_univ _⟩
  have hm (x : ι) : (R x).card ≤ (R i).card := hi x (Finset.mem_univ _)
  have hn : 0 < (R i).card := (Finset.card_pos.mpr ha).trans_le (hm a)
  have hr := Finset.card_pos.mp hn
  refine ⟨i, hr, hm, singleRow R i, single_law hr, single_fits _ _, fun o ho => ?_⟩
  suffices hupper : ∀ v : ι → κ → ℝ, Joint v → Fits R v →
      entropy o (cols v) - entropy o (rows v) ≤ log ((R i).card : ℝ) from
    ⟨le_antisymm (hupper _ (single_law hr) (single_fits _ _)) (single_gain hr ho), hupper⟩
  intro v hv hf
  exact incidence hv (by exact_mod_cast hn) (fun x => by
    exact_mod_cast (Finset.card_le_card (hf x)).trans (hm x)) ho

end EntropyIncidence
