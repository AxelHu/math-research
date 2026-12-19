import CoordinateLaws.CapSecants
import CoordinateLaws.OrderCrossings

/-! The secant criterion tests uniqueness among all feasible subtables.
The interval is in the original order q. Only the input counts are assumed positive. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℕ} {k : ℕ}

def capLog (c : ι → ℕ) (k : ℕ) : ℝ := log (mass (cap c k))
def capEntropy (c : ι → ℕ) (k : ℕ) : ℝ := entropy (cap c k)

theorem capLog_strict (c : ι → ℕ) :
    StrictMonoOn (capLog c) (levels c : Set ℕ) := by
  intro i hi j hj hij
  have hp : 0 < mass (cap c i) := by
    simpa [candidate] using (candidate_feasible 0 (c := c) hi).2
  obtain ⟨l, _, hl⟩ := univ.exists_mem_eq_sup univ_nonempty c
  have hjl := (mem_Icc.mp (show j ∈ levels c from hj)).2.trans_eq hl
  apply log_lt_log hp
  apply sum_lt_sum
  · intro m _
    exact Nat.cast_le.mpr (min_le_min_left (c m) hij.le)
  refine ⟨l, mem_univ l, ?_⟩
  simp only [cap, min_eq_right (hij.le.trans hjl), min_eq_right hjl, Nat.cast_lt]
  exact hij

omit [Nonempty ι] in
theorem cap_rescale {q : ℝ} (hq : q < 1) (c : ι → ℕ) (k : ℕ) :
    logValue q (cap c k) =
      (1 - q) * (capEntropy c k + q / (1 - q) * capLog c k) := by
  rw [mul_add, ← mul_assoc (1 - q), mul_div_cancel₀ q (sub_pos.mpr hq).ne']
  unfold capLog capEntropy entropy logValue
  ring

theorem unique_cap_iff (hc : ∀ i, 0 < c i) (hk : k ∈ levels c)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∀ d, Maximizes q c d ↔ d = cap c k) ↔
    Supports (levels c) (capLog c) (capEntropy c) k (q / (1 - q)) := by
  have hmem (i : ℕ) (hi : i ∈ levels c) : cap c i ∈ pool c :=
    mem_union.mpr (Or.inl (mem_image.mpr ⟨i, hi, rfl⟩))
  have hlt (i : ℕ) : logValue q (cap c i) < logValue q (cap c k) ↔
      capEntropy c i + q / (1 - q) * capLog c i <
      capEntropy c k + q / (1 - q) * capLog c k := by
    rw [cap_rescale hq', cap_rescale hq', mul_lt_mul_iff_right₀ (sub_pos.mpr hq')]
  constructor
  · intro h i hi hine
    have hm := (h _).mpr rfl
    apply (hlt i).mp
    apply (raw_max hq hm (hmem i hi)).lt_of_ne
    intro he
    have heq := (h _).mp (max_of_equal hq hm (hmem i hi) he.symm)
    exact hine ((capLog_strict c).injOn hi hk (congrArg (fun d => log (mass d)) heq))
  intro h
  have only (d : ι → ℕ) (hd : Maximizes q c d) : d = cap c k := by
    obtain ⟨i, hi, rfl⟩ := optimal_cap hq hq'.le hd
    by_cases he : i = k
    · rw [he]
    exact False.elim ((not_lt_of_ge (raw_max hq hd (hmem k hk))) ((hlt i).mpr (h i hi he)))
  obtain ⟨_, _, hm⟩ := finite_maximum hq hc
  intro d
  refine ⟨only d, fun hd => ?_⟩
  rwa [hd, ← only _ hm]

def LeadsBelow (c : ι → ℕ) (k : ℕ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    ∀ q : ℝ, a < q → q < b → ∀ d, Maximizes q c d ↔ d = cap c k

theorem leadsBelow_iff (hc : ∀ i, 0 < c i) (hk : k ∈ levels c) :
    LeadsBelow c k ↔ Separated (levels c) (capLog c) (capEntropy c) k := by
  constructor
  · rintro ⟨a,b,ha,hab,hb,h⟩
    obtain ⟨q,haq,hqb⟩ := exists_between hab
    have hq := ha.trans_lt haq
    have hq' := hqb.trans_le hb
    exact ((unique_cap_iff hc hk hq.le hq').mp (h q haq hqb)).separated
      (div_pos hq (sub_pos.mpr hq')) (capLog_strict c) hk
  intro h
  obtain ⟨a,b,ha,hab,h⟩ := h.interval (capLog_strict c) hk
  have ha' : 0 < 1 + a := by linarith
  have hb' : 0 < 1 + b := by linarith
  have h₀ := div_nonneg ha ha'.le
  have h₁ : b / (1 + b) ≤ 1 := (div_le_iff₀ hb').mpr (by linarith)
  refine ⟨_, _, h₀, (div_lt_div_iff₀ ha' hb').mpr (by linarith), h₁, ?_⟩
  intro q haq hqb
  have hq := h₀.trans haq.le
  have hq' := hqb.trans_le h₁
  apply (unique_cap_iff hc hk hq hq').mpr
  apply h
  · rw [lt_div_iff₀ (sub_pos.mpr hq')]
    linarith only [(div_lt_iff₀ ha').mp haq]
  rw [div_lt_iff₀ (sub_pos.mpr hq')]
  linarith only [(lt_div_iff₀ hb').mp hqb]

end CoordinateLaws.Optimal
