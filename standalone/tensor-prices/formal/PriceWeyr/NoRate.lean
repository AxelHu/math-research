module

public import PriceWeyr.Model

/-!
# Arbitrary target sequences and the absence of a universal faster rate

For a nonmonotone target the exact criterion is domination by a summable
nonnegative antitone sequence. The upper envelope supplies that majorant
without any nesting hypothesis on observations. We also construct a
single price escaping any proposed improvement on the reciprocal rate.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

open Filter Topology

variable {ι M : Type*} [AddCommMonoid M]
variable {w : M →+ (ι →₀ ℤ)} {d level : ι → ℕ} {obs : ℕ → M → M → Prop}
variable {P : (M →+ ℝ) → Prop} {C : ℝ}

/-- The least antitone majorant need not be given in advance. -/
theorem arbitrary_domination_iff (p : BlindPairs w d obs) (o : Observations w d level obs)
    (upper : ∀ F, P F → ∃ B, Chart w F d B)
    (r : Realizes w d P C) (hC : 0 < C) (u : ℕ → ℝ) :
    (∃ F, P F ∧ ∃ c : ℝ, 0 < c ∧ ∀ h, c * u h ≤ worst w F d obs h) ↔
    (∃ v : ℕ → ℝ, (∀ h, 0 ≤ v h) ∧ Antitone v ∧ Summable v ∧ ∀ h, u h ≤ v h) := by
  constructor
  · rintro ⟨F,hF,c,hc,hle⟩
    obtain ⟨B,hB⟩ := upper F hF
    obtain ⟨_,a,e,_⟩ := hB.expansion p.unbounded
    refine ⟨fun h => envelope level a h / c, fun h =>
      div_nonneg (envelope_nonneg _ _ h) hc.le, ?_, ?_, ?_⟩
    · intro i j hij
      exact div_le_div_of_nonneg_right (envelope_antitone o.positive e.summable hij) hc.le
    · exact (envelope_summable o.positive e.summable).div_const c
    · intro h
      rw [le_div_iff₀ hc, mul_comm]
      exact (hle h).trans (e.worst_le o h)
  · rintro ⟨v,hv,hm,hs,hle⟩
    obtain ⟨F,hF,c,hc,hw⟩ := (domination_iff p o upper r hC hv hm).mpr hs
    exact ⟨F, hF, c, hc, fun h => (mul_le_mul_of_nonneg_left (hle h) hc.le).trans (hw h)⟩

/-- An explicit witness sequence for the failure of any proposed
asymptotic rate. The selected indices need not be monotone. -/
private theorem escape {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ v : ℕ → ℝ, (∀ h, 0 ≤ v h) ∧ Antitone v ∧ Summable v ∧
      ∀ s : ℕ, ∃ h ≥ s, (s : ℝ) * |ε h| < ((h : ℝ)+1) * v h := by
  let a (s : ℕ) : ℝ := (1/2 : ℝ)^s
  have ha (s : ℕ) : 0 < a s := by unfold a; positivity
  have hs : Summable fun s => |a s| := by
    simp only [abs_of_pos (ha _)]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have pick (s : ℕ) : ∃ h ≥ s, (s : ℝ) * |ε h| < a s := by
    have ht := hε.abs.const_mul (s : ℝ)
    rw [abs_zero,mul_zero] at ht
    exact ((eventually_ge_atTop s).and (ht.eventually_lt_const (ha s))).exists
  choose k hk hu using pick
  let l (s : ℕ) := k s + 1
  have hl (s : ℕ) : 0 < l s := Nat.succ_pos _
  refine ⟨envelope l a, envelope_nonneg _ _, envelope_antitone hl hs,
    envelope_summable hl hs, fun s => ⟨k s,hk s,(hu s).trans_le ?_⟩⟩
  have hterm : term l a s (k s) ≤ envelope l a (k s) :=
    (term_summable hl hs _).le_tsum s (fun i _ => term_nonneg _ _ i _)
  rw [term, ite_eq_left (show k s < 2 * l s by unfold l; omega), abs_of_pos (ha s),
    show (l s : ℝ) = (k s : ℝ) + 1 by simp [l]] at hterm
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hterm

/-- For every ε tending to zero one price beats every multiple of
|ε(h)|/(h+1) at arbitrarily large indices. -/
theorem no_universal_rate (p : BlindPairs w d obs) (o : Observations w d level obs)
    (upper : ∀ F, P F → ∃ B, Chart w F d B)
    (r : Realizes w d P C) (hC : 0 < C) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ F, P F ∧ ∀ A : ℝ, ∃ᶠ h in atTop, A * |ε h| < ((h : ℝ)+1) * worst w F d obs h := by
  obtain ⟨v,hv,hm,hs,he⟩ := escape hε
  obtain ⟨F,hF,c,hc,hw⟩ := (domination_iff p o upper r hC hv hm).mpr hs
  refine ⟨F,hF,fun A => frequently_atTop.mpr fun n => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (A / c)
  let s := max n j
  obtain ⟨h,hh,hlt⟩ := he s
  have hsc : A ≤ c * (s : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ hc]
    exact hj.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨h, (le_max_left _ _).trans hh, ?_⟩
  refine (mul_le_mul_of_nonneg_right hsc (abs_nonneg _)).trans_lt ?_
  rw [mul_assoc]
  refine (mul_lt_mul_of_pos_left hlt hc).trans_le ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hw h) (by positivity)

end PhasePrices.Weyr
