import BooleanThreshold.Universal

/-! The sharp pair term. The supremum of an increasing sequence is a
phase constant whose error at time n is at most twice the pair excess. -/

noncomputable section
namespace BooleanThreshold

open Real Filter Topology

def pairPhase (x : ℕ → ℝ) (n : ℕ) : ℝ := 1/x n + log (x n) - n

def phaseLimit (x : ℕ → ℝ) := ⨆ n, pairPhase x n

theorem pair_increment {a b : ℝ} (ha : 0 < a) (hu : a ≤ 1/2) (he : b = a-a^2) :
    1/a + log a + 1 ≤ 1/b + log b ∧
    1/b + log b + 2*b ≤ 1/a + log a + 2*a + 1 := by
  have hb : 0 < b := by nlinarith
  have hl := log_le_sub_one_of_pos (div_pos ha hb)
  have hr := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne'] at hl
  rw [log_div hb.ne' ha.ne'] at hr
  have e : 1/b - a/b = 1/a := by field_simp; nlinarith only [he]
  have f : b/a = 1-a := by field_simp; nlinarith only [he]
  have g : a/b - 1 - a ≤ 2*a^2 := by
    have e' : a/b - 1 - a = a^3/b := by field_simp; rw [he]; ring
    rw [e']
    apply (div_le_iff₀ hb).mpr
    have h : a/2 ≤ b := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a)]
  constructor <;> linarith only [hl,hr,e,f,g,he]

structure PairSequence (x : ℕ → ℝ) : Prop where
  first : 0 < x 0
  small : x 0 ≤ 1/2
  formula : ∀ n, x (n+1) = x n - (x n)^2

variable {x : ℕ → ℝ}

theorem PairSequence.bounds (h : PairSequence x) (n : ℕ) : 0 < x n ∧ x n ≤ 1/2 := by
  induction n with
  | zero => exact ⟨h.first,h.small⟩
  | succ n ih => rw [h.formula]; constructor <;> nlinarith only [ih.1,ih.2]

theorem PairSequence.mono (h : PairSequence x) : Monotone (pairPhase x) := by
  apply monotone_nat_of_le_succ
  intro n
  have hb := h.bounds n
  have he := (pair_increment hb.1 hb.2 (h.formula n)).1
  unfold pairPhase
  rw [Nat.cast_succ]
  linarith only [he]

theorem PairSequence.anti (h : PairSequence x) :
    Antitone (fun n => pairPhase x n + 2*x n) := by
  apply antitone_nat_of_succ_le
  intro n
  have hb := h.bounds n
  have he := (pair_increment hb.1 hb.2 (h.formula n)).2
  unfold pairPhase
  rw [Nat.cast_succ]
  linarith only [he]

theorem PairSequence.bracket (h : PairSequence x) (n : ℕ) :
    ∀ m, pairPhase x m ≤ pairPhase x n + 2*x n := by
  intro m
  rcases le_total m n with hm|hm
  · linarith only [h.mono hm, (h.bounds n).1]
  · have he : pairPhase x m + 2*x m ≤ pairPhase x n + 2*x n := h.anti hm
    linarith only [he,(h.bounds m).1]

theorem PairSequence.bounded (h : PairSequence x) : BddAbove (Set.range (pairPhase x)) := by
  refine ⟨pairPhase x 0 + 2*x 0, ?_⟩
  rintro _ ⟨m,rfl⟩
  exact h.bracket 0 m

theorem PairSequence.error (h : PairSequence x) (n : ℕ) :
    pairPhase x n ≤ phaseLimit x ∧ phaseLimit x ≤ pairPhase x n + 2*x n :=
  ⟨le_ciSup h.bounded n, ciSup_le (h.bracket n)⟩

theorem PairSequence.limit (h : PairSequence x) :
    Tendsto (pairPhase x) atTop (𝓝 (phaseLimit x)) :=
  tendsto_atTop_ciSup h.mono h.bounded

theorem PairSequence.reciprocal (h : PairSequence x) :
    Tendsto (fun n => 1/x n) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  have h₁ := h.mono (Nat.zero_le n)
  have h₂ := log_le_sub_one_of_pos (one_div_pos.mpr h.first)
  rw [log_div one_ne_zero h.first.ne',log_one] at h₂
  have h₃ := log_le_sub_one_of_pos (h.bounds n).1
  unfold pairPhase at h₁
  rw [Nat.cast_zero] at h₁
  linarith only [h₁,h₂,h₃,(h.bounds n).2]

theorem PairSequence.scale (h : PairSequence x) :
    Tendsto (fun n : ℕ => (n:ℝ)*x n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n => log (1/x n) / (1/x n)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.reciprocal
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub hlog).sub
    (h.limit.div_atTop h.reciprocal)
  rw [sub_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards with n
  have hn := (h.bounds n).1
  unfold pairPhase
  rw [log_div one_ne_zero hn.ne',log_one]
  field_simp
  ring

theorem PairSequence.sharp (h : PairSequence x) :
    Tendsto (fun n => 1/x n - (n:ℝ) - log n) atTop (𝓝 (phaseLimit x)) := by
  have ht := h.limit.sub (h.scale.log one_ne_zero)
  rw [log_one,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  unfold pairPhase
  rw [log_mul (by exact_mod_cast hn : (n:ℝ) ≠ 0) (h.bounds n).1.ne']
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Weights ι} {p : ℝ} {i j : ι}

theorem Marginals.pair_sequence (hμ : Marginals μ p) (hne : i ≠ j)
    (hpos : 0 < excess μ p {i,j}) : PairSequence (fun n => excess (orbit μ n) p {i,j}) := by
  refine ⟨hpos, ?_, hμ.pair_recurrence hne⟩
  simpa using hμ.pair_bound hne 0

theorem Marginals.pair_sharp (hμ : Marginals μ p) (hne : i ≠ j)
    (hpos : 0 < excess μ p {i,j}) :
    ∃ θ : ℝ, Tendsto (fun n => 1 / excess (orbit μ n) p {i,j} - (n:ℝ) - log n)
      atTop (𝓝 θ) :=
  ⟨_, (hμ.pair_sequence hne hpos).sharp⟩

end BooleanThreshold
