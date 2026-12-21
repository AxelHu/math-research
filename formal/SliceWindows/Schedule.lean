import SliceWindows.Conditional

/-!
# Actual epoch minima and a pathwise uniform limit

The adaptive choices of lengths are quantified inside the pathwise
conclusion.  The envelope is fixed before the sample is drawn.
-/

open Finset Filter Topology

noncomputable section

namespace SliceWindows

lemma epoch_nonempty (j : ℕ) :
    (Ico (2^j) (2^(j+1)) : Finset ℕ).Nonempty :=
  ⟨2^j, mem_Ico.mpr ⟨le_rfl,pow_lt_pow_right₀ (by decide) (by omega)⟩⟩

def minima (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  (Ico (2^j) (2^(j+1))).inf' (epoch_nonempty j) w

theorem minima_spec (w : ℕ → ℕ) : EpochMin w (minima w) where
  lower h h' := inf'_le w (mem_Ico.mpr ⟨h,h'⟩)
  attained j := by
    obtain ⟨n,hn,hw⟩ := exists_mem_eq_inf' (epoch_nonempty j) w
    exact ⟨n,(mem_Ico.mp hn).1,(mem_Ico.mp hn).2,hw.symm⟩

theorem monotone_minima_iff {w : ℕ → ℕ} (hw : Monotone w) :
    Admissible (minima w) ↔ AboveLogLog w := by
  have he := minima_spec w
  have hm : minima w = fun j => w (2^j) := by
    funext j
    obtain ⟨n,hn,_,h⟩ := he.attained j
    exact le_antisymm (he.lower le_rfl (pow_lt_pow_right₀ (by decide) (by omega)))
      ((hw hn).trans h.le)
  rw [hm]
  exact monotone_window_iff hw

variable {b : ℕ → ℕ}

theorem Admissible.grows (hb : Admissible b) : Tendsto b atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  have ht := (tendsto_order.1 (hb 1 one_pos).tendsto_atTop_zero).2
    _ (Real.exp_pos (-(m:ℝ)))
  filter_upwards [ht] with j hj
  have h := Real.exp_lt_exp.mp hj
  exact_mod_cast (show (m:ℝ) ≤ b j by linarith)

theorem Admissible.clipped (hb : Admissible b) : Admissible (fun j => min (b j) j) := by
  intro a ha
  have hg : Summable (fun j : ℕ => Real.exp (-a * j)) := by
    convert summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (by linarith)) using 1
    ext j
    rw [mul_comm, Real.exp_nat_mul]
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ ((hb a ha).add hg)
  intro j
  dsimp only
  rcases le_total (b j) j with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem epoch_eventually {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∀ᶠ j : ℕ in atTop, ∀ n ≥ 2^j, p n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with j hj n hn
  exact hN n (hj.trans (Nat.lt_two_pow_self.le.trans hn))

def AtCost (b : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, 2^j ≤ n → n < 2^(j+1) →
    ∀ l : ℕ, 1 ≤ l → b j ≤ l → l ≤ n → g n l ≤ δ*n*l

def UniformCost (b : ℕ → ℕ) (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → AtCost b g δ

/-- An eventually valid choice of window lengths. -/
def Fits (w b : ℕ → ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 1 ≤ w n ∧ b n.log2 ≤ w n ∧ w n ≤ n

theorem fits_minima {w : ℕ → ℕ} (hw : ∀ n ≥ 1, 1 ≤ w n ∧ w n ≤ n) :
    Fits w (minima w) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ⟨(hw n hn).1,(minima_spec w).lower (Nat.log2_self_le (by omega))
    Nat.lt_log2_self,(hw n hn).2⟩

variable {g : ℕ → ℕ → ℝ}

theorem AtCost.mono {δ δ' : ℝ} (h : AtCost b g δ) (hd : δ ≤ δ') :
    AtCost b g δ' := by
  filter_upwards [h] with j hj n hn hn' l hl hb' hl'
  exact (hj n hn hn' l hl hb' hl').trans (by gcongr)

theorem UniformCost.tendsto (h : UniformCost b g) (hg : ∀ n l, 0 ≤ g n l)
    {w : ℕ → ℕ} (hw : Fits w b) :
    Tendsto (fun n : ℕ => g n (w n) / (w n) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
  · exact Eventually.of_forall fun n =>
      ha.trans_le (div_nonneg (div_nonneg (hg n (w n)) (by positivity)) (by positivity))
  · obtain ⟨J,hJ⟩ := eventually_atTop.1 (h (a/2) (by linarith))
    filter_upwards [hw, eventually_ge_atTop (2^J : ℕ)] with n hn hn'
    have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn'
    have hj := (Nat.le_log2 hn0.ne').2 hn'
    have hle := hJ n.log2 hj n (Nat.log2_self_le hn0.ne') Nat.lt_log2_self
      (w n) hn.1 hn.2.1 hn.2.2
    apply lt_of_le_of_lt _ (show a/2 < a by linarith)
    exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).2
      ((div_le_iff₀ (by exact_mod_cast (show 0 < w n from hn.1) : (0:ℝ) < w n)).2 hle)

end SliceWindows
