import SliceWindows.Schedule

/-!
# Two-sided information when the projected dimension is full

The total lower bound follows from exact source information and an upper
bound for the information of the scalar observation.  Windows of length
at most 2j in epoch j suffice, since the longer ones split exactly.
-/

open Finset Filter Topology

noncomputable section

namespace SliceWindows

variable {u : ℕ → ℝ} {t c δ : ℝ} {n l j : ℕ}

/-- All increments in the middle interval occur l times. -/
lemma sliding_sum_ge (hu : ∀ i, i < n → 0 ≤ u i) (hl : 2*l ≤ n) :
    (l:ℝ) * segment u l (n-2*l) ≤ ∑ i ∈ starts n l, segment u i l := by
  unfold segment
  rw [sum_comm (s := starts n l)]
  calc
    _ = ∑ _k ∈ range l, ∑ i ∈ range (n-2*l), u (l+i) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      have hi : Set.InjOn (fun i : ℕ => l-k+i) ↑(range (n-2*l)) :=
        fun _ _ _ _ h => Nat.add_left_cancel h
      have hsub : (range (n-2*l)).image (fun i => l-k+i) ⊆ starts n l := by
        intro p hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        have := mem_range.mp hi
        exact mem_starts.mpr (by omega)
      have h := sum_le_sum_of_subset_of_nonneg (f := fun i => u (i+k))
        hsub (fun i h _ => hu _ (by have := mem_starts.mp h; omega))
      rw [sum_image hi] at h
      apply le_trans _ h
      exact sum_le_sum fun i _ => le_of_eq (congrArg u (by omega))

lemma absCost_identity (u : ℕ → ℝ) (c : ℝ) (n l : ℕ) :
    absCost u c n l = 2 * upperCost u c n l +
      (starts n l).card * (c*l) - ∑ i ∈ starts n l, segment u i l := by
  have h : ∀ i, |segment u i l - c*l| =
      2 * max (segment u i l - c*l) 0 + c*l - segment u i l := by
    intro i
    by_cases h : 0 ≤ segment u i l - c*l
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_nonpos (le_of_not_ge h)]
      ring
  simp only [absCost,h,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,upperCost]
  ring

theorem short_absolute (hu : ∀ i, i < n → 0 ≤ u i) (hc : 0 ≤ c)
    (hl : 1 ≤ l) (hlen : 2*l ≤ n)
    (hlow : c*n - 3*δ*n ≤ segment u l (n-2*l))
    (hup : upperCost u c n l ≤ δ*n*l) :
    absCost u c n l ≤ 5*δ*n*l := by
  have hcard : ((starts n l).card : ℝ) ≤ n := by
    exact_mod_cast (show (starts n l).card ≤ n by simp [starts]; omega)
  rw [absCost_identity]
  linarith [sliding_sum_ge hu hlen,mul_le_mul_of_nonneg_left hlow
    (show (0:ℝ) ≤ l by positivity),mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ c*l by positivity)]

def ExactPrefix (u : ℕ → ℝ) (t : ℝ) : Prop :=
  Tendsto (fun n : ℕ => segment u 0 n / n) atTop (𝓝 t)

/-- A bound for a single scalar observation, before averaging start levels. -/
def ScalarBound (x : Readout) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → 2*l ≤ n →
    segment x.source l (n-2*l) - (1+δ)*n ≤ segment (x.post n) l (n-2*l)

structure ScalarReady (x : Readout) (t : ℝ) : Prop where
  source_nonneg : ∀ i, 0 ≤ x.source i
  post_nonneg : ∀ n i, i < n → 0 ≤ x.post n i
  exactPrefix : ExactPrefix x.source t
  scalar : ScalarBound x

lemma four_mul_le_pow {j : ℕ} (hj : 4 ≤ j) : 4*j ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

lemma epoch_ratio (hd : 0 < δ) (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, A*j ≤ δ*2^j := by
  have h : Tendsto (fun j : ℕ => A*((j:ℝ)/2^j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1
      (show (1:ℝ) < 2 by norm_num)).const_mul A
  filter_upwards [(tendsto_order.1 h).2 _ hd] with j hj
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hj
  exact hj.le

lemma ExactPrefix.eventually_bounds (h : ExactPrefix u t) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (t-δ)*n ≤ segment u 0 n ∧ segment u 0 n ≤ (t+δ)*n := by
  filter_upwards [(tendsto_order.1 h).1 (t-δ) (by linarith),
    (tendsto_order.1 h).2 (t+δ) (by linarith),eventually_ge_atTop 1] with n hl hu hn
  have hpos : (0:ℝ) < n := by positivity
  exact ⟨((lt_div_iff₀ hpos).1 hl).le,((div_lt_iff₀ hpos).1 hu).le⟩

theorem ScalarReady.middle {x : Readout} (h : ScalarReady x t)
    (ht : 1 ≤ t) (hd : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ n ≥ 2^j, ∀ l : ℕ, 1 ≤ l → l ≤ 2*j →
      (t-1)*n - 3*δ*n ≤ segment (x.post n) l (n-2*l) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.exactPrefix.eventually_bounds hd)
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop N,
    epoch_eventually (h.scalar δ hd),epoch_ratio hd (4*t+2*δ)] with
    j hj hjN hs hsmall n hn l hl hl'
  have h4 := (four_mul_le_pow hj).trans hn
  have h1 := (hN (n-l) (by omega)).1
  have h2 := (segment_mono h.source_nonneg (i := 0) hl').trans (hN (2*j) (by omega)).2
  have heq : segment x.source 0 (n-l) =
      segment x.source 0 l + segment x.source l (n-2*l) := by
    simpa only [show l+(n-2*l) = n-l by omega, Nat.zero_add] using
      segment_add x.source 0 l (n-2*l)
  rw [heq, Nat.cast_sub (show l ≤ n by omega)] at h1
  rw [Nat.cast_mul,Nat.cast_ofNat] at h2
  have hshort : (4*t+2*δ)*j ≤ δ*n :=
    hsmall.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hd.le)
  have hlj : (l:ℝ) ≤ 2*j := by exact_mod_cast hl'
  linarith [hs n hn l hl (by omega),
    mul_le_mul_of_nonneg_left hlj (show 0 ≤ t by linarith),
    show 0 ≤ δ*l by positivity]

/-- Clipping the envelope to j keeps the exponential test and supplies
the short band needed for lower deviations. -/
theorem ScalarReady.absolute {x : Readout} {b : ℕ → ℕ} (h : ScalarReady x t)
    (ht : 1 ≤ t) (hu : UniformCost (fun j => min (b j) j)
      (fun n l => upperCost (x.post n) (t-1) n l)) :
    UniformCost b (fun n l => absCost (x.post n) (t-1) n l) := by
  intro ε he
  let δ := ε/5
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop 4,h.middle ht hd,hu δ hd] with
    j hj hm hupper n hn hn' l hl hbl _
  have h4 := (four_mul_le_pow hj).trans hn
  have hshort : ∀ m, 1 ≤ m → min (b j) j ≤ m → m ≤ 2*j →
      absCost (x.post n) (t-1) n m ≤ ε*n*m := by
    intro m hm1 hmin hm'
    have hh := short_absolute (h.post_nonneg n) (sub_nonneg.mpr ht)
      hm1 (by omega) (hm n hn m hm1 hm') (hupper n hn hn' m hm1 hmin (by omega))
    unfold δ at hh
    linarith
  by_cases hl' : l ≤ 2*j
  · exact hshort l hl ((min_le_left _ _).trans hbl) hl'
  · exact band_to_all (u := x.post n) (t := t-1) (δ := ε) (n := n)
      (show 1 ≤ j by omega) (fun m hjm hmw =>
        hshort m (by omega) ((min_le_right _ _).trans hjm) hmw) l (by omega)

end SliceWindows
