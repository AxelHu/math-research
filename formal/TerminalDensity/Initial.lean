import TerminalDensity.Total
import TerminalDensity.Layer

/-! A single sequence tending to zero serves every angular rank.
The input prefix condition supplies its total size. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

def usable (t : ℝ) : Prop :=
  0 < t ∧ (∀ i j, i ≤ j → j < s.p → s.A j t ≤ s.A i t) ∧
  (∀ i, Sees (s.A i) (s.B i) s.m t) ∧
  (∀ i, 0 < s.A i t → start (s.A i) s.b ≤ t)

theorem usable_ae : ∀ᵐ t : ℝ, t ∈ Ioo 0 s.b → s.usable t := by
  filter_upwards [s.ordered, ae_all_iff.mpr (fun i => (s.rows i).sees),
    ae_all_iff.mpr (fun i => (s.input i).start_bound s.b)] with t ho hs hb
  exact fun ht => ⟨ht.1, ho ht, hs, fun i => hb i ht.1⟩

theorem sample {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, s.usable t ∧ t ≤ δ ∧ s.q - δ ≤ rate s.p s.A t := by
  let v := min δ s.b
  have hv : 0 < v := lt_min hδ s.pos
  have hb : v ≤ s.b := min_le_right _ _
  by_contra! h
  have he : (∫ x in (0 : ℝ)..v, rate s.p s.A x) ≤ ∫ _ in (0 : ℝ)..v, s.q - δ := by
    apply mono_interval hv.le (rate_integrable s.input s.p 0 v) intervalIntegrable_const
    filter_upwards [s.usable_ae] with t ht
    intro ht'
    exact (h t (ht ⟨ht'.1, ht'.2.trans_le hb⟩) (ht'.2.le.trans (min_le_left _ _))).le
  rw [← cum_diff s.input, cum_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at he
  nlinarith [s.base v ⟨hv.le, hb⟩]

structure Initial (a : ℕ → ℝ) : Prop where
  mem : ∀ i < s.p, a i ∈ Icc (0 : ℝ) 1
  ordered : ∀ i j, i ≤ j → j < s.p → a j ≤ a i
  total : s.q ≤ ∑ i ∈ Finset.range s.p, a i
  first : ∀ i, 0 < a i → start (s.A i) s.b = 0
  double : ∀ i, 0 < a i → ∀ᵐ u : ℝ, u ∈ Ioo 0 s.b → u ∈ used s.m →
    min 1 (a i + s.m u) ≤ s.B i (2*u)

theorem initial : ∃ a, s.Initial a := by
  obtain ⟨δ, _, hδ, hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y hy using fun n => s.sample (hδ n)
  have hy0 : Tendsto y atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun n => (hy n).1.1.le) (fun n => (hy n).2.1)
  have hc : IsCompact {f : ℕ → ℝ | ∀ i, f i ∈ Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨a, ha, φ, hφ, he⟩ := hc.tendsto_subseq (x := fun n i => s.A i (y n))
    (fun _ i => ⟨(s.input i).nn _, (s.input i).top _⟩)
  let t := y ∘ φ
  have ht : ∀ n, s.usable (t n) := fun n => (hy (φ n)).1
  have ht0 : Tendsto t atTop (𝓝 0) := hy0.comp hφ.tendsto_atTop
  have limA : ∀ i, Tendsto (fun n => s.A i (t n)) atTop (𝓝 (a i)) :=
    tendsto_pi_nhds.mp he
  refine ⟨a, fun i _ => ha i, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    exact le_of_tendsto_of_tendsto (limA j) (limA i)
      (Eventually.of_forall fun n => (ht n).2.1 i j hij hj)
  · have hsum := tendsto_finset_sum (Finset.range s.p) (f := fun i n => s.A i (t n))
      (a := a) (fun i _ => limA i)
    have hq : Tendsto (fun n => s.q - δ (φ n)) atTop (𝓝 s.q) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := s.q)).sub (hd.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hq hsum (Eventually.of_forall fun n => (hy (φ n)).2.2)
  · intro i hi
    refine le_antisymm (ge_of_tendsto ht0 ?_) (start_nn _ s.pos.le)
    filter_upwards [(limA i).eventually (lt_mem_nhds hi)] with n hn
    exact (ht n).2.2.2 i hn
  · intro i hi
    exact (s.rows i).at_zero s.pos.le hi (fun n => ⟨(ht n).1, (ht n).2.2.1 i⟩) ht0 (limA i)

theorem first_zero {i : ℕ} (hi : i < s.k) : start (s.A i) s.b = 0 := by
  obtain ⟨a, ha⟩ := s.initial
  exact ha.first i (layer_head_pos s.kmax s.qlo ha.mem ha.total ha.ordered i hi)

end TerminalDensity.Ranks
