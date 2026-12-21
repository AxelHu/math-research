import CommonExtrema.Weak

/-!
# The exact budget on the last cell

On the equality face the entire complement of the largest matching
cell is seen at every level below one. This gives a necessary and
sufficient condition involving just that cell, without an oscillation
assumption. In particular its absolute deviation is at most one.
-/

open MeasureTheory CommonStates Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonExtrema
namespace Listing

universe u v
variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
variable {e : Experiment Ω S} {n : ℕ} (L : Listing e n) (d : Density e)

def rootTail (t : ℝ) : ℝ :=
  (e.q.restrict (e.cell (L.state n))).real {x | t < |d.h x - 1|}

def RootBudget : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, t^2 * (critical n + L.rootTail d t) ≤ critical n

variable [MeasurableSingletonClass S]

theorem below_one (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (hroot : L.y n = Real.sqrt (1 - critical n)) (ha : L.Allocated d)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    e.q.real {x | t < |d.h x - 1|} = critical n + L.rootTail d t := by
  let A := {x | t < |d.h x - 1|}
  let B := e.cell (L.state n)
  let M := (L.cells (n+1))ᶜ
  have hB : MeasurableSet B := e.measurable_cell _
  have hM : MeasurableSet M := (L.cells_measurable _).compl
  have hs : L.y n ^ 2 = 1 - critical n := by
    rw [hroot, Real.sq_sqrt (by linarith [critical_lt_quarter hn])]
  have hc : e.q.real Bᶜ = critical n := by
    rw [measureReal_compl hB, probReal_univ, e.mass_cell_q]
    change 1 - L.y n ^ 2 = _
    linarith only [hs]
  rw [rootTail,measureReal_restrict_apply' hB]
  change e.q.real A = critical n + e.q.real (A ∩ B)
  apply le_antisymm
  · have hd : Disjoint (A ∩ B) Bᶜ :=
      disjoint_left.mpr fun _ hx hy => hy hx.2
    rw [add_comm, ← hc, ← measureReal_union hd hB.compl]
    exact measureReal_mono fun x hx => (em (x ∈ B)).elim
      (fun hb => Or.inl ⟨hx,hb⟩) Or.inr
  have hsmall : total L.y n < 1/4 := by
    linarith only [L.root_mass, hroot, critical_total hn, critical_total_lt hn]
  have ht0 := ht.1
  have ht1 := ht.2
  have he : L.tail d n t = area L.y n := by
    have h0 : 0 ≤ total L.y n := Finset.sum_nonneg (fun j _ => L.y_nonneg j)
    have hS := area_le_sq_total (n := n) (x := L.y) (fun j _ => L.y_nonneg j)
    have hcrit : 1/16 ≤ critical n := by
      unfold critical
      nlinarith [(rate_spec hn).1.1]
    rw [L.allocated_prefix d hn hpos ha le_rfl t ht0, cap, min_eq_left]
    apply (le_div_iff₀ (sq_pos_of_pos ht0)).mpr
    exact (mul_le_of_le_one_right (area_nonneg _ _) (by nlinarith : t^2 ≤ 1)).trans
      (by nlinarith)
  have hnB : Disjoint (L.cells n) B := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hx
    have hik := Finset.mem_range.mp hi
    exact hik.ne (L.inj i (hik.trans (Nat.lt_succ_self _)) n
      (Nat.lt_succ_self _) ((e.mem_cell.mp hi').1.symm.trans (e.mem_cell.mp hx').1))
  have hA : NullMeasurableSet A e.q :=
    nullMeasurableSet_lt aemeasurable_const
      (d.integrable.aemeasurable.sub aemeasurable_const).norm
  have hd : Disjoint (A ∩ L.cells (n+1)) M :=
    disjoint_left.mpr fun _ hx hy => hy hx.2
  have hu : e.q.real (A ∩ L.cells (n+1)) + e.q.real M ≤ e.q.real A := by
    have hh : (A ∩ L.cells (n+1) ∪ M : Set Ω) =ᵐ[e.q] A := by
      filter_upwards [d.vanishes_on_null hM L.p_outside] with x hx
      apply propext
      change x ∈ A ∩ L.cells (n+1) ∪ M ↔ x ∈ A
      by_cases hm : x ∈ M
      · have ha' : x ∈ A := by simpa [A, hx hm] using ht1
        simp [hm,ha']
      · have hmem : x ∈ L.cells (n+1) := not_not.mp hm
        simp [hm,hmem]
    rw [← measureReal_union hd hM,measureReal_congr hh]
  have hd' : Disjoint (A ∩ L.cells n) (A ∩ B) :=
    hnB.mono inter_subset_right inter_subset_right
  rw [L.cells_succ n, inter_union_distrib_left,
    measureReal_union₀ (hA.inter hB.nullMeasurableSet) hd'.aedisjoint] at hu
  have hm : e.q.real M = critical n - area L.y n := by
    unfold M
    rw [measureReal_compl (L.cells_measurable _), probReal_univ,
      L.q_cells le_rfl, area_succ, hs]
    ring
  have hl : L.tail d n t ≤ e.q.real (A ∩ L.cells n) := by
    rw [tail,measureReal_restrict_apply' (L.cells_measurable _)]
    exact measureReal_mono fun _ hx =>
      ⟨(show t < _ - 1 from hx.1).trans_le (le_abs_self _), hx.2⟩
  linarith only [hu,hm,he,hl]

theorem root_unit (hb : L.RootBudget d) :
    ∀ᵐ x ∂e.q, x ∈ e.cell (L.state n) → |d.h x - 1| ≤ 1 := by
  have hlim : Tendsto (fun t : ℝ => t^2 * (critical n + L.rootTail d 1)) (𝓝[<] 1)
      (𝓝 (critical n + L.rootTail d 1)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (1:ℝ)) (tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1))).pow 2).mul_const
        (critical n + L.rootTail d 1)
  have hle : critical n + L.rootTail d 1 ≤ critical n := by
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
    have hm : L.rootTail d 1 ≤ L.rootTail d t :=
      measureReal_mono (fun _ hx => ht.2.trans hx)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hm _) (sq_nonneg _)).trans (hb t ht)
  have hzero : L.rootTail d 1 = 0 := le_antisymm (by linarith only [hle]) measureReal_nonneg
  rw [rootTail,measureReal_restrict_apply' (e.measurable_cell _),
    measureReal_eq_zero_iff] at hzero
  rw [ae_iff]
  simpa [Set.inter_comm, Set.setOf_and] using hzero

theorem exact_criterion [Fintype S] (hn : 0 < n) (hc : Fintype.card S = n+1)
    (hpos : ∀ a, 0 < e.mass a) :
    weak d = ENNReal.ofReal (critical n) ↔
      L.y n = Real.sqrt (1 - critical n) ∧ L.Allocated d ∧ L.RootBudget d := by
  constructor
  · intro heq
    obtain ⟨_, hr, ha⟩ := L.equality_necessary d hn hpos heq
    refine ⟨hr, ha, fun t ht => ?_⟩
    rw [← L.below_one d hn hpos hr ha ht]
    exact (weak_le d (critical_positive hn).le).mp heq.le t ht.1
  · rintro ⟨hr, ha, hb⟩
    refine le_antisymm ((weak_le d (critical_positive hn).le).mpr ?_) (minimum d hn hc hpos)
    intro t ht
    rcases lt_or_ge t 1 with h|h
    · rw [L.below_one d hn hpos hr ha ⟨ht,h⟩]
      exact hb t ⟨ht,h⟩
    have ht' : e.q.real {x | t < |d.h x - 1|} = L.tail d n t := by
      rw [tail,measureReal_restrict_apply' (L.cells_measurable n)]
      apply measureReal_congr
      filter_upwards [L.root_unit d hb, d.nonneg, d.vanishes_on_null
        (L.cells_measurable (n+1)).compl L.p_outside] with x hx hn0 hmis
      apply propext
      change t < |d.h x - 1| ↔ t < d.h x - 1 ∧ x ∈ L.cells n
      constructor
      · intro hh
        have hp : t < d.h x - 1 := by
          rcases lt_abs.mp hh with hd|hd
          · exact hd
          · linarith
        refine ⟨hp, ?_⟩
        by_contra ho
        have hr' : x ∉ e.cell (L.state n) := fun he' => hh.not_ge ((hx he').trans h)
        have hm : x ∈ (L.cells (n+1))ᶜ := by
          rw [L.cells_succ n]
          exact fun he' => he'.elim ho hr'
        linarith [hmis hm]
      · exact fun hx' => hx'.1.trans_le (le_abs_self _)
    rw [ht', L.allocated_prefix d hn hpos ha le_rfl t ht, mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos ht)).mp (min_le_right _ _)

/-- Every extremizer saturates all tail tests above the last breakpoint. -/
theorem forced_plateau (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (heq : weak d = ENNReal.ofReal (critical n)) {t : ℝ}
    (ht : Real.sqrt (critical n) / Real.sqrt (area L.y n) ≤ t) :
    t^2 * e.q.real {x | t < |d.h x - 1|} = critical n := by
  have hS : 0 < area L.y n :=
    lt_of_lt_of_le (sq_pos_of_pos (show 0 < L.y 0 from hpos _))
      (Finset.single_le_sum (f := fun i => (L.y i)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr hn))
  have hs := Real.sqrt_pos.mpr hS
  have ht0 := (div_pos (Real.sqrt_pos.mpr (critical_positive hn)) hs).trans_le ht
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((div_le_iff₀ hs).mp ht) 2
  rw [Real.sq_sqrt (critical_positive hn).le, mul_pow, Real.sq_sqrt hS.le] at hsq
  have hc : critical n / t^2 ≤ area L.y n :=
    (div_le_iff₀ (sq_pos_of_pos ht0)).mpr (by rw [mul_comm]; exact hsq)
  have hu := (weak_le d (critical_positive hn).le).mp heq.le
  have he := L.exact_prefix_tail d hn hpos hu le_rfl t ht0
  rw [cap, min_eq_right hc] at he
  apply le_antisymm (hu t ht0)
  rw [mul_comm, ← div_le_iff₀ (sq_pos_of_pos ht0), ← he, tail,
    measureReal_restrict_apply' (L.cells_measurable n)]
  exact measureReal_mono fun _ h =>
    (show t < _ - 1 from h.1).trans_le (le_abs_self _)

end Listing
end CommonExtrema
