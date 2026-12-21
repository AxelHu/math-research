import CommonExtrema.Target
import CommonExtrema.Calibration

/-!
# Equality laws and the attainment test

Necessity is unconditional. The converse uses the separate small
oscillation estimate on the root, just as in the construction.
-/

open MeasureTheory CommonStates Set Filter
noncomputable section

namespace CommonExtrema

universe u v
variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
variable {e : Experiment Ω S} {n : ℕ}

namespace Listing

variable (L : Listing e n) (d : Density e)

/-- The prescribed law of the conditional density on each nonroot
matching rectangle, with both measures left at their common mass. -/
def Allocated : Prop :=
  ∀ k < n, (e.q.restrict (e.cell (L.state k))).map (fun x => L.y k * d.h x) =
    (volume.restrict (Ioo (area L.y k) (area L.y (k+1)))).map
      (target (critical n) (L.y k))

def RootBound : Prop :=
  ∀ᵐ x ∂e.q, x ∈ e.cell (L.state n) → |d.h x - 1| ≤ rate n / 2

variable [MeasurableSingletonClass S]

theorem allocated_iff_tails (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a) :
    L.Allocated d ↔ ∀ k < n, ∀ t > 0,
    (e.q.restrict (e.cell (L.state k))).real {x | t < d.h x - 1} =
      cap (area L.y (k+1)) (critical n) t - cap (area L.y k) (critical n) t := by
  unfold Allocated
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  have hy : 0 < L.y k := hpos _
  have hr : 0 < rate n := by linarith [(rate_spec hn).1.1]
  apply allocation_iff d.integrable.aemeasurable.restrict (area_nonneg _ _)
    _ _ hy
  · rw [measureReal_restrict_apply_univ, e.mass_cell_q,area_succ]
    unfold y
    ring
  · rw [area_succ]
    nlinarith
  · unfold critical
    positivity

/-- Both the critical masses and the entire nonroot laws are forced. -/
theorem forced_laws (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ht : d.CenteredTail (critical n)) :
    (∀ k < n, L.y k = criticalMass n k) ∧ L.y n = Real.sqrt (1 - critical n) ∧
      L.Allocated d := by
  obtain ⟨hy, hroot⟩ := L.equality_profile d hn hpos ht
  exact ⟨hy, hroot, (L.allocated_iff_tails d hn hpos).mpr
    (fun _ hk => L.exact_cell_tail d hn hpos ht hk)⟩

theorem tail_step {k : ℕ} (hk : k < n) (t : ℝ) :
    L.tail d (k+1) t = L.tail d k t +
      (e.q.restrict (e.cell (L.state k))).real {x | t < d.h x - 1} := by
  let A := {x | t < d.h x - 1}
  have hd : Disjoint (L.cells k) (e.cell (L.state k)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hx
    have hik := Finset.mem_range.mp hi
    have he := L.inj i (hik.trans (hk.trans (Nat.lt_succ_self _))) k
      (hk.trans (Nat.lt_succ_self _)) ((e.mem_cell.mp hi').1.symm.trans (e.mem_cell.mp hx').1)
    exact hik.ne he
  have he := measureReal_union (μ := e.q.restrict A) hd (e.measurable_cell _)
  rw [measureReal_restrict_apply ((L.cells_measurable k).union (e.measurable_cell _)),
    measureReal_restrict_apply (L.cells_measurable k),
    measureReal_restrict_apply (e.measurable_cell _), inter_comm _ A, inter_comm _ A,
    inter_comm _ A] at he
  unfold tail
  rw [measureReal_restrict_apply' (L.cells_measurable (k+1)),
    measureReal_restrict_apply' (L.cells_measurable k),
    measureReal_restrict_apply' (e.measurable_cell _), L.cells_succ k]
  exact he

theorem allocated_prefix (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ha : L.Allocated d) {k : ℕ} (hk : k ≤ n) (t : ℝ) (ht : 0 < t) :
    L.tail d k t = cap (area L.y k) (critical n) t := by
  induction k with
  | zero =>
    have hv : 0 ≤ critical n := by unfold critical; positivity
    simp [tail,cells,cap, min_eq_left (show 0 ≤ critical n / t^2 by positivity)]
  | succ k ih =>
    have hk' := Nat.lt_of_succ_le hk
    rw [L.tail_step d hk', ih hk'.le, (L.allocated_iff_tails d hn hpos).mp ha k hk' t ht]
    ring

theorem sharp_tail (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ha : L.Allocated d) (hb : L.RootBound d) {t : ℝ} (ht : 1 ≤ t) :
    e.q.real {x | t < |d.h x - 1|} = cap (area L.y n) (critical n) t := by
  rw [← L.allocated_prefix d hn hpos ha le_rfl t (zero_lt_one.trans_le ht), tail,
    measureReal_restrict_apply' (L.cells_measurable n)]
  apply measureReal_congr
  filter_upwards [hb, d.nonneg, d.vanishes_on_null
    (L.cells_measurable (n+1)).compl L.p_outside] with x hx hn0 hmis
  apply propext
  change t < |d.h x - 1| ↔ t < d.h x - 1 ∧ x ∈ L.cells n
  constructor
  · intro hh
    have hp : t < d.h x - 1 := by
      rcases lt_abs.mp hh with h|h
      · exact h
      · linarith
    refine ⟨hp, ?_⟩
    by_contra ho
    have hr : x ∉ e.cell (L.state n) :=
      fun h => hh.not_ge ((hx h).trans (by linarith [rate_lt_one hn]))
    have hm : x ∈ (L.cells (n+1))ᶜ := by
      rw [L.cells_succ n]
      exact fun h => h.elim ho hr
    linarith [hmis hm]
  · exact fun h => h.1.trans_le (le_abs_self _)

/-- A sufficient condition for attaining the sharp threshold. The
law of an arbitrary finite-alphabet source may be tested directly. -/
theorem attain (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (hroot : L.y n = Real.sqrt (1 - critical n))
    (ha : L.Allocated d) (hb : L.RootBound d) :
    d.CenteredTail (critical n) := by
  intro t ht
  rcases le_or_gt t (rate n/2) with hsmall | hlarge
  · apply le_trans (mul_le_of_le_one_right (sq_nonneg _) measureReal_le_one)
    unfold critical
    nlinarith
  rcases le_or_gt 1 t with hbig | hmid
  · rw [L.sharp_tail d hn hpos ha hb hbig, mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos ht)).mp (min_le_right _ _)
  have hsub : e.q.real {x | t < |d.h x - 1|} ≤ e.q.real (e.cell (L.state n))ᶜ := by
    let A := {x | t < |d.h x - 1|}
    have he : A =ᵐ[e.q] (A ∩ (e.cell (L.state n))ᶜ : Set Ω) := by
      filter_upwards [hb] with x hx
      apply propext
      change t < |d.h x - 1| ↔ t < |d.h x - 1| ∧ x ∉ e.cell (L.state n)
      exact ⟨fun h => ⟨h, fun he => h.not_ge ((hx he).trans hlarge.le)⟩, And.left⟩
    rw [measureReal_congr he]
    exact measureReal_mono inter_subset_right
  rw [measureReal_compl (e.measurable_cell _), probReal_univ,e.mass_cell_q] at hsub
  have hs : e.mass (L.state n) ^ 2 = 1 - critical n := by
    change L.y n ^ 2 = _
    rw [hroot, Real.sq_sqrt (by linarith [critical_lt_quarter hn])]
  exact (mul_le_of_le_one_left measureReal_nonneg
    (show t^2 ≤ 1 by nlinarith)).trans (by linarith only [hsub,hs])

end Listing

end CommonExtrema
