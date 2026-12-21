import CommonExtrema.Listing

/-!
# The weak second-moment threshold for every finite common variable

The two degrees of freedom in the scalar theorem are tested directly
on events in the original probability space. No tail formula on
individual cells is assumed.
-/

open MeasureTheory CommonStates Set Filter
open scoped ENNReal
noncomputable section

namespace CommonExtrema

universe u v
variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
variable {e : Experiment Ω S} {n : ℕ} [MeasurableSingletonClass S]

namespace Listing

variable (L : Listing e n) (d : Density e)

theorem deficit {k : ℕ} (hk : k ≤ n+1) :
    total L.y k - area L.y k ≤ ∫ x in L.cells k, |d.h x - 1| ∂e.q := by
  calc
    _ = ∫ x in L.cells k, d.h x - 1 ∂e.q := by
      rw [integral_sub d.integrable.integrableOn (integrable_const _),
        d.represent _ (L.cells_measurable k), L.p_cells hk, setIntegral_const, L.q_cells hk,
        smul_eq_mul, mul_one]
    _ ≤ _ := le_trans (le_abs_self _) abs_integral_le_integral_abs

theorem budget_at_one {V : ℝ} (ht : d.CenteredTail V) :
    (e.q.restrict (L.cells n)).real {x | 1 ≤ |d.h x - 1|} + mismatch L.y n ≤ V := by
  let A := {x | 1 ≤ |d.h x - 1|}
  let M := (L.cells (n+1))ᶜ
  have hM : MeasurableSet M := (L.cells_measurable _).compl
  have he : (A ∩ L.cells n ∪ M : Set Ω) =ᵐ[e.q] (A ∩ L.cells n ∪ (M ∩ A) : Set Ω) := by
    filter_upwards [d.vanishes_on_null hM L.p_outside] with x hx
    apply propext
    change x ∈ A ∩ L.cells n ∪ M ↔ x ∈ A ∩ L.cells n ∪ (M ∩ A)
    by_cases hm : x ∈ M
    · simp [hm, A, hx hm]
    · simp [hm]
  have hd : Disjoint (A ∩ L.cells n) M :=
    Set.disjoint_left.mpr fun _ hx hm => hm (L.cells_mono (Nat.le_succ n) hx.2)
  rw [measureReal_restrict_apply' (L.cells_measurable _), ← L.q_outside,
    ← measureReal_union hd hM, measureReal_congr he]
  exact (measureReal_mono (union_subset inter_subset_left inter_subset_right)).trans
    (d.centered_at_one ht)

theorem small_total {V : ℝ} (ht : d.CenteredTail V) (hv : V < 1/4) :
    total L.y n < 1/4 := by
  have hm : mismatch L.y n ≤ V :=
    (le_add_of_nonneg_left measureReal_nonneg).trans (L.budget_at_one d ht)
  rw [← L.q_outside, measureReal_compl (L.cells_measurable _),
    probReal_univ, L.q_cells le_rfl] at hm
  linarith [L.max_mass, L.root_mass]

theorem pays {V : ℝ} (ht : d.CenteredTail V) (R : ℝ) (hR : 1 ≤ R) :
    charged V L.y n R := by
  have hi : Integrable (fun x => |d.h x - 1|) e.q :=
    (d.integrable.sub (integrable_const _)).abs
  have hb := integral_le_two_cutoffs hi
    (Eventually.of_forall (fun x => abs_nonneg _)) (L.cells_measurable n)
    hR (fun t htt => ht t ((zero_lt_one.trans_le hR).trans htt))
  rw [L.q_cells (Nat.le_succ _)] at hb
  refine ((L.deficit d (Nat.le_succ _)).trans hb).trans ?_
  have h := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (L.budget_at_one d ht))
    (sub_nonneg.mpr hR)
  linarith only [h]

theorem passes (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ht : d.CenteredTail (critical n)) : PrefixTest (rate n) L.y n := by
  have hi : Integrable (fun x => |d.h x - 1|) e.q :=
    (d.integrable.sub (integrable_const _)).abs
  have hr : 0 < rate n := by linarith [(rate_spec hn).1.1]
  intro i hi'
  let H := Real.sqrt (area L.y (i+1))
  have hH : 0 < H := by
    have hy : 0 < L.y i := hpos _
    apply Real.sqrt_pos.mpr
    rw [area_succ]
    exact add_pos_of_nonneg_of_pos (area_nonneg _ _) (sq_pos_of_pos hy)
  have hH2 : H^2 = area L.y (i+1) := Real.sq_sqrt (area_nonneg _ _)
  let R := rate n / (2 * H)
  have hR : 0 < R := by unfold R; positivity
  have hle : i+1 ≤ n+1 := Nat.succ_le_succ hi'.le
  have hb := integral_le_cutoff_of_tail hi
    (Eventually.of_forall (fun x => abs_nonneg _)) (L.cells (i+1))
    hR (fun t htt => ht t (hR.trans htt))
  rw [L.q_cells hle] at hb
  refine ((L.deficit d hle).trans hb).trans_eq ?_
  change R * area L.y (i+1) + critical n / R = rate n * H
  rw [← hH2, critical]
  unfold R
  field_simp
  ring

/-- The equality case determines all the masses, including the root. -/
theorem equality_profile (hn : 0 < n) (hpos : ∀ a, 0 < e.mass a)
    (ht : d.CenteredTail (critical n)) :
    (∀ j < n, L.y j = criticalMass n j) ∧ L.y n = Real.sqrt (1 - critical n) := by
  have he := profile_unique hn (y := L.y) (fun _ _ => hpos _)
    (fun i hi => L.sorted i (hi.trans (Nat.lt_succ_self _)))
    (L.small_total d ht (critical_lt_quarter hn)) (L.passes d hn hpos ht) (L.pays d ht)
  refine ⟨he, ?_⟩
  have ht' : total L.y n = total (criticalMass n) n :=
    Finset.sum_congr rfl (fun i hi => he i (Finset.mem_range.mp hi))
  linarith [L.root_mass, critical_total hn]

end Listing

/-- The sharp lower bound (paper, Theorem 1.1), with n+1 positive
states. No stationarity or ergodicity assumption is needed. -/
theorem weak_lower_bound [Fintype S] (d : Density e) (hn : 0 < n)
    (hc : Fintype.card S = n+1) (hpos : ∀ a, 0 < e.mass a)
    {V : ℝ} (ht : d.CenteredTail V) : critical n ≤ V := by
  by_contra! hlt
  let L := Listing.ofCard e hc
  have hw : d.CenteredTail (critical n) := fun t hp => (ht t hp).trans hlt.le
  have h0 := (L.equality_profile d hn hpos hw).1 0 hn
  have hsingle := d.centered_state_sq ht (L.state 0) (hpos _)
  change (1 - L.y 0)^2 ≤ _ at hsingle
  change L.y 0 = cellMass (rate n) 0 at h0
  rw [h0, cellMass_zero (rate_spec hn).1] at hsingle
  unfold critical at hlt
  linarith only [hlt, hsingle]

end CommonExtrema
