import CutOverlaps.PastMixed

/-! From a uniform estimate with a fresh independent future to
simultaneous smallness for the actual posterior, uniformly over
a bounded label. The family need not be countable. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past
open Cells Finset
variable {A K : Type*} [MeasurableSpace A] [Fintype K]
    (p : Process A) (C : Cells (Path A)) (L : Path A → K → Fin 7)
variable [Countable A] {ι : Type*}

theorem common_budget (K : Type*) [Fintype K] {η : ℝ} (pos : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ L : Path A → K → Fin 7, Measurable L →
      ∀ (C : ι → Cells (Path A)) (T : ι → Set (Path A) → Set (Path A)),
      (∀ u U, MeasurableSet[complete L] (T u U)) →
      (∀ u x, p.law.real {y | splice 0 (x,y) ∈ caught (C u) (T u)} ≤ b) →
      ∃ B : Set (Path A), MeasurableSet B ∧ p.law.real B ≤ η ∧ ∀ u,
        ∀ᵐ x ∂p.law, x ∉ B → share (complete L) p.law (C u) (T u) x ≤ η := by
  have ac : Uniformly (fun _ : Unit => joint p.law 0) (fun _ => p.law) := by
    intro ε h
    obtain ⟨D,d,g⟩ := truncate p.reverse_cut h
    exact ⟨D,d,fun _ => g⟩
  obtain ⟨t,ht,cut⟩ := ac.small (mul_pos pos pos)
  let M := (Fintype.card (K → Fin 7):ℝ)
  let b := t / M
  have pm : 0 < M := by unfold M; positivity
  have pb : 0 < b := div_pos ht pm
  refine ⟨b,pb,?_⟩
  intro L hL C T known bound
  let E (u) := {x | η < share (complete L) p.law (C u) (T u) x}
  let W (u) := caught (C u) (T u)
  have sub := complete_sub hL
  have me (u) : MeasurableSet[(complete L)] (E u) :=
    measurableSet_lt measurable_const (share_known (complete L) p.law (C u) (T u) (known u))
  have mw (u) : MeasurableSet (W u) := caught_meas _ _ (fun U => sub _ (known u U))
  suffices ∃ B : Set (Path A), MeasurableSet[(complete L)] B ∧ p.law.real B ≤ η ∧
      ∀ u, E u ≤ᵐ[p.law] B by
    obtain ⟨B,mB,small,e⟩ := this
    refine ⟨B,sub _ mB,small,fun u => ?_⟩
    filter_upwards [e u] with x hx
    exact fun h => not_lt.mp (fun lt => h (hx lt))
  apply select_exception p.law sub me pos
  intro u S ms dis high J
  let Y (i) := S i ∩ W (u i)
  have my (i) : MeasurableSet (Y i) := (sub _ (ms i)).inter (mw _)
  have dy : Set.PairwiseDisjoint (↑J : Set ℕ) Y :=
    fun i _ j _ ne => (dis ne).mono Set.inter_subset_left Set.inter_subset_left
  have h : p.law.real (⋃ i ∈ J, Y i) < η*η := by
    refine cut () _ (J.measurableSet_biUnion (fun i _ => my i)) ?_
    apply splice_bound p (J.measurableSet_biUnion (fun i _ => my i))
    exact fun x => (splice_choose p L ms dis pb (fun i => bound (u i)) J x).trans_eq
      (mul_div_cancel₀ t pm.ne')
  rw [measureReal_biUnion_finset dy (fun i _ => my i)] at h
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  exact (sum_le_sum fun i _ =>
    high_share p.law (C (u i)) (T (u i)) sub (known (u i)) (ms i) (high i)).trans h.le

end CutOverlaps.Dictionary.Past
