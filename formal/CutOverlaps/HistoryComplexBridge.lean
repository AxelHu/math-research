import CutOverlaps.HistorySections

/-! Propagate absolute precision from a compact planar observation to
an enlarged compact domain. A fixed linear price is enough for all
pairs of words and all lengths. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts Components

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem enlarge_bound {b m j : ℕ} (hj : 0 < j) (bound : Zeros.Bounded V F ((2:ℝ)^b))
    (sub : W ⊆ V) (reach : Propagation.Reach W K U m)
    (small : ∀ z ∈ K, ‖F z‖ ≤ tolerance ((m*(b+1))*j:ℕ)) :
    ∀ z ∈ U, ‖F z‖ ≤ tolerance j := by
  let G (z : ℂ) := F z / (2:ℂ)^b
  have normG (z : ℂ) : ‖G z‖ = ‖F z‖ / (2:ℝ)^b := by
    unfold G
    rw [norm_div,norm_pow]
    norm_num
  have unitG : Propagation.UnitBound W G := by
    refine ⟨(bound.smooth.mono sub).div_const _,?_⟩
    intro z hz
    rw [normG,div_le_iff₀ (by positivity),one_mul]
    exact bound.bound z (sub hz)
  have initial (z : ℂ) (hz : z ∈ K) : ‖G z‖ ≤ (1/2:ℝ)^(m*((b+1)*j)) := by
    rw [normG,←mul_assoc,←tolerance_nat]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (small z hz)
  intro z hz
  have result := reach G unitG ((b+1)*j) initial z hz
  rw [normG,←tolerance_nat,div_le_iff₀' (by positivity),tolerance_cost] at result
  apply result.trans
  apply tolerance_anti
  have h : b+j ≤ (b+1)*j := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right b hj) _
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast h)

theorem complex_bridge [CompactSpace K] [CompactSpace U]
    (sys : RegularSystem φ K V) (q : RegularSystem φ U V)
    (inter : (interior K).Nonempty) (eye : K ⊆ closure Ω)
    (op : IsOpen W) (conn : IsPreconnected W)
    (observe : K ⊆ W) (inside : U ⊆ W) (sub : W ⊆ V) :
    ∃ C, Bridge sys.inner q Ω C := by
  have live : (W ∩ interior K).Nonempty := by
    obtain ⟨z,hz⟩ := inter
    exact ⟨z,observe (interior_subset hz),hz⟩
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace U)
  obtain ⟨m,hm,reach⟩ := Propagation.compact_reach op conn live compact inside
  obtain ⟨b,price⟩ := Segment.to_dyadic (Metric.diam V)
  refine ⟨m*(b+1),by positivity,?_,?_⟩
  · intro n x y ε hε close
    exact (sys.close n x y hε).mpr fun z hz => close z (eye hz)
  intro n x y j hj near
  have small := (sys.close n x y (tolerance_pos _).le).mp near
  have bound := Lift.contrast_bound sys price n x y
  have result := enlarge_bound hj bound sub reach
    (fun z hz => by rw [←dist_eq_norm]; exact small z hz)
  apply (q.close n x y (tolerance_pos _).le).mpr
  intro z hz
  rw [dist_eq_norm]
  exact result z hz

end CutOverlaps.History
