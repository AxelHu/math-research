import CutOverlaps.HistoryTailCentre

/-! Realize a strongly separated positive finite law in the original
semigroup. At a nonpositive target exponent the singleton construction
does not require a positive Hausdorff dimension. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

open Metric

theorem install (D : Distortion.Data G.map Line.segment)
    (pre : G.family.system.Preimages K) (hn : 1 ≤ n) (V : Finset unitInterval)
    (sub : (V : Set unitInterval) ⊆ K)
    (gap : (V : Set unitInterval).Pairwise (fun x y => 4*period n < dist x y))
    (pay : 1 ≤ (V.card:ℝ)*tolerance (a*(n+margin D))) (pos : 0 ≤ a) :
    ∃ p : Sep D a, ∀ i, p.w i = (Fintype.card p.A : ℝ)⁻¹ := by
  have live : 0 < V.card := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul] at pay
    norm_num at pay
  letI : Nonempty ↥V := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp live)
  have hc : 0 < (V.card:ℝ) := by exact_mod_cast live
  have exists_word (x : ↥V) := around D pre (sub x.property) hn
  choose U low high y _ eq using exists_word
  have close (x : ↥V) (z : unitInterval) : dist x.val ((U x).act z) ≤ period n := by
    conv_lhs => lhs; rw [←eq x]
    exact (span (U x) _ _).trans (tolerance_anti (low x))
  refine ⟨{ A := ↥V
            w := fun _ => (V.card:ℝ)⁻¹
            positive := fun _ => inv_pos.mpr hc
            total := ?_
            piece := U
            steep := fun i => le_trans (by exact_mod_cast hn) (low i)
            pay := ?_
            gap := ?_ },?_⟩
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']
  · intro i
    exact ((inv_le_iff_one_le_mul₀ hc).mpr (by rw [mul_comm]; exact pay)).trans
      (tolerance_anti (mul_le_mul_of_nonneg_left (high i) pos))
  · intro i j ne x z
    have far : 4*period n < dist i.val j.val := gap i.property j.property
      (fun h => ne (Subtype.ext h))
    refine (tolerance_anti (low i)).trans ?_
    have h := dist_triangle4 i.val ((U i).act x) ((U j).act z) j.val
    rw [dist_comm ((U j).act z) j.val] at h
    change period n ≤ _
    linarith only [far,h,close i x,close j z,period_pos n]
  intro i
  change (V.card:ℝ)⁻¹ = (Fintype.card ↥V:ℝ)⁻¹
  rw [Fintype.card_coe]

theorem alphabet (D : Distortion.Data G.map Line.segment)
    (compact : IsCompact K) (live : K.Nonempty) (pre : G.family.system.Preimages K)
    (small : a ≤ 0 ∨ a < (dimH K).toReal) :
    ∃ p : Sep D a, ∀ i, p.w i = (Fintype.card p.A : ℝ)⁻¹ := by
  rcases le_or_gt a 0 with ha | ha
  · obtain ⟨x,hx⟩ := live
    obtain ⟨U,hU,_,_⟩ := around D pre hx (show 1 ≤ (1:ℕ) from le_rfl)
    have pay : 1 ≤ tolerance (a*charge D U) := by
      have le := mul_nonpos_of_nonpos_of_nonneg ha (charge_nn D U)
      exact le_trans (by simp [tolerance]) (tolerance_anti le)
    refine ⟨{ A := Unit
              w := fun _ => 1
              positive := fun _ => zero_lt_one
              total := by simp
              piece := fun _ => U
              steep := fun _ => by simpa only [Nat.cast_one] using hU
              pay := fun _ => pay
              gap := fun i j ne => (ne (Subsingleton.elim i j)).elim },?_⟩
    intro i
    change (1:ℝ) = (Fintype.card Unit:ℝ)⁻¹
    simp
  obtain ⟨n,hn,V,sub,gap,pay⟩ := rich compact ha.le (small.resolve_left ha.not_ge) (margin D)
  exact install D pre hn V sub gap pay ha.le

end CutOverlaps.History.Tail
