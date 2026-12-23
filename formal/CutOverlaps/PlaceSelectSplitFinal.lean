import CutOverlaps.PlaceSelectSplitAround

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

theorem install (d : Disks.Ground F K D I V i r)
    (hn : 1 ≤ n) (B : Finset ℂ)
    (sub : (B : Set ℂ) ⊆ K)
    (gap : (B : Set ℂ).Pairwise (fun x y => 4*period n < dist x y))
    (pay : 1 ≤ (B.card:ℝ)*tolerance (a*(n+margin d))) (pos : 0 ≤ a) :
    ∃ p : Sep d a, ∀ i, p.w i = (Fintype.card p.X : ℝ)⁻¹ := by
  have live : 0 < B.card := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul] at pay
    norm_num at pay
  letI : Nonempty ↥B := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp live)
  have hc : 0 < (B.card:ℝ) := by exact_mod_cast live
  have exists_word (x : ↥B) := around d (sub x.property) hn
  choose U low high y hy eq using exists_word
  have close (x : ↥B) (z : ℂ) (hz : z ∈ I) : dist x.val (run (U x) z) ≤ period n := by
    conv_lhs => lhs; rw [←eq x]
    exact span d (U x) (interior_subset (d.base.sub (hy x))) hz (low x)
  refine ⟨{ X := ↥B
            w := fun _ => (B.card:ℝ)⁻¹
            positive := fun _ => inv_pos.mpr hc
            total := ?_
            word := U
            steep := fun i => le_trans (by exact_mod_cast (show 1 ≤ n+reach d by omega)) (low i)
            pay := ?_
            gap := ?_ },?_⟩
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']
  · intro i
    exact ((inv_le_iff_one_le_mul₀ hc).mpr (by rw [mul_comm]; exact pay)).trans
      (tolerance_anti (mul_le_mul_of_nonneg_left (high i) pos))
  · intro i j ne x hx z hz
    have far : 4*period n < dist i.val j.val := gap i.property j.property
      (fun h => ne (Subtype.ext h))
    have en : (n:ℝ) ≤ loss φ I (U i) := (Nat.cast_le.mpr (Nat.le_add_right n _)).trans (low i)
    refine (tolerance_anti en).trans ?_
    have h := dist_triangle4 i.val (run (U i) x) (run (U j) z) j.val
    rw [dist_comm (run (U j) z) j.val] at h
    change period n ≤ _
    linarith only [far,h,close i x hx,close j z hz,period_pos n]
  intro i
  change (B.card:ℝ)⁻¹ = (Fintype.card ↥B:ℝ)⁻¹
  rw [Fintype.card_coe]

theorem alphabet (d : Disks.Ground F K D I V i r)
    (small : a ≤ 0 ∨ a < (dimH K).toReal) :
    ∃ p : Sep d a, ∀ i, p.w i = (Fintype.card p.X : ℝ)⁻¹ := by
  rcases le_or_gt a 0 with ha | ha
  · obtain ⟨x,hx⟩ := d.base.core.live
    obtain ⟨U,hU,_,_⟩ := around d hx (show 1 ≤ (1:ℕ) from le_rfl)
    have pay : 1 ≤ tolerance (a*charge d U) := by
      have le := mul_nonpos_of_nonpos_of_nonneg ha (add_nonneg (loss_nn d U) (toll_nn d))
      exact le_trans (by simp [tolerance]) (tolerance_anti le)
    refine ⟨{ X := Unit
              w := fun _ => 1
              positive := fun _ => zero_lt_one
              total := by simp
              word := fun _ => U
              steep := fun _ => by exact le_trans (by exact_mod_cast (show 1 ≤ 1+reach d by omega)) hU
              pay := fun _ => pay
              gap := fun i j ne => (ne (Subsingleton.elim i j)).elim },?_⟩
    intro i
    change (1:ℝ) = (Fintype.card Unit:ℝ)⁻¹
    simp
  obtain ⟨n,hn,B,sub,gap,pay⟩ := rich d.base.core.compact ha.le (small.resolve_left ha.not_ge) (margin d)
  exact install d hn B sub gap pay ha.le

end Split

end CutOverlaps.History.Sets
