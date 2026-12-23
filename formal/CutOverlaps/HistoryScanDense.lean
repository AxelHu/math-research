import CutOverlaps.HistoryScanWitness
import CutOverlaps.DyadicScales

/-! In every interval of comparable length there is a positive
density of physical tests with the actual coding law. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

def Frequent (q : Pack A) (φ : A → ℂ → ℂ) (D : ℝ) (b n : ℕ) (η : ℝ) : Prop :=
  ∀ u : ℕ, ∃ S : Finset ℕ, η*n ≤ S.card ∧
    ∀ j ∈ S, u ≤ j ∧ j ≤ u+b*n ∧ Good q φ D η j


variable [Fintype A] (p : Normal F K D I V i r)

theorem frequent {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : Pack A) (b v : ℕ), n ≤ v → v ≤ b*n →
      (∀ u : ℕ, pointPrice q p (u+v) - pointPrice q p u ≤ (D-δ)*v) →
      Frequent q φ D b n (δ * Real.log 2 / 8) := by
  let η := δ * Real.log 2 / 8
  have pos : 0 < η := by unfold η; have := log_two_pos; positivity
  obtain ⟨t,ht⟩ := eventually_atTop.1 (Ball.periods_zero.eventually
    (gt_mem_nhds (show 0 < η/8 by positivity)))
  obtain ⟨m,hm⟩ := exists_nat_gt (((t:ℝ)+5)/η)
  filter_upwards [eventually_ge_atTop m] with n hn
  intro q b v nv vb low u
  let S := levels q p u v t (2*η)
  have start (k) (hk : k ∈ S) : k < v ∧ t ≤ k ∧ 2*η ≤ oscillation q p (u+v) k :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩
  refine ⟨S.image (fun k => u+v-k),?_,?_⟩
  · have inj : Set.InjOn (fun k => u+v-k) (S : Set ℕ) := by
      intro a ha b hb same
      have ha' := (start a ha).1
      have hb' := (start b hb).1
      change u+v-a = u+v-b at same
      omega
    rw [Finset.card_image_of_injOn inj]
    have h := level_count q p u v t (show 0 ≤ 2*η by positivity)
    have j := mul_le_mul_of_nonneg_right (low u) log_two_pos.le
    have l := (div_lt_iff₀ pos).mp (hm.trans_le (Nat.cast_le.mpr hn))
    have z := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr nv) pos.le
    unfold S
    unfold η at *
    linarith only [h,j,l,z]
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨kv,tk,hi⟩ := start k hk

    exact ⟨by omega,by omega,detect q p (show k ≤ u+v by omega) hi
      (by change 8 * period k ≤ η; linarith only [ht k tk])⟩

include p in
theorem at_all_scales (E : ℝ) (a : ℕ) {ρ : ℝ} (pos : 0 < ρ) :
    ∃ b : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : Pack A, Costs q φ I E (2*ρ*n) (a*n) → Frequent q φ D b n η := by
  let δ := (D-(dimH K).toReal)/2
  have pd : 0 < δ := by unfold δ; linarith only [p.gap.2.1]
  obtain ⟨b,hb⟩ := defect p a E pos (by unfold δ; linarith) pd
  refine ⟨b,δ * Real.log 2 / 8,by have := log_two_pos; positivity,?_⟩
  filter_upwards [hb,frequent p pd] with n costs tests
  intro q c
  obtain ⟨v,lo,hi,h⟩ := costs q c
  exact tests q _ _ lo hi h

end CutOverlaps.History.Sets.Scan
