import CutOverlaps.ClockPacketPhysical
import CutOverlaps.ClockPacketGap
import CutOverlaps.DyadicScales

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
open scoped Classical

variable {K : Set unitInterval} (q : Source K)

def Good (η : ℝ) (j : ℕ) : Prop :=
  ∃ g : ℝ → ℝ, Test (period j) g ∧
    η ≤ ∫ x, delta (period j) g (q.output x) ∂q.paths

def Frequent (b n : ℕ) (η : ℝ) : Prop :=
  ∀ u : ℕ, ∃ S : Finset ℕ, η*n ≤ S.card ∧
    ∀ j ∈ S, u ≤ j ∧ j ≤ u+b*n ∧ Good q η j

theorem frequent {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K : Set unitInterval} (q : Source K) (b v : ℕ), n ≤ v → v ≤ b*n →
      (∀ u : ℕ, pointPrice q (u+v) - pointPrice q u ≤ (1-δ)*v) →
      Frequent q b n (δ * Real.log 2 / 8) := by
  let η := δ * Real.log 2 / 8
  have p : 0 < η := by unfold η; have := log_two_pos; positivity
  obtain ⟨t,ht⟩ := eventually_atTop.1 (Ball.periods_zero.eventually
    (gt_mem_nhds (show 0 < η/2 by positivity)))
  obtain ⟨m,hm⟩ := exists_nat_gt (((t:ℝ)+3)/η)
  filter_upwards [eventually_ge_atTop m] with n hn
  intro K q b v nv vb low u
  let S := levels q u v t (2*η)
  have start (k) (hk : k ∈ S) : k < v ∧ t ≤ k ∧ 2*η ≤ responseAt q (u+v) k :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩
  refine ⟨S.image (fun k => u+v-k),?_,?_⟩
  · have inj : Set.InjOn (fun k => u+v-k) (S : Set ℕ) := by
      intro a ha b hb same
      have ha' := (start a ha).1
      have hb' := (start b hb).1
      change u+v-a = u+v-b at same
      omega
    rw [Finset.card_image_of_injOn inj]
    have h := level_count q u v t (show 0 ≤ 2*η by positivity)
    have j := mul_le_mul_of_nonneg_right (low u) log_two_pos.le
    have l := (div_lt_iff₀ p).mp (hm.trans_le (Nat.cast_le.mpr hn))
    have z := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr nv) p.le
    unfold S
    unfold η at *
    linarith only [h,j,l,z]
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨kv,tk,hi⟩ := start k hk
    obtain ⟨g,tg,s⟩ := real_test q (show k ≤ u+v by omega)
    refine ⟨by omega,by omega,g,tg,?_⟩
    change η ≤ _
    linarith only [hi,s,ht k tk]

end DistinctPressure.PacketGain.Clock
