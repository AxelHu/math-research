import CutOverlaps.PacketGainBlChain
import CutOverlaps.PacketGainBlRoot

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}

variable {ε : ℝ} {k : ℕ}

structure Charts (r : ℝ) where
  pos : 0 < r
  centers : Finset unitInterval
  dense : ∀ x : unitInterval, ∃ y ∈ centers, dist x y ≤ r/2
  steps : ℕ
  long : 1 ≤ (steps:ℝ)*r

theorem charts (hr : 0 < r) : Nonempty (Charts r) := by
  classical
  obtain ⟨s,_,fin,h⟩ := finite_approx_of_totallyBounded
    (isCompact_univ (X := unitInterval)).totallyBounded (r/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/r)
  refine ⟨hr,fin.toFinset,?_,m,((div_lt_iff₀ hr).mp hm).le⟩
  intro x
  obtain ⟨y,hy,near⟩ := Set.mem_iUnion₂.mp (h (mem_univ x))
  exact ⟨y,fin.mem_toFinset.mpr hy,(mem_ball.mp near).le⟩

theorem Charts.disks (C : Charts r) (hf : Tube f r A)
    (ha : 0 < A) (pos : 0 < ε) (small : ε ≤ r)
    (x : unitInterval) (anchor : A < (2:ℝ)^k * ‖f (pt x)‖) :
    ∃ Z : unitInterval → Finset ℂ,
      ∀ y, Local f (pt y) r A ε (2^C.steps*k) (Z y) := by
  apply Classical.axiomOfChoice
  intro y
  obtain ⟨z,hz,good⟩ := hf.chain C.pos x y anchor C.steps ((unit_bound x y).trans C.long)
  exact (hf y).localize C.pos ha pos small hz good

end DistinctPressure.PacketGain.Localization
