import CutOverlaps.PlaceSelectSpliceRead

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}

namespace Layout

variable (s : Layout W a q μ l L)

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

open Cells Defect

variable {Q : Packet} {J t : ℕ} {θ ζ C width η error H c : ℝ}
    {U B : Cells (Path q.R)}

variable {j : ℕ} {b : ℝ}

theorem tests (live : 1 ≤ M) (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1)
    (slots : 0 < l) (eps : 0 < θ) (small : θ < 1/2) (nn : 0 ≤ C)
    (margins : Scale.Margins θ j b ζ) (ok : Ready p W L n ζ) (test : s.Detects p θ ζ C)
    (baseInfo : Evidence p s Q m J t U B θ width η error)
    (cost : q.chi φ ≤ H + m * Q.lyapunov + width + 7 * θ * n * c + error) :
    ScaleTests (q.track p) (a.score μ) (s.read p t U B width η error)
      Q (q.data p l slots) n m J (dimH K).toReal (CollisionSum.entropy μ id) H c θ θ θ
      (2*(C+5*nine)) (((4:ℝ)^n)⁻¹) 1 := by
  have bound : 0 ≤ 2*(C+5*nine) := by have := nine_nonneg; positivity
  refine ⟨a.score_mono pos,s.scores,bound,by positivity,
    fun _ hj => s.local_read p total slots baseInfo cost hj,
    fun _ _ => s.score _,fun _ _ => s.score _,fun _ _ => rfl,?_⟩
  intro h large
  have tail := s.tail p live pos total eps small nn margins ok test h large
  rw [a.last] at tail
  refine tail.trans_eq ?_
  change _ = (1+2*θ) * (q.limit p - q.track p (h/2)) + _ + _
  ring

theorem assemble (live : 1 ≤ M) (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1)
    (slots : 0 < l) (eps : 0 < θ) (small : θ < 1/2) (nn : 0 ≤ C)
    (margins : Scale.Margins θ j b ζ) (ok : Ready p W L n ζ) (test : s.Detects p θ ζ C)
    (baseInfo : Evidence p s Q m J t U B θ width η error)
    (cost : q.chi φ ≤ H + m * Q.lyapunov + width + 7 * θ * n * c + error)
    (windows : Pressure.bits M < θ * J) :
    ∃ y : Defect.Reading, Bounds y Q (q.data p l slots) n m (dimH K).toReal
        (CollisionSum.entropy μ id) H c θ θ θ ∧
      y.error = error + (8*(C+5*nine)/(3*(n:ℝ)^2) + ((4:ℝ)^n)⁻¹) := by
  obtain ⟨_,_,y,bounds,h⟩ :=
    (s.tests p live pos total slots eps small nn margins ok test baseInfo cost).choose
      ok.positive s.total_bound windows
  refine ⟨y,bounds,h.trans ?_⟩
  simp only [read,PacketGain.reading]
  ring

end Layout
end Shield

end CutOverlaps.History.Sets
