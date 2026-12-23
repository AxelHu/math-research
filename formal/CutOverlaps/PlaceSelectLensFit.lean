import CutOverlaps.PlaceSelectLensMatch
import CutOverlaps.PlaceSelectLensObserve

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y X : Type*} {tail : Y → ℂ} {J P G H : List A}
    {C L W M u δ ρ : ℝ} {N b k T lo hi : ℕ}

local notation "run" => RealMultipliers.word φ

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    [MeasurableSpace Γ] {label : Cells Γ} (q : Gate φ I label N T C)


def listCost (T b B c : ℕ) := (T+1)*((2*b+1)^2*B)*(2*(2*c+1)^2)

variable [Fintype Γ] [MeasurableSingletonClass Γ] {γ : Measure Γ}
  [MeasurableSpace Y] {ν : Measure Y} {β ε : ℝ} {B c : ℕ}
  {screen : Screen γ Y (β/2)} {gate : Gate φ I screen.label N T C}

theorem Crossing.compatible (p : Crossing gate J P k W M L ρ)
    (pc : 0 ≤ C) (inside : ∀ y, tail y ∈ I)
    (l : Tails ν tail N B β) (marks : ∀ y, screen.angle y = polar D N (gate.read tail y))
    (size : footprint d.data.maximum M ≤ b)
    (price : 4*C*distanceFee d.data.maximum d.data.loss M C L W ≤ c)
    (limit : listCost T b B c * tolerance screen.t ≤ ε) :
    screen.compatible (fits (gate.forecast tail J) (gate.forecast tail P) ρ
      (l.loaded gate.level k)) ε := by
  intro y a
  let ok := fits (gate.forecast tail J) (gate.forecast tail P) ρ (l.loaded gate.level k)
  let Q := screen.label.atPoint a ∩ cols ok y
  let hit := fun g tag => ∃ z : Y, stamp tail N k (gate.level g) z = tag ∧
    dist (gate.forecast tail J g y) (gate.forecast tail P g z) < ρ
  obtain ⟨tags,count,list⟩ := l.tags k T b y
  have included : ∀ g ∈ Q, ∃ j ∈ tags, hit g j := by
    rintro g ⟨_,z,seen,near⟩
    have close := p.location d (inside y) (inside z) g near
    have large := close.trans (mul_le_mul_of_nonneg_right size (period_pos _).le)
    exact ⟨_,list _ (gate.high g) z seen large,z,rfl,near⟩
  have short : ∀ g ∈ Q, ∀ h ∈ Q, ∀ j, hit g j → hit h j →
      side (gate.read tail y g) = side (gate.read tail y h) →
      ∀ b, |coordinates D (gate.read tail y g) b - coordinates D (gate.read tail y h) b| ≤
        c*period N := by
    rintro g hg h hh j ⟨z,tag,near⟩ ⟨w,tag',near'⟩ eq b
    have same : h ∈ screen.label.atPoint g := by rw [screen.label.stable hg.1]; exact hh.1
    exact (p.match_tag d pc inside same near near' (tag.trans tag'.symm) eq b).trans
      (mul_le_mul_of_nonneg_right price (period_pos _).le)
  obtain ⟨L,bound,all⟩ := Lens.cover D (gate.read tail y) Q hit tags included short
  have cards := bound.trans (Nat.mul_le_mul_right _ count)
  refine ⟨L,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cards)
    (tolerance_pos screen.t).le).trans limit,?_⟩
  intro g same good
  rw [marks]
  exact all g ⟨same,good⟩

end Lens

end CutOverlaps.History.Sets
