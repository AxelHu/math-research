import CutOverlaps.PairOpenSpan
import CutOverlaps.PairOpenAxis
import CutOverlaps.PairOpenTangent

/-! The three cases are exhaustive and disjoint. Full real affine
span is tested on the fixed points of the individual letters alone. -/

noncomputable section
open Set Function
namespace RealMultipliers

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}

namespace RealModel

variable (r : RealModel Ω φ) (F : OpenFamily Ω φ)
include F

theorem line_of_curve (i : ι) (curve : InvariantCurve Ω (range φ)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ j, (d * (r.centres j - r.centres i)).im = 0 := by
  let ψ := conjugate r.h r.k φ
  have C := r.chart
  have G : Family r.U ψ := F.bounded_family C r.bounded
  have agree (j) (z) (hz : z ∈ Ω) : ψ j (r.h z) = r.h (φ j z) := F.words C [j] hz
  have back (j) (y) (hy : y ∈ r.U) : φ j (r.k y) = r.k (ψ j y) :=
    C.reverse_letters (fun a => (F.letter a).maps) agree hy
  have transported := C.flip.pull_invariant (fun a => (G.letter a).maps) back curve
  obtain ⟨Γ,live,sub,closed,reg,inv⟩ := transported
  have middle (j) : r.centres j ∈ Γ := by
    have fix : ψ j (r.centres j) = r.centres j :=
      (agree j _ (r.inside j)).trans (congrArg r.h (r.fixed j))
    exact fixed_in_curve ((G.letter j).attracting G.domain (C.forward (r.inside j)) fix)
      live sub closed (inv _ (mem_range_self j))
  obtain ⟨d,nz,direction⟩ := tangent_rays reg (middle i)
  refine ⟨d,nz,fun j => direction _ (r.a i) (r.size i).1 (r.size i).2 ?_⟩
  intro n
  induction n with
  | zero => simpa using middle j
  | succ n ih =>
    have next := inv _ (mem_range_self i) ih
    change r.h (φ i (r.k _)) ∈ Γ at next
    rw [r.action _ _ (C.backward (sub ih)),C.right (sub ih)] at next
    refine Eq.mp (congrArg (· ∈ Γ) ?_) next
    unfold centres
    rw [pow_succ,Complex.ofReal_mul]
    ring

theorem curve_iff : InvariantCurve Ω (range φ) ↔ affineSpan ℝ (range r.centres) ≠ ⊤ := by
  obtain ⟨z,hz⟩ := F.conn.nonempty
  obtain ⟨i,_⟩ := F.moves z hz
  rw [line_iff _ i]
  exact ⟨r.line_of_curve F i,fun ⟨_,nz,all⟩ => r.curve_of_line F i nz all⟩

end RealModel

def FullReal (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∃ r : RealModel Ω φ, affineSpan ℝ (range r.centres) = ⊤

namespace OpenFamily

variable (F : OpenFamily Ω φ)
include F

theorem full_iff : FullReal Ω φ ↔ AllReal Ω φ ∧ ¬InvariantCurve Ω (range φ) := by
  constructor
  · rintro ⟨r,top⟩
    exact ⟨F.real_iff.mpr (Or.inr r.homothetic),fun curve => (r.curve_iff F).mp curve top⟩
  rintro ⟨real,no⟩
  obtain ⟨r⟩ := F.homothety_model ((F.real_iff.mp real).resolve_left no)
  exact ⟨r,by_contra fun ne => no ((r.curve_iff F).mpr ne)⟩

theorem trichotomy :
    (¬AllReal Ω φ ∨ InvariantCurve Ω (range φ) ∨ FullReal Ω φ) ∧
    (InvariantCurve Ω (range φ) → AllReal Ω φ) ∧
    (FullReal Ω φ → AllReal Ω φ ∧ ¬InvariantCurve Ω (range φ)) := by
  refine ⟨?_,fun curve => F.real_iff.mpr (Or.inl curve),F.full_iff.mp⟩
  by_cases real : AllReal Ω φ
  · right
    by_cases curve : InvariantCurve Ω (range φ)
    · exact Or.inl curve
    exact Or.inr (F.full_iff.mpr ⟨real,curve⟩)
  exact Or.inl real

end OpenFamily
end RealMultipliers
