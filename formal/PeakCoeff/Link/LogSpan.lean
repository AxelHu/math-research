import PeakCoeff.Link.PeakCount

/-! The positive generator of the logarithmic lattice is determined
by the original contraction ratios, hence has no hidden multiple. -/
noncomputable section
namespace PeakLink
open PeakBridge

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def LogSpan (r : I → ℝ) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ (∀ i, ∃ n : ℕ, 0<n ∧ -Real.log (r i) = n*ℓ) ∧
  ∀ t : ℝ, (∀ i, ∃ m : ℤ, -Real.log (r i) = m*t) → ∃ m : ℤ, ℓ=m*t

namespace Presentation
variable {T : PeakSystem I V} (P : Presentation T G)

theorem log_mul (g h : G) : -Real.log (P.S.scale (g*h)) =
    -Real.log (P.S.scale g) + -Real.log (P.S.scale h) := by
  rw [map_mul,Real.log_mul (P.S.pos _).ne' (P.S.pos _).ne']
  ring

theorem log_span : LogSpan T.r (-Real.log (P.S.scale P.step)) := by
  refine ⟨neg_pos.mpr (Real.log_neg (P.S.pos _) P.step_lt),fun i => ?_,fun t ht => ?_⟩
  · refine ⟨P.duration i,P.duration_pos i,?_⟩
    rw [P.letter_ratio,Real.log_pow,mul_neg]
  have hp (g : G) (hg : g ∈ P.C.S) : ∃ m : ℤ, -Real.log (P.S.scale g)=m*t := by
    rw [P.gen_closure] at hg
    induction hg using Submonoid.closure_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [P.gen_scale]
      exact ht i
    | one => exact ⟨0,by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨m,hm⟩ := ha
      obtain ⟨n,hn⟩ := hb
      exact ⟨m+n,by rw [P.log_mul,hm,hn,Int.cast_add,add_mul]⟩
  obtain ⟨d,hd,hs⟩ := P.C.clear P.step
  obtain ⟨a,ha⟩ := hp _ hs
  obtain ⟨b,hb⟩ := hp _ hd
  refine ⟨a-b,?_⟩
  rw [P.log_mul,hb] at ha
  rw [Int.cast_sub,sub_mul]
  exact eq_sub_of_add_eq ha

end Presentation
end PeakLink
