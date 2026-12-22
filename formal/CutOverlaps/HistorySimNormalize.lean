import CutOverlaps.HistorySimTransport
import HolomorphicOverlaps.PlaneLinearizer

/-! Recover the contraction ratios from the fixed points, then
shrink the entire coordinate by a common positive scalar. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
open RealMultipliers
variable {A : Type*} {Ω : Set ℂ} {φ : A → ℂ → ℂ}

theorem slope (F : OpenFamily Ω φ) {h : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ h Ω) (inj : InjOn h Ω)
    (i : A) {a b : ℂ} (eq : ∀ z ∈ Ω, h (φ i z) = a * h z + b) :
    0 < ‖a‖ ∧ ‖a‖ < 1 := by
  obtain ⟨exists_fix,bound⟩ := F.fixed_point [i] (List.cons_ne_nil _ _)
  obtain ⟨p,hp,fix⟩ := exists_fix.exists
  have size : 0 < ‖deriv (φ i) p‖ ∧ ‖deriv (φ i) p‖ < 1 := bound p hp fix
  change φ i p = p at fix
  have C := OpenFamily.chart F.op hol inj
  have d := C.transport_deriv (G := fun z => a*z+b)
    (F.letter i).hol (F.letter i).maps (fun z hz => (eq z hz).symm) hp
  have lin : HasDerivAt (fun z => a*z+b) a (h p) := by
    simpa only [mul_one] using ((hasDerivAt_id' (h p)).const_mul a).add_const b
  rw [lin.deriv,fix,mul_comm (deriv h p)] at d
  rwa [mul_right_cancel₀ (C.nonzero hp) d]

variable [Fintype A] [Nonempty A]

theorem scaled {a : A → ℂ} (b : A → ℂ)
    (sz : ∀ i, 0 < ‖a i‖ ∧ ‖a i‖ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, ‖b i / (B : ℂ)‖ + ‖a i‖ ≤ 1 := by
  let cost (i : A) := ‖b i‖ / (1 - ‖a i‖)
  obtain ⟨j,_,big⟩ := Finset.exists_max_image Finset.univ cost Finset.univ_nonempty
  have nonneg : 0 ≤ cost j := div_nonneg (norm_nonneg _) (sub_nonneg.mpr (sz j).2.le)
  have pos : 0 < cost j + 1 := by positivity
  refine ⟨_,pos,?_⟩
  intro i
  have le : cost i ≤ cost j + 1 := (big i (Finset.mem_univ _)).trans (le_add_of_nonneg_right zero_le_one)
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le,
    ←le_sub_iff_add_le,div_le_iff₀ pos,mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr (sz i).2)).mp le

theorem normalize (F : OpenFamily Ω φ) (aff : HolomorphicOverlaps.AffineIn Ω φ) :
    Nonempty (Model Ω φ) := by
  obtain ⟨h,hol,inj,aff⟩ := aff
  choose a b eq using aff
  have sizes := fun i => slope F hol inj i (eq i)
  obtain ⟨B,pos,bd⟩ := scaled b sizes
  let q : Frame A := ⟨a,fun i => b i / (B : ℂ),sizes,bd⟩
  let H (z : ℂ) := h z / (B : ℂ)
  have an : AnalyticOnNhd ℂ H Ω := fun z hz => (hol z hz).div_const
  have one : InjOn H Ω := fun _ hx _ hy e =>
    inj hx hy (div_left_inj' (Complex.ofReal_ne_zero.mpr pos.ne') |>.mp e)
  have chart := OpenFamily.chart F.op an one
  have action (i : A) (z : ℂ) (hz : z ∈ Ω) : q.map i (H z) = H (φ i z) := by
    change a i * (h z / (B : ℂ)) + b i / (B : ℂ) = h (φ i z) / (B : ℂ)
    rw [eq i z hz,add_div,mul_div_assoc]
  exact ⟨⟨q,_,_,_,chart,transported F chart action,action⟩⟩

theorem of_homothetic (F : OpenFamily Ω φ) (hom : ConjugateHomothetic Ω (range φ)) :
    ∃ m : Model Ω φ, m.q.real := by
  have real := F.real_iff.mpr (Or.inr hom)
  obtain ⟨h,hol,inj,eq⟩ := hom
  have aff : HolomorphicOverlaps.AffineIn Ω φ := by
    refine ⟨h,hol,inj,?_⟩
    intro i
    obtain ⟨a,_,b,step⟩ := eq _ (mem_range_self i)
    exact ⟨a,b,step⟩
  obtain ⟨m⟩ := normalize F aff
  exact ⟨m,(m.real_iff F).mpr real⟩

end CutOverlaps.History.Sim
