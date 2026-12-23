import CutOverlaps.PlaceSelectShieldFees

/-! Each suffix maps the comparison domain over an entire disk of
uniformly controlled radius, by lifting from the origin. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts

namespace Context
variable {r : Context φ I}
namespace Fees
variable {δ : ℝ} {a b p : List A} {m k : ℕ} (t : r.Fees δ)

omit [Fintype A]

theorem lower (a : List A) {z w : ℂ} (hz : z ∈ r.V) (hw : w ∈ r.V)
    (short : a.length ≤ m) :
    dist z w ≤ (2:ℝ)^(t.D*m) * dist (RealMultipliers.word φ a z) (RealMultipliers.word φ a w) := by
  have low := t.inverse.word_lower a.length (extend a.get) ⟨z,hz⟩ ⟨w,hw⟩
  change dist z w ≤ (2:ℝ)^(t.D*a.length) *
    dist (((multiply r.system.outer a.length (extend a.get)).map ⟨z,hz⟩):ℂ)
      (((multiply r.system.outer a.length (extend a.get)).map ⟨w,hw⟩):ℂ) at low
  rw [History.value_outer,History.value_outer,path_word] at low
  exact low.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ short)) dist_nonneg)

theorem cover (a : List A) (short : a.length ≤ m) :
    closedBall (RealMultipliers.word φ a 0) (period (t.D*m+t.J)) ⊆
      RealMultipliers.word φ a '' I := by
  intro z hz
  have close := mem_closedBall.mp hz
  have y : z ∈ r.V := by
    apply r.system.sub
    apply r.embed
    apply t.safe _ (r.eye (r.keep a r.zero))
    rw [←dist_eq_norm]
    exact close.trans (History.Jet.anti (Nat.le_add_left _ _))
  let zero : r.U := ⟨0,r.embed (r.domain.sub (r.eye r.zero))⟩
  let target : r.V := ⟨z,y⟩
  have eq : ((multiply r.system.extension.outer a.length (extend a.get)).map
      (r.system.extension.incl zero):ℂ) = RealMultipliers.word φ a 0 := by
    rw [←path_word]
    exact History.value_outer r.system _ _ _
  have fee := Nat.mul_le_mul_left t.D short
  have near : dist target ((multiply r.system.extension.outer a.length (extend a.get)).map
      (r.system.extension.incl zero)) ≤ tolerance (t.D*a.length:ℕ) := by
    rw [Subtype.dist_eq,eq]
    exact close.trans (History.Jet.anti (fee.trans (Nat.le_add_right _ _)))
  obtain ⟨w,ew,hw⟩ := t.inverse.lift _ _ _ _ near
  rw [Subtype.dist_eq,Subtype.dist_eq,eq] at hw
  refine ⟨w,t.disk (mem_closedBall.mpr ?_),?_⟩
  · refine hw.trans ((mul_le_mul_of_nonneg_left close (by positivity)).trans ?_)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) fee)
      (period_pos _).le).trans_eq ?_
    rw [period,period,tolerance_cost,Nat.cast_add,add_sub_cancel_left]
  rw [←path_word,←History.value_outer r.system _ _ w]
  exact congrArg Subtype.val ew

end Fees
end Context

end CutOverlaps.History.Sets.Shield
