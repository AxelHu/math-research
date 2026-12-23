import CutOverlaps.PlaceSelectShieldBroad

/-! The inverse state is analytic on the whole padded observation
domain. Uniqueness and commutation use the actual word equations. -/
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

def need (m : ℕ) := t.C*(t.D*m+t.J)

structure Solves (a b : List A) (P : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ P r.Δ
  near : ∀ z ∈ r.Δ, ‖P z - z‖ ≤ period t.J
  eq : ∀ z ∈ r.Ω, RealMultipliers.word φ b (P z) = RealMultipliers.word φ a z

theorem solve (len : a.length = b.length) (short : a.length ≤ m)
    (close : ∀ x ∈ I, dist (RealMultipliers.word φ a x) (RealMultipliers.word φ b x)
      ≤ period (t.need m)) : ∃ P, t.Solves a b P := by
  have pos := Nat.add_pos_right (t.D*m) t.fine
  have cm := t.complex_close len pos close
  have eqb : composeMaps φ a.length (extend b.get) = RealMultipliers.word φ b := by
    rw [len,path_word]
  have base : dist (multiply r.system.inner a.length (extend a.get))
      (multiply r.system.inner a.length (extend b.get)) ≤ period (t.D*m+t.J) := by
    apply (r.system.close _ _ _ (period_pos _).le).mpr
    rw [path_word,eqb]
    exact cm
  have price : t.D*a.length ≤ t.D*m := Nat.mul_le_mul_left _ short
  have lift : Components.Branch r.system.extension a.length
      (extend a.get) (extend b.get) (period t.J) := by
    apply t.inverse.branch
    · exact base.trans (History.Jet.anti (price.trans (Nat.le_add_right _ _)))
    refine (mul_le_mul_of_nonneg_left base (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) price)
      (period_pos _).le).trans_eq ?_
    rw [period,period,tolerance_cost,Nat.cast_add,add_sub_cancel_left]
  obtain ⟨P,sol,near⟩ := History.solve r.system lift
  refine ⟨P,sol.analytic.mono r.inner,fun z hz => near _ (r.embed hz),?_⟩
  intro z hz
  rw [←eqb,←path_word]
  exact sol.identifies _ (r.embed (r.domain.sub hz))

variable {t} {P Q : ℂ → ℂ}

omit [Nonempty A] in
theorem Solves.delta (s : t.Solves a b P) : MapsTo P r.Ω r.Δ :=
  fun z hz => t.safe _ hz _ (s.near z (r.domain.sub hz))

theorem Solves.unique (x : t.Solves a b P) (y : t.Solves a b Q) : EqOn P Q r.Ω := by
  intro z hz
  have sub := r.embed.trans r.system.sub
  have inj := History.injective_word r.system b.length (extend b.get)
  rw [path_word] at inj
  exact inj (sub (x.delta hz)) (sub (y.delta hz))
    ((x.eq _ hz).trans (y.eq _ hz).symm)

theorem Solves.step (x : t.Solves a b P) (y : t.Solves (a ++ p) (b ++ p) Q)
    {z : ℂ} (hz : z ∈ r.Ω) :
    P (RealMultipliers.word φ p z) = RealMultipliers.word φ p (Q z) := by
  have h := r.small p hz
  have sub := r.embed.trans r.system.sub
  have inj := History.injective_word r.system b.length (extend b.get)
  rw [path_word] at inj
  apply inj (sub (x.delta h)) (sub (r.large _ (y.delta hz)))
  have eq := y.eq z hz
  rw [RealMultipliers.word_append,RealMultipliers.word_append,Function.comp_apply,
    Function.comp_apply] at eq
  rw [x.eq _ h,eq]

end Fees
end Context

end CutOverlaps.History.Sets.Shield
