import CutOverlaps.PlaceSelectCollisionActual

/-! Under exponential separation the coarse label is already exact
at a fixed linear precision. This case uses no inverse branch. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l t u M : ℕ}
omit [Fintype A] [Nonempty A]

def Separated (φ : A → ℂ → ℂ) (I : Set ℂ) (C : ℕ) : Prop :=
  ∀ a b : List A, 0 < a.length → a.length = b.length →
    (∀ x ∈ I, dist (RealMultipliers.word φ a x) (RealMultipliers.word φ b x) ≤
      period (C*a.length)) →
    EqOn (RealMultipliers.word φ a) (RealMultipliers.word φ b) I

theorem separated (low : ExponentialLower φ I) : ∃ C, Separated φ I C := by
  obtain ⟨c,hc,control⟩ := low
  obtain ⟨C,hC⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1/2:ℝ) < 1)
  refine ⟨C,?_⟩
  intro a b ha len close
  by_contra ne
  have live : I.Nonempty := by
    by_contra none
    exact ne fun x hx => (none ⟨x,hx⟩).elim
  have gap := control a.reverse b.reverse (by simpa using len) (by
    simpa only [RealMultipliers.OpenFamily.field_word,List.reverse_reverse] using ne)
  rw [List.length_reverse,wordGap,RealMultipliers.OpenFamily.field_word,
    RealMultipliers.OpenFamily.field_word,List.reverse_reverse,List.reverse_reverse] at gap
  have strict : period (C*a.length) < c^a.length := by
    rw [period,tolerance_nat,pow_mul]
    exact pow_lt_pow_left₀ hC (by positivity) ha.ne'
  apply strict.not_ge
  apply gap.trans
  apply csSup_le (live.image _)
  rintro _ ⟨x,hx,rfl⟩
  change ‖run b x - run a x‖ ≤ _
  rw [norm_sub_rev,←dist_eq_norm]
  exact close _ hx

variable {C : ℕ} {X : Type*} [Fintype X] (a : Target φ I M n X)

theorem Separated.exact (sep : Separated φ I C)
    (live : 1 ≤ M) (late : C*a.length ≤ t) : Function.Injective (a.tag t) := by
  intro x y same
  apply a.unique
  apply sep _ _ (by rw [a.len]; exact a.positive) (by rw [a.len,a.len])
  intro z hz
  rw [a.len]
  exact (a.near live same z hz).trans (History.Jet.anti late)

theorem Separated.free (sep : Separated φ I C)
    (live : 1 ≤ M) (late : C*a.length ≤ t) (p : X → ℝ) (u : ℕ) :
    conditional p (a.tag t) (a.tag u) = 0 := by
  have inj := sep.exact a live late
  unfold conditional
  exact sub_eq_zero.mpr (entropy_same p (fun x y =>
    ⟨fun h => congrArg Prod.fst h,fun h => congrArg (fun v => (a.tag t v,a.tag u v)) (inj h)⟩))

end CutOverlaps.History.Sets.Shield
