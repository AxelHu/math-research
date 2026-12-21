import CutOverlaps.AngleLoss
import CutOverlaps.GridChildren

/-! The layer length only has to exceed W times the word length.
W depends on the slope gap and the desired error exponent.
All polynomial costs and the length threshold can be fixed later. -/

noncomputable section
open Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Phase

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {p : Process A} {d : Coding A I} {D d₀ E C : ℝ} {k L N : ℕ}

def UniformProfile (p : Process A) (d : Coding A I) (D : ℝ) : Prop :=
  ∀ x : ℝ, D < x → ∀ᶠ L : ℕ in atTop, ∀ u : ℕ,
    entropyOf p (d.cell 0 (u+L)) - entropyOf p (d.cell 0 u) ≤ x * L

structure Budget (e : Exponents D d₀) (E C : ℝ) (k L N : ℕ) : Prop where
  positive : 0 < L
  large : 1 ≤ e.δ * L
  count : ∀ P : ℝ, P * tolerance (d₀*L) ≤ C * (L:ℝ)^k →
    P * tolerance ((d₀+e.δ)*L) ≤ 1
  pay : ∀ J : ℝ, J * tolerance (e.τ*L) ≤ C * (L:ℝ)^k →
    J * tolerance (e.a*L) ≤ tolerance (E*N) * tolerance (e.d*L)

theorem UniformProfile.eventual (profile : UniformProfile p d D) (e : Exponents D d₀) :
    ∀ᶠ L : ℕ in atTop, Profile p d L (e.d*L) e.β := by
  filter_upwards [profile _ e.sparse] with L bound
  intro u
  rw [←mul_assoc]
  exact bound u

theorem Exponents.budgets (e : Exponents D d₀) (E : ℝ) :
    ∃ W : ℕ, 0 < W ∧ ∀ C : ℝ, ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, ∀ N : ℕ, W*N ≤ L →
      Budget e E C k L N := by
  obtain ⟨W,hW,paid⟩ := e.list_payment E
  refine ⟨W,hW,fun C k => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (1/e.δ)
  filter_upwards [paid C k,e.angle_count C k,eventually_ge_atTop M,eventually_gt_atTop 0]
    with L pay count large pos
  intro N h
  refine ⟨pos,?_,count,pay N h⟩
  rw [mul_comm]
  exact (div_le_iff₀ e.loss).mp (hM.le.trans (Nat.cast_le.mpr large))

end CutOverlaps.Angles
