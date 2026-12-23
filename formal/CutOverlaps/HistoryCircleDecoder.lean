import CutOverlaps.HistoryCircleEndpoints
import CutOverlaps.HistoryJetDyadic

/-! Width and label resolution may be chosen separately. The cost
of jet order n is linear in n times the width exponent. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Circle
open Direct

variable {I : Set ℂ} {s d D k n : ℕ} {C : Fin s → MarkerChart I}
    {r M h ε L : ℝ}

open Recovery (growth growth_mono growth_big)
open Route Phase Angles Components

def fine (n E B : ℕ) := ((E+1)+n*B)+1

theorem decoder (compact : IsCompact I) (id : Detects C d n L) (hd : d ≤ D) (E B : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m : ℕ in atTop, ∀ (X J : Type) (A : X → ℂ → ℂ) (R : X → J)
      (e : ℕ → X → X → Prop),
      (∀ x, MapsTo (A x) I I) → Wide I A (period (B*m)) →
      (∀ x y, (∀ t ∈ I, ‖A x t - A y t‖ ≤ period (E*m)) → R x = R y) →
      (∀ i : Fin s, ∀ x y, e i x y → Link (C i) d D r
        (period ((E+1)*m)) (period (fine n E B*m)) (A x) (A y)) →
      Endpoints e R s := by
  obtain ⟨r,M,lt,reg,step⟩ := common compact id D
  let g := growth M s
  have g0 : 0 ≤ g := zero_le_one.trans (growth_big reg.large _)
  have F : 0 < fine n E B := Nat.succ_pos _
  have pay := (Jet.decay _ F).const_mul g
  rw [mul_zero] at pay
  refine ⟨r,reg.pos,?_⟩
  filter_upwards [pay.eventually (gt_mem_nhds reg.pos),Jet.absorb (Nat.lt_succ_self E) (g*(1 + loss n M L)),
    Jet.absorb (Nat.lt_succ_self ((E+1)+n*B)) g] with m small cost err
  intro X J A R e loc size stable edge
  have pay' : g * period (fine n E B*m) ≤ period ((E+1)*m) * period (B*m)^n := by
    refine err.trans_eq ?_
    rw [Nat.add_mul,Nat.mul_assoc n,period_add,Jet.power n]
  refine endpoints hd id reg lt step (period_pos _) (period_pos _) (Jet.unit _) small.le
    (period_pos _).le pay' loc size R ?_ edge
  intro x y close
  apply stable
  intro t ht
  have le : E+1 ≤ fine n E B := by unfold fine; omega
  have gap := Jet.anti (Nat.mul_le_mul_right m le)
  refine (close _ ht).trans (le_trans ?_ cost)
  rw [mul_assoc,add_mul (1:ℝ),one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add gap le_rfl) g0


end CutOverlaps.History.Circle
