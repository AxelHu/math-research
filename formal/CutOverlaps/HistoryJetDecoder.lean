import CutOverlaps.HistoryJetEndpoints
import CutOverlaps.HistoryJetDyadic

/-! One common output and width exponent E. The error exponent
is chosen from the low jet order n before choosing the larger
approximation degree D. -/

noncomputable section
open Set Filter Metric Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Recovery
open Jet
local notation "seg" => Icc (0:ℝ) 1

variable {s d D k n : ℕ} {C : Fin s → MarkerChart seg}
    {r M h ε L : ℝ}
open Route Phase

def fine (n E : ℕ) := 2^n * (E+1) + 1

theorem decoder (id : Detects C d n L) (hd : d ≤ D) (E : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ m : ℕ in atTop, ∀ (X J : Type) (A : X → ℝ → ℝ) (R : X → J)
      (e : ℕ → X → X → Prop),
      (∀ x, MapsTo (A x) seg seg) → Wide A (period (E*m)) →
      (∀ x y, (∀ t ∈ seg, |A x t - A y t| ≤ period (E*m)) → R x = R y) →
      (∀ i : Fin s, ∀ x y, e i x y → Link (C i) d D r
        (period ((E+1)*m)) (period (fine n E*m)) (A x) (A y)) →
      Endpoints e R s := by
  obtain ⟨r,M,lt,reg,step⟩ := common id D
  let g := growth M s
  have g0 : 0 ≤ g := zero_le_one.trans (growth_big reg.large _)
  have F : 0 < fine n E := Nat.succ_pos _
  have pay := (Jet.decay _ F).const_mul g
  rw [mul_zero] at pay
  refine ⟨r,reg.pos,?_⟩
  filter_upwards [pay.eventually (gt_mem_nhds reg.pos),Jet.absorb (Nat.lt_succ_self E) n,
    Jet.absorb (Nat.lt_succ_self E) (g*(1 + loss n M L)),
    Jet.absorb (Nat.lt_succ_self (2^n*(E+1))) g] with m small width cost err
  intro X J A R e loc size stable edge
  rw [Nat.mul_assoc,power (2^n)] at err
  refine endpoints hd id reg lt step (period_pos _) (Jet.unit _) small.le (period_pos _).le err
    loc (fun x => ?_) R ?_ edge
  · obtain ⟨a,b,room,sub⟩ := size x
    exact ⟨a,b,(add_le_add le_rfl width).trans room,sub⟩
  intro x y close
  apply stable
  intro t ht
  have le : E+1 ≤ fine n E := (Nat.le_mul_of_pos_left _ (by positivity :
    0 < (2:ℕ)^n)).trans (Nat.le_succ _)
  have gap := Jet.anti (Nat.mul_le_mul_right m le)
  refine (close _ ht).trans (le_trans ?_ cost)
  rw [mul_assoc,add_mul (1:ℝ),one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add gap le_rfl) g0

end CutOverlaps.History.Recovery
