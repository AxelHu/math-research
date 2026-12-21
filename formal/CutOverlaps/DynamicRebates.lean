import CutOverlaps.DynamicNormals

/-! Only two tails of the single-block rebate enter the estimate.
Large rebates can be capped at the upper tier, so no bound on
the worst price or spelling information is needed. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset

variable {A ι : Type*} {a : ℕ} (b : ι → Word A a → ℝ)
    (u : Policy A ι a) {β γ B : ℝ}

def below (γ : ℝ) (v : ι) (w : Word A a) := b v w < γ*a
def above (B : ℝ) (v : ι) (w : Word A a) := B*a ≤ b v w

theorem single_gain (nn : ∀ v w, 0 ≤ b v w) (base : 0 ≤ β) (small : γ ≤ β)
    (i : ℕ) (x : Path A) :
    γ*a + ((B-β)*a) * (events (above b B) u i).indicator (fun _ => (1:ℝ)) x -
      (β*a) * (events (below b γ) u i).indicator (fun _ => (1:ℝ)) x ≤
      b (u i (block 0 (i*a) x)) (block (i*a) a x) := by
  let z := b (u i (block 0 (i*a) x)) (block (i*a) a x)
  have e : γ*(a:ℝ) ≤ β*a := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have h : 0 ≤ β*(a:ℝ) := by positivity
  have k : 0 ≤ z := nn _ _
  simp only [events,hit,above,below,Set.indicator,Set.mem_setOf_eq]
  change γ*a + (B-β)*a*(if B*a ≤ z then 1 else 0) -
    β*a*(if z < γ*a then 1 else 0) ≤ z
  split <;> split <;> linarith

theorem gain_sum (nn : ∀ v w, 0 ≤ b v w) (base : 0 ≤ β) (small : γ ≤ β)
    (B : ℝ) (m : ℕ) (x : Path A) :
    ↑m*(γ*a) + ((B-β)*a)*visits (events (above b B) u) m x -
      (β*a)*visits (events (below b γ) u) m x ≤ bill b u m x := by
  have e := sum_le_sum (s := range m)
    (fun i _ => single_gain b u (B := B) nn base small i x)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ←mul_sum,←mul_sum] at e
  exact e

theorem aggregate (nn : ∀ v w, 0 ≤ b v w) (base : 0 ≤ β)
    (small : γ ≤ β) (large : β < B) {m : ℕ} {x : Path A}
    {τ ρ ζ : ℝ} (room : ζ ≤ γ+(B-β)*ρ-β*τ)
    (low : visits (events (below b γ) u) m x ≤ τ*m)
    (high : ρ*m ≤ visits (events (above b B) u) m x) :
    ζ*a*m ≤ bill b u m x := by
  have pos := sub_pos.mpr large
  refine le_trans ?_ (gain_sum b u nn base small B m x)
  linarith only [mul_le_mul_of_nonneg_left high (show 0 ≤ (B-β)*a by positivity),
    mul_le_mul_of_nonneg_left low (show 0 ≤ β*a by positivity),
    mul_le_mul_of_nonneg_right room (show 0 ≤ (a:ℝ)*m by positivity)]

end CutOverlaps.Dictionary.Past.Dynamic
