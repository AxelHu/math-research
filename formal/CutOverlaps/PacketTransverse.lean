import CutOverlaps.PacketDirections

/-! Only the distinguished axis is retained after paying for all
transverse coordinates. No nonsingularity is needed. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells
variable {K E : Type*} [Fintype K] {m M : ℕ} {p : Fin m → Law E}
variable {V : Terms p K} {σ : K → ℝ}

def shade (j : K) (y : K → ℝ) (l : K) := if l = j then 0 else y l

def visible (M : ℕ) (j : K) (y : K → ℝ) := mesh M (shade j y)

theorem transverse (hc : centred V) (hd : diagonal V σ)
    (hσ : ∀ j, 0 ≤ σ j) (M : ℕ) (j : K) :
    price (Narrow.copies p) (fun x => visible M j (packetSum V x)) ≤
      ∑ l ∈ univ.erase j, (span M (σ l) + (2 + 1 / Real.log 2)) := by
  let f (l : K) (x : Samples p) := ⌊(M:ℝ)*packetSum V x l⌋
  apply (Shared.sum (Narrow.copies p) (fun l => label (f l)) (univ.erase j)
    (blank _) (label (fun x => visible M j (packetSum V x))) ?_).trans
  · exact sum_le_sum fun l _ => scalar_price (Narrow.copies p)
      (fun x => packetSum V x l) (hσ l) (axis_second hc hd l).le M
  intro x y h
  change visible M j (packetSum V y) = visible M j (packetSum V x)
  funext l
  by_cases e : l = j
  · simp only [visible,mesh,shade,e,if_true]
  simp only [visible,mesh,shade,if_neg e]
  exact h l (mem_erase.mpr ⟨e,mem_univ _⟩)

def dimLoss (d : ℕ) :=
  (d:ℝ) * (Real.log 44 / Real.log 2) + ((d-1:ℕ):ℝ) * (2 + 1 / Real.log 2)

theorem line_gain (hM : 0 < M)
    (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (hσ : ∀ j, 0 ≤ σ j) (h₂ : ∀ j, σ j ≤ 2) (j : K) :
    span M (σ j) - dimLoss (Fintype.card K) ≤
      price (Narrow.copies p) (fun x => mesh M (packetSum V x)) -
      price (Narrow.copies p) (fun x => visible M j (packetSum V x)) := by
  have a := entropy_lower hM hc hs hd hσ h₂
  have b := transverse hc hd hσ M j
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ j),
    card_univ] at b
  rw [gain,←add_sum_erase _ _ (mem_univ j)] at a
  unfold dimLoss
  linarith only [a,b]

end CutOverlaps.Dictionary.Packet
