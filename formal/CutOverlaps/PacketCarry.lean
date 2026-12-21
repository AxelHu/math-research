import CutOverlaps.PacketWiring

/-! At most one binary carry per axis is needed for a grid sum.
After projection the deleted axis needs no carry. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells
variable {K : Type*}

def carry (a b : ℝ) := decide (⌊a+b⌋ ≠ ⌊a⌋+⌊b⌋)

theorem floor_add (a b : ℝ) :
    ⌊a+b⌋ = ⌊a⌋+⌊b⌋+(if carry a b then 1 else 0) := by
  have lo : ⌊a⌋+⌊b⌋ ≤ ⌊a+b⌋ := Int.le_floor.mpr (by
    push_cast
    linarith [Int.floor_le a,Int.floor_le b])
  have hi : ⌊a+b⌋ < ⌊a⌋+⌊b⌋+2 := Int.floor_lt.mpr (by
    push_cast
    linarith [Int.lt_floor_add_one a,Int.lt_floor_add_one b])
  simp only [carry,decide_eq_true_eq]
  split <;> omega

def flags (M : ℕ) (a b : K → ℝ) (l : K) := carry (M*a l) (M*b l)

theorem total_mesh (M : ℕ) (a b : K → ℝ) (l : K) :
    mesh M (a+b) l = mesh M a l + mesh M b l + (if flags M a b l then 1 else 0) := by
  rw [mesh,Pi.add_apply,mul_add,floor_add]
  rfl

variable [Fintype K] {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
variable [Finite F] (P : Measure F) [IsProbabilityMeasure P]
variable (M : ℕ) (C G : F → K → ℝ)

theorem full_mesh :
    entropy P Set.univ (label (fun x => mesh M (G x)))
      ((label C).pair (label (fun x => mesh M (C x+G x)))) ≤ Fintype.card K := by
  apply binary_price P _ _
    (fun x b l => mesh M (C x+G x) l - mesh M (C x) l - if b l then 1 else 0)
    (fun x => flags M (C x) (G x))
  intro x y hy
  have h₁ : C y = C x := hy.1
  have h₂ : mesh M (C y+G y) = mesh M (C x+G x) := hy.2
  funext l
  rw [←h₂,←h₁,total_mesh]
  ring

theorem transverse_mesh (j : K) :
    entropy P Set.univ (label (fun x => visible M j (C x)))
      ((label (fun x => mesh M (C x+G x))).pair (label (fun x => visible M j (G x)))) ≤
        ((Fintype.card K - 1 : ℕ):ℝ) := by
  let S := univ.erase j
  have e : Fintype.card (↥S) = Fintype.card K - 1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ j),card_univ]
  rw [←e]
  apply binary_price P _ _
    (fun x b l => if h : l ∈ S then
      mesh M (C x+G x) l - visible M j (G x) l - (if b ⟨l,h⟩ then 1 else 0)
      else 0)
    (fun x l => flags M (C x) (G x) l.val)
  intro x y hy
  have h₁ : mesh M (C y+G y) = mesh M (C x+G x) := hy.1
  have h₂ : visible M j (G y) = visible M j (G x) := hy.2
  funext l
  by_cases eq : l = j
  · simp [eq,S,visible,mesh,shade]
  have hl : l ∈ S := mem_erase.mpr ⟨eq,mem_univ _⟩
  rw [dif_pos hl,←h₁,←h₂,total_mesh]
  have same (y : K → ℝ) : visible M j y l = mesh M y l := by
    simp only [visible,mesh,shade,if_neg eq]
  rw [same,same]
  ring

end CutOverlaps.Dictionary.Packet
