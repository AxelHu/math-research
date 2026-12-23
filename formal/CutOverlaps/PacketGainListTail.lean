import CutOverlaps.PacketGainListCover

/-! A list of children per coarse interval gives one list of
level-and-child pairs around a fixed tail value. The cost of
allowing all gate levels is their number, with no independence
requirement between a gate level and its derivative bin. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components

variable {Ω Γ Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Y]
    {μ : Measure Ω} {γ : Measure Γ}
    {ν : Measure Y} {β δ ρ : ℝ}
    {P V O H F : Cells Ω} {R : Set Ω} {code : Ω → I} {x : I → ℝ}
open Phase
open scoped Classical

variable {N B : ℕ} {tail : Y → ℝ}

structure ShortTails (ν : Measure Y) (tail : Y → ℝ) (N B : ℕ) (β : ℝ) where
  set : ℕ → Set Y
  meas : ∀ u, MeasurableSet (set u)
  mass : ∀ u, 1-β/2 ≤ ν.real (set u)
  keep : ℕ → ℤ → Finset ℤ
  size : ∀ u b, (keep u b).card ≤ B
  selected : ∀ u z, z ∈ set u → digit (u+N) 0 (tail z) ∈ keep u (digit u 0 (tail z))

def child (tail : Y → ℝ) (N k v : ℕ) (z : Y) := (v,digit (k-v+N) 0 (tail z))

namespace ShortTails
variable (l : ShortTails ν tail N B β)

def loaded (v : Γ → ℕ) (k : ℕ) := {p : Γ × Y | p.2 ∈ l.set (k-v p.1)}

theorem loaded_meas [Fintype Γ] [MeasurableSingletonClass Γ] (v : Γ → ℕ) (k : ℕ) :
    MeasurableSet (l.loaded v k) := by
  have eq : l.loaded v k = ⋃ g, ({g} : Set Γ) ×ˢ l.set (k-v g) := by
    ext ⟨g,y⟩
    simp [loaded]
  rw [eq]
  exact MeasurableSet.iUnion fun g => (measurableSet_singleton _).prod (l.meas _)

theorem around (u C : ℕ) (y : Y) :
    ∃ L : Finset ℤ, L.card ≤ (2*C+1)*B ∧
      ∀ z ∈ l.set u, dist (tail z) (tail y) ≤ C*period u →
        digit (u+N) 0 (tail z) ∈ L := by
  let i := digit u 0 (tail y)
  let J := Finset.Icc (i-C) (i+C)
  have size : J.card = 2*C+1 := by
    unfold J
    rw [Int.card_Icc]
    omega
  refine ⟨J.biUnion (l.keep u),?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun j _ => l.size u j)).trans_eq (by simp [size]))
  intro z hz near
  rw [Real.dist_eq] at near
  have up := neighbor (θ := 0) near
  have low := neighbor (θ := 0) ((abs_sub_comm _ _).le.trans near)
  exact Finset.mem_biUnion.mpr ⟨digit u 0 (tail z),
    Finset.mem_Icc.mpr ⟨sub_le_iff_le_add.mpr low,up⟩,l.selected u z hz⟩

theorem tags (k V C : ℕ) (y : Y) :
    ∃ L : Finset (ℕ × ℤ), L.card ≤ (V+1)*((2*C+1)*B) ∧
      ∀ v ≤ V, ∀ z ∈ l.set (k-v), dist (tail z) (tail y) ≤ C*period (k-v) →
        child tail N k v z ∈ L := by
  choose S sz all using fun v => l.around (k-v) C y
  let I := Finset.range (V+1)
  refine ⟨I.biUnion (fun v => (S v).image (Prod.mk v)),?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun v _ => Finset.card_image_le.trans (sz v))).trans_eq (by simp [I]))
  intro v hv z hz near
  exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_range.mpr (Nat.lt_succ_of_le hv),
    Finset.mem_image_of_mem _ (all v z hz near)⟩

end ShortTails
end DistinctPressure.PacketGain.Probe
