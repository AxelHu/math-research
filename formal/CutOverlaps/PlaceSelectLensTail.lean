import CutOverlaps.PlaceSelectLensPolar

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles


variable {Y Γ : Type*} [MeasurableSpace Y] [MeasurableSpace Γ]
    {ν : Measure Y} {tail : Y → ℂ} {N B : ℕ} {β : ℝ}

def square (u : ℕ) (z : ℂ) := (digit u 0 z.re,digit u 0 z.im)

theorem square_close {z w : ℂ} (eq : square N z = square N w) :
    dist z w ≤ 2 * period N := by
  obtain ⟨one,two⟩ := Prod.mk.inj eq
  rw [dist_eq_norm,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (Phase.close one) (Phase.close two))

structure Tails (ν : Measure Y) (tail : Y → ℂ) (N B : ℕ) (β : ℝ) where
  set : ℕ → Set Y
  meas : ∀ u, MeasurableSet (set u)
  mass : ∀ u, 1-β/2 ≤ ν.real (set u)
  keep : ℕ → ℤ × ℤ → Finset (ℤ × ℤ)
  size : ∀ u b, (keep u b).card ≤ B
  selected : ∀ u z, z ∈ set u → square (u+N) (tail z) ∈ keep u (square u (tail z))

def stamp (tail : Y → ℂ) (N k v : ℕ) (z : Y) := (v,square (k-v+N) (tail z))

namespace Tails

variable (l : Tails ν tail N B β)

def loaded (v : Γ → ℕ) (k : ℕ) := {p : Γ × Y | p.2 ∈ l.set (k-v p.1)}

theorem loaded_meas [Fintype Γ] [MeasurableSingletonClass Γ] (v : Γ → ℕ) (k : ℕ) :
    MeasurableSet (l.loaded v k) := by
  have eq : l.loaded v k = ⋃ g, ({g} : Set Γ) ×ˢ l.set (k-v g) := by
    ext ⟨g,y⟩
    simp [loaded]
  rw [eq]
  exact MeasurableSet.iUnion fun g => (measurableSet_singleton _).prod (l.meas _)

theorem around (u C : ℕ) (y : Y) :
    ∃ L : Finset (ℤ × ℤ), L.card ≤ (2*C+1)^2*B ∧
      ∀ z ∈ l.set u, dist (tail z) (tail y) ≤ C*period u →
        square (u+N) (tail z) ∈ L := by
  let span := fun i : ℤ => Finset.Icc (i-C) (i+C)
  have size (i : ℤ) : (span i).card = 2*C+1 := by
    unfold span
    rw [Int.card_Icc]
    omega
  have near {x w : ℝ} (small : |x-w| ≤ C*period u) : digit u 0 x ∈ span (digit u 0 w) := by
    have up := neighbor (θ := 0) small
    have low := neighbor (θ := 0) ((abs_sub_comm _ _).le.trans small)
    exact Finset.mem_Icc.mpr ⟨sub_le_iff_le_add.mpr low,up⟩
  let J := span (digit u 0 (tail y).re) ×ˢ span (digit u 0 (tail y).im)
  refine ⟨J.biUnion (l.keep u),?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun j _ => l.size u j)).trans_eq (by simp [J,size,sq]))
  intro z hz close
  rw [dist_eq_norm] at close
  exact Finset.mem_biUnion.mpr ⟨square u (tail z),Finset.mem_product.mpr
    ⟨near ((Complex.abs_re_le_norm _).trans close),near ((Complex.abs_im_le_norm _).trans close)⟩,
    l.selected u z hz⟩

theorem tags (k V C : ℕ) (y : Y) :
    ∃ L : Finset (ℕ × ℤ × ℤ), L.card ≤ (V+1)*((2*C+1)^2*B) ∧
      ∀ v ≤ V, ∀ z ∈ l.set (k-v), dist (tail z) (tail y) ≤ C*period (k-v) →
        stamp tail N k v z ∈ L := by
  choose S sz all using fun v => l.around (k-v) C y
  let I := Finset.range (V+1)
  refine ⟨I.biUnion (fun v => (S v).image (Prod.mk v)),?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun v _ => Finset.card_image_le.trans (sz v))).trans_eq (by simp [I]))
  intro v hv z hz near
  exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_range.mpr (Nat.lt_succ_of_le hv),
    Finset.mem_image_of_mem _ (all v z hz near)⟩

end Tails
end Lens

end CutOverlaps.History.Sets
