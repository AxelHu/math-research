import CutOverlaps.HistoryScanWheel

/-! Charge a successful pair once. The two compared rows
are allowed to have overlapping images as records. Neither
injectivity of the packet construction nor an injective
choice from pairs to records is assumed. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Dial dialLaw)
open Frame (mark clock)
variable {q : Pack A} {b : A} {s h N : ℕ}

namespace Draw
variable (p : Draw q i b s h)

def shifts (m : ℕ) (t : Fin (h+1)) (a : Bool) : Fin (m+1) → Fin (h+1) :=
  Fin.cases (if a then t+1 else t) (fun _ => t)

def turn (t : Fin (h+1)) (a : Bool) (w : Word p.Wheel (m+1)) : Word q.R (m+1) :=
  p.spin (shifts m t a) w

def success (T : Set (Word q.R (m+1))) (w : Word p.Wheel (m+1)) : Set (Fin (h+1)) :=
  {t | p.turn t false w ∈ T ∨ p.turn t true w ∈ T}

theorem pair_count (T : Set (Word q.R (m+1))) (w : Word p.Wheel (m+1)) :
    (Finset.univ.filter (fun t => t ∈ p.success T w)).card ≤
      (Finset.univ.filter (fun a : Fin (h+1) × Bool => p.turn a.1 a.2 w ∈ T)).card := by
  let S := Finset.univ.filter (fun a : Fin (h+1) × Bool => p.turn a.1 a.2 w ∈ T)
  refine (Finset.card_le_card (t := S.image Prod.fst) ?_).trans Finset.card_image_le
  intro t ht
  rcases (show p.turn t false w ∈ T ∨ p.turn t true w ∈ T from
      (Finset.mem_filter.mp ht).2) with a|a
  · exact Finset.mem_image.mpr ⟨(t,false),Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨(t,true),Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,rfl⟩

theorem pay (k : Fin (s+1)) (T : Set (Word q.R (m+1))) {c : ℝ} (pc : 0 ≤ c)
    (hit : ∀ w ∈ p.ready (m+1) k, c*(h+1) ≤
      (Finset.univ.filter fun t => t ∈ p.success T w).card) :
    ((1/2:ℝ)^(k.val+2))^(m+1) * c / 2 ≤ (Scan.law q (m+1)).real T := by
  let f := fun (a : Fin (h+1) × Bool) => p.turn (m:=m) a.1 a.2
  have r := Clock.counting (p.joint (m+1)) (Scan.law q (m+1)) (p.ready (m+1) k) T f
    (fun a => p.spin_preserving _) (c := c*(h+1))
    (fun w hw => (hit w hw).trans (Nat.cast_le.mpr (p.pair_count T w)))
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] at r
  have a := mul_le_mul_of_nonneg_right (p.ready_mass k (m+1))
    (show 0 ≤ c*(h+1) by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (h:ℝ)+1 by positivity)
  linarith only [a,r]

end Draw

end CutOverlaps.History.Sets.Scan
