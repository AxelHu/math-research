import CutOverlaps.PlaceSelectLocateRead

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ
variable {X Y : Type*} [Fintype X] [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {p : ℝ} {c : Atlas I V}

def expense (c : Atlas I V) (l : ℕ) (X : Type*) [Fintype X] :=
  Fintype.card X ^ 2 * (c.centers.card * (c.K*l))

def Power (ν : Measure Y) (P : Y → ℂ) (v : ℕ) (p : ℝ) :=
  ∀ z : ℂ, ν.real {y | dist (P y : ℂ) z < 2*period v} ≤ p

theorem Power.outside {P : Y → ℂ} (h : Power ν P v p) (S : Finset ℂ) :
    ν.real {y | ¬ Locate.Outside S v (P y)} ≤ (S.card:ℝ)*p := by
  let A (z : ℂ) := {y | dist (P y : ℂ) z < 2*period v}
  have sub : {y | ¬ Locate.Outside S v (P y)} ⊆ ⋃ z ∈ S, A z := by
    intro y hy
    change ¬ ∀ z ∈ S, 2*period v ≤ dist (P y:ℂ) z at hy
    push Not at hy
    obtain ⟨z,hz,h⟩ := hy
    exact Set.mem_iUnion₂.mpr ⟨z,hz,h⟩
  exact (measureReal_mono sub (measure_ne_top ν _)).trans ((measureReal_biUnion_finset_le S A).trans
    ((Finset.sum_le_sum (fun z _ => h z)).trans_eq (by simp)))

theorem family (h : Rates c v j k l a t) (U : X → List A) :
    ∃ Z : Finset ℂ, Z.card ≤ expense c l X ∧
      ∀ H : List A, Fits (c.K*l) v (size d H) → Locate.Outside Z v (run H 0) →
        ∀ C, 2 ≤ C → ∀ x y, Pair φ I (U x) (U y) H j C a t := by
  choose Z bound good using fun p : X × X => select d h (U p.1) (U p.2)
  refine ⟨Finset.univ.biUnion Z,?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun y _ => bound y)).trans_eq (by simp [expense,Fintype.card_prod,sq]))
  intro H fit out C two x y
  refine good (x,y) H fit ?_ C two
  exact fun z hz => out z (Finset.mem_biUnion.mpr ⟨(x,y),Finset.mem_univ _,hz⟩)

theorem sample (h : Rates c v j k l a t) (U : X → List A) (H : Y → List A)
    (fits : ∀ y, Fits (c.K*l) v (size d (H y)))
    (pos : 0 ≤ p) (power : Power ν (fun y => run (H y) 0) v p)
    (paid : (expense c l X:ℝ)*p ≤ 1/(Fintype.card X:ℝ)) :
    ∃ bad : Set Y, ν.real bad ≤ 1/(Fintype.card X:ℝ) ∧ ∀ y ∉ bad,
      ∀ C, 2 ≤ C → ∀ i m, Pair φ I (U i) (U m) (H y) j C a t := by
  obtain ⟨Z,bound,good⟩ := family d h U
  exact ⟨_,(power.outside Z).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr bound) pos).trans paid),fun y hy => good _ (fits y) (not_not.mp hy)⟩

end Locate

end CutOverlaps.History.Sets
