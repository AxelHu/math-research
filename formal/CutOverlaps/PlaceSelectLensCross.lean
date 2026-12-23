import CutOverlaps.PlaceSelectLensGate

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {Γ Y X : Type*} {tail : Y → ℂ} {J P G H : List A}
    {C L W M u δ ρ : ℝ} {N b k T lo hi : ℕ}

local notation "run" => RealMultipliers.word φ

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    [MeasurableSpace Γ] {label : Cells Γ} (q : Gate φ I label N T C)


structure Crossing (q : Gate φ I label N T C) (J P : List A) (k : ℕ)
    (W M L ρ : ℝ) : Prop where
  room : T+N ≤ k
  positive : 0 < N
  lower : 0 ≤ W
  upper : 0 ≤ M
  regular : 0 ≤ L
  bands : ∀ g, ∀ y ∈ I, Window (φ := φ) J P (q.word g) y W M (q.size k g) (period N) ρ
  localize : Local φ I J P C L

namespace Family

variable [Fintype X] {U : Set X} (f : Family φ I U C L ρ lo hi N)

include d in
theorem measurable [MeasurableSpace Y] (inside : ∀ y, tail y ∈ I) (meas : Measurable tail)
    (i : X) (g : Γ) : Measurable (q.forecast tail (f.maps i) g) := by
  have cont := (F.hol (f.maps i ++ q.word g)).continuousOn.mono d.base.base
  have intail : Measurable (fun y => (⟨tail y,inside y⟩ : I)) := meas.subtype_mk
  have eq : q.forecast tail (f.maps i) g =
      (Set.restrict I (run (f.maps i ++ q.word g))) ∘ (fun y => (⟨tail y,inside y⟩ : I)) :=
    funext fun _ => (Shield.app ..).symm
  rw [eq]
  exact cont.restrict.measurable.comp intail

variable [Nonempty X]

include d in
theorem crossing (live : 0 < N) (first : T+N ≤ lo) (pc : 0 < C) (nn : 0 ≤ L)
    (low : lo ≤ k) (high : k < hi) (a : X) (yes : a ∈ U) (b : X) (ok : b ∈ U)
    (far : mesh X k < dist (point (φ := φ) f.maps f.norm a) (point (φ := φ) f.maps f.norm b))
    (near : dist (point (φ := φ) f.maps f.norm a) (point (φ := φ) f.maps f.norm b) ≤ tolerance k) :
    Crossing q (f.maps b) (f.maps a) k (C^3*(2*Fintype.card X)) (C^3) L ρ := by
  have room := first.trans low
  have before : mesh X hi ≤ mesh X k :=
    div_le_div_of_nonneg_right (tolerance_anti (Nat.cast_le.mpr (by omega)))
      (Nat.cast_nonneg _)
  have stable := f.localized a yes b ok (before.trans far.le)
  refine ⟨room,live,by positivity,by positivity,nn,?_,stable⟩
  intro g y hy
  have inside := d.stays (q.word g) hy
  have card : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have comp := stable.bounds _ inside
  rw [point_gap f.maps a b f.positive] at comp
  have e := Probe.calibrate (ρ := ρ) pc (show 0 < 2*(Fintype.card X:ℝ) by positivity)
    (show 0 ≤ q.size k g from (period_pos _).le) (norm_nonneg _) (norm_nonneg _)
    dist_nonneg (period_pos N).le f.positive.le
    (f.slope a yes _ inside) (q.scale g _ hy) comp (by rw [q.size_eq room]; exact mesh_lower far)
    (by rw [q.size_eq room]; exact near)
    (by rw [q.size_eq room]; exact f.accuracy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (TestGeometry.mesh_mono high.le) f.positive.le) (period_pos _).le))
  refine ⟨?_,?_,e.2.2⟩
  · rw [chain d _ _ hy,norm_mul]; exact e.1
  rw [chain d _ _ hy,norm_mul]; exact e.2.1

end Family
end Lens

end CutOverlaps.History.Sets
