import CutOverlaps.PlaceSelectLocateShort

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

/-- Stabilization is required for mesh crossings. Absolute resolution
is a separate requirement, tested at a smaller threshold cost. -/
structure Pair (φ : A → ℂ → ℂ) (I : Set ℂ) (U W H : List A)
    (j : ℕ) (C a t : ℝ) : Prop where
  resolve : dist (RealMultipliers.word φ U (RealMultipliers.word φ H 0))
      (RealMultipliers.word φ W (RealMultipliers.word φ H 0)) ≤ period j →
      ∀ y ∈ I, dist (RealMultipliers.word φ U y) (RealMultipliers.word φ W y) ≤ t
  read : a ≤ dist (RealMultipliers.word φ U (RealMultipliers.word φ H 0))
      (RealMultipliers.word φ W (RealMultipliers.word φ H 0)) →
      Lens.Local φ I (U++H) (W++H) C 4

theorem read (s : Trace (fun z => run U z - run W z) (run H 0) v k)
    (fit : Fits k v (size d H)) (two : 2 ≤ C) : Lens.Local φ I (U++H) (W++H) C 4 := by
  have wide (y) (hy : y ∈ I) := (center d H hy).trans
    (show size d H ≤ 2*size d H by linarith only [fit.pos])
  constructor
  · intro y hy
    simp only [RealMultipliers.word_append,Function.comp_apply,dist_eq_norm]
    have cmp := s.spread fit (wide _ hy)
    exact ⟨cmp.1.trans (mul_le_mul_of_nonneg_right two (norm_nonneg _)),
      cmp.2.trans (mul_le_mul_of_nonneg_right two (norm_nonneg _))⟩
  intro y hy z hz
  simp only [RealMultipliers.word_append,Function.comp_apply]
  exact s.relative fit (center d H hy) (center d H hz) (short d _ hy hz) dist_nonneg

variable {c : Atlas I V}

structure Rates (c : Atlas I V) (v j k l : ℕ) (a t : ℝ) : Prop where
  room : period v ≤ period c.J/2
  live : 0 < k
  order : k ≤ l
  price : period k ≤ t
  test : period l < a
  cost : c.K*k*(5+v) ≤ j

theorem select (h : Rates c v j k l a t) (U W : List A) :
    ∃ Z : Finset ℂ, Z.card ≤ c.centers.card * (c.K*l) ∧
      ∀ H : List A, Fits (c.K*l) v (size d H) → Locate.Outside Z v (run H 0) →
        ∀ C, 2 ≤ C → Pair φ I U W H j C a t := by
  have smooth := c.difference d U W
  by_cases far : ∃ y ∈ I, t < dist (run U y) (run W y)
  · obtain ⟨y,hy,hi⟩ := far
    rw [dist_eq_norm] at hi
    obtain ⟨Z,bound,good⟩ := c.localize smooth h.room h.live ⟨y,hy,h.price.trans_lt hi⟩
    have le := Nat.mul_le_mul_left c.K h.order
    refine ⟨Z,bound.trans (Nat.mul_le_mul_left _ le),?_⟩
    intro H fit out C two
    have s := good _ (d.stays H d.origin) out
    refine ⟨?_,fun _ => read d s (fit.mono le) two⟩
    intro near
    rw [dist_eq_norm] at near
    exact ((s.lower _ h.cost).not_ge near).elim
  push Not at far
  by_cases hit : ∃ y ∈ I, a ≤ dist (run U y) (run W y)
  · obtain ⟨y,hy,hi⟩ := hit
    rw [dist_eq_norm] at hi
    obtain ⟨Z,bound,good⟩ := c.localize smooth h.room (h.live.trans_le h.order)
      ⟨y,hy,h.test.trans_le hi⟩
    exact ⟨Z,bound,fun H fit out C two =>
      ⟨fun _ => far,fun _ => read d (good _ (d.stays H d.origin) out) fit two⟩⟩
  exact ⟨∅,by simp,fun H _ _ _ _ => ⟨fun _ => far,
    fun hi => (hit ⟨_,d.stays H d.origin,hi⟩).elim⟩⟩

end Locate

end CutOverlaps.History.Sets
