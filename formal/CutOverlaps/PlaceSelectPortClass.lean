import CutOverlaps.PlaceSelectPortTest

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Cells Dictionary DistinctPressure.PacketGain
variable {q : Pack A} {s b E H T N : ℕ} {B : Fin s → List A} {a : List A}
    {X Y J Z : Type}
local notation "run" => RealMultipliers.word φ

def ClassStable (φ : A → ℂ → ℂ) (I : Set ℂ) (a : List A) (W : X → List A)
    (idx : X → J) (N : ℕ) : Prop :=
  ∀ x y, idx x = idx y → Disks.Ground.Close φ I (W x ++ a) (W y ++ a) (period N) → x = y

theorem ClassStable.clip [Nonempty X] {W : X → List A} {idx : X → J}
    (sure : ClassStable φ I a W idx N) (t : J) :
    Disks.Stable φ I a (W ∘ Cylinder.clip idx t) (Cylinder.clip idx t) N :=
  fun x y => sure _ _ ((Cylinder.common_class idx t x).trans (Cylinder.common_class idx t y).symm)

def Apart (φ : A → ℂ → ℂ) (I : Set ℂ) (W : X → List A) (idx : X → J) : Prop :=
  ∀ u v, idx u = idx v → ∀ x ∈ I, ∀ y ∈ I, RealMultipliers.word φ (W u) x = RealMultipliers.word φ (W v) y → u = v

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)

include d in
theorem stable (b : ℕ) :
    ∃ P : ℕ, ∀ {n E : ℕ}, 0 < n → P ≤ E → ∀ (a : List A)
      {X J : Type} (W : X → List A) (idx : X → J), Apart φ I W idx →
      (∀ x, (W x ++ a).length ≤ b*n) → ClassStable φ I a W idx (E*n) := by
  obtain ⟨P,hP⟩ := d.image_rate b
  refine ⟨P,?_⟩
  intro n E pos room a X J W idx apart len u v same near
  have mem : run (W u ++ a) 0 ∈ closedBall (run (W v ++ a) 0) (period (P*n)) :=
    mem_closedBall.mpr ((near 0 d.origin).trans (Jet.anti (Nat.mul_le_mul_right n room)))
  obtain ⟨x,hx,eq⟩ := hP n pos _ (len v) mem
  simp only [RealMultipliers.word_append,Function.comp_apply] at eq
  exact apart u v same _ (d.stays _ d.origin) _ (d.stays _ hx) eq.symm

theorem append {H : Split.Draw A} {W : X → List A} {idx : X → J}
    (head : H.separated φ I) (apart : Apart φ I W idx) (d : Disks.Ground F K D I V i r) :
    Apart φ I (fun z : H.X × X => H.word z.1 ++ W z.2) (idx ∘ Prod.snd) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ same x hx y hy h
  simp only [RealMultipliers.word_append,Function.comp_apply] at h
  obtain rfl := head i j _ (d.stays _ hx) _ (d.stays _ hy) h
  have se := injective_word F _ (d.base.base (d.stays _ hx)) (d.base.base (d.stays _ hy)) h
  exact Prod.ext rfl (apart s t same x hx y hy se)

end Port

end CutOverlaps.History.Sets
