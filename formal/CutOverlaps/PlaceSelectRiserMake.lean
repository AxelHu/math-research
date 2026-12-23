import CutOverlaps.PlaceSelectRiserPosterior

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Riser
open Shield Cells Dictionary DistinctPressure DistinctPressure.PacketGain Port

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {B₀ V₀ C L G H R P T c : ℕ} {ε ζ θ β δ a : ℝ}
local notation "run" => RealMultipliers.word φ

variable {y : A} {z : ℂ} (L₁ : Bool → List A) (L₂ : ℕ → Bool → List A)
    (B : Fin s → List A) (p : Split.Sep d a)
    {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S)

open Oriented

def make (y : A) (B₀ G L j : ℕ) [NeZero j] (ε : ℝ) (n : ℕ) :
    Kit A s j (clock ε n) (clock ε n) where
  i := i
  y := y
  a := List.replicate (clock ε n) i
  B := B
  L := L₁
  T := L₂
  H := p.restart n B₀
  Γ := ShortGate.Records (p.restart n (2*L)) G j
  γ := ShortGate.law (p.restart n (2*L)) G j
  G := ShortGate.word (p.restart n (2*L)) (link L₁ L₂) G
  U := ShortGate.Index G j
  idx := ShortGate.idx (p.restart n (2*L)) G j


omit [NeZero s] in
theorem margins (y : A) (B₀ G L : ℕ) (pos : 0 < ε) (small : ε < 1/2) :
    ∀ᶠ n in atTop, (make L₁ L₂ B p y B₀ G L j ε n).Margins n := by
  obtain ⟨grow,high,_⟩ := times pos small
  have many {X : Type} [Fintype X] (f : X → ℕ) : ∀ᶠ n in atTop, ∀ z, f z ≤ clock ε n :=
    (grow.eventually (eventually_ge_atTop (Finset.univ.sup f))).mono
      fun _ high z => (Finset.le_sup (f := f) (Finset.mem_univ z)).trans high
  have marks : ∀ᶠ n in atTop, ∀ z : Fin s, (B z).length ≤ clock ε n :=
    many _
  have word : ∀ᶠ n in atTop, ∀ z : Selector j, (Oriented.link L₁ L₂ z).length ≤ clock ε n :=
    many _
  filter_upwards [marks,word] with n ok len
  exact ⟨le_rfl,high n,(List.length_replicate).le,ok,len⟩

end Riser

end CutOverlaps.History.Sets
