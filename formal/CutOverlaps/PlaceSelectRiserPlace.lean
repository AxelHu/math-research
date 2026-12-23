import CutOverlaps.PlaceSelectRiserCollect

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

variable {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S)
    (p : Lens.Precision D (ε/10) θ) {c₀ : ℝ} {label : Cells k.Γ}

/-- These two bounds only involve actual derivatives and are independent
of the later marker family. -/
def Room (d : Disks.Ground F K D I V i r) (B₀ B E b : ℕ) : Prop :=
  (∀ n : ℕ, ∀ U, Split.fee d U ≤ (B₀+1:ℝ)*n → U.length ≤ E*n) ∧
    ∀ n : ℕ, ∀ U, Split.fee d U ≤ (B₀+B+2:ℝ)*n → U.length ≤ b*n

theorem room (d : Disks.Ground F K D I V i r) (B₀ B : ℕ) :
    ∃ E b, Room d B₀ B E b := by
  obtain ⟨E,first⟩ := Port.bounded d (B₀+1)
  obtain ⟨b,last⟩ := Port.bounded d (B₀+B+2)
  exact ⟨E,b,first,last⟩

def blocks (b R : ℕ) := b+R+2
def span (b R : ℕ) := b+R+14

theorem place
    (margin : k.Margins n)
    (batch : Split.Batch d n B₀ a c₀ k.H.ν k.H.word)
    (low : c₀ ≤ n) (small : c ≤ n)
    (gate : Oriented.Small d n (6*G*L) (L*n) j δ a p.η c k.γ k.G k.idx label)
    (size : Room d B₀ (6*G*L) E b)
    (old : ∀ w : Word Q.q.R (repeats d.base W Q n), (Q.q.row w).length ≤ R*n) :
    (∀ v, (k.H.word v).length ≤ E*n) ∧
    (∀ v, (k.middle v).length + n ≤ blocks b R*n) ∧
    (∀ w : Word Q.q.R (repeats d.base W Q n), (Q.q.row w).length+n ≤ blocks b R*n) ∧
    ∀ hn : 0 < n, k.box.Short (front d.base k.a hn) Q (repeats d.base W Q n) (span b R) := by
  have head (v) : (k.H.word v).length ≤ E*n := by
    apply size.1
    linarith only [batch.high v,low]
  have mid (v) : (k.middle v).length ≤ b*n := by
    apply size.2
    dsimp only [Kit.middle]
    refine (Split.fee_join d _ _).trans ?_
    have h := Nat.cast_le (α := ℝ) |>.mpr small
    linarith only [batch.high v.1,gate.batch.high v.2,h,low]
  refine ⟨head,?_,?_,?_⟩
  · intro v
    rw [blocks,Nat.add_mul,Nat.add_mul]
    have := mid v
    omega
  · intro v
    rw [blocks,Nat.add_mul,Nat.add_mul]
    have := old v
    omega
  intro hn
  apply Kit.Margins.short Q _ margin mid old
  exact Nat.add_le_add_left margin.guard n

end Riser

end CutOverlaps.History.Sets
