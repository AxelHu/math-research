import CutOverlaps.PlaceSelectRiserOnce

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
    (p : Lens.Precision D (ε/10) θ)

set_option maxHeartbeats 1800000 in
theorem choose_rows (P : ℕ) (pos : 0 < ε) (small : ε < 1/2)
    (extra : ℝ) (size : Room d B₀ (6*G*L) E b)
    (old : ∀ {n m : ℕ}, m ≤ (W.b+1)*n → ∀ w : Word Q.q.R m, (Q.q.row w).length ≤ R*n) :
    ∃ s : ℕ, 0 < s ∧ ∃ (B : Fin s → List A) (N T : ℕ),
      ∀ [NeZero s], ∀ᶠ n in atTop, ∀ k : Kit A s j (clock ε n) (clock ε n),
      k.B = B → k.a = List.replicate (clock ε n) i → Cylinder.count k.U ≤ extra →
      k.Margins n → ∀ {c₀ : ℝ} {c : ℕ} {label : Cells k.Γ},
      k.H.separated φ I →
      Split.Batch d n B₀ a c₀ k.H.ν k.H.word → c₀ ≤ n → c ≤ n →
      Oriented.Small d n (6*G*L) (L*n) j δ a p.η c k.γ k.G k.idx label →
      Rows k d Q ε n P N T (span b R) := by
  have room : 2 ≤ blocks b R := Nat.le_add_left _ _
  obtain ⟨s,ps,B,N,T,read⟩ := Port.select d W Q (j := j) pos room P (span b R) extra
    (clock ε) (times pos small).2.2
  refine ⟨s,ps,B,N,T,?_⟩
  intro _
  filter_upwards [read,eventually_ge_atTop Q.slots] with n ok long
  intro k eq anchor paid margin c₀ c label disjoint batch low enough gate
  obtain ⟨_,mid,back,_⟩ := place k Q p margin batch low enough gate size
    (old (repeats_bound d.base W Q long))
  intro _ _ _ κ _ hn u m q cap short
  exact ok κ hn k eq anchor paid margin short mid back
    (Port.append (H := k.H) (W := k.G) (idx := k.idx) disjoint gate.apart d)

end Riser

end CutOverlaps.History.Sets
