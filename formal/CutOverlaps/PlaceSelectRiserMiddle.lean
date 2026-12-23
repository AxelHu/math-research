import CutOverlaps.PlaceSelectRiserTools
import CutOverlaps.HistoryOrientKit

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

variable (p : Lens.Precision D (ε/10) θ) (c₀ : Locate.Atlas I V)
    {D₀ : ℝ} {K₀ : ℕ}
    {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S)
    [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
    (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ]
    (law : ∀ x, κ.real {x} = d.base.mass n x)
    (hn : 0 < n) {label : Cells k.Γ} {error : ℝ}

local notation "u₀" => Shield.front d.base k.a hn
local notation "m₀" => Shield.repeats d.base W Q n
local notation "q₀" => k.box.draw u₀ Q κ m₀
local notation "old₀" => Q.q.oldTag d.base k.a (P*n) (m := m₀)
local notation "cap₀" => k.box.caption d.base Q u₀ κ m₀ (P*n)

set_option maxHeartbeats 1800000 in
theorem observed (margin : k.Margins n) (pos : 0 < ε) (pl : 0 < L)
    (time : Mid.Timing d c₀ p (2*d.data.maximum) (Fintype.card A) 5
      (E+5) L (6*G+1) V₀ n)
    (initial₀ : Initial φ k.H (Fintype.card A) J V₀ n)
    (head : ∀ v, (k.H.word v).length ≤ E*n)
    (early : Mid.cost d (E+5) L (6*G+1) ≤ P)
    (limit : ∀ v : Word Q.q.R m₀, (Q.q.row v).length ≤ R*n)
    (gate : Oriented.Small d n (6*G*L) (L*n) j δ a p.η c k.γ k.G k.idx label)
    (extra : c ≤ n)
    (uniform : Split.Uniform d (q₀) n L C (R+4) θ p.β)
    (err : 6 ≤ error) :
    ∀ j < J,
      let h := Defect.resolution n j
      let X := k.box.target (m := m₀) u₀ Q κ
      let Y := k.box.outside (m := m₀) u₀ Q κ
      let Z := k.box.copies (m := m₀) u₀ Q κ
      let R₀ := symbol ((u₀).tag (P*n) ∘ X)
      let ℒ := PacketGain.base R₀ (symbol (id ∘ Y)) (symbol (old₀ ∘ Z))
      (1-ε)*Cells.entropy (q₀).paths univ (symbol ((u₀).tag (depth (h/8)) ∘ X)) R₀ ≤
        cmi (q₀).paths (symbol X) (ℒ.pair ((q₀).gate d.base (h/2))) R₀ + error := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨thin,power⟩ := initial (k := k) (φ := φ) (V₀ := V₀) (M := Fintype.card A) (J := J) margin (by exact initial₀)
  have small (y : k.Y) : (u₀).length+(k.inner y).length ≤ (E+5)*n := by
    change n+k.a.length+(k.inner y).length ≤ _
    rw [k.inner_eq,List.length_append,Nat.add_mul]
    have a := margin.guard
    have b := margin.high
    have c := margin.stem y
    have h := head y.2.2.2.2
    omega
  have price (z : k.Γ) : Shield.cost φ (k.G z) 0 ≤ ↑((6*G+1)*(L*n):ℕ) := by
    apply (Kit.cost_fee d _ d.origin).trans
    apply (gate.batch.high z).trans
    have big := Nat.cast_le (α := ℝ) |>.mpr (extra.trans (Nat.le_mul_of_pos_left n pl))
    push_cast at big ⊢
    linarith only [big]
  have endLen (w : Fin s) (v : Word Q.q.R m₀) :
      (k.tail w ++ (Q.q.row v ++ k.a)).length ≤ (R+4)*n := by
    simp only [List.length_append,Nat.add_mul]
    have l := limit v
    have m := margin.tail w
    have a := margin.guard
    have b := margin.high
    omega
  exact Mid.middle k.ρ k.γ (Cylinder.coin s) k.outer k.inner k.G k.tail k.a Q u₀ κ old₀ d p
    Fintype.card_pos pos.le time small early thin power
    (fun y => (margin.outer y).trans (Nat.mul_le_mul_left _ margin.high)) price gate.thin
    uniform endLen gate.rich err

end Riser

end CutOverlaps.History.Sets
