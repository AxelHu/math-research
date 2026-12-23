import CutOverlaps.PlaceSelectRiserMiddle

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


set_option maxHeartbeats 2000000 in
include law in
theorem rise (margin : k.Margins n) (pos : 0 < ε) (pl : 0 < L)
    (time : Mid.Timing d c₀ p (2*d.data.maximum) (Fintype.card A) 5
      (E+5) L (6*G+1) V₀ n)
    (init : Initial φ k.H (Fintype.card A) J V₀ n)
    (head : ∀ v, (k.H.word v).length ≤ E*n)
    (early : Mid.cost d (E+5) L (6*G+1) ≤ P)
    (limit : ∀ v : Word Q.q.R m₀, (Q.q.row v).length ≤ R*n)
    (gate : Oriented.Small d n (6*G*L) (L*n) j δ a p.η c k.γ k.G k.idx label)
    (extra : c ≤ n)
    (uniform : Split.Uniform d (q₀) n L C (R+4) θ p.β)
    (err : 6 ≤ error)
    (batch : Split.Batch d n B₀ a D₀ k.H.ν k.H.word)
    (money : a*(B₀*n:ℝ) ≤ Dictionary.price k.H.ν id)
    (fast : P*n ≤ depth (Layout.first n/8))
    (prior : m₀ * Q.q.limit d.base ≤ Dictionary.price (Q.q.roll m₀) old₀ + error)
    (thin : ((dimH K).toReal-a)*(B₀+6*G*L:ℕ) ≤ ε)
    (posterior : Scan.FromLeft (q₀) d.base cap₀ (depth (Layout.first n/2)) ≤ 3*ε*n)
    (cost : (h:ℝ) ≤ ε*n) (δ₀ : Distortion.Data φ I)
    (toll : 5*Split.tax d + D₀ + c + 3*Shield.toll δ₀ ≤ error)
    (short : k.box.Short u₀ Q m₀ T)
    (detect : ∀ S : Layout W u₀ (q₀) (d.base.mass n) (m₀*Q.slots) T,
      S.Detects d.base ε ζ 6) :
    ∃ z : Shield.Stage d.base W Q T n J (2*d.P) ε ζ 6, z.error = error := by
  have enough := reserve d.base W Q n
  have middle := observed k p c₀ Q κ hn margin pos pl time (by exact init)
    head early limit gate extra uniform err
  have paid := k.budget d margin batch.high gate.batch.high cost δ₀ toll
  have surplus := k.income money gate.price
  have eps : 0 ≤ error := le_trans (by norm_num) err
  have width := mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg n)
  rw [mul_assoc] at width
  have income : ((dimH K).toReal - ((dimH K).toReal-a))*((B₀+6*G*L:ℕ)*n:ℝ) ≤
      Dictionary.price k.box.ν id := by
    rw [sub_sub_cancel]
    exact surplus
  have post := posterior.trans (le_add_of_nonneg_right eps)
  rw [Scan.FromLeft,k.box.exposed] at post
  have ev := k.box.measurements d.base u₀ Q κ law id old₀ short enough
    fast eps width income prior post middle
  exact k.box.construct d.base δ₀ u₀ Q κ law id old₀ short enough rfl
    (fun _ => rfl) paid ev (detect _)

end Riser

end CutOverlaps.History.Sets
