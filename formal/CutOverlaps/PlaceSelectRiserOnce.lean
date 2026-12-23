import CutOverlaps.PlaceSelectRiserRules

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
    (p : Lens.Precision D (ε/10) θ) (atlas : Locate.Atlas I V)
    {c₀ : ℝ} {label : Cells k.Γ} {F₀ : ℕ}
local notation "m₀" => Shield.repeats d.base W Q n

set_option maxHeartbeats 2400000 in
theorem once (δ₀ : Distortion.Data φ I)
    (margin : k.Margins n) (pos : 0 < ε) (pl : 0 < L) (pd : 0 < δ)
    (small : (h:ℝ) ≤ ε*n)
    (time : Mid.Timing d atlas p (2*d.data.maximum) (Fintype.card A) 5
      (E+5) L (6*G+1) V₀ n)
    (init : Initial φ k.H (Fintype.card A) J V₀ n)
    (early : Mid.cost d (E+5) L (6*G+1) ≤ P)
    (allow : Kit.allowance d B₀ R ≤ C)
    (limit : ∀ v : Word Q.q.R m₀, (Q.q.row v).length ≤ R*n)
    (gate : Oriented.Small d n (6*G*L) (L*n) j δ a p.η c k.γ k.G k.idx label)
    (extra : c ≤ n)
    (batch : Split.Batch d n B₀ a c₀ k.H.ν k.H.word)
    (low : c₀ ≤ n) (tax : Split.tax d ≤ n)
    (money : a*(B₀*n:ℝ) ≤ Dictionary.price k.H.ν id)
    (thin : ((dimH K).toReal-a)*(B₀+6*G*L:ℕ) ≤ ε)
    (size : Room d B₀ (6*G*L) E b)
    (rows : Rows k d Q ε n P N T (span b R))
    (inputs : Inputs k d p a δ B₀ C L G F₀ R n)
    (test : TestGate d p C L G F₀ b R n ζ) :
    Branch k d Q n P N T J (span b R) ε ζ (cost d δ₀ c₀ c) := by
  obtain ⟨head,_,_,valid⟩ := place k Q p margin batch low extra gate size limit
  intro _ _ _ κ _ law hn u m q cap
  obtain ⟨prep,rt⟩ := rows κ hn (valid hn)
  refine ⟨prep,rt,?_⟩
  intro error high fast prior post
  have len : u.length ≤ n+h := Nat.add_le_add_left margin.guard _
  obtain ⟨full,profit,contracts⟩ := k.estimates Q u κ d allow margin len limit tax batch low
    gate extra pd
  have uniform := inputs.1 q full
  have macro₀ := inputs.2 q (k.cut Q u κ) profit
  exact rise k p atlas Q κ law hn margin pos pl time (by exact init) head early limit gate extra
    uniform ((le_max_left _ _).trans high) batch money fast prior thin post small δ₀
    ((le_max_right _ _).trans high) (valid hn) (fun S => test S contracts uniform macro₀)

end Riser

end CutOverlaps.History.Sets
