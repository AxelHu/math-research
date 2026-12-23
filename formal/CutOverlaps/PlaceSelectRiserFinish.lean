import CutOverlaps.PlaceSelectRiserWidth
import CutOverlaps.PlaceSelectRiserBelow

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
    {F₀ : ℕ} {y : A} {z : ℂ}
    {L₁ : Bool → List A} {L₂ : ℕ → Bool → List A}

set_option maxHeartbeats 2400000 in
theorem finish (p : Lens.Precision D (ε/10) θ) (atlas : Locate.Atlas I V)
    (δ₀ : Distortion.Data φ I) (marker : Scan.Frame.Marker φ K y z)
    (pos : 0 < ε) (small : ε < 1/2) (pd : 0 < δ)
    (gates : Oriented.Gates d δ p.η L₁ L₂ G F₀)
    (allow : Kit.allowance d B₀ R ≤ C) (pl : 0 < L)
    (old : ∀ {n m : ℕ}, m ≤ (W.b+1)*n → ∀ w : Word Q.q.R m, (Q.q.row w).length ≤ R*n)
    (test : ∀ b : ℕ, ∀ᶠ n in atTop, TestGate d p C L G F₀ b R n ζ)
    (time : ∀ E : ℕ, ∀ᶠ n in atTop, Mid.Timing d atlas p (2*d.data.maximum) (Fintype.card A)
        5 (E+5) L (6*G+1) V₀ n)
    (q : Split.Sep d a) (high : δ < a)
    (thin : ((dimH K).toReal-a)*(B₀+6*G*L:ℕ) ≤ ε)
    (init : ∀ᶠ n in atTop, Initial φ (q.restart n B₀) (Fintype.card A) J V₀ n)
    (inputs : ∀ j : ℕ, 0 < j → ∀ᶠ n in atTop, ∀ (s : ℕ) [NeZero s] [NeZero j] (t h : ℕ)
      (k : Kit A s j t h), k.L = L₁ → k.T = L₂ → Inputs k d p a δ B₀ C L G F₀ R n) :
    ∃ H : ℕ, ∀ τ : ℝ, 0 < τ → ∀ N : ℕ,
      ∃ n ≥ N, ∃ v : Shield.Stage d.base W Q H n J (2*d.P) ε ζ 6, v.error ≤ τ*n := by
  obtain ⟨E,b,size⟩ := room d B₀ (6*G*L)
  obtain ⟨P,early,w,grow,live,cheap⟩ := forward d Q pos (Mid.cost d (E+5) L (6*G+1))
  obtain ⟨j,pj,short⟩ := ((eventually_gt_atTop (0:ℕ)).and (gates.small q high L pl)).exists
  letI : NeZero j := ⟨pj.ne'⟩
  obtain ⟨c,gate⟩ := short
  obtain ⟨s,ps,B,N,T,rows⟩ := choose_rows Q p (j := j) (a := a) (δ := δ) P pos small
    (Cylinder.count (Oriented.ShortGate.Index G j)) size old
  letI : NeZero s := ⟨ps.ne'⟩
  let box := make L₁ L₂ B q y B₀ G L j ε
  let c₀ := B₀*(q.extra+Split.tax d)+Split.tax d
  refine ⟨span b R,collect Q pos small marker grow live cheap box (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (bill := cost d δ₀ c₀ c) (N := N) (T := T) ?_⟩
  have big := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [margins L₁ L₂ B q y B₀ G L (j := j) pos small,
    gate,rows,inputs j pj,init,test b,time E,eventually_ge_atTop c,eventually_ge_atTop Q.slots,
    big.eventually (eventually_ge_atTop c₀),big.eventually (eventually_ge_atTop (Split.tax d))]
    with n margin g r ok st detect timely extra large low tax
  have pa := (pd.trans high).le
  have batch := q.batch pa n B₀
  have read : Rows (box n) d Q ε n P N T (span b R) := r (box n) rfl rfl le_rfl margin (q.restart_disjoint n B₀) batch low extra g
  have foot := ok s (clock ε n) (clock ε n) (box n) rfl rfl
  intro ne ms sm κ pr law hn
  exact once (box n) Q p atlas δ₀ margin pos pl pd (Nat.floor_le (by positivity))
    timely (by exact st) early allow (old (repeats_bound d.base W Q large)) g extra batch low tax
    (q.restart_info pa n B₀) thin size (by exact read) foot (by exact detect) κ law hn

end Riser

end CutOverlaps.History.Sets
