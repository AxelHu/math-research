import CutOverlaps.PlaceSelectRiserBranch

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

set_option maxHeartbeats 2200000 in
theorem collect {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S)
    {w : ℕ → ℕ} {y : A} {z : ℂ} {bill : ℝ}
    (pos : 0 < ε) (small : ε < 1/2) (marker : Scan.Frame.Marker φ K y z)
    (grow : StrictMono w) (live : ∀ e, 0 < w e) (cheap : Forward d Q ε P w)
    (box : ∀ n, Kit A s j (clock ε n) (clock ε n))
    (one : ∀ n, (box n).i = i) (two : ∀ n, (box n).y = y)
    (anchor : ∀ n, (box n).a = List.replicate (clock ε n) i)
    (works : ∀ᶠ n in atTop, Branch (box n) d Q n P N T J H ε ζ bill) :
    ∀ τ : ℝ, 0 < τ → ∀ K₀ : ℕ,
      ∃ n ≥ K₀, ∃ v : Shield.Stage d.base W Q H n J (2*d.P) ε ζ 6, v.error ≤ τ*n := by
  letI : Nonempty A := ⟨i⟩
  letI : ∀ n, Nonempty ↥(level F n) := fun n => (level_nonempty F n).to_subtype
  letI : ∀ n, MeasurableSpace ↥(level F n) := fun _ => ⊤
  letI : ∀ n, MeasurableSingletonClass ↥(level F n) := fun _ => ⟨fun _ => trivial⟩
  let a := fun e => Shield.front d.base (box (w e)).a (live e)
  let m := fun e => Shield.repeats d.base W Q (w e)
  let q := fun e => (box (w e)).box.draw (a e) Q (d.base.sampler (w e)) (m e)
  let cap := fun e => (box (w e)).box.caption d.base Q (a e) (d.base.sampler (w e)) (m e) (P*w e)
  have ready := grow.tendsto_atTop.eventually works
  have row : ∀ᶠ e in atTop,
      Scan.Prepared (q e) i y N (w e) (clock ε (w e)) (clock ε (w e)) ∧
      ∀ l, Scan.Reverse (q e) φ I (cap e) l (T*l*w e) (ε*l*w e) := by
    filter_upwards [ready] with e h
    have main := h (d.base.sampler (w e)) d.base.singleton (live e)
    refine ⟨?_,main.2.1⟩
    rw [←one (w e),←two (w e)]
    exact main.1
  have low (C : ℕ) : ∀ᶠ e in atTop, Scan.LowCost (q e) φ I (cap e) (C*w e) (ε*w e) := by
    filter_upwards [cheap C ε pos] with e r
    have price : Affordable d.base W Q (a e) (box (w e)).a P C ε := by
      unfold a
      rw [anchor]
      exact (r (live e)).2.2
    exact price _ _ d.base.singleton rfl
  have answer := posterior d.base marker pos small grow.tendsto_atTop q cap row low
  intro τ pt K₀
  have big := grow.tendsto_atTop.eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (bill/τ)))
  obtain ⟨e,h,r,p,hi,hb⟩ := (ready.and ((cheap 0 τ pt).and
    (answer.and ((grow.tendsto_atTop.eventually (eventually_ge_atTop K₀)).and big)))).exists
  have rate : bill ≤ τ*w e := (div_le_iff₀' pt).mp hb
  have old := (r (live e)).2.1
  rw [←anchor (w e)] at old
  obtain ⟨v,eq⟩ := (h (d.base.sampler (w e)) d.base.singleton (live e)).2.2
    (τ*w e) rate (r (live e)).1 old p
  exact ⟨w e,hi,v,eq.le⟩

end Riser

end CutOverlaps.History.Sets
