import CutOverlaps.PlaceSelectRiserFinish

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

/-- Complete independent-slot descent. The permitted overhead is fixed
by the ground and is independent of the desired precision, number of
target refinements, and previous near-minimizer. -/
theorem supply (d : Disks.Ground F K D I V i r)
    (W : Plan φ I (Fintype.card A)) : Shield.Supply d.base W (2*d.P) := by
  obtain ⟨δ₀⟩ := Shield.comparison d.base
  obtain ⟨y,z,marker⟩ := Scan.marker d.base
  obtain ⟨atlas⟩ := Locate.atlas d
  obtain ⟨θ,wide,thin⟩ := exists_between d.base.gap.2.1
  have live := d.base.gap.1
  have pd : 0 < (dimH K).toReal/4 := by positivity
  intro ε pos small Q J _ ζ pz tiny
  obtain ⟨R,old⟩ := old_limit W Q
  obtain ⟨p⟩ := Lens.precision (show 0 < ε/10 by positivity) (by linarith) thin
  obtain ⟨L₁,L₂,G,F₀,gates⟩ := Oriented.gates d pd p.entropy
  obtain ⟨V₀,B₀,pv,_,st⟩ := Mid.first_stop d (half_pos live) (Fintype.card A) J 3
  obtain ⟨C,pay,outer⟩ := ((eventually_ge_atTop (Kit.allowance d B₀ R)).and
    (Split.exterior d (R+4))).exists
  obtain ⟨L,pl,test,time,input⟩ := width p atlas pos small wide pv pz tiny gates outer B₀
  obtain ⟨a,large,low,paid,⟨q⟩⟩ := below d pos (B₀+6*G*L)
  have high : (dimH K).toReal/4 < a := by linarith only [large,live]
  have init : ∀ᶠ n in atTop, Initial φ (q.restart n B₀) (Fintype.card A) J V₀ n :=
    st a large (low.le.trans d.base.cap) q
  obtain ⟨H,build⟩ := finish Q p atlas δ₀ marker pos small pd gates pay pl
    (by exact old) test time q high paid init (input a (pd.trans high).le low.le paid)
  exact ⟨H,6,by norm_num,build⟩

/-- No failure configuration survives in either ambient dimension. -/
theorem impossible (p : Normal F K D I V i r) : False := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨d⟩ := Disks.ground p
  obtain ⟨W⟩ := Shield.plan p (Fintype.card A)
  exact Shield.contradiction d.base W Fintype.card_pos (c := 2*d.P) (by positivity) (supply d W)

end Riser

end CutOverlaps.History.Sets
