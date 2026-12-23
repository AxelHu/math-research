import CutOverlaps.HistoryJetSegment
import CutOverlaps.HistoryMarkerSupport

/-! Uniform bounds on actual maps of the pressure system. The
constant depends on the order, never on the length or spelling. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open MobiusOverlaps.Cuts Components Distortion

variable {A : Type*} {F : A → ℝ → ℝ} {I : Set ℝ} (d : Data F I)
    (an : ∀ i, AnalyticOnNhd ℝ (F i) I)
open DistinctPressure DistinctPressure.Pressure DistinctPressure.Pressure.Interval TestGeometry
open scoped Pointwise

variable [Fintype A] [Nonempty A] (G : Generators A)
local notation "seg" => Line.segment

private theorem split_last {α : Type*} [Monoid α] (S : System α)
    {n : ℕ} {g : α} (hg : g ∈ S.maps (n+1)) :
    ∃ a ∈ S.maps n, ∃ b ∈ S.letters, a * b = g := by
  rw [System.maps_add,Markers.first] at hg
  exact Finset.mem_mul.mp hg

theorem spelling {n : ℕ} {g : LipEnd unitInterval}
    (hg : g ∈ G.family.system.maps n) :
    ∃ w : Word A n, Extends (fun x => g • x) (TestGeometry.product G.map w) := by
  induction n generalizing g with
  | zero =>
    have he : g = 1 := Finset.mem_one.mp (by simpa only [System.maps,pow_zero] using hg)
    subst g
    exact ⟨Fin.elim0,fun _ => rfl,fun _ _ => differentiableAt_id⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := split_last _ hg
    obtain ⟨i,rfl⟩ := G.mem_letters.mp hb
    obtain ⟨v,hv⟩ := ih ha
    let u := fun _ : Fin 1 => i
    obtain ⟨w,e⟩ := TestGeometry.join G.map v u
    have eq : TestGeometry.product G.map u = G.map i := by
      have t : extend u 0 = i := by simpa [block,u] using congrFun (read_extend u) 0
      change id ∘ G.map (extend u ((0:ℕ):ℤ)) = _
      rw [Nat.cast_zero,t]
      rfl
    refine ⟨w,?_⟩
    rw [e,eq]
    exact hv.compose (G.extends_map i)

theorem normalized (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {g : LipEnd unitInterval}, g ∈ G.family.system.maps n →
      ∃ f : ℝ → ℝ, Extends (fun x => g • x) f ∧ AnalyticOnNhd ℝ f seg ∧
        ∀ x ∈ seg, ∀ y ∈ seg, Bound f x k (C * |deriv f y|) := by
  obtain ⟨d⟩ := data G.mapsTo hol (Markers.interval G hol).slope
  obtain ⟨C,pos,h⟩ := normalized_words d hol k
  refine ⟨C,pos,?_⟩
  intro n g hg
  obtain ⟨w,hw⟩ := spelling G hg
  exact ⟨_,hw,words d hol n (extend w),h n (extend w)⟩

end CutOverlaps.History.Jet
