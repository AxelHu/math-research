import CutOverlaps.HistoryScanMass
import CutOverlaps.ClockPacketFixed

/-! A fixed number of independent record letters gives a
uniformly separating test at every accessible fine scale. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Dial dialLaw)
open Frame (mark clock)
variable {q : Pack A} {b : A} {s h N : ℕ}

open Disks
local notation "W" => RealMultipliers.word φ
variable [Fintype A] (g : Ground F K D I V i r)
variable {R J v L d : ℕ} {η e β B : ℝ}

def Focus (q : Pack A) (φ : A → ℂ → ℂ) (I : Set ℂ) (z : Fin d → ℂ)
    (B e β : ℝ) (m H : ℕ) : Prop :=
  ∀ o : ℂ, ∀ v L : ℕ, v+H ≤ L → ∀ P Q : List A, Frame.charge φ P + H ≤ v →
    Frame.Close φ I P Q B (period v) → ∀ k,
    period v / 2 ≤ dist (RealMultipliers.word φ Q (z k)) (RealMultipliers.word φ P (z k)) →
    ∃ γ, β ≤ (law q m).real (successful q φ o m L (e*period v) γ P Q) * γ

variable {Q : ℕ → Pack A} {n₀ s₀ h₀ : ℕ → ℕ} {z : ℂ}
include g

theorem fixed (marker : Frame.Marker φ K b z) (d : ℕ) (pb : 0 < B) (pos : 0 < η)
    (pn : Tendsto n₀ atTop atTop) (ps : Tendsto s₀ atTop atTop)
    (low : ∀ᶠ j in atTop, n₀ j ≤ L*h₀ j) (short : ∀ᶠ j in atTop, h₀ j ≤ n₀ j)
    (made : ∀ᶠ j in atTop, Prepared (Q j) i b N (n₀ j) (s₀ j) (h₀ j))
    (freq : ∀ᶠ j in atTop, Frequent (Q j) φ D R (n₀ j) η) :
    ∃ m H : ℕ, ∃ e β : ℝ, 0 < e ∧ 0 < β ∧ β ≤ 1 ∧
    ∀ᶠ j in atTop, Focus (Q j) φ I (Frame.node r z d) B e β (m+1) (H*n₀ j) := by
  obtain ⟨m,enough⟩ := Draw.travel g R L
  obtain ⟨c,J,M,ε,e,S,tune⟩ :=
    Frame.recipe g (by norm_num : (0:ℝ) < 1/4) pb pos (Draw.tick g m)
  let H := Draw.lead g N m R c J + 1
  let γ := η/8/Walk.scale M
  let β := min 1 (Draw.mass d m (Draw.tick g m) 1 η * γ)
  have pg : 0 < γ := div_pos (by positivity) (Walk.scale_pos M)
  refine ⟨m,H,e,β,tune.fine,lt_min one_pos (mul_pos (Draw.mass_pos _ _ _ _ pos) pg),
    min_le_left _ _,?_⟩
  filter_upwards [low,short,made,freq,pn.eventually (eventually_ge_atTop 1),
    pn.eventually (Clock.nat_large (Draw.tolls g m)),
    pn.eventually (Clock.nat_large (Draw.error g m)),
    pn.eventually (Clock.period_small tune.fine),
    ps.eventually (marker.marks g d pb),
    ps.eventually (eventually_ge_atTop J)] with j lo hi prep fr nn budget fee fine ready pad
  obtain ⟨⟨p⟩,length,_⟩ := prep
  intro o v U reach P Q' high close k gap
  let t : Fin (s₀ j+1) := ⟨k.val,by have := ready.1; omega⟩
  have pay : Frame.charge φ P + Draw.lead g N m R c J*n₀ j ≤ v := by
    rw [← Nat.cast_mul]
    exact (add_le_add le_rfl (Nat.cast_le.mpr
      (Nat.mul_le_mul_right (n₀ j) (Nat.le_succ _)))).trans high
  have end' : period U ≤ e*period v := by
    have sm := Jet.anti (show v+n₀ j ≤ U by
      exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (show 0 < H by unfold H; omega)) v).trans reach)
    rw [Clock.split_period,mul_comm] at sm
    exact sm.trans (mul_le_mul_of_nonneg_right fine (period_pos _).le)
  have marked := ready.2 P Q' _ (period_pos _) close k gap
  exact ⟨γ,(min_le_right _ _).trans (mul_le_mul_of_nonneg_right
    (p.mass_lower g tune o P Q' (j := t) k.isLt marked enough lo budget fee pad fr nn
      (fun a => (length a).2) hi pay end') pg.le)⟩

end CutOverlaps.History.Sets.Scan
