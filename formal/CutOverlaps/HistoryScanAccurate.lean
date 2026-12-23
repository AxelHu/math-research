import CutOverlaps.HistoryScanSuffix

/-! The order d is picked before the marked orbit. The same
constant works at every grid level through the final report. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

def Accurate (φ : A → ℂ → ℂ) (I : Set ℂ) (z : Fin d → ℂ) (B : ℝ) (m w : ℕ) : Prop :=
  ∀ P Q S : List A, m ≤ S.length → ∀ v ≤ w,
    (∀ j, dist (RealMultipliers.word φ (Q++S) (z j))
      (RealMultipliers.word φ (P++S) (z j)) ≤ 2*period v) →
      Frame.Close φ I (P++S) (Q++S) B (period v)

theorem Accurate.mono {w' : ℕ} (h : Accurate φ I z B m w) (le : w' ≤ w) :
    Accurate φ I z B m w' :=
  fun P Q S hm v hv => h P Q S hm v (hv.trans le)

variable [Fintype A] (g : Ground F K D I V i r)
include g

theorem accuracy (H : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ z : Fin d → ℂ, Function.Injective z → (∀ j, z j ∈ I) →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, Accurate φ I z B m (H*m) := by
  obtain ⟨d,pd,degree⟩ := Jet.exponent g.data.small.1.le g.data.small.2 H
  refine ⟨d,pd,?_⟩
  intro z inj live
  obtain ⟨ε,pe,sep⟩ := separation g inj live
  have pc := zero_lt_one.trans_le g.one
  obtain ⟨B,pb,h⟩ := amount d g.pos (by positivity : 0 < 2*g.C)
    (positive g) (by norm_num : (0:ℝ) < 2) pe
  refine ⟨B,pb,?_⟩
  filter_upwards [Newton.close g d] with m hm
  intro P Q S long v le observed
  have small : ‖deriv (W S) 0‖^d ≤ period v := by
    have t := (shrink g S g.center).trans
      (pow_le_pow_of_le_one g.data.small.1.le g.data.small.2.le long)
    apply (pow_le_pow_left₀ (norm_nonneg _) t d).trans
    rw [←pow_mul,Nat.mul_comm]
    exact (degree m).trans (Jet.anti le)
  have act (y : ℂ) : Frame.difference φ P Q (W S y) =
      Frame.difference φ (P++S) (Q++S) y := by
    simp only [Frame.difference,RealMultipliers.word_append,Function.comp_apply]
  have val (j) : ‖Frame.difference φ P Q (W S (z j))‖ ≤ 2*period v := by
    rw [act,Frame.difference,←dist_eq_norm]
    exact observed j
  have result := h _ _ I z _ _ _ (Newton.domain g P Q S) (estimates g S)
    (hm S long) (g.slope S g.center).2 small live (sep S) val
  constructor
  · intro y hy
    rw [dist_eq_norm]
    exact (show ‖Frame.difference φ (P++S) (Q++S) y‖ ≤ B*period v by
      rw [←act]; exact result.1 _ hy)
  intro y hy u hu
  rw [←act,←act]
  exact result.2 _ hy _ hu

end CutOverlaps.History.Sets.Scan
