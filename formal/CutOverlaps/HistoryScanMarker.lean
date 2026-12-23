import CutOverlaps.HistoryScanNodes

/-! The relative lower bound after marking is one quarter,
independent of the number of bits read between successive
levels. Choose the layer by the largest observed coordinate. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

variable {s h D₀ : ℕ} {b : A}

def Close (φ : A → ℂ → ℂ) (I : Set ℂ) (P Q : List A) (B E : ℝ) :=
  (∀ x ∈ I, dist (RealMultipliers.word φ Q x) (RealMultipliers.word φ P x) ≤ B*E) ∧
    ∀ x ∈ I, ∀ y ∈ I, ‖difference φ P Q x - difference φ P Q y‖ ≤ B*E*dist x y

variable (m₀ : Marker φ K b z)
include g m₀

theorem Marker.close (s : ℕ) (k : Fin D₀) (d : D₀ ≤ s) :
    dist (W (mark i b s k.val) 0) (node r z D₀ k) ≤ g.data.maximum * g.data.ρ^s * g.C := by
  have hz := g.base.sys.sub (interior_subset (g.base.sub m₀.1))
  have len : (mark i b s k.val).length = s := by simp [mark]; omega
  rw [← m₀.at_point g s k]
  refine (g.lipschitz _ hz g.center).1.trans ?_
  have sm := shrink g (mark i b s k.val) hz
  rw [len] at sm
  rw [dist_comm,dist_zero_right]
  exact mul_le_mul (mul_le_mul_of_nonneg_left sm (zero_le_one.trans g.data.large))
    (g.boundV hz) (norm_nonneg _) (mul_nonneg (zero_le_one.trans g.data.large)
      (pow_nonneg g.data.small.1.le _))

theorem Marker.marks (D₀ : ℕ) (pb : 0 < B) :
    ∀ᶠ s : ℕ in atTop, D₀ ≤ s ∧
    ∀ P Q : List A, ∀ E > 0, Close φ I P Q B E → ∀ k : Fin D₀,
      E/2 ≤ dist (W Q (node r z D₀ k)) (W P (node r z D₀ k)) →
      Gap φ I (P ++ mark i b s k.val) (Q ++ mark i b s k.val) (1/4) B E := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one g.data.small.1.le g.data.small.2
  have u : Tendsto (fun s : ℕ => B*(g.data.maximum * g.data.ρ^s * g.C)) atTop (𝓝 0) := by
    simpa using ((h.const_mul g.data.maximum).mul_const g.C).const_mul B
  filter_upwards [eventually_ge_atTop D₀,u.eventually_lt_const
    (by norm_num : (0:ℝ)<1/4)] with s large fine
  refine ⟨large,?_⟩
  intro P Q E pe close k node_gap
  let U := mark i b s k.val
  have eq (x) : difference φ (P ++ U) (Q ++ U) x = difference φ P Q (W U x) := by
    rw [difference,difference,RealMultipliers.word_append,RealMultipliers.word_append]
    rfl
  have zero := g.stays U g.origin
  have scale := mul_pos pb pe
  constructor
  · have cap := (close.2 _ (m₀.location g k) _ zero).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans (m₀.close g s k large)) scale.le)
    rw [dist_eq_norm] at node_gap
    have lo : E/2 ≤ ‖difference φ P Q (node r z D₀ k)‖ := node_gap
    have h := norm_le_norm_sub_add (difference φ P Q (node r z D₀ k))
      (difference φ P Q (W U 0))
    rw [eq]
    linarith only [h,cap,lo,mul_lt_mul_of_pos_right fine pe]
  · rw [eq,difference,←dist_eq_norm]
    exact close.1 _ zero
  intro x hx
  rw [eq,eq]
  refine (close.2 _ (g.stays U hx) _ zero).trans (mul_le_mul_of_nonneg_left ?_ scale.le)
  rw [←dist_zero_right x]
  exact g.weak U (g.base.sys.sub hx) g.center

end Frame

end CutOverlaps.History.Sets.Scan
