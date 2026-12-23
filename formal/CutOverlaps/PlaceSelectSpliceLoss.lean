import CutOverlaps.PlaceSelectSpliceRate
import CutOverlaps.WordDistortion

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable (δ : Distortion.Data φ I) {z y : ℂ}
local notation "run" => RealMultipliers.word φ

def cost (φ : A → ℂ → ℂ) (u : List A) (z : ℂ) :=
  bits ‖deriv (RealMultipliers.word φ u) z‖

def fee (δ : Distortion.Data φ I) := Pressure.bits δ.C

def toll (δ : Distortion.Data φ I) := Pressure.bits δ.maximum

omit [Fintype A] in
theorem fee_nonneg : 0 ≤ fee δ :=
  div_nonneg (Real.log_nonneg δ.big) Pressure.log_two_pos.le

omit [Fintype A] in
theorem toll_nonneg : 0 ≤ toll δ :=
  div_nonneg (Real.log_nonneg δ.large) Pressure.log_two_pos.le

include p

theorem comparison : Nonempty (Distortion.Data φ I) :=
  Distortion.analytic p.sys p.compact p.sys.sub (fun j _ hx => p.sys.forward j (p.sys.sub hx))
    (fun j => ((F.letter j).hol).mono p.base)
    (fun j x hx => p.derivative j x (p.sys.sub hx))

theorem positive (u : List A) (hz : z ∈ I) : 0 < ‖deriv (run u) z‖ :=
  norm_pos_iff.mpr (RealMultipliers.no_critical F.op (F.hol u)
    (Sets.injective_word F u) (p.base hz))

theorem cost_append (u v : List A) (hz : z ∈ I) :
    cost φ (u++v) z = cost φ u (run v z) + cost φ v z := by
  have hv := Layout.keep p v hz
  have d := deriv_comp z (F.hol u _ (p.base hv)).differentiableAt
    (F.hol v _ (p.base hz)).differentiableAt
  unfold cost
  rw [RealMultipliers.word_append,d,norm_mul,bits,bits,bits,
    Real.log_mul (positive p u hv).ne' (positive p v hz).ne',neg_add,add_div]

theorem word_price (u : List A) (hz : z ∈ I) :
    cost φ u z ≤ u.length * fee δ := by
  letI : Nonempty A := ⟨i⟩
  have low := δ.derivative_lower u.length (MobiusOverlaps.Cuts.extend u.get) hz
  rw [path_word] at low
  have compare := Pressure.bits_le zero_lt_one low
  rw [Pressure.bits_one,Pressure.bits_mul (pow_pos (zero_lt_one.trans_le δ.big) _) (positive p _ hz),
    Pressure.bits_pow] at compare
  rw [cost,bits,neg_div,fee]
  exact neg_le_iff_add_nonneg.mpr compare

theorem variation (u : List A) (hz : z ∈ I) (hy : y ∈ I) :
    cost φ u z ≤ cost φ u y + toll δ := by
  letI : Nonempty A := ⟨i⟩
  have low := (δ.derivatives u.length (MobiusOverlaps.Cuts.extend u.get) hz hy).upper
  rw [path_word] at low
  have compare := Pressure.bits_le (positive p u hy) low
  rw [Pressure.bits_mul (zero_lt_one.trans_le δ.large) (positive p u hz)] at compare
  unfold cost toll bits Pressure.bits at *
  simp only [neg_div]
  linarith only [compare]

end Shield

end CutOverlaps.History.Sets
