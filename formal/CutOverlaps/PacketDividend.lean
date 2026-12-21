import CutOverlaps.PacketThreshold

/-! An affine lower bound valid on every realised history. Only the
active fraction enters the bound, so no concentration estimate or
independence between its different indicators is needed. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (C : F → Space K)
    {m : ℕ} {p : Fin m → Law (Space K)}

/-- The projected entropy condition is simultaneous in the direction. -/
def gap (k : ℕ) (δ e : ℝ) :=
  0 ≤ e ∧ ∀ u : Space K, ‖u‖ = 1 →
    H P k C + 2*δ*k ≤ H P k (fun x => project u (C x)) + k + e

theorem gap_of_rates {k : ℕ} (hk : 0 < k) {δ e s : ℝ}
    (nn : 0 ≤ e) (bound : ∀ u : Space K, ‖u‖ = 1 →
      |H P k C/k - s| + max 0 (s-1+2*δ - H P k (fun x => project u (C x))/k) ≤ e) :
    gap P C k δ (e*k) := by
  refine ⟨by positivity,?_⟩
  intro u hu
  let a := H P k C
  let b := H P k (fun x => project u (C x))
  have h : a/k-s + (s-1+2*δ-b/k) ≤ e :=
    (add_le_add (le_abs_self _) (le_max_right _ _)).trans (bound u hu)
  have pos : (0:ℝ) < k := by exact_mod_cast hk
  field_simp at h
  change a + 2*δ*k ≤ b + k + e*k
  linarith only [h]

def overhead (d : ℕ) := |selectionLoss d| + 4*d

theorem realised_gain [Nonempty K] {δ e a q : ℝ} {u k : ℕ}
    (hc : zeroMean p) (hs : short p (2^k)) (hC : oneCell C)
    (hg : gap P C k δ e) (hδ : 0 ≤ δ)
    (hu : a-q ≤ 1) (trigger : q < a → 1 ≤ energy p)
    (R : F × Samples p → Space K) (z : Space K)
    (rep : ∀ x, (2:ℝ)^u • R x = z + noisy C p x) :
    H P k C + 2*δ*k*(a-q) - e - overhead (Fintype.card K) ≤
      increment (P.prod (Narrow.copies p)) u k R := by
  rw [increment_scale,funext rep]
  refine le_trans ?_ (translated_increment _ (noisy C p) z 0 k)
  have hn : (0:ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  have hp : 0 ≤ 2*δ*k := by positivity
  unfold overhead
  by_cases h : q < a
  · obtain ⟨v,hv,b⟩ := successful k hc hs (trigger h)
    linarith only [b P C hC,hg.2 v hv,hn,mul_le_of_le_one_right hp hu,
      le_abs_self (selectionLoss (Fintype.card K))]
  have ne := sub_nonpos.mpr (le_of_not_gt h)
  linarith only [baseline P C k p hC,hg.1,mul_nonpos_of_nonneg_of_nonpos hp ne,
    abs_nonneg (selectionLoss (Fintype.card K))]

theorem activation {b m : ℕ} {η v a : ℝ} (hm : 0 < m) (hη : 0 < η) (ha : a ≤ 1)
    (counts : (m:ℝ)*a*η ≤ (4:ℝ)^b*v) :
    a - (4:ℝ)^b/(m*η) ≤ 1 ∧ ((4:ℝ)^b/(m*η) < a → 1 ≤ v) := by
  refine ⟨(sub_le_self _ (by positivity)).trans ha,?_⟩
  intro hit
  have t := (div_lt_iff₀ (by positivity : 0 < (m:ℝ)*η)).mp hit
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^b)
  linarith only [t,counts]

end CutOverlaps.Dictionary.Packet
