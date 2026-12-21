import CutOverlaps.PacketGroups

/-! Amplification at the actual shifted grid. Each old group is
priced by precisely its reference covariance trace. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L K F : Type*} [Fintype K] {m r : ℕ}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)
    (group : Fin m → Fin r)

theorem amplify [Nonempty K] {t u b k : ℕ} {δ η : ℝ} {e : F → ℝ}
    (hc : current_gap P X u k δ e) (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 0 < r)
    (hb : 2 * Fintype.card K * 2^k ≤ 2^b)
    (hf : diameter p f Y (t+u+b)) :
    increment P u k X + 2*δ*k*(incidence p f Y group (t+u+b) η - (4:ℝ)^b/(r*η)) -
      (∫ x, e x ∂P) - overhead (Fintype.card K) ≤
      increment (P.prod (Narrow.copies p)) u k (combined X p Y t) := by
  have h (x : Samples p) := activation (b := b) hr hη
    (fraction_le p f Y group (t+u+b) η hr x)
    ((fraction_trace p f Y group (t+u+b) η hr x).trans_eq (blocks_trace p f Y (t+u) b x).symm)
  rw [←mean_fraction]
  refine packet_income P X p f Y _ hc hδ hb hf (fun y => (h y).1) ?_
  intro y hit
  rw [←blocks_trace p f Y (t+u) b y]
  exact le_mul_of_one_le_right (by positivity) ((h y).2 hit)

variable (θ : K → Fin 3)

def tags (n : ℕ) (i : Fin m) := Reference.label (f i) (Y i) (Reference.grid θ) n

theorem tags_diameter (n : ℕ) : diameter p (tags f Y θ n) Y n := by
  intro i a b h
  exact (Reference.grid θ).small n _ _ (Prod.mk.inj h).2

theorem tags_trace (n : ℕ) (j : Fin r) (x : Samples p) :
    subTrace p (tags f Y θ n) Y group n j x =
      ∑ i ∈ univ.filter (fun i => group i = j),
        Reference.variance (p i) (f i) (Y i) (Reference.grid θ) n ((p i).value (x i)) :=
  rfl

def activeRate (n : ℕ) (η : ℝ) :=
  incidence p (tags f Y θ n) Y group n η

theorem at_grid [Nonempty K] {t u b k : ℕ} {δ η : ℝ} {e : F → ℝ}
    (hc : current_gap P X u k δ e) (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 0 < r)
    (hb : 2 * Fintype.card K * 2^k ≤ 2^b) :
    increment P u k X + 2*δ*k*(activeRate p f Y group θ (t+u+b) η - (4:ℝ)^b/(r*η)) -
      (∫ x, e x ∂P) - overhead (Fintype.card K) ≤
      increment (P.prod (Narrow.copies p)) u k (combined X p Y t) :=
  amplify P X p _ Y group hc hδ hη hr hb (tags_diameter p f Y θ _)

end CutOverlaps.Dictionary.Packet
