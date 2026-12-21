import CutOverlaps.TerminalProxy

/-! Pay the residual twice, at separate resolutions. The short
code is averaged on the terminal history before exchange. -/

noncomputable section

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Window
open Transfer Cells Tariff Ledger

variable {F K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] [Fintype K] {Q : Measure F} [IsProbabilityMeasure Q]
    {D : ℕ} (w : Window Q K D)
    (P : Measure F) [IsProbabilityMeasure P]

theorem proxy_coarse (t : ℕ) (x : F) :
    avg Q (w.history t) (fun y => size (w.proxy t y)) x / 2^D ≤
      Tariff.dim K*(1+2*w.drift t x) := by
  apply w.coarse t x _ (fun y => dist (w.estimate t (t+D) y) (w.estimate t t y))
    2 _ (average_move _ _ _ (w.endpoint t) (w.live t x)) (by norm_num)
  intro y
  rw [proxy]
  split
  · exact divided_difference _ _ _ _
  simp only [Tariff.size,Pi.zero_apply,Int.cast_zero,abs_zero,zero_div,sum_const_zero]
  exact mul_nonneg dim_nn (by positivity)

theorem residual_coarse (t : ℕ) (x : F) :
    avg Q (w.history t) (fun y => size (w.remainder t y)) x / 2^D ≤
      Tariff.dim K*(1+4*w.drift t x) :=
  w.coarse t x _ _ 4 (fun y => divided_difference t D (w.part t y) (w.estimate t (t+D) y))
    (average_error _ _ _ (w.endpoint t) (w.live t x)) (by norm_num)

theorem fee_le (t : ℕ) (x : F) :
    w.fee t x ≤ Tariff.width K 0 + Tariff.dim K*(1+2*w.drift (t+D) x) := by
  let u := t+D
  let r := fun y => dist (w.part t y) (w.estimate t u y)
  have h : avg Q (w.history u) r x ≤ 2*Ledger.scatter Q (w.history u) (w.part t) x :=
    Ledger.centered _ _ _ (w.live u x)
  have hd : 2^u*avg Q (w.history u) r x ≤ 2*w.drift u x := by
    have g := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^u)
    linarith only [g,w.paid t u (Nat.le_add_right _ _) x]
  have b (y) : w.charge t y ≤ Tariff.width K 0 + Tariff.dim K * (1+2^u*r y) :=
    (coarse_free D (w.remainder t y)).trans (add_le_add le_rfl (difference _ _ _))
  have c := avg_mono Q (w.live u x) (f := w.charge t)
    (g := fun y => Tariff.width K 0 + Tariff.dim K * (1+2^u*r y)) (fun y _ => b y)
  rw [avg_add,avg_fixed,avg_scale,avg_add,avg_fixed,avg_scale] at c
  exact c.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add_right hd _) dim_nn))

theorem bill (t : ℕ) (x : F) :
    w.incurred t x ≤ mix Q w.history (w.bid P) t x + mix Q w.history w.fee t x +
      (2 + 2*Tariff.dim K) + (6*Tariff.dim K)*w.drift t x := by
  have a := insured P Q (w.history t) (w.proxy t) (w.live t x) D
  have b := cost_bound Q (w.history t) (w.remainder t) x D (valid_code 0)
  have e : mix Q w.history w.fee t x = avg Q (w.history t) (w.charge t) x :=
    tower _ (w.endpoint t) (w.live t x) _
  rw [e]
  unfold charge
  unfold mix bid
  linarith only [a,b,w.as_pair t x,w.proxy_coarse t x,w.residual_coarse t x]


def risk (D T : ℕ) (K : Type*) [Fintype K] (B : ℝ) := T + (limit K D)^2*(D*B)

theorem translated {B : ℝ} {T : ℕ} (budget : ∀ b : ℕ,
      Ledger.total P T (fun t x => w.drift (t+b) x) ≤ B)
    (pos : 0 < D) (dom : Predict.covers P Q) :
    Ledger.total P T w.incurred ≤ Ledger.total P T (w.bid P) +
      T * (2+Tariff.width K 0+3*Tariff.dim K) + 8*Tariff.dim K*B +
      2*risk D T K (Predict.cost P Q) := by
  have p := Ledger.exchange dom w.nest w.live pos (one_le _) (w.bid_range P) (w.tests P).1 T
  have q := Ledger.exchange dom w.nest w.live pos (one_le _) w.fee_range (w.tests P).2 T
  have a := Ledger.monotone P T
    (g := w.incurred)
    (h := fun t x => mix Q w.history (w.bid P) t x + mix Q w.history w.fee t x +
      (2 + 2*Tariff.dim K) + (6*Tariff.dim K)*w.drift t x)
    (fun t _ x => w.bill P t x)
  have b := Ledger.monotone P T (g := w.fee)
    (h := fun t x => Tariff.width K 0 + Tariff.dim K*(1+2*w.drift (t+D) x))
    (fun t _ x => w.fee_le t x)
  simp only [Ledger.add,Ledger.fixed,Ledger.scale] at a b
  have z := budget 0
  simp only [Nat.add_zero] at z
  unfold risk
  linarith only [a,b,(abs_le.mp p).1,(abs_le.mp q).1,
    mul_le_mul_of_nonneg_left z (dim_nn (K := K)),
    mul_le_mul_of_nonneg_left (budget D) (dim_nn (K := K))]

end CutOverlaps.Dictionary.Window
