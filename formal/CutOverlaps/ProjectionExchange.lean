import CutOverlaps.TrackProjection

/-! At most one change of law for each packet offset. The exposure of
a later error through the initial cell uses the product reference law.
After the exchange all later errors are evaluated on the actual tuple. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Packet
variable (θ : K → Fin 3) (b : Frames.Pace (Fintype.card K))

def offsetTest (i t : ℕ) (x : Samples q) := a.tracked s c q θ t x b i

theorem error_forecast (t : ℕ) (x : Samples q) :
    (a.frames s c).accrued q b t x (a.errorAt s c q θ b) =
      ∑ i ∈ range b.q, Ledger.mix (Narrow.copies q) ((a.frames s c).history q θ)
        (a.offsetTest s c q θ b i) t x := by
  let w := a.frames s c
  let Q := Narrow.copies q
  let H := w.history q θ t
  have live : 0 < Q.real (H.atPoint x) := w.history_live q θ t x
  unfold Frames.accrued
  by_cases h : w.interior q b.span t x
  · obtain ⟨j,hj⟩ := interior_iff.mp h
    rw [if_pos h,a.errorAt_eq s c q θ b t x j hj,rowLoss,Packet.errors]
    refine sum_congr rfl fun i hi => ?_
    refine (a.level_average s c q θ t x j b i).trans ?_
    apply Ledger.avg_equal Q live
    intro y hy
    have sel := hj.known θ hy
    have active := a.shift_current s c q t y b i (mem_range.mp hi) sel
    rw [offsetTest,tracked,if_pos sel.interior,a.stage_eq s c q θ b.k b.δ (t+i*b.k) y active]
  rw [if_neg h]
  symm
  refine sum_eq_zero fun i _ => ?_
  rw [Ledger.mix]
  conv_rhs => rw [←Ledger.avg_fixed Q H x 0]
  apply Ledger.avg_equal Q live
  intro y hy
  rw [offsetTest,tracked,if_neg (mt (w.interior_known q b.span t x θ hy).mp h)]

variable (P : Measure (Samples q)) [IsProbabilityMeasure P] (T : ℕ)

theorem invoice_forecast :
    (a.frames s c).invoice q b P T (a.errorAt s c q θ b) =
      ∑ i ∈ range b.q, Ledger.total P T
        (Ledger.mix (Narrow.copies q) ((a.frames s c).history q θ)
          (a.offsetTest s c q θ b i)) := by
  simp only [Frames.invoice,error_forecast,integral_finset_sum _ (fun _ _ => Integrable.of_finite),
    Ledger.total]
  rw [sum_comm]

theorem offset_injection (i : ℕ) (room : ∀ x, a.tickAt s c q m x ≤ T) :
    Ledger.total P T (a.offsetTest s c q θ b i) ≤
      Ledger.total P T (a.stage s c q θ b.k b.δ) := by
  let f := a.stage s c q θ b.k b.δ
  let g u := ∫ x, f u x ∂P
  have nn (u) (x) : 0 ≤ f u x := (a.stage_range s c q θ b.k b.δ u x b.margin.le).1
  have bound : Ledger.total P T (a.offsetTest s c q θ b i) ≤
      ∑ t ∈ range T, g (i*b.k+t) := by
    refine sum_le_sum fun t _ => ?_
    rw [Nat.add_comm (i*b.k)]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_
    unfold offsetTest tracked
    split
    · exact le_rfl
    exact nn _ _
  refine bound.trans ?_
  have hi (u : ℕ) : 0 ≤ g u := integral_nonneg (nn _)
  have r : ∑ t ∈ range T, g (i*b.k+t) ≤ ∑ t ∈ range (i*b.k+T), g t := by
    rw [sum_range_add]
    exact le_add_of_nonneg_left (sum_nonneg fun u _ => hi u)
  rw [Nat.add_comm (i*b.k) T,sum_range_add] at r
  have tail : ∑ t ∈ range (i*b.k), g (T+t) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    have e : f (T+t) = 0 := by
      funext x
      exact a.stage_zero s c q θ b.k b.δ _ x fun bad =>
        (not_lt_of_ge ((room x).trans (le_trans (Nat.le_add_right T t)
          (Nat.le_add_right (T+t) b.k)))) bad.1
    unfold g
    simp only [e,Pi.zero_apply,integral_zero]
  rw [tail,add_zero] at r
  exact r

theorem projection_price (law : Predict.marginals q P)
    (room : ∀ x, a.tickAt s c q m x ≤ T) :
    (a.frames s c).invoice q b P T (a.errorAt s c q θ b) ≤
      b.q*(Ledger.total P T (a.stage s c q θ b.k b.δ) +
        (T+(maxError K b.k b.δ)^2*(b.span*Frames.excess q P))) := by
  let w := a.frames s c
  let Q := Narrow.copies q
  have hd : 0 < b.span := Nat.add_pos_left (Nat.mul_pos b.blocks b.step) _
  rw [a.invoice_forecast]
  have per (i : ℕ) (hi : i ∈ range b.q) :
      Ledger.total P T (Ledger.mix Q (w.history q θ) (a.offsetTest s c q θ b i)) ≤
        Ledger.total P T (a.stage s c q θ b.k b.δ) +
          (T+(maxError K b.k b.δ)^2*(b.span*Frames.excess q P)) := by
    have h := Ledger.exchange (g := a.offsetTest s c q θ b i) (Predict.support q P)
      (fun _ _ e => w.earlier q θ e) (w.history_live q θ) hd
      (maxError_one _ _ b.margin.le) (fun t x => a.tracked_range s c q θ t x b i)
      (a.tracked_seen s c q θ b i (mem_range.mp hi)) T
    rw [Predict.excess _ _ law] at h
    exact (sub_le_iff_le_add'.mp ((abs_sub_comm _ _).le.trans h |>
      fun u => (le_abs_self _).trans u)).trans
      (add_le_add (a.offset_injection s c q θ b P T i room) le_rfl)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum per

end CutOverlaps.Dictionary.Layout
