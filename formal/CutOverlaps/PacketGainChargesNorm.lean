import CutOverlaps.PacketGainChargesWord

/-! The best forward Lipschitz constant controls all inverse
secants of a product up to one fixed distortion factor. This is
uniform in its length and all coincidences between spellings. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise Topology

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k : ℕ} {B : Type*}
    {u v : unitInterval → unitInterval} {a b : ℝ}

theorem distortions {A : Type*} [Fintype A] [Nonempty A] {f : A → ℝ → ℝ}
    (sys : Line.Interval f) : Nonempty (Distortion.Data f Line.segment) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  obtain ⟨r⟩ := Realized.unit_interval sys.forward sys.analytic sys.slope
  exact Distortion.analytic r.system isCompact_Icc (r.contains.trans r.system.sub)
    sys.forward sys.analytic (fun i x hx => by rw [Real.norm_eq_abs]; exact (sys.slope i x hx).2)

theorem original_distortions (G : Generators σ)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval) :
    Nonempty (Distortion.Data G.map Line.segment) :=
  distortions ⟨G.mapsTo,analytic,fun i x hx =>
    ⟨G.lo_pos.trans_le (G.bounds i x hx).1,(G.bounds i x hx).2.trans_lt G.hi_lt⟩⟩

theorem from_slopes {f : ℝ → ℝ} (e : Extends u f) {L M : ℝ} (hl : 0 < L) (hm : 0 < M)
    (lower : ∀ z : unitInterval, L ≤ M * ‖deriv f z‖) :
    Charge u (-Pressure.bits L + Pressure.bits M) := by
  intro x y
  obtain ⟨z,hz⟩ := e.secant x y
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    pow_bits hl,pow_bits hm,hz,mul_assoc,le_inv_mul_iff₀ hl,←mul_assoc]
  have h := lower z
  rw [Real.norm_eq_abs] at h
  exact mul_le_mul_of_nonneg_right h dist_nonneg

variable (D : Distortion.Data G.map Line.segment)
    {g : LipEnd unitInterval}

include D in
theorem word_scale (h : g ∈ G.family.system.maps n) :
    Charge (fun x => g • x) (Pressure.loss G.family.system.scale g + Pressure.bits D.maximum) := by
  obtain ⟨w,e⟩ := spelling h
  have pos : 0 < D.maximum := zero_lt_one.trans_le D.large
  refine from_slopes e (G.family.system.scale_pos h) pos ?_
  intro z
  refine LipEnd.scale_le (mul_nonneg pos.le (norm_nonneg _)) ?_
  intro x y
  obtain ⟨t,ht⟩ := e.secant x y
  have cmp := (D.derivatives n w z.property t.property).upper
  rw [ht,←Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right cmp dist_nonneg

theorem old_charge (o : Source K) (D : Distortion.Data o.f Line.segment)
    (v : Word o.A m) (z : unitInterval) :
    Charge (fun x : unitInterval => (⟨product o.f v x,product_stays o v x.property⟩ : unitInterval))
      (Source.loss (product o.f v) z + Pressure.bits D.maximum) := by
  let w := MobiusOverlaps.Cuts.extend v
  have e : Extends (fun x : unitInterval => (⟨product o.f v x,product_stays o v x.property⟩ : unitInterval))
      (product o.f v) := ⟨fun _ => rfl,fun _ hx => D.derivative m w hx⟩
  have lower : 0 < ‖deriv (product o.f v) z‖ :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (D.derivative_lower m w z.property))
      (pow_nonneg (zero_le_one.trans D.big) m)
  rw [Source.loss,show CutOverlaps.bits = fun t => -Pressure.bits t from
    funext (fun t => by rw [CutOverlaps.bits,Pressure.bits,neg_div])]
  refine from_slopes e lower (zero_lt_one.trans_le D.large) ?_
  exact fun y => (D.derivatives m w y.property z.property).upper

end DistinctPressure.PacketGain
