import CutOverlaps.BorderReadouts

/-! The normalized section likelihood under its own past law is distributed as the record likelihood. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

theorem Reads.decode_left (h : Reads o d) (s : Fin m) :
    ∀ᵐ t ∂firstLaw o, d.left (observeAt o.P s t) = s ∧
      d.pastRecord (observeAt o.P s t) = t.1 := by
  have all := Measure.ae_ae_of_ae_prod h.left
  by_contra bad
  have z : Digit.flat m {s} = 0 := measure_mono_null (singleton_subset_iff.mpr bad)
    (ae_iff.mp all)
  rw [Digit.single,one_div] at z
  exact ENNReal.inv_ne_zero.mpr (by finiteness) z

theorem Reads.row_law (h : Reads o d) (y : Stream (A m k B o.P)) :
    MeasurePreserving (fun x => likelihood o d (x,y) / m) (conditional o d y)
      ((Record.row o.p o.g (d.futureRecord y)).map
        (fun x => o.g (x,d.futureRecord y))) := by
  have ml : Measurable (fun x => likelihood o d (x,y) / m) :=
    ((likelihood_m o d).comp (measurable_id.prodMk measurable_const)).div_const _
  have mw : Measurable (fun x => o.g (x,d.futureRecord y)) :=
    o.rows.measurable.comp (measurable_id.prodMk measurable_const)
  refine ⟨ml,?_⟩
  rw [h.conditional_eq y,Measure.map_map ml (observeAt_m _ _)]
  have ac : (Record.row o.p o.g (d.futureRecord y)).prod (half m k B) ≪ firstLaw o := by
    rw [Record.row,prod_withDensity_left mw.ennreal_ofReal]
    exact withDensity_absolutelyContinuous _ _
  have pr : MeasurePreserving Prod.fst
      ((Record.row o.p o.g (d.futureRecord y)).prod (half m k B))
      (Record.row o.p o.g (d.futureRecord y)) := measurePreserving_fst
  refine Eq.trans (Measure.map_congr ?_)
    (show _ = _ from (Measure.map_map mw pr.measurable).symm.trans
      (congrArg (Measure.map _) pr.map_eq))
  filter_upwards [ac.ae_le (h.decode_left (d.right y))] with t ht
  simp only [Function.comp_apply,likelihood,ht.1,ht.2,if_true]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))

end CutOverlaps.History.Junction.Border
end

/-! An upper-tail budget on the record is inherited by every conditional past law. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

def excess (ε : ℝ) (Ω : ℝ → ℝ) (t : ℝ) := if 1+ε < t then Ω t else 0

theorem excess_nonneg (settings : Record.Settings N J ε τ χ Ω) (t : ℝ) :
    0 ≤ excess ε Ω t := by
  unfold excess
  split
  · exact (Real.exp_pos t).le.trans (settings.growth t (by linarith [settings.epos]))
  exact le_rfl

theorem excess_m (settings : Record.Settings N J ε τ χ Ω) :
    Measurable (excess ε Ω) := by
  suffices Monotone (excess ε Ω) from this.measurable
  intro x y h
  by_cases hx : 1+ε < x
  · have lx : 1 ≤ x := by linarith [settings.epos]
    rw [excess,if_pos hx,excess,if_pos (hx.trans_le h)]
    exact settings.mono lx (lx.trans h) h
  rw [excess,if_neg hx]
  exact excess_nonneg settings _

theorem Reads.tail_excess (h : Reads o d) (settings : Record.Settings N J ε τ χ Ω)
    (y : Stream (A m k B o.P)) :
    (∫⁻ x, ENNReal.ofReal (excess ε Ω (likelihood o d (x,y)/m)) ∂conditional o d y)
      ≤ ENNReal.ofReal τ := by
  have mE : Measurable (fun t => ENNReal.ofReal (excess ε Ω t)) :=
    (excess_m settings).ennreal_ofReal
  have mw : Measurable (fun x => o.g (x,d.futureRecord y)) :=
    o.rows.measurable.comp (measurable_id.prodMk measurable_const)
  rw [(h.row_law y).lintegral_comp mE,lintegral_map mE mw]
  refine le_trans (le_of_eq ?_) (o.rows.small (d.futureRecord y))
  rw [←lintegral_indicator (measurableSet_lt measurable_const mw)]
  apply lintegral_congr
  intro x
  simp only [indicator,mem_setOf_eq,Border.excess]
  split <;> simp

end CutOverlaps.History.Junction.Border
end

/-! Testing a past marginal with a pointwise cost bounded by likelihood times a tail budget. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

def AtMost {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : X → ℝ) (a : ℝ) :=
  Integrable F μ ∧ ∫ x, F x ∂μ ≤ a

theorem from_cost {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F H W : X → ℝ} {c b τ : ℝ}
    (prob : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (H x))))
    (mf : Measurable F) (mh : Measurable H) (mw : Measurable W)
    (nn : ∀ x, 0 ≤ F x) (nh : ∀ x, 0 ≤ H x) (nw : ∀ x, 0 ≤ W x)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (ht : 0 ≤ τ)
    (bd : ∀ x, F x ≤ H x * (c + b * W x))
    (cost : (∫⁻ x, ENNReal.ofReal (W x)
      ∂μ.withDensity (fun t => ENNReal.ofReal (H t))) ≤ ENNReal.ofReal τ) :
    AtMost μ F (c + b * τ) := by
  let ν := μ.withDensity (fun t => ENNReal.ofReal (H t))
  have mi : Measurable (fun x => ENNReal.ofReal (c+b*W x)) :=
    (measurable_const.add (measurable_const.mul mw)).ennreal_ofReal
  have calc_eq (x : X) :
      ENNReal.ofReal (c+b*W x) =
        ENNReal.ofReal c + ENNReal.ofReal b * ENNReal.ofReal (W x) := by
    rw [ENNReal.ofReal_add hc (mul_nonneg hb (nw _)),ENNReal.ofReal_mul hb]
  have total : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal (c+b*τ) := calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (c+b*W x) ∂ν := by
      rw [show ν = μ.withDensity _ from rfl,lintegral_withDensity_eq_lintegral_mul _ mh.ennreal_ofReal mi]
      refine lintegral_mono fun x => ?_
      rw [Pi.mul_apply,←ENNReal.ofReal_mul (nh x)]
      exact ENNReal.ofReal_le_ofReal (bd x)
    _ ≤ _ := by
      simp_rw [calc_eq]
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_const_mul _ mw.ennreal_ofReal,ENNReal.ofReal_add hc (mul_nonneg hb ht),
        ENNReal.ofReal_mul hb]
      exact add_le_add le_rfl (mul_le_mul_right cost _)
  have f : 0 ≤ᵐ[μ] F := Eventually.of_forall nn
  refine ⟨⟨mf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal f).mpr
    (lt_of_le_of_lt total ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae f mf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top total).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end CutOverlaps.History.Junction.Border
end

/-! One comparison works for the square, any finite Young function and all positive moments of order at least one. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

theorem measurable_of_increasing {X : Type*} [MeasurableSpace X] {H : X → ℝ}
    (mh : Measurable H) (nh : ∀ x, 0 ≤ H x)
    {Φ : ℝ → ℝ} (mono : MonotoneOn Φ (Ici 0)) :
    Measurable (fun x => Φ (H x)) := by
  have inc : Monotone (fun t : ℝ => Φ (max 0 t)) :=
    fun a b hab => mono (mem_Ici.mpr (le_max_left 0 a)) (mem_Ici.mpr (le_max_left 0 b))
      (max_le_max le_rfl hab)
  have g : Measurable (fun x => Φ (max 0 (H x))) := inc.measurable.comp mh
  simpa only [max_eq_right (nh _)] using g

theorem Reads.test (h : Reads o d) (settings : Record.Settings N J ε τ χ Ω)
    {Φ : ℝ → ℝ} {c b : ℝ} (mono : MonotoneOn Φ (Ici 0))
    (nn : ∀ z ≥ 0, 0 ≤ Φ z) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (compare : ∀ t ≥ 0, Φ (m*t) ≤ m*t * (c + b * excess ε Ω t))
    (y : Stream (A m k B o.P)) :
    AtMost (shown o).fst (fun x => Φ (likelihood o d (x,y))) (c+b*τ) := by
  let H := fun x => likelihood o d (x,y)
  have mh : Measurable H := (likelihood_m o d).comp (measurable_id.prodMk measurable_const)
  have nh : ∀ x, 0 ≤ H x := fun x => likelihood_pos _ _ _
  have mw : Measurable (fun x => excess ε Ω (H x/m)) :=
    (excess_m settings).comp (mh.div_const _)
  refine from_cost (h.probability y) (measurable_of_increasing mh nh mono) mh mw
    (fun x => nn _ (nh x)) nh (fun _ => excess_nonneg settings _) hc hb settings.tpos.le
    ?_ (h.tail_excess settings y)
  intro x
  have t := compare (H x / m) (div_nonneg (nh x) (Nat.cast_nonneg _))
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))] at t
  exact t

end CutOverlaps.History.Junction.Border
end

/-! A finite convex test with no growth restriction at infinity. The secant from M to 2M controls the small overshoot. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

structure FiniteYoung (Φ : ℝ → ℝ) : Prop where
  zero : Φ 0 = 0
  nonneg : ∀ t ≥ 0, 0 ≤ Φ t
  convex : ConvexOn ℝ (Ici 0) Φ

def envelope (M : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :=
  Real.exp t + M*t + Φ (M*t)

namespace FiniteYoung
variable {Φ : ℝ → ℝ} {M t : ℝ} (h : FiniteYoung Φ)
include h

theorem chord (hM : 0 ≤ M) (ht : 0 ≤ t) (lt : t ≤ 1) : Φ (M*t) ≤ t * Φ M := by
  have e := h.convex.2 (mem_Ici.mpr hM) (mem_Ici.mpr le_rfl) ht
    (sub_nonneg.mpr lt) (show t+(1-t) = 1 by ring)
  simpa only [smul_eq_mul,mul_zero,h.zero,add_zero,mul_comm t M] using e

theorem increasing : MonotoneOn Φ (Ici 0) := by
  intro x hx y hy xy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rcases hy.eq_or_lt with h0|py
  · exact le_of_eq (congrArg Φ (le_antisymm xy (h0.symm.trans_le hx)))
  have t := h.chord py.le (div_nonneg hx hy) ((div_le_one py).mpr xy)
  rw [mul_div_cancel₀ _ py.ne'] at t
  exact t.trans (mul_le_of_le_one_left (h.nonneg _ hy) ((div_le_one py).mpr xy))

theorem overshoot (hM : 0 ≤ M) (he : 0 ≤ ε) (le : ε ≤ 1)
    (ht : 0 ≤ t) (lt : t ≤ 1+ε) :
    Φ (M*t) ≤ t * (Φ M + ε*Φ (2*M)) := by
  have n := h.nonneg _ hM
  have u : 0 ≤ ε * Φ (2*M) := mul_nonneg he (h.nonneg _ (by positivity))
  rcases le_total t 1 with lo|hi
  · exact (h.chord hM ht lo).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right u) ht)
  have v := h.convex.2 (mem_Ici.mpr hM) (mem_Ici.mpr (show 0 ≤ 2*M by positivity))
    (sub_nonneg.mpr le) he (show 1-ε+ε = 1 by ring)
  simp only [smul_eq_mul,show (1-ε)*M+ε*(2*M) = M*(1+ε) by ring] at v
  exact (h.increasing (mem_Ici.mpr (mul_nonneg hM ht))
    (mem_Ici.mpr (by positivity)) (mul_le_mul_of_nonneg_left lt hM)).trans
    (v.trans ((add_le_add_left (mul_le_of_le_one_left n (by linarith : 1-ε ≤ 1)) _).trans
      (le_mul_of_one_le_left (add_nonneg n u) hi)))

theorem envelope_mono (hM : 0 ≤ M) : MonotoneOn (envelope M Φ) (Ici 1) := by
  intro a ha b hb hab
  have pa : 0 ≤ a := zero_le_one.trans ha
  have pb := pa.trans hab
  have eq := mul_le_mul_of_nonneg_left hab hM
  exact add_le_add (add_le_add (Real.exp_le_exp.mpr hab) eq)
    (h.increasing (mem_Ici.mpr (mul_nonneg hM pa)) (mem_Ici.mpr (mul_nonneg hM pb)) eq)

theorem growth (hM : 0 ≤ M) (lt : 1 ≤ t) : Real.exp t ≤ envelope M Φ t := by
  have hmt := mul_nonneg hM (zero_le_one.trans lt)
  exact (le_add_of_nonneg_right hmt).trans (le_add_of_nonneg_right (h.nonneg _ hmt))

end FiniteYoung

end CutOverlaps.History.Junction.Border
end

/-! Simultaneous second moment and Young bounds close to their lower envelopes. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

namespace FiniteYoung
variable {Φ : ℝ → ℝ} {M t : ℝ} (h : FiniteYoung Φ)

include h

theorem young_test (hM : 1 ≤ M) (he : 0 ≤ ε) (le : ε ≤ 1) (ht : 0 ≤ t) :
    Φ (M*t) ≤ M*t * ((Φ M + ε * Φ (2*M))/M + 1 * excess ε (envelope M Φ) t) := by
  have pM : 0 < M := zero_lt_one.trans_le hM
  have u : 0 ≤ (Φ M + ε * Φ (2*M))/M := div_nonneg
    (add_nonneg (h.nonneg _ pM.le) (mul_nonneg he (h.nonneg _ (by positivity)))) pM.le
  rw [one_mul,excess]
  split
  · next ht' =>
    have q : 1 ≤ M*t := one_le_mul_of_one_le_of_one_le hM (by linarith)
    have b := h.nonneg _ (zero_le_one.trans q)
    exact (le_mul_of_one_le_left b q).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (add_nonneg (Real.exp_pos t).le (zero_le_one.trans q))).trans
        (le_add_of_nonneg_left u)) (zero_le_one.trans q))
  · next small =>
    rw [add_zero]
    exact (h.overshoot pM.le he le ht (not_lt.mp small)).trans_eq (by field_simp)

theorem square_test (hM : 0 ≤ M) (he : 0 ≤ ε) (ht : 0 ≤ t) :
    (M*t)^2 ≤ M*t * (M*(1+ε) + 1 * excess ε (envelope M Φ) t) := by
  have nt := mul_nonneg hM ht
  rw [sq,one_mul,excess]
  apply mul_le_mul_of_nonneg_left _ nt
  split
  · exact ((le_add_of_nonneg_left (Real.exp_pos t).le).trans
      (le_add_of_nonneg_right (h.nonneg _ nt))).trans (le_add_of_nonneg_left (by positivity))
  · next hs => rw [add_zero]; exact mul_le_mul_of_nonneg_left (not_lt.mp hs) hM

end FiniteYoung

variable {Φ : ℝ → ℝ} {o : Data m k B N J ε τ χ (envelope m Φ)} {d : Readers o.P m k B}

theorem Reads.square (h : Reads o d) (hΦ : FiniteYoung Φ)
    (a : Record.Settings N J ε τ χ (envelope m Φ)) (y : Stream (A m k B o.P)) :
    AtMost (shown o).fst (fun x => likelihood o d (x,y) ^ 2) (m*(1+ε)+τ) := by
  have me := a.epos
  simpa only [one_mul] using h.test a (Φ := fun z => z^2) (c := m*(1+ε)) (b := 1)
    (fun _ hx _ _ xy => pow_le_pow_left₀ (mem_Ici.mp hx) xy _) (fun x _ => sq_nonneg x)
    (by positivity) zero_le_one (fun _ ht => hΦ.square_test (Nat.cast_nonneg _) me.le ht) y

theorem Reads.young (h : Reads o d) (hΦ : FiniteYoung Φ)
    (a : Record.Settings N J ε τ χ (envelope m Φ)) (le : ε ≤ 1)
    (y : Stream (A m k B o.P)) :
    AtMost (shown o).fst (fun x => Φ (likelihood o d (x,y)))
      ((Φ m + ε * Φ (2*m))/m + τ) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.one_le
  simpa only [one_mul] using h.test a (c := (Φ m + ε * Φ (2*m))/m) (b := 1) hΦ.increasing hΦ.nonneg
    (div_nonneg (add_nonneg (hΦ.nonneg _ (Nat.cast_nonneg _))
      (mul_nonneg a.epos.le (hΦ.nonneg _ (by positivity)))) (Nat.cast_nonneg _)) zero_le_one
    (fun _ ht => hΦ.young_test hm a.epos.le le ht) y

end CutOverlaps.History.Junction.Border
end

/-! All real orders are bounded uniformly over futures. The bound depends on the order. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

def multiplier (M v : ℝ) := M ^ v * (Nat.factorial ⌈v⌉₊ : ℝ)

theorem power_test (settings : Record.Settings N J ε τ χ Ω)
    {M u t : ℝ} (hm : 0 ≤ M) (hu : 1 ≤ u) (ht : 0 ≤ t) :
    (M*t)^u ≤ M*t * ((M*(1+ε))^(u-1) + multiplier M (u-1) * excess ε Ω t) := by
  let v := u-1
  have hv : 0 ≤ v := sub_nonneg.mpr hu
  have hu' : 1+v = u := by unfold v;ring
  have exp : (M*t)^u = M*t * ((M*t)^v) := by
    have u0 : 1+v ≠ 0 := by linarith
    exact (congrArg (fun s : ℝ => (M*t)^s) hu'.symm).trans (by
      rw [Real.rpow_add' (mul_nonneg hm ht) u0,Real.rpow_one])
  rw [exp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm ht)
  unfold excess
  split
  · next high =>
    have ht' : 1 ≤ t := by linarith [settings.epos]
    have price : t^v ≤ Nat.factorial ⌈v⌉₊ * Ω t := by
      have q : t^v ≤ t^⌈v⌉₊ := by
        simpa only [Real.rpow_natCast] using
          Real.rpow_le_rpow_of_exponent_le ht' (Nat.le_ceil v)
      have pos : 0 < (Nat.factorial ⌈v⌉₊ : ℝ) := by positivity
      rw [mul_comm,←div_le_iff₀ pos]
      exact (div_le_div_of_nonneg_right q pos.le).trans
        ((Real.pow_div_factorial_le_exp t ht _).trans (settings.growth t ht'))
    have he := settings.epos
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [Real.mul_rpow hm ht,multiplier,mul_assoc]
    exact mul_le_mul_of_nonneg_left price (Real.rpow_nonneg hm _)
  · next low =>
    rw [mul_zero,add_zero]
    exact Real.rpow_le_rpow (mul_nonneg hm ht)
      (mul_le_mul_of_nonneg_left (not_lt.mp low) hm) hv

theorem Reads.powers (h : Reads o d) (settings : Record.Settings N J ε τ χ Ω) (u : ℝ)
    (hu : 1 ≤ u) :
    ∃ c : ℝ, ∀ y, AtMost (shown o).fst (fun x => likelihood o d (x,y) ^ u) c := by
  have he := settings.epos
  have u0 := zero_le_one.trans hu
  refine ⟨((m:ℝ)*(1+ε))^(u-1) + multiplier m (u-1) * τ, fun y => ?_⟩
  exact h.test settings (Φ := fun z => z^u)
    (fun _ ha _ _ e => Real.rpow_le_rpow (mem_Ici.mp ha) e u0)
    (fun _ ht => Real.rpow_nonneg ht _) (by positivity) (by unfold multiplier; positivity)
    (fun _ ht => power_test settings (Nat.cast_nonneg m) hu ht) y

end CutOverlaps.History.Junction.Border
end

/-! One small parameter fixes both moment margins. The number of codes is then chosen independently of the digit base. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {δ M : ℝ} {Φ : ℝ → ℝ}

theorem margins (h : FiniteYoung Φ) (hM : 1 ≤ M) (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1/10 ∧ t < δ ∧ M*(1+t)+t < M+δ ∧
      (Φ M + t * Φ (2*M))/M+t < Φ M/M+δ := by
  have mp := zero_lt_one.trans_le hM
  have nn := h.nonneg (2*M) (by positivity)
  obtain ⟨t,ht,u⟩ := exists_between
    (show (0:ℝ) < min (1/10) (δ / (1+M+Φ (2*M))) by positivity)
  obtain ⟨small,low⟩ := lt_min_iff.mp u
  have budget := (lt_div_iff₀ (by positivity : 0 < 1+M+Φ (2*M))).mp low
  have total : t+t*M+t*Φ (2*M) < δ := by linarith
  refine ⟨t,ht,small,by nlinarith,by nlinarith,?_⟩
  apply (mul_lt_mul_iff_right₀ mp).mp
  rw [mul_add,mul_add,mul_div_cancel₀ _ mp.ne',mul_div_cancel₀ _ mp.ne']
  nlinarith

theorem alphabet_size {t : ℝ} (ht : 0 < t) (small : t < 1/10) (hj : 1 ≤ J) :
    ∃ N : ℕ, 5 ≤ N ∧ (N:ℝ)/(N-1) < 1+t ∧ (J:ℝ)/N < min t 1 ∧
      1/(N:ℝ)+2*t < 1/2 := by
  obtain ⟨N,b⟩ := exists_nat_gt (max 5 ((J:ℝ)/t + 2))
  obtain ⟨a,w⟩ := max_lt_iff.mp b
  have hj' : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have n5 : (5:ℕ) < N := by exact_mod_cast a
  have n0 : 0 < (N:ℝ) := by linarith
  have large : (J:ℝ) < (N-2)*t := (div_lt_iff₀ ht).mp (by linarith)
  refine ⟨N,n5.le,(div_lt_iff₀ (by linarith : (0:ℝ) < N-1)).mpr (by linarith),?_,?_⟩
  · rw [min_eq_left (by linarith : t ≤ 1)]
    exact (div_lt_iff₀ n0).mpr (by linarith)
  have r : 1/(N:ℝ) < 1/5 := (div_lt_iff₀ n0).mpr (by linarith)
  linarith

end CutOverlaps.History.Junction.Border
end
