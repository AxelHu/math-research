import CutOverlaps.JunctionClipping
import CutOverlaps.JunctionMoments

/-! The right cut controls each fixed left exterior. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Law A) {C : ℝ≥0∞}

omit [MeasurableSingletonClass A] in
theorem domination : p.μ ≤ eLpNorm (h p) ∞ (joint p.μ 0) • joint p.μ 0 := by
  rw [eLpNorm_exponent_top,←withDensity_const]
  refine (p.μ.withDensity_rnDeriv_eq (joint p.μ 0) p.ac).symm.trans_le (withDensity_mono ?_)
  filter_upwards [enorm_ae_le_eLpNormEssSup (h p) (joint p.μ 0),
    p.μ.rnDeriv_lt_top (joint p.μ 0)] with x hx ht
  rw [h,Real.enorm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht.ne] at hx
  exact hx

theorem side (dom : p.μ ≤ C • joint p.μ 0) {n : ℕ} (w : Word A n)
    {S : Set (Path A)} (ms : MeasurableSet S) (x : Path A) :
    p.μ {y | splice 0 (x,shift n y) ∈ S ∧ block 0 n y = w} ≤
      C * (p.μ {y | block 0 n y = w} * p.μ {y | splice 0 (x,y) ∈ S}) := by
  let U := {y | splice 0 (x,shift n y) ∈ S ∧ block 0 n y = w}
  have mu : MeasurableSet U := ((measurable_splice 0)
    (ms) |>.preimage (measurable_const.prodMk (measurable_shift n))).inter (Bridge.letters_m w)
  let T := shift (-(n:ℤ)) ⁻¹' U
  have mt : MeasurableSet T := measurable_shift _ mu
  rw [←(p.moves_back n).measure_preimage mu.nullMeasurableSet]
  refine (dom T).trans_eq ?_
  rw [Measure.smul_apply,smul_eq_mul,joint,Measure.map_apply (measurable_splice _) mt]
  have eq : splice 0 ⁻¹' T =
      (shift (-(n:ℤ)) ⁻¹' {z | block 0 n z = w}) ×ˢ {y | splice 0 (x,y) ∈ S} := by
    ext ⟨a,b⟩
    simp only [T,U,mem_preimage,mem_setOf_eq,mem_prod,
      (Bridge.final_glue a b n).1,(Bridge.final_glue a b n).2]
    exact and_comm
  rw [eq,Measure.prod_prod,(p.moves_back n).measure_preimage (Bridge.letters_m w).nullMeasurableSet]

end CutOverlaps.History.Junction.Touch
end

/-! The two exterior half-lines, conditioned on any finite word, share the same density ceiling. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Touch

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m w u : ℝ}
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Law A) {C : ℝ≥0∞}

theorem exterior (live : MemLp (h p) ∞ (joint p.μ 0)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, ∀ w : Word A n,
      (p.μ.restrict {x | block 0 n x = w}).map (Bridge.exterior n) ≤
        (p.μ {x | block 0 n x = w} * C) • joint p.μ 0 := by
  let C := eLpNorm (h p) ∞ (joint p.μ 0)
  have cf : C ≠ ∞ := live.2.ne
  have dom : p.μ ≤ C • joint p.μ 0 := domination p
  refine ⟨C*C,ENNReal.mul_ne_top cf cf,fun n w => Measure.le_iff.mpr ?_⟩
  intro S ms
  let U := {x | block 0 n x = w}
  let V := (Bridge.exterior n ⁻¹' S) ∩ U
  have mV : MeasurableSet V := (Bridge.exterior_m n ms).inter (Bridge.letters_m w)
  rw [Measure.map_apply (Bridge.exterior_m n) ms, Measure.restrict_apply (Bridge.exterior_m n ms)]
  refine (dom V).trans ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,joint,
    Measure.map_apply (measurable_splice _) mV,Measure.map_apply (measurable_splice _) ms,
    Measure.prod_apply ((measurable_splice 0) mV),Measure.prod_apply ((measurable_splice 0) ms)]
  have m : Measurable (fun x => p.μ (Prod.mk x ⁻¹' (splice 0 ⁻¹' S))) :=
    measurable_measure_prodMk_left ((measurable_splice 0) ms)
  rw [show p.μ U * (C*C) = C * (C * p.μ U) by ac_rfl, mul_assoc C (C * p.μ U),
    ←lintegral_const_mul _ m]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply lintegral_mono
  intro x
  have eq : Prod.mk x ⁻¹' (splice 0 ⁻¹' V) =
      {y | splice 0 (x,shift n y) ∈ S ∧ block 0 n y = w} := by
    ext y
    simp only [mem_preimage,mem_inter_iff,V,U,mem_setOf_eq,
      (Bridge.first_glue (n:=n) x y).1,(Bridge.first_glue (n:=n) x y).2]
  dsimp only
  rw [eq,mul_assoc]
  exact side p dom w ms x

end CutOverlaps.History.Junction.Touch
end
