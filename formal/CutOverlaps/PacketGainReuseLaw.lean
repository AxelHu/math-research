import CutOverlaps.PacketGainReuseSample

/-! The old segment remains an iid row, independently of the
outer and intervening pieces. The entire non-target template
is independent of the new target. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

theorem independent_reads {Ω Y X : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace X] {μ : Measure Ω} {ν : Measure Y} {τ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] {f : Ω → Y × X}
    (mp : MeasurePreserving f μ (ν.prod τ)) (R : Cells Y) (S : Cells X) :
    Separate μ (R.read (measurable_fst.comp mp.measurable))
      (S.read (measurable_snd.comp mp.measurable)) := by
  intro z
  let A := R.atPoint (f z).1
  let B := S.atPoint (f z).2
  have left : MeasurePreserving (Prod.fst ∘ f) μ ν :=
    (show MeasurePreserving Prod.fst (ν.prod τ) ν from ⟨measurable_fst,Measure.fst_prod⟩).comp mp
  have right : MeasurePreserving (Prod.snd ∘ f) μ τ :=
    (show MeasurePreserving Prod.snd (ν.prod τ) τ from ⟨measurable_snd,Measure.snd_prod⟩).comp mp
  have ha : MeasurableSet A := R.meas _
  have hb : MeasurableSet B := S.meas _
  rw [inter_comm,mul_comm]
  change μ.real (f ⁻¹' (A ×ˢ B)) =
    μ.real ((Prod.fst ∘ f) ⁻¹' A) * μ.real ((Prod.snd ∘ f) ⁻¹' B)
  rw [mp.measureReal_preimage (ha.prod hb).nullMeasurableSet,measureReal_prod_prod,
    left.measureReal_preimage ha.nullMeasurableSet,right.measureReal_preimage hb.nullMeasurableSet]

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => s.draw r analytic h law hn hm
local notation "U" => s.target r analytic h law hn hm
local notation "E" => s.extras r analytic h law hn hm
local notation "V" => s.copies r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))

theorem joint : MeasurePreserving T (Q).ν (s.ν.prod (Clock.row o m)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := row_prob o m
  exact (show MeasurePreserving Prod.fst ((s.ν.prod (Clock.row o m)).prod (targetLaw law))
    (s.ν.prod (Clock.row o m)) from ⟨measurable_fst,Measure.fst_prod⟩)

theorem prior_row : MeasurePreserving V (Q).ν (Clock.row o m) := by
  letI := row_prob o m
  have snd : MeasurePreserving Prod.snd (s.ν.prod (Clock.row o m)) (Clock.row o m) :=
    ⟨measurable_snd,Measure.snd_prod⟩
  exact snd.comp (s.joint r analytic h law hn hm)

theorem prior_extra : MeasurePreserving E (Q).ν s.ν := by
  letI := row_prob o m
  have fst : MeasurePreserving Prod.fst (s.ν.prod (Clock.row o m)) s.ν :=
    ⟨measurable_fst,Measure.fst_prod⟩
  exact fst.comp (s.joint r analytic h law hn hm)

theorem factors : Factors (Q).ν T U ((Q).prior T) (Scale.law G.family.system n w) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := row_prob o m
  exact sample_factors (s.ν.prod (Clock.row o m)) (targetLaw law) id (target_weight law)

theorem law_target (x : Scale.Support G.family.system n) :
    (Q).ν.real ((U) ⁻¹' {x}) = Scale.law G.family.system n w x :=
  (Q).target_marginal T U (s.factors r analytic h law hn hm) x

theorem free_old {I : Type*} (v : Word o.A m → I) :
    Separate (Q).paths (symbol E) (symbol (v ∘ V)) := by
  letI := row_prob o m
  exact independent_reads ((s.joint r analytic h law hn hm).comp (Q).head_map)
    (Dictionary.label id) (Dictionary.label v)

theorem extra_price :
    entropy (Q).paths univ (symbol E) (blank _) = Dictionary.price s.ν id := by
  rw [symbol_price]
  have p := s.prior_extra r analytic h law hn hm
  have e := read_entropy p.measurable (Q).ν (Dictionary.label id) (blank _)
  rw [p.map_eq] at e
  exact e

end ThreeSegment
end DistinctPressure.PacketGain
