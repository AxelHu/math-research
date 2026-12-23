import CutOverlaps.ClockPacketDetector

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {l L : ℕ} {e γ β : ℝ} {P Q : Piece G}

variable {h₀ : Word q.A m → ℤ → ℝ}

theorem detector.unit (ok : ∀ w, detector r P Q L e γ h₀ w) (l : ℕ) (x : Path q.A) :
    readout q l L h₀ x ∈ Icc 0 1 := by
  obtain ⟨_,u,_⟩ := ok (block 0 m (shift l x))
  exact u _

theorem detector.single (ok : ∀ w, detector r P Q L e γ h₀ w) {a b : Path q.A}
    (ha : closeTo r l P e a) (hb : closeTo r l Q e b) (y : Path q.A) :
    (successful r m L e γ P Q).indicator (fun _ => γ) (block 0 m y) ≤
      renewal q m (fun t => readout q l L h₀ (renew q l (t,b))) y -
      renewal q m (fun t => readout q l L h₀ (renew q l (t,a))) y := by
  obtain ⟨R,_,it,pos,read⟩ := ok (block 0 m y)
  have two (x : Path q.A) := section_int q m (g := fun t => readout q l L h₀ (renew q l (t,x)))
    ((readout_known q l L h₀).measurable.comp
      ((renew_law q l).measurable.comp (measurable_id.prodMk measurable_const)))
    (fun _ => detector.unit ok l _) y
  unfold renewal
  rw [← integral_sub (two b) (two a)]
  apply pos.trans
  refine integral_mono it ((two b).sub (two a)) ?_
  intro z
  simp only [read_twice r]
  exact read _ (q.output_in _) _ _ (ha.append _ _ (q.output_in _)) (hb.append _ _ (q.output_in _))

theorem detector.blocks (ok : ∀ w, detector r P Q L e γ h₀ w) {a b : Path q.A}
    (ha : closeTo r l P e a) (hb : closeTo r l Q e b) :
    (row q m).real (successful r m L e γ P Q)*γ ≤
      renewal q l (readout q l L h₀) b - renewal q l (readout q l L h₀) a := by
  let T := successful r m L e γ P Q
  have one (x : Path q.A) := section_int q l (readout_known q l L h₀).measurable
    (detector.unit ok l) x
  rw [renewal,renewal,renewal_full (one b) m,renewal_full (one a) m,
    ←integral_sub (renewal_int (one b) m) (renewal_int (one a) m)]
  have mp : MeasurePreserving (block 0 m) q.paths (row q m) := ⟨measurable_block 0 _,rfl⟩
  have mt := (Set.to_countable T).measurableSet
  have mt' := mp.measurable mt
  have g := integral_mono ((integrable_const γ).indicator mt')
    ((renewal_int (one b) m).sub (renewal_int (one a) m))
    (fun y => show _ ≤ _ from detector.single ok ha hb y)
  rwa [integral_indicator mt',setIntegral_const,smul_eq_mul,
    mp.measureReal_preimage mt.nullMeasurableSet] at g

theorem resolve {R : Cells (Path q.A)} (known : (words q.A l).refines R)
    {S T : Set (Path q.A)} (hs : S ∈ R.parts) (ht : T ∈ R.parts)
    (ps : 0 < q.paths.real S) (pt : 0 < q.paths.real T)
    (s : ∀ x ∈ S, closeTo r l P e x) (t : ∀ y ∈ T, closeTo r l Q e y)
    (mass : β ≤ (row q m).real (successful r m L e γ P Q)*γ) :
    ∃ g, (view q l m L).Known g ∧ (∀ x, g x ∈ Icc 0 1) ∧
       β ≤ Step.mean q.paths T g - Step.mean q.paths S g := by
  obtain ⟨h,ok⟩ := detectors r P Q m L e γ
  have it := (readout_known q l L h).integrable q.paths
  refine ⟨_,readout_known q l L h,detector.unit ok l,?_⟩
  rw [renewal_mean it known ht,renewal_mean it known hs]
  exact Step.mean_gap (renewal_int it l) (R.part_meas hs) (R.part_meas ht) ps pt
    (fun a ha b hb => mass.trans (detector.blocks ok (s a ha) (t b hb)))

end DistinctPressure.PacketGain.Clock
