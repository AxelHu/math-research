import CutOverlaps.HistoryScanDetector

/-! Disintegration along the two renewed blocks preserves the
gap between any two positive-mass cells of the current tier. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Step.Plane
open Clock (renew renew_next renew_word renew_law renewal section_int)
variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)
    {L : ℕ} {e γ β : ℝ} {P Q : List A}

local notation "W" => RealMultipliers.word φ

open Clock (renewal_full renewal_int renewal_mean)
variable {q p}
variable {h₀ : Word q.R m → GridPoint → ℝ}

theorem detector.unit (ok : ∀ w, detector q p P Q L e γ h₀ w) (l : ℕ) (x : Path q.R) :
    readout q p l L h₀ x ∈ Icc 0 1 := by
  obtain ⟨_,u,_⟩ := ok (block 0 m (shift l x))
  exact u _

theorem detector.single (ok : ∀ w, detector q p P Q L e γ h₀ w) {a b : Path q.R}
    (ha : closeTo q (φ := φ) (I := I) l P e a) (hb : closeTo q (φ := φ) (I := I) l Q e b) (y : Path q.R) :
    (successful q φ (offset q p) m L e γ P Q).indicator (fun _ => γ) (block 0 m y) ≤
      renewal (records q) m (fun t => readout q p l L h₀ (renew (records q) l (t,b))) y -
      renewal (records q) m (fun t => readout q p l L h₀ (renew (records q) l (t,a))) y := by
  obtain ⟨R,_,it,pos,read⟩ := ok (block 0 m y)
  have two (x : Path q.R) := section_int (records q) m (g := fun t => readout q p l L h₀ (renew (records q) l (t,x)))
    ((readout_known q p l L h₀).measurable.comp
      ((renew_law (records q) l).measurable.comp (measurable_id.prodMk measurable_const)))
    (fun _ => detector.unit ok l _) y
  unfold renewal
  rw [← integral_sub (two b) (two a)]
  apply pos.trans
  refine integral_mono it ((two b).sub (two a)) ?_
  intro z
  simp only [read_twice q p]
  exact read z _ _ (ha.append p _ _) (hb.append p _ _)

theorem detector.blocks (ok : ∀ w, detector q p P Q L e γ h₀ w) {a b : Path q.R}
    (ha : closeTo q (φ := φ) (I := I) l P e a) (hb : closeTo q (φ := φ) (I := I) l Q e b) :
    (law q m).real (successful q φ (offset q p) m L e γ P Q)*γ ≤
      renewal (records q) l (readout q p l L h₀) b - renewal (records q) l (readout q p l L h₀) a := by
  let T := successful q φ (offset q p) m L e γ P Q
  have one (x : Path q.R) := section_int (records q) l (readout_known q p l L h₀).measurable
    (detector.unit ok l) x
  rw [renewal,renewal,renewal_full (q := records q) (one b) m,renewal_full (q := records q) (one a) m,
    ←integral_sub (renewal_int (q := records q) (one b) m) (renewal_int (q := records q) (one a) m)]
  have ci : Integrable (fun _ : Path q.R => γ) (records q).paths :=
    show Integrable (fun _ => γ) q.paths from integrable_const _
  have mp : MeasurePreserving (block (A := q.R) 0 m) (records q).paths (law q m) := ⟨measurable_block 0 _,rfl⟩
  have mt := (Set.to_countable T).measurableSet
  have mt' := mp.measurable mt
  have g := integral_mono (ci.indicator mt')
    ((renewal_int (q := records q) (one b) m).sub (renewal_int (q := records q) (one a) m))
    (fun y => show _ ≤ _ from detector.single ok ha hb y)
  rwa [integral_indicator mt',setIntegral_const,smul_eq_mul,
    mp.measureReal_preimage mt.nullMeasurableSet] at g

theorem resolve {R : Cells (Path q.R)} (known : (CutOverlaps.words q.R l).refines R)
    {S T : Set (Path q.R)} (hs : S ∈ R.parts) (ht : T ∈ R.parts)
    (ps : 0 < q.paths.real S) (pt : 0 < q.paths.real T)
    (s : ∀ x ∈ S, closeTo q (φ := φ) (I := I) l P e x) (t : ∀ y ∈ T, closeTo q (φ := φ) (I := I) l Q e y)
    (mass : β ≤ (law q m).real (successful q φ (offset q p) m L e γ P Q)*γ) :
    ∃ g, (view q p l m L).Known g ∧ (∀ x, g x ∈ Icc 0 1) ∧
       β ≤ Step.mean q.paths T g - Step.mean q.paths S g := by
  obtain ⟨h,ok⟩ := detectors q p P Q m L e γ
  have it := (readout_known q p l L h).integrable q.paths
  refine ⟨_,readout_known q p l L h,detector.unit ok l,?_⟩
  change β ≤ Step.mean (records q).paths T (readout q p l L h) -
    Step.mean (records q).paths S (readout q p l L h)
  rw [renewal_mean (q := records q) it known ht,renewal_mean (q := records q) it known hs]
  exact Step.mean_gap (renewal_int (q := records q) it l) (R.part_meas hs) (R.part_meas ht) ps pt
    (fun a ha b hb => mass.trans (detector.blocks ok (s a ha) (t b hb)))

end CutOverlaps.History.Sets.Scan
