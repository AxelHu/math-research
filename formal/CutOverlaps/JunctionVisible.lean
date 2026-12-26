import CutOverlaps.JunctionNoise

/-! At a centred peak both visible halves witness the correct boundary orientation. Replacing an entire opposite leg leaves each corresponding half unchanged. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree

theorem reset_left {r : ℕ → ℕ} {b : ℕ} {p : Spot} (h : 0 ≤ p.1)
    (z : Noise r b) (d : Fin (b^(r p.2))) : matchNoise true (resetB p z d) z := by
  intro k hk
  have neg : k < 0 := hk
  have out : k ∉ range (sitesB r p) := by
    rintro ⟨i,hi⟩
    unfold sitesB rightSite at hi
    omega
  exact ⟨rfl,Ribbon.write_out _ _ _ out,rfl⟩

theorem reset_right {r : ℕ → ℕ} {b : ℕ} {p : Spot} (h : p.1 ≤ 0)
    (z : Noise r b) (d : Fin (b^(r p.2))) : matchNoise false (resetA p z d) z := by
  intro k hk
  have pos : 0 ≤ k := hk
  have out : k ∉ range (sitesA r p) := by
    rintro ⟨i,hi⟩
    unfold sitesA leftSite at hi
    omega
  exact ⟨Ribbon.write_out _ _ _ out,rfl,rfl⟩

namespace Encoding
variable {t : Tree} {A G : Type*} [Group G] (d : Encoding t A G) {b : ℕ}

def leftBorder (i : ℕ) := {x : Stream (SymbolPair A b) | (d.decoder b).recoverLeft i x 0 < i}
def rightBorder (i : ℕ) := {y : Stream (SymbolPair A b) | (d.decoder b).recoverRight i y 0 < i}

def event (n i : ℕ) (p : Spot) := {a : Sides A b | p ∈ t.atCut n (d.hidden i a)}

theorem hidden_zero (i : ℕ) (a : Sides A b) : d.hidden i a 0 = i := rfl

theorem border {n j : ℕ} {a : Sides A b} (e : a ∈ d.event n (j+1) (0,j)) :
    a.1 ∈ d.leftBorder (j+1) ∧ a.2 ∈ d.rightBorder (j+1) := by
  have h := (Tree.centered (t := t) (n := n) (z := d.rays (j+1) a)).mp e
  have l := (h.1 0 (t.radius_pos n j)).trans_lt (Nat.lt_succ_of_le (t.shorter j))
  have r := (h.2 0 (t.radius_pos n j)).trans_lt (Nat.lt_succ_of_le (t.shorter j))
  exact ⟨l,r⟩

variable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A] [NeZero b]

theorem leftBorder_m (i : ℕ) : MeasurableSet (d.leftBorder (b := b) i) :=
  measurableSet_lt ((measurable_pi_apply 0).comp ((d.decoder b).recoverLeft_m i)) measurable_const

theorem rightBorder_m (i : ℕ) : MeasurableSet (d.rightBorder (b := b) i) :=
  measurableSet_lt ((measurable_pi_apply 0).comp ((d.decoder b).recoverRight_m i)) measurable_const

theorem event_m (n i : ℕ) (p : Spot) : MeasurableSet (d.event (b := b) n i p) :=
  d.hidden_m i (t.cut_known n p)

end Encoding

end CutOverlaps.History.Tail
end

/-! Reduction of marginal normalization to a test on a fixed legal state path, before integrating over the state rays. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

theorem neutral {f : Sides A b → ℝ≥0∞} (mf : Measurable f)
    (cond : ∀ z : Rays, (∀ k, t.edge (stitch i z k) (stitch i z (k+1))) →
      ∫⁻ v, t.likelihood n (stitch i z) (paint (t.inside n (stitch i z)) v) *
        f (t.splitAt n d.label i (z,v)) ∂Ink.law (t.radius n) b =
      ∫⁻ v, f (t.splitAt n d.label i (z,v)) ∂Ink.law (t.radius n) b) :
    ∫⁻ a, (w.piece d i).K a * f a ∂(w.piece d i).base =
      ∫⁻ a, f a ∂(w.piece d i).base := by
  have a := w.reference_piece d i
  have m := (w.piece d i).known.mul mf
  rw [←a.lintegral_comp m,←a.lintegral_comp mf]
  have h := m.comp a.measurable
  have hh := mf.comp a.measurable
  simp only [Function.comp_def] at h hh
  rw [supply,lintegral_prod _ h.aemeasurable,lintegral_prod _ hh.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [w.pinned_edges i] with z hz
  have eq (v : t.Field n b) : (w.piece d i).K (t.splitAt n d.label i (z,v)) =
      t.likelihood n (stitch i z) (paint (t.inside n (stitch i z)) v) := d.kernel_at (z,v) hz
  simp only [eq]
  exact cond z hz

end Weights

end CutOverlaps.History.Tail
end

/-! The actual marginal likelihoods are one on the corresponding boundary events. A centred peak lies in both events, so their product is one there. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

theorem row_on (j : ℕ) :
    ∀ᵐ z ∂(w.piece d (j+1)).base, z.1 ∈ d.leftBorder (j+1) → (w.piece d (j+1)).row z.1 = 1 := by
  let i := j+1
  have proj : MeasurePreserving Prod.fst (w.piece d i).base (w.piece d i).left :=
    measurePreserving_fst
  refine conditional_one proj (w.piece d i).row_m (w.piece d i).known
    (w.piece d i).first (d.leftBorder_m i) ?_
  intro f mf supp
  refine w.neutral d i (f := fun z => f z.1) (mf.comp measurable_fst) ?_
  intro z ok
  by_cases active : z.1 0 < i
  · have h : stitch i z (-1) < stitch i z 0 := by
      have h' := stitch_minus i z 0
      norm_num at h'
      rw [h',stitch_at]
      exact active
    have m : Measurable (fun v : t.Field n b => f (t.splitAt n d.label i (z,v)).1) :=
      mf.comp (measurable_fst.comp ((t.split_m n d.label i).comp
        (measurable_const.prodMk measurable_id)))
    refine Tree.neutralB (t := t) (n := n) (j := j) (stitch_at i z) h m ?_
    intro p hp v a
    exact congrArg f (t.split_left n d.label i (x := (z,resetB p v a)) (y := (z,v))
      rfl (reset_left hp v a))
  have off (v : t.Field n b) : f (t.splitAt n d.label i (z,v)).1 = 0 := by
    refine supp _ (fun h => active ?_)
    have found := d.reconstruct (n := n) (i := i) (z,v) ok
    exact (congrArg (fun q : Rays => q.1 0) found).symm.trans_lt h
  simp only [off,mul_zero]

theorem col_on (j : ℕ) :
    ∀ᵐ z ∂(w.piece d (j+1)).base, z.2 ∈ d.rightBorder (j+1) → (w.piece d (j+1)).col z.2 = 1 := by
  let i := j+1
  have proj : MeasurePreserving Prod.snd (w.piece d i).base (w.piece d i).right :=
    measurePreserving_snd
  refine conditional_one proj (w.piece d i).col_m (w.piece d i).known
    (w.piece d i).second (d.rightBorder_m i) ?_
  intro f mf supp
  refine w.neutral d i (f := fun z => f z.2) (mf.comp measurable_snd) ?_
  intro z ok
  by_cases active : z.2 0 < i
  · have h : stitch i z 1 < stitch i z 0 := by
      have h' := stitch_plus i z 0
      norm_num at h'
      rw [h',stitch_at]
      exact active
    have m : Measurable (fun v : t.Field n b => f (t.splitAt n d.label i (z,v)).2) :=
      mf.comp (measurable_snd.comp ((t.split_m n d.label i).comp
        (measurable_const.prodMk measurable_id)))
    refine Tree.neutralA (t := t) (n := n) (j := j) (stitch_at i z) h m ?_
    intro p hp v a
    exact congrArg f (t.split_right n d.label i (x := (z,resetA p v a)) (y := (z,v))
      rfl (reset_right hp v a))
  have off (v : t.Field n b) : f (t.splitAt n d.label i (z,v)).2 = 0 := by
    refine supp _ (fun h => active ?_)
    have found := d.reconstruct (n := n) (i := i) (z,v) ok
    exact (congrArg (fun q : Rays => q.2 0) found).symm.trans_lt h
  simp only [off,mul_zero]

def center (j : ℕ) : Center (w.piece d (j+1)) where
  event := d.event n (j+1) (0,j)
  known := d.event_m _ _ _
  unbiased := by
    have m := d.event_m (b := b) n (j+1) (0,j)
    refine (ae_restrict_iff' m).mpr ?_
    filter_upwards [w.row_on d j,w.col_on d j] with z l r
    intro hz
    have good := d.border hz
    rw [Tile.independent,l good.1,r good.2,one_mul]

end Weights

end CutOverlaps.History.Tail
end

/-! An event determined by the first coordinate preserves the law of a readout from the second coordinate, up to the mass of the event. Both identifications may hold only almost surely. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable {T : Type*} [MeasurableSpace S] [MeasurableSpace T]

theorem independent_event {μ : Measure X} {ν : Measure Y} {ρ : Measure S} {τ : Measure T}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : X × Y → S} {l : S → T}
    (h : MeasurePreserving g (μ.prod ν) ρ) (ml : Measurable l) {U : Set S}
    (mU : MeasurableSet U) {V : Set X} (mv : MeasurableSet V)
    (event : ∀ᵐ z ∂μ.prod ν, g z ∈ U ↔ z.1 ∈ V)
    {u : Y → T} (a : MeasurePreserving u ν τ)
    (keep : ∀ᵐ z ∂μ.prod ν, z.1 ∈ V → l (g z) = u z.2) :
    (ρ.restrict U).map l = ρ U • τ := by
  have agree : g ⁻¹' U =ᵐ[μ.prod ν] V ×ˢ univ := by
    filter_upwards [event] with z hz
    exact propext (hz.trans (and_iff_left (mem_univ _)).symm)
  have prob : ρ U = μ V := by
    rw [←h.measure_preimage mU.nullMeasurableSet,measure_congr agree,Measure.prod_prod,
      measure_univ,mul_one]
  have same : l ∘ g =ᵐ[(μ.prod ν).restrict (V ×ˢ univ)] u ∘ Prod.snd := by
    filter_upwards [ae_restrict_of_ae keep,ae_restrict_mem (mv.prod MeasurableSet.univ)]
      with z hz hV
    exact hz hV.1
  rw [prob,←h.map_eq,Measure.restrict_map h.measurable mU,Measure.restrict_congr_set agree,
    Measure.map_map ml h.measurable,Measure.map_congr same,←Measure.restrict_prod_eq_prod_univ,
    ←Measure.map_map a.measurable measurable_snd,Measure.map_snd_prod,Measure.restrict_apply_univ,
    Measure.map_smul,a.map_eq]

end CutOverlaps.History.Tail
end

/-! Under the product reference law the visible decoder has exactly the two Markov rays. On any stated straddling event its digit pair still has the independent uniform law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

theorem rays_law :
    MeasurePreserving (d.rays i) (w.piece d i).base (w.chain.both i) := by
  refine ⟨d.rays_m i,?_⟩
  rw [←(w.reference_piece d i).map_eq,Measure.map_map (d.rays_m i) (t.split_m n d.label i),
    Measure.map_congr (show d.rays i ∘ t.splitAt n d.label i =ᵐ[w.supply i] Prod.fst
      from w.rays_ref d i),supply]
  exact measurePreserving_fst.map_eq

theorem hidden_law :
    MeasurePreserving (d.hidden i) (w.piece d i).base (w.chain.pinned i) :=
  (show MeasurePreserving (stitch i) (w.chain.both i) (w.chain.pinned i)
    from ⟨stitch_m _,rfl⟩).comp (w.rays_law d i)

theorem event_price (p : Spot) :
    (w.piece d i).base (d.event n i p) ≤ ENNReal.ofReal (w.π (p.2+1) / w.π i) := by
  have sub : d.event (b := b) n i p ⊆ d.hidden i ⁻¹' {x | x p.1 = p.2+1} :=
    fun _ h => h.1.1
  refine (measure_mono sub).trans ?_
  rw [(w.hidden_law d i).measure_preimage
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).nullMeasurableSet]
  exact w.chain.pinned_visit _ _ _

theorem pair_law (p : Spot) :
    ((w.piece d i).base.restrict (d.event n i p)).map
      (fun a => pair (t.radius n) p (tracks (sew a))) =
      (w.piece d i).base (d.event n i p) • (Digit.pair (b^(t.radius n p.2))).base := by
  let V := {z : Rays | p ∈ t.atCut n (stitch i z)}
  have mv : MeasurableSet V := stitch_m i (t.cut_known n p)
  have e : ∀ᵐ z ∂w.supply i, t.splitAt n d.label i z ∈ d.event n i p ↔ z.1 ∈ V := by
    filter_upwards [w.rays_ref d i] with z hz
    change p ∈ t.atCut n (stitch i (d.rays i (t.splitAt n d.label i z))) ↔ _
    rw [hz]
    rfl
  have read : MeasurePreserving (fun z : t.Field n b => pair (t.radius n) p z.1)
      (Ink.law (t.radius n) b) (Digit.pair (b^(t.radius n p.2))).base :=
    (uniform (t.radius n) p).comp measurePreserving_fst
  refine independent_event (μ := w.chain.both i) (ν := Ink.law (t.radius n) b)
    (w.reference_piece d i) ((uniform _ _).measurable.comp (tracks_m.comp sew_m)) (d.event_m n i p) mv e read ?_
  exact Eventually.of_forall fun z hz => by
    simp only [Function.comp_apply,d.split_tracks]
    exact Tree.unused hz z.2

def slab (j : ℕ) (p : Spot) :
    Slab (w.piece d (j+1)).base (w.piece d (j+1)).k (d.event n (j+1) p) (b^(t.radius n p.2)) :=
  Slab.pair (fun a => pair (t.radius n) p (tracks (sew a)))
    ((uniform _ _).measurable.comp (tracks_m.comp sew_m)) (w.pair_law d _ p) (by
      filter_upwards [ae_restrict_mem (d.event_m n (j+1) p)] with a ha
      exact congrArg ENNReal.toReal
        (Tree.one_peak (d.hidden_zero (j+1) a) ha (tracks (sew a))))

end Weights

end CutOverlaps.History.Tail
end

/-! The conditional cut of the actual visible process is a Sample. The higher-level and root error events follow from single-time state visits, without conditioning on an unobserved state estimator. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def placeAt (R : ℕ) (a : Fin (2*R)) := (a.val:ℤ) - R

theorem places {R : ℕ} {k : ℤ} (h : k.natAbs < R) : ∃ a, placeAt R a = k :=
  ⟨⟨(k+R).toNat,by omega⟩,by simp only [placeAt]; omega⟩

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

theorem cost_event (a : Sides A b) (h : (w.piece d i).k a ≠ 1) :
    ∃ p, p ∈ t.atCut n (d.hidden i a) := by
  by_contra none
  apply h
  change (t.likelihood n (d.hidden i a) (tracks (sew a))).toReal = 1
  rw [Tree.no_peak none,ENNReal.toReal_one]

theorem missed_event (j : ℕ) :
    (w.piece d (j+1)).base (w.center d j).eventᶜ =
      w.chain.both (j+1) (t.middle n j)ᶜ := by
  have h : (w.center d j).eventᶜ = d.rays (b := b) (j+1) ⁻¹' (t.middle n j)ᶜ := by
    ext a
    exact not_congr (Tree.centered (t := t) (z := d.rays (j+1) a) (n := n))
  rw [h]
  exact (w.rays_law d (j+1)).measure_preimage (t.middle_m n j).compl.nullMeasurableSet

def offCenter (j : ℕ) : Crossings (t.schedule n w.base) w.α j (w.center d j) where
  event l a := d.event n (j+1) (placeAt (t.radius n l) a,l)
  price l _ a := w.event_price d (j+1) (placeAt (t.radius n l) a,l)
  read l _ a := w.slab d j (placeAt (t.radius n l) a,l)
  cover := Eventually.of_forall fun z off ne => by
    obtain ⟨p,hp⟩ := w.cost_event d (j+1) z ne
    have hi : j < p.2 := Tree.outside (z := d.rays (j+1) z) hp
      (fun m => off (Tree.centered.mpr m))
    obtain ⟨a,e⟩ := places (Tree.cut_depth hp).1
    refine ⟨p.2,hi,a,?_⟩
    change (placeAt (t.radius n p.2) a,p.2) ∈ t.atCut n (d.hidden (j+1) z)
    rwa [e,Prod.mk.eta]

def atRoot : RootCrossings (w.piece d 0) (w.π 0) (n+1) ((b:ℝ)^(n+1)) where
  event a := {z | d.hidden 0 z (placeAt (n+1) a) ≠ 0}
  rare a := by
    let k := placeAt (n+1) a
    change (w.piece d 0).base (d.hidden 0 ⁻¹' {x | x k = 0}ᶜ) ≤ _
    rw [(w.hidden_law d 0).measure_preimage
      (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.nullMeasurableSet]
    exact w.chain.pinned_miss 0 k
  cover := Eventually.of_forall fun z ne => by
    obtain ⟨p,hp⟩ := w.cost_event d 0 z ne
    obtain ⟨a,e⟩ := places ((Tree.cut_depth hp).1.trans_eq
      (Tree.root_size hp (d.hidden_zero 0 z)))
    refine ⟨a,?_⟩
    change d.hidden 0 z (placeAt (n+1) a) ≠ 0
    rw [e,hp.1.1]
    exact Nat.succ_ne_zero _
  cap := Eventually.of_forall fun z =>
    t.upper_cut n (d.hidden 0 z) (d.hidden_zero 0 z) (tracks (sew z))
  positive := one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ b))

def sample : Sample n (w.mixture d) Φ where
  s := t.schedule n w.base
  α := w.α
  ε := w.ε
  choice := w.choice
  tiny := w.tiny
  small := w.small
  mass := rfl
  R := n+1
  B := (b:ℝ)^(n+1)
  root_price := w.root
  root := w.atRoot d
  c := w.center d
  central j := w.slab d j (0,j)
  higher := w.offCenter d
  missed := by
    change ∑' j, (w.piece d (j+1)).base (w.center d j).eventᶜ ≤ _
    simp only [w.missed_event]
    exact w.missed_total

end Weights

end CutOverlaps.History.Tail
end

/-! The entire observation commutes with translating the state path, both iid tracks and the packet tape. The chosen finite string coding is independent of time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
variable {t : Tree} {n b : ℕ} {r : ℕ → ℕ}

def slide (a : ℤ) (p : Spot) : Spot := (p.1 + a,p.2)

def moveField (a : ℤ) (z : Noise r b) : Noise r b :=
  ((shift a z.1.1,shift a z.1.2),shift a z.2)

theorem moveField_law [NeZero b] (a : ℤ) :
    MeasurePreserving (moveField a) (Ink.law r b) (Ink.law r b) := by
  have digit : MeasurePreserving (shift a) (Ribbon.iid b) (Ribbon.iid b) :=
    ⟨measurable_shift _,Line.independent_shift _ _⟩
  have rolls : MeasurePreserving (shift a) (Line.independent (seed r b))
      (Line.independent (seed r b)) := ⟨measurable_shift _,Line.independent_shift _ _⟩
  exact (digit.prod digit).prod rolls

theorem left_move (p : Spot) (k : ℕ) (a : ℤ) :
    leftSite (slide a p) k = leftSite p k + a := by
  simp only [leftSite,slide]
  omega

theorem right_move (p : Spot) (k : ℕ) (a : ℤ) :
    rightSite (slide a p) k = rightSite p k + a := by
  simp only [rightSite,slide]
  omega

theorem peaks_move (x : Path ℕ) (p : Spot) (a : ℤ) :
    p ∈ t.peaks n (shift a x) ↔ slide a p ∈ t.peaks n x := by
  simp only [Tree.peaks,mem_setOf_eq,shift,left_move,right_move,
    show ∀ k : ℕ, rightSite p k + a + 1 = rightSite p k + 1 + a by intro k; omega]
  rfl

def moveIndex (a : ℤ) (u : Index r) : Index r := ⟨slide a u.1,u.2⟩

theorem active_move (x : Path ℕ) (u : Index (t.radius n)) (a k : ℤ) :
    active (t.radius n) (t.peaks n (shift a x)) k u ↔
      active (t.radius n) (t.peaks n x) (k+a) (moveIndex a u) := by
  simp only [active,peaks_move,moveIndex,sitesB,right_move,add_left_inj]

theorem color_move (z : Noise r b) (a : ℤ) (p : Spot) :
    color p (moveField a z) = color (slide a p) z := by
  have e : shift a z.1.1 ∘ sitesA r p = z.1.1 ∘ sitesA r (slide a p) := by
    funext k
    simp only [Function.comp_apply,sitesA,shift,left_move]
  simp only [color,moveField,readA,Ribbon.read,e]
  rfl

theorem index_inverse (u : Index r) (a : ℤ) : moveIndex a (moveIndex (-a) u) = u := by
  obtain ⟨⟨k,j⟩,i⟩ := u
  simp [moveIndex,slide]

theorem painted_move (x : Path ℕ) (z : Noise (t.radius n) b) (a k : ℤ) :
    (paint (t.peaks n (shift a x)) (moveField a z)).2 k =
      (paint (t.peaks n x) z).2 (k+a) := by
  by_cases act : ∃ u, active (t.radius n) (t.peaks n (shift a x)) k u
  · obtain ⟨u,h⟩ := act
    rw [value (t.separated _ _) h,value (t.separated _ _) ((active_move x u a k).mp h)]
    simp only [atIndex,moveIndex,color_move]
    rfl
  have free : ¬∃ u, active (t.radius n) (t.peaks n x) (k+a) u := by
    rintro ⟨u,h⟩
    refine act ⟨moveIndex (-a) u,(active_move _ _ _ _).mpr ?_⟩
    rwa [index_inverse]
  rw [idle act,idle free]
  rfl

theorem output_move {A : Type*} (u : ℕ → ℕ → A) (a : ℤ) (z : t.Source n b) :
    t.output n u (shift a z.1,moveField a z.2) = shift a (t.output n u z) := by
  funext k
  refine Prod.ext ?_ (Prod.ext rfl (painted_move _ _ _ _))
  change u (z.1 (k+a)) (z.1 (k+1+a)) = u (z.1 (k+a)) (z.1 (k+a+1))
  rw [show k+1+a = k+a+1 by omega]

end CutOverlaps.History.Tail
end

/-! Shifting and domination commute with the observation law. In particular a positive transition between two pinned state paths remains an adjacency of their visible laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob

namespace Tree

variable (t : Tree) (n b : ℕ) [NeZero b]
variable {A : Type*} [MeasurableSpace A] (u : ℕ → ℕ → A)

def observe (μ : Measure (Path ℕ)) :=
  (μ.prod (Ink.law (t.radius n) b)).map (t.output n u)

instance observe_prob (μ : Measure (Path ℕ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (t.observe n b u μ) :=
  Measure.isProbabilityMeasure_map (t.output_m n u).aemeasurable

theorem observe_map (μ : Measure (Path ℕ)) [SFinite μ] (a : ℤ) :
    (t.observe n b u μ).map (shift a) = t.observe n b u (μ.map (shift a)) := by
  have mv := moveField_law (r := t.radius n) (b := b) a
  have e : (μ.map (shift a)).prod (Ink.law (t.radius n) b) =
      (μ.prod (Ink.law (t.radius n) b)).map (Prod.map (shift a) (moveField a)) := by
    rw [←Measure.map_prod_map _ _ (measurable_shift _) mv.measurable,mv.map_eq]
  rw [observe,Measure.map_map (measurable_shift _) (t.output_m n u),observe,e,
    Measure.map_map (t.output_m n u) ((measurable_shift _).prodMap mv.measurable)]
  exact congrArg (fun f => (μ.prod (Ink.law (t.radius n) b)).map f)
    (funext fun z => (output_move u a z).symm)

theorem observe_ac {μ ν : Measure (Path ℕ)} (h : μ ≪ ν) :
    t.observe n b u μ ≪ t.observe n b u ν := by
  exact (h.prod (Measure.AbsolutelyContinuous.rfl (μ := Ink.law (t.radius n) b))).map
    (t.output_m n u)

theorem observe_adjacent {μ ν : Measure (Path ℕ)} (h : Adjacent μ ν) :
    Adjacent (t.observe n b u μ) (t.observe n b u ν) := by
  obtain ⟨τ,prob,hτ,fτ⟩ := h
  exact ⟨t.observe n b u τ,inferInstance,t.observe_ac n b u hτ,
    (t.observe_map n b u τ 1).symm ▸ t.observe_ac n b u fτ⟩

end Tree

end CutOverlaps.History.Tail
end

/-! Realization as a stationary ergodic law satisfying reverse cut domination. The product of the actual marginals belongs to the same visible process used for the sharp tail estimates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

theorem component :
    t.observe n b d.label (w.chain.pinned i) = (w.piece d i).joint.map sew :=
  (w.path_piece d i).map_eq

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem combine :
    t.observe n b d.label w.chain.law =
      blend w.π (fun j => t.observe n b d.label (w.chain.pinned j)) := by
  rw [observe,Chain.law,blend_prod,blend_map _ _ (t.output_m n d.label)]
  rfl

theorem realize :
    t.observe n b d.label w.chain.law = (w.mixture d).p.map sew := by
  rw [w.combine d]
  change _ = (blend w.π (fun j => (w.piece d j).joint)).map sew
  rw [blend_map _ _ sew_m]
  exact congrArg (blend w.π) (funext (w.component d))

theorem split_law :
    (t.observe n b d.label w.chain.law).map (CommonStates.Process.cut 0) = (w.mixture d).p := by
  rw [w.realize d,Measure.map_map (CommonStates.Process.m_cut _) sew_m,
    show CommonStates.Process.cut 0 ∘ sew (A := SymbolPair A b) = id from funext cut_sew,
    Measure.map_id]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem visible_stationary : MeasurePreserving (shift 1)
    (t.observe n b d.label w.chain.law) (t.observe n b d.label w.chain.law) :=
  ⟨measurable_shift _,by rw [t.observe_map n b d.label w.chain.law 1,w.chain.stationary.map_eq]⟩

theorem visible_ergodic : Ergodic (shift 1) (t.observe n b d.label w.chain.law) := by
  have h := w.visible_stationary d
  rw [w.combine d] at h ⊢
  refine w.chain.criterion (fun j => t.observe n b d.label (w.chain.pinned j)) h ?_
    (fun j k e => t.observe_adjacent n b d.label (w.chain.adjacent j k e))
  intro j
  simp only [w.component d j]
  exact (w.piece d j).equivalent

def process : Junction.Law (SymbolPair A b) where
  μ := t.observe n b d.label w.chain.law
  erg := w.visible_ergodic d
  ac := by
    apply ac_of_pair
    rw [w.split_law d]
    exact (w.mixture d).ac

theorem process_pair : (w.process d).pair = (w.mixture d).p :=
  w.split_law d

end Weights

end CutOverlaps.History.Tail
end

/-! Finite visible windows remain positive. Erase only the finitely many peaks whose right letters enter the window, then restore them using strictly positive likelihoods. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
attribute [local instance] Digit.flat_prob
namespace Ink
variable {r : ℕ → ℕ} {W : Set Spot} {b : ℕ}

def owners (r : ℕ → ℕ) (W : Set Spot) (k : ℤ) :=
  {p ∈ W | k ∈ range (sitesB r p)}

theorem only_owner (sep : Separated r W) (k : ℤ) : (owners r W k).Subsingleton := by
  rintro p ⟨hp,i,e⟩ q ⟨hq,j,f⟩
  exact sep.right hp hq i.isLt j.isLt (e.trans f.symm)

theorem erase_window (sep : Separated r W) (D : Finset ℤ) :
    ∃ (F : Finset Spot) (U : Set Spot), (↑F ∪ U) = W ∧
      (∀ p ∈ F, p ∉ U) ∧ ∀ k ∈ D, ¬∃ u, active r U k u := by
  let V := ⋃ k ∈ D, owners r W k
  have fv : V.Finite := D.finite_toSet.biUnion fun k _ => (only_owner sep k).finite
  have sub : V ⊆ W := by
    intro p hp
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    obtain ⟨_,a⟩ := mem_iUnion.mp hk
    exact a.1
  refine ⟨fv.toFinset,W \ V,?_,fun _ h v => v.2 (fv.mem_toFinset.mp h),?_⟩
  · rw [fv.coe_toFinset]
    exact union_diff_cancel sub
  rintro k hk ⟨⟨p,i⟩,⟨hp,hn⟩,eq⟩
  exact hn (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,hp,i,eq⟩⟩)

variable [NeZero b]

theorem window_positive (sep : Separated r W) (D : Finset ℤ) {f : Tracks b → ℝ≥0∞}
    (mf : Measurable f) (keep : ∀ x y : Tracks b,
      (∀ k ∈ D, x.1 k = y.1 k ∧ x.2 k = y.2 k) → f x = f y)
    (positive : 0 < ∫⁻ z, f z ∂raw b) :
    0 < ∫⁻ z, f (paint W z) ∂law r b := by
  obtain ⟨F,U,rfl',fresh,free⟩ := erase_window sep D
  have h : Separated r (↑F ∪ U) := rfl'.symm ▸ sep
  have g (z : Noise r b) : f (paint U z) = f z.1 :=
    keep _ _ fun k hk => ⟨rfl,idle (free k hk) z⟩
  rw [←rfl',finite_test h fresh mf]
  simp only [g]
  have low (z : Noise r b) : (1/2:ℝ≥0∞)^F.card ≤ score r F (paint U z) := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun p _ => Digit.positive (pair _ p _))
  refine lt_of_lt_of_le ?_ (lintegral_mono (fun z => mul_le_mul_left (low z) (f z.1)))
  have fst : MeasurePreserving Prod.fst (law r b) (raw b) := measurePreserving_fst
  rw [lintegral_const_mul _ (show Measurable (fun z : Noise r b => f z.1) from mf.comp measurable_fst),fst.lintegral_comp mf]
  exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.div_pos one_ne_zero (by finiteness)).ne') positive.ne'

end Ink

end CutOverlaps.History.Tail
end
