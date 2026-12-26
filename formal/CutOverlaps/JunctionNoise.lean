import CutOverlaps.JunctionRecords

/-! The cut likelihood is at least one quarter and is uniformly bounded on the root by the number of strings of the prescribed minimum length. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink
attribute [local instance] Digit.flat_prob
namespace Tree
variable (t : Tree) (n : ℕ) {b : ℕ} [NeZero b]

theorem two (x : Path ℕ) : (t.cutList n x).card ≤ 2 :=
  (t.separated n x).card_le _ (t.cut_list n x).le

theorem lower_cut (x : Path ℕ) (z : Tracks b) : 1/4 ≤ t.likelihood n x z := by
  calc
    (1:ℝ≥0∞)/4 = (1/2:ℝ≥0∞)^2 := by rw [one_div,one_div,←ENNReal.inv_pow]; norm_num
    _ ≤ (1/2:ℝ≥0∞)^(t.cutList n x).card :=
      pow_le_pow_of_le_one (zero_le _) (by norm_num) (t.two n x)
    _ = ∏ _p ∈ t.cutList n x, (1/2:ℝ≥0∞) := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod' (fun p _ => Digit.positive (pair (t.radius n) p z))

theorem upper_cut (x : Path ℕ) (e : x 0 = 0) (z : Tracks b) :
    (t.likelihood n x z).toReal ≤ (b:ℝ)^(n+1) := by
  have pos : 1 ≤ (b:ℝ)^(n+1) := one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ b))
  rw [likelihood,Ink.score,ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _p ∈ t.cutList n x, √((b:ℝ)^(n+1)) := by
      apply Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
      intro p hp
      have lim := (Digit.limits ((pair (t.radius n) p z).1-(pair (t.radius n) p z).2)).2
      rw [show (Ink.price (t.radius n) p z).toReal =
        Digit.rank ((pair (t.radius n) p z).1-(pair (t.radius n) p z).2)
        from Digit.pair_k _]
      exact lim.trans_eq (by rw [Nat.cast_pow,root_size ((t.cut_iff n x p).mp hp) e])
    _ ≤ √((b:ℝ)^(n+1)) ^ 2 := by
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr pos) (t.two n x)
    _ = _ := Real.sq_sqrt (by positivity)

end Tree

end CutOverlaps.History.Tail
end

/-! Averaging over an untouched leg. The normalization still holds for every test insensitive to resampling that leg, such as a test of the opposite half. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
attribute [local instance] Digit.flat_prob
namespace Ink
variable {r : ℕ → ℕ} {b : ℕ} [NeZero b]

variable {p : Spot}

theorem meanB {f : Noise r b → ℝ≥0∞} (hf : Measurable f)
    (keep : ∀ z a, f (resetB p z a) = f z) :
    ∫⁻ z, Ink.price r p z.1 * f z ∂law r b = ∫⁻ z, f z ∂law r b := by
  have m := ((price_m r p).comp measurable_fst).mul hf
  refine (resampling (refreshB p) m).symm.trans (lintegral_congr ?_)
  intro z
  simp only [Function.comp_apply,price_resetB,keep]
  rw [lintegral_mul_const _ (measurable_of_countable _),Digit.left_line,one_mul]

theorem meanA {f : Noise r b → ℝ≥0∞} (hf : Measurable f)
    (keep : ∀ z a, f (resetA p z a) = f z) :
    ∫⁻ z, Ink.price r p z.1 * f z ∂law r b = ∫⁻ z, f z ∂law r b := by
  have m := ((price_m r p).comp measurable_fst).mul hf
  refine (resampling (refreshA p) m).symm.trans (lintegral_congr ?_)
  intro z
  simp only [Function.comp_apply,price_resetA,keep]
  rw [lintegral_mul_const _ (measurable_of_countable _),Digit.right_line,one_mul]

end Ink

open Ink
namespace Tree
variable {t : Tree} {n b j : ℕ} [NeZero b] {x : Path ℕ}
variable {f : Noise (t.radius n) b → ℝ≥0∞}

theorem neutralB (h : x 0 = j+1) (asc : x (-1) < x 0) (hf : Measurable f)
    (keep : ∀ p : Spot, 0 ≤ p.1 → ∀ z d, f (resetB p z d) = f z) :
    ∫⁻ z, t.likelihood n x (paint (t.inside n x) z) * f z ∂law (t.radius n) b =
      ∫⁻ z, f z ∂law (t.radius n) b := by
  by_cases peak : ∃ p, p ∈ t.atCut n x
  · obtain ⟨p,hp⟩ := peak
    simp only [one_peak h hp,Ink.price,unused hp]
    exact meanB (p := p) hf (keep p (on_left hp asc))
  simp only [no_peak peak,one_mul]

theorem neutralA (h : x 0 = j+1) (desc : x 1 < x 0) (hf : Measurable f)
    (keep : ∀ p : Spot, p.1 ≤ 0 → ∀ z d, f (resetA p z d) = f z) :
    ∫⁻ z, t.likelihood n x (paint (t.inside n x) z) * f z ∂law (t.radius n) b =
      ∫⁻ z, f z ∂law (t.radius n) b := by
  by_cases peak : ∃ p, p ∈ t.atCut n x
  · obtain ⟨p,hp⟩ := peak
    simp only [one_peak h hp,Ink.price,unused hp]
    exact meanA (p := p) hf (keep p (on_right hp desc))
  simp only [no_peak peak,one_mul]

end Tree

end CutOverlaps.History.Tail
end

/-! A track filled only by internal peaks is local to either side of the cut, including the state at the shared endpoint. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink
def onSide (L : Bool) (k : ℤ) := if L then k < 0 else 0 ≤ k

def agree (L : Bool) (x y : Path ℕ) :=
  ∀ k, onSide L k → x k = y k ∧ x (k+1) = y (k+1)

def matchNoise {r : ℕ → ℕ} {b : ℕ} (L : Bool) (z w : Noise r b) :=
  ∀ k, onSide L k → z.1.1 k = w.1.1 k ∧ z.1.2 k = w.1.2 k ∧ z.2 k = w.2 k

namespace Tree
variable {t : Tree} {n b : ℕ} {x y : Path ℕ} {L : Bool} {k : ℤ}

theorem inside_stays {u : Index (t.radius n)} (hk : onSide L k)
    (a : active (t.radius n) (t.inside n x) k u) :
    onSide L u.1.1 ∧ ∀ i < t.radius n u.1.2,
      onSide L (leftSite u.1 i) ∧ onSide L (rightSite u.1 i) := by
  have e := internal_iff.mp a.1.2
  have f := a.2
  have r := u.2.isLt
  unfold wholeLeft wholeRight at e
  unfold sitesB rightSite at f
  cases L <;> simp only [onSide,Bool.false_eq_true,if_false,if_true,leftSite,rightSite] at hk ⊢ <;>
    constructor
  all_goals omega

theorem transfer {u : Index (t.radius n)} (h : agree L x y) (hk : onSide L k)
    (a : active (t.radius n) (t.inside n x) k u) :
    active (t.radius n) (t.inside n y) k u := by
  obtain ⟨center,legs⟩ := inside_stays hk a
  refine ⟨⟨⟨(h _ center).1.symm.trans a.1.1.1,?_⟩,a.1.2⟩,a.2⟩
  intro i hi
  obtain ⟨l,r⟩ := legs i hi
  exact ⟨(h _ l).1.symm.trans (a.1.1.2 i hi).1,(h _ r).2.symm.trans (a.1.1.2 i hi).2⟩

theorem local_digit {z w : Noise (t.radius n) b} (h : agree L x y) (e : matchNoise L z w)
    (hk : onSide L k) :
    (paint (t.inside n x) z).2 k = (paint (t.inside n y) w).2 k := by
  by_cases act : ∃ u, active (t.radius n) (t.inside n x) k u
  · obtain ⟨u,a⟩ := act
    obtain ⟨center,legs⟩ := inside_stays hk a
    have first : z.1.1 ∘ sitesA (t.radius n) u.1 = w.1.1 ∘ sitesA (t.radius n) u.1 :=
      funext fun i => (e _ (legs i i.isLt).1).1
    rw [value (t.inside_sep n x) a,value (t.inside_sep n y) (transfer h hk a)]
    simp only [atIndex,color,readA,Ribbon.read,first,(e _ center).2.2]
  have back : agree L y x := fun i hi => ⟨(h _ hi).1.symm,(h _ hi).2.symm⟩
  have other : ¬∃ u, active (t.radius n) (t.inside n y) k u :=
    fun ⟨u,a⟩ => act ⟨u,transfer back hk a⟩
  rw [idle act,idle other]
  exact (e _ hk).2.1

end Tree

end CutOverlaps.History.Tail
end

/-! The finite-alphabet path records an edge label and the two digits. The same map with crossing peaks omitted defines a split reference observation. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Ink
variable {A : Type*} {b : ℕ}

abbrev SymbolPair (A : Type*) (b : ℕ) := A × Fin b × Fin b

def mark (u : ℕ → ℕ → A) (x : Path ℕ) (z : Tracks b) : Path (SymbolPair A b) :=
  fun k => (u (x k) (x (k+1)),z.1 k,z.2 k)

def tracks (y : Path (SymbolPair A b)) : Tracks b := (fun k => (y k).2.1,fun k => (y k).2.2)

theorem tracks_mark (u : ℕ → ℕ → A) (x : Path ℕ) (z : Tracks b) :
    tracks (mark u x z) = z := rfl

variable [MeasurableSpace A]

theorem mark_m (u : ℕ → ℕ → A) {x : X → Path ℕ} {f : X → Tracks b}
    (hx : Measurable x) (hf : Measurable f) : Measurable (fun z => mark u (x z) (f z)) := by
  apply measurable_pi_iff.mpr
  intro k
  have c : Measurable (fun z => u (x z k) (x z (k+1))) :=
    (measurable_of_countable (Function.uncurry u)).comp
      (((measurable_pi_apply _).comp hx).prodMk ((measurable_pi_apply _).comp hx))
  exact c.prodMk (((measurable_pi_apply _).comp (measurable_fst.comp hf)).prodMk
    ((measurable_pi_apply _).comp (measurable_snd.comp hf)))

theorem tracks_m : Measurable (tracks (A := A) (b := b)) :=
  (measurable_pi_iff.mpr fun k => measurable_fst.comp
    (measurable_snd.comp (measurable_pi_apply k))).prodMk
    (measurable_pi_iff.mpr fun k => measurable_snd.comp
      (measurable_snd.comp (measurable_pi_apply k)))

namespace Tree
variable (t : Tree) (n : ℕ) (u : ℕ → ℕ → A)

abbrev Field (t : Tree) (n b : ℕ) := Noise (t.radius n) b
abbrev Source (t : Tree) (n b : ℕ) := Path ℕ × t.Field n b
abbrev Rays := Stream ℕ × Stream ℕ
abbrev Base (t : Tree) (n b : ℕ) := Rays × t.Field n b
abbrev Piece (t : Tree) (n b : ℕ) := Stream ℕ × t.Field n b
abbrev Sides (A : Type*) (b : ℕ) := Stream (SymbolPair A b) × Stream (SymbolPair A b)

def output (z : t.Source n b) := mark u z.1 (paint (t.peaks n z.1) z.2)
def internal (z : t.Source n b) := mark u z.1 (paint (t.inside n z.1) z.2)
def pin (i : ℕ) (z : t.Base n b) : t.Source n b := (stitch i z.1,z.2)

def splitAt (i : ℕ) (z : t.Base n b) : Sides A b :=
  CommonStates.Process.cut 0 (t.internal n u (t.pin n i z))

theorem output_m : Measurable (t.output (b := b) n u) :=
  mark_m u measurable_fst
    (variable_m (W := fun z : t.Source n b => t.peaks n z.1)
      (fun z => t.separated n z.1) (fun p => measurable_fst (t.peaks_m n p)) measurable_snd)

theorem internal_m : Measurable (t.internal (b := b) n u) :=
  mark_m u measurable_fst
    (variable_m (W := fun z : t.Source n b => t.inside n z.1)
      (fun z => t.inside_sep n z.1) (fun p => measurable_fst (t.inside_known n p)) measurable_snd)

theorem pin_m (i : ℕ) : Measurable (t.pin (b := b) n i) :=
  ((stitch_m i).comp measurable_fst).prodMk measurable_snd

theorem split_m (i : ℕ) : Measurable (t.splitAt (b := b) n u i) :=
  (CommonStates.Process.m_cut 0).comp ((t.internal_m n u).comp (t.pin_m n i))

omit [MeasurableSpace A] in
theorem local_symbol {L : Bool} {x y : t.Source n b}
    (h : agree L x.1 y.1) (e : matchNoise L x.2 y.2)
    {k : ℤ} (hk : onSide L k) : t.internal n u x k = t.internal n u y k := by
  exact Prod.ext (congrArg₂ u (h k hk).1 (h k hk).2)
    (Prod.ext (e k hk).1 (local_digit h e hk))

end Tree

end CutOverlaps.History.Tail
end

/-! Splice independent copies of both tracks and their packet arrays. The resulting noise has the original full law on both sides at once. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction
namespace Refresh
variable {T : Type*} [MeasurableSpace S] [MeasurableSpace T]

def regroup (u : (X × Y) × (S × T)) := ((u.1.1,u.2.1),u.1.2,u.2.2)

theorem regrouping (μ : Measure X) (ν : Measure Y) (ρ : Measure S) (τ : Measure T)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving regroup ((μ.prod ν).prod (ρ.prod τ)) ((μ.prod ρ).prod (ν.prod τ)) := by
  have mid : MeasurePreserving (fun z : Y × S × T => (z.2.1,z.1,z.2.2))
      (ν.prod (ρ.prod τ)) (ρ.prod (ν.prod τ)) :=
    (measurePreserving_prodAssoc ρ ν τ).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id τ)).comp
        ((measurePreserving_prodAssoc ν ρ τ).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc μ ρ (ν.prod τ)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod mid).comp (measurePreserving_prodAssoc μ ν (ρ.prod τ)))

def tandem (f : X × X → X) (g : Y × Y → Y) :=
  Prod.map f g ∘ (regroup (X := X) (Y := Y) (S := X) (T := Y))

theorem together {f : X × X → X} {g : Y × Y → Y}
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (a : MeasurePreserving f (μ.prod μ) μ) (c : MeasurePreserving g (ν.prod ν) ν) :
    MeasurePreserving (tandem f g) ((μ.prod ν).prod (μ.prod ν)) (μ.prod ν) :=
  (a.prod c).comp (regrouping μ ν μ ν)

theorem splice_iid (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (splice 0) ((Line.independent μ).prod (Line.independent μ))
      (Line.independent μ) :=
  ⟨measurable_splice _,Line.independent_splice _ _⟩

end Refresh

namespace Ink
variable {r : ℕ → ℕ} {b : ℕ}

def divide : Noise r b × Noise r b → Noise r b :=
  Refresh.tandem (Refresh.tandem (splice 0) (splice 0)) (splice 0)

attribute [local instance] Digit.flat_prob

theorem splice_law [NeZero b] :
    MeasurePreserving divide ((law r b).prod (law r b)) (law r b) :=
  Refresh.together (Refresh.together (Refresh.splice_iid (Digit.flat b))
    (Refresh.splice_iid (Digit.flat b))) (Refresh.splice_iid (seed r b))

theorem divide_left (z w : Noise r b) : matchNoise true (divide (z,w)) z := by
  intro k hk
  have h : k < 0 := hk
  simp only [divide,Refresh.tandem,Function.comp_apply,Refresh.regroup,Prod.map_fst,
    Prod.map_snd,splice,if_pos h,and_self]

theorem divide_right (z w : Noise r b) : matchNoise false (divide (z,w)) w := by
  intro k hk
  have h : ¬ k < 0 := not_lt.mpr hk
  simp only [divide,Refresh.tandem,Function.comp_apply,Refresh.regroup,Prod.map_fst,
    Prod.map_snd,splice,if_neg h,and_self]

end Ink

end CutOverlaps.History.Tail
end

/-! Sewing two rays at the shared state. Each visible half of the reference sample is a function of only the ray and noise from the matching side. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction
namespace Tree
variable {A : Type*} {b : ℕ} (t : Tree) (n : ℕ) (u : ℕ → ℕ → A) (i : ℕ)

def meet (z : t.Piece n b × t.Piece n b) : t.Base n b :=
  ((z.1.1,z.2.1),divide (z.1.2,z.2.2))

def halfL (z : t.Piece n b) := (t.splitAt n u i ((z.1,z.1),z.2)).1
def halfR (z : t.Piece n b) := (t.splitAt n u i ((z.1,z.1),z.2)).2

theorem stitch_left (v w z : Stream ℕ) : agree true (stitch i (v,w)) (stitch i (v,z)) := by
  intro k hk
  have h : k < 0 := hk
  have e (j : ℤ) (hj : j ≤ 0) : stitch i (v,w) j = stitch i (v,z) j := by
    rcases hj.eq_or_lt with rfl | lt
    · rfl
    simp only [stitch,sew,if_pos lt]
  exact ⟨e _ h.le,e _ (by omega)⟩

theorem stitch_right (v w z : Stream ℕ) : agree false (stitch i (v,w)) (stitch i (z,w)) := by
  intro k hk
  have h : 0 ≤ k := hk
  simp only [stitch,sew,if_neg h.not_gt,if_neg (show ¬ k+1 < 0 by omega),and_self]

theorem split_left {x y : t.Base n b} (same : x.1.1 = y.1.1)
    (locality : matchNoise true x.2 y.2) :
    (t.splitAt n u i x).1 = (t.splitAt n u i y).1 := by
  have h : agree true (t.pin n i x).1 (t.pin n i y).1 := by
    change agree true (stitch i (x.1.1,x.1.2)) (stitch i (y.1.1,y.1.2))
    rw [same]
    exact stitch_left _ _ _ _
  funext k
  exact t.local_symbol n u h locality (k := -(k:ℤ)-1) (by change -(k:ℤ)-1 < 0; omega)

theorem split_right {x y : t.Base n b} (same : x.1.2 = y.1.2)
    (locality : matchNoise false x.2 y.2) :
    (t.splitAt n u i x).2 = (t.splitAt n u i y).2 := by
  have h : agree false (t.pin n i x).1 (t.pin n i y).1 := by
    change agree false (stitch i (x.1.1,x.1.2)) (stitch i (y.1.1,y.1.2))
    rw [same]
    exact stitch_right _ _ _ _
  funext k
  change Junction.future _ k = Junction.future _ k
  rw [future_at,future_at]
  exact t.local_symbol n u h locality (show (0:ℤ) ≤ k by omega)

theorem split_meet (z : t.Piece n b × t.Piece n b) :
    t.splitAt n u i (t.meet n z) = (t.halfL n u i z.1,t.halfR n u i z.2) := by
  refine Prod.ext ?_ ?_
  · exact t.split_left n u i (x := t.meet n z) (y := ((z.1.1,z.1.1),z.1.2))
      rfl (divide_left _ _)
  exact t.split_right n u i (x := t.meet n z) (y := ((z.2.1,z.2.1),z.2.2))
    rfl (divide_right _ _)

variable [MeasurableSpace A]

theorem halfL_m : Measurable (t.halfL (b := b) n u i) :=
  measurable_fst.comp ((t.split_m n u i).comp
    ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd))

theorem halfR_m : Measurable (t.halfR (b := b) n u i) :=
  measurable_snd.comp ((t.split_m n u i).comp
    ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd))

end Tree

end CutOverlaps.History.Tail
end

/-! The split observation under independent state rays and independent noise has exactly the product of the two prescribed reference marginals. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ)
variable [NeZero b] {A : Type*} [MeasurableSpace A] (u : ℕ → ℕ → A) (i : ℕ)

def supply : Measure (t.Base n b) := (w.chain.both i).prod (Ink.law (t.radius n) b)

def channel : Measure (t.Piece n b) := (w.chain.ray i).prod (Ink.law (t.radius n) b)

instance supply_prob : IsProbabilityMeasure (w.supply i) := by unfold supply; infer_instance
instance channel_prob : IsProbabilityMeasure (w.channel i) := by unfold channel; infer_instance

def sideL := (w.channel i).map (t.halfL n u i)
def sideR := (w.channel i).map (t.halfR n u i)
def ref := (w.sideL u i).prod (w.sideR u i)

instance sideL_prob : IsProbabilityMeasure (w.sideL u i) :=
  Measure.isProbabilityMeasure_map (t.halfL_m n u i).aemeasurable

instance sideR_prob : IsProbabilityMeasure (w.sideR u i) :=
  Measure.isProbabilityMeasure_map (t.halfR_m n u i).aemeasurable

instance ref_prob : IsProbabilityMeasure (w.ref u i) := by unfold ref; infer_instance

theorem meet_law :
    MeasurePreserving (t.meet n) ((w.channel i).prod (w.channel i)) (w.supply i) :=
  ((MeasurePreserving.id (w.chain.both i)).prod splice_law).comp
    (Refresh.regrouping (w.chain.ray i) (Ink.law (t.radius n) b)
      (w.chain.ray i) (Ink.law (t.radius n) b))

theorem reference :
    MeasurePreserving (t.splitAt n u i) (w.supply i) (w.ref u i) := by
  refine ⟨t.split_m n u i,?_⟩
  rw [←(w.meet_law i).map_eq,Measure.map_map (t.split_m n u i) (w.meet_law i).measurable,
    ref,sideL,sideR,Measure.map_prod_map _ _ (t.halfL_m n u i) (t.halfR_m n u i)]
  exact congrArg (fun f => ((w.channel i).prod (w.channel i)).map f)
    (funext fun z => t.split_meet n u i z)

theorem source :
    MeasurePreserving (t.pin n i) (w.supply i) ((w.chain.pinned i).prod (Ink.law (t.radius n) b)) :=
  (show MeasurePreserving (stitch i) (w.chain.both i) (w.chain.pinned i)
    from ⟨stitch_m _,rfl⟩).prod (MeasurePreserving.id _)

end Weights

end CutOverlaps.History.Tail
end

/-! Decode from visible symbols only. The recovered state path reconstructs the entire cut likelihood on every legal hidden path. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} {A G : Type*} [Group G]

structure Encoding (t : Tree) (A G : Type*) [Group G] where
  state : ℕ → G
  injective : Function.Injective state
  label : ℕ → ℕ → A
  step : A → G
  legal : ∀ i j, t.edge i j → step (label i j) = state i * (state j)⁻¹
  realize : ∀ i a, ∃ j, t.edge i j ∧ label i j = a

namespace Encoding
variable (d : Encoding t A G)

def decoder (b : ℕ) : Decoder (SymbolPair A b) ℕ G where
  state := d.state
  injective := d.injective
  step a := d.step a.1
  report _ := d.state 0

def rays (i : ℕ) (z : Sides A b) : Rays :=
  ((d.decoder b).recoverLeft i z.1,(d.decoder b).recoverRight i z.2)

def hidden (i : ℕ) (z : Sides A b) := stitch i (d.rays i z)

theorem increments {x : Path ℕ} (ok : ∀ k, t.edge (x k) (x (k+1))) (z : Tracks b) :
    (d.decoder b).increments x (mark d.label x z) := fun k => d.legal _ _ (ok k)

theorem reconstruct {i : ℕ} (z : t.Base n b) (ok : ∀ k,
    t.edge (stitch i z.1 k) (stitch i z.1 (k+1))) :
    d.rays i (t.splitAt n d.label i z) = z.1 := by
  have h := (d.decoder b).rays (d.increments ok (paint (t.inside n (stitch i z.1)) z.2))
  exact Prod.ext h.1 h.2

theorem split_tracks (i : ℕ) (z : t.Base n b) :
    tracks (sew (t.splitAt n d.label i z)) = paint (t.inside n (stitch i z.1)) z.2 := by
  rw [splitAt,sew_cut]
  rfl

variable [NeZero b]

def kernel (n i : ℕ) (z : Sides A b) := t.likelihood n (d.hidden i z) (tracks (sew z))

theorem kernel_at {i : ℕ} (z : t.Base n b)
    (ok : ∀ k, t.edge (stitch i z.1 k) (stitch i z.1 (k+1))) :
    d.kernel n i (t.splitAt n d.label i z) =
      t.likelihood n (stitch i z.1) (paint (t.inside n (stitch i z.1)) z.2) := by
  rw [kernel,hidden,d.reconstruct z ok,d.split_tracks]

variable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem rays_m (i : ℕ) : Measurable (d.rays (b := b) i) :=
  (((d.decoder b).recoverLeft_m i).comp measurable_fst).prodMk
    (((d.decoder b).recoverRight_m i).comp measurable_snd)

theorem hidden_m (i : ℕ) : Measurable (d.hidden (b := b) i) :=
  (stitch_m i).comp (d.rays_m i)

theorem kernel_m (n i : ℕ) : Measurable (d.kernel (b := b) n i) :=
  t.likelihood_m n (d.hidden_m i) (tracks_m.comp sew_m)

end Encoding

end CutOverlaps.History.Tail
end

/-! A visible tile is a genuine conditional law. Its likelihood against the product of its reference sides follows by integrating the finite restoration identity over the two Markov rays. -/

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

theorem integration {f : Sides A b → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ z, f (CommonStates.Process.cut 0 (t.output n d.label (t.pin n i z))) ∂w.supply i =
      ∫⁻ a, d.kernel n i a * f a ∂w.ref d.label i := by
  have m := (d.kernel_m n i).mul mf
  rw [←(w.reference d.label i).lintegral_comp m]
  have h := mf.comp ((CommonStates.Process.m_cut 0).comp
    ((t.output_m n d.label).comp (t.pin_m (b := b) n i)))
  have hh := m.comp (t.split_m n d.label i)
  simp only [Function.comp_def] at h hh
  rw [supply,lintegral_prod _ h.aemeasurable,lintegral_prod _ hh.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [w.pinned_edges i] with z hz
  have fixed : Measurable (fun y : Tracks b =>
      f (CommonStates.Process.cut 0 (mark d.label (stitch i z) y))) :=
    mf.comp ((CommonStates.Process.m_cut 0).comp
      (mark_m d.label measurable_const measurable_id))
  have eq (v : t.Field n b) := d.kernel_at (n := n) (i := i) (z,v) hz
  simp only [eq]
  exact t.cut_test n (stitch i z) fixed

def piece : Tile (Stream (SymbolPair A b)) (Stream (SymbolPair A b)) where
  left := w.sideL d.label i
  right := w.sideR d.label i
  K := d.kernel n i
  known := d.kernel_m n i
  unit := by
    have e := w.integration d i (f := fun _ => 1) measurable_const
    simp only [lintegral_const,measure_univ,mul_one] at e
    exact e.symm
  low := Eventually.of_forall fun a => t.lower_cut n (d.hidden i a) (tracks (sew a))

theorem reference_piece :
    MeasurePreserving (t.splitAt n d.label i) (w.supply i) (w.piece d i).base :=
  w.reference d.label i

theorem joint_piece :
    MeasurePreserving (fun z => CommonStates.Process.cut 0 (t.output n d.label (t.pin n i z)))
      (w.supply i) (w.piece d i).joint := by
  have m := (CommonStates.Process.m_cut 0).comp
    ((t.output_m n d.label).comp (t.pin_m (b := b) n i))
  simp only [Function.comp_def] at m
  refine ⟨m,Measure.ext_of_lintegral _ fun f mf => ?_⟩
  rw [lintegral_map mf m,Tile.joint,
    lintegral_withDensity_eq_lintegral_mul _ (w.piece d i).known mf]
  exact w.integration d i mf

theorem path_piece :
    MeasurePreserving (t.output n d.label) ((w.chain.pinned i).prod (Ink.law (t.radius n) b))
      ((w.piece d i).joint.map sew) := by
  refine ⟨t.output_m n d.label,?_⟩
  rw [←(w.source i).map_eq,Measure.map_map (t.output_m n d.label) (t.pin_m n i),
    ←(w.joint_piece d i).map_eq,Measure.map_map sew_m (w.joint_piece d i).measurable]
  exact congrArg (fun f => (w.supply i).map f) (funext fun z => (sew_cut _).symm)

end Weights

end CutOverlaps.History.Tail
end

/-! The two one-sided visible reports agree almost surely on each component and recover the state index. This constructs the actual countable cut mixture. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem pushed {μ : Measure X} {ν : Measure Y} {g : X → Y}
    (h : MeasurePreserving g μ ν) {P : Y → Prop} (m : MeasurableSet {y | P y})
    (e : ∀ᵐ x ∂μ, P (g x)) : ∀ᵐ y ∂ν, P y := by
  rw [←h.map_eq,ae_map_iff h.measurable.aemeasurable m]
  exact e

open MobiusOverlaps.Cuts Ink Junction Tree
attribute [local instance] Digit.flat_prob
namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ) [NeZero b]
variable {A G : Type*} [Group G] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [Nonempty A] (d : Encoding t A G) (i : ℕ)

theorem supply_edges :
    ∀ᵐ z ∂w.supply i, ∀ k, t.edge (stitch i z.1 k) (stitch i z.1 (k+1)) := by
  rw [supply]
  exact Measure.quasiMeasurePreserving_fst.ae (w.pinned_edges i)

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem rays_ref :
    ∀ᵐ z ∂w.supply i, d.rays i (t.splitAt n d.label i z) = z.1 :=
  (w.supply_edges i).mono fun z h => d.reconstruct z h

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem read_ref :
    ∀ᵐ z ∂w.supply i, (d.decoder b).left (t.splitAt n d.label i z).1 = i ∧
      (d.decoder b).right (t.splitAt n d.label i z).2 = i := by
  have a := w.read_pinned (d.decoder b) (fun _ => rfl) i
  have c : ∀ᵐ z ∂w.supply i, ∀ y, (d.decoder b).increments (stitch i z.1) y →
      (d.decoder b).left (Junction.past y) = i ∧ (d.decoder b).right (Junction.future y) = i := by
    rw [supply]
    exact Measure.quasiMeasurePreserving_fst.ae a
  filter_upwards [c,w.supply_edges i] with z hz ok
  exact hz _ (d.increments ok (paint (t.inside n (stitch i z.1)) z.2))

theorem readL : ∀ᵐ x ∂(w.piece d i).left, (d.decoder b).left x = i := by
  have h : MeasurePreserving Prod.fst (w.piece d i).base (w.piece d i).left :=
    measurePreserving_fst
  exact pushed (h.comp (w.reference_piece d i))
    (measurableSet_eq_fun (d.decoder b).left_m measurable_const)
    ((w.read_ref d i).mono fun _ hx => hx.1)

theorem readR : ∀ᵐ y ∂(w.piece d i).right, (d.decoder b).right y = i := by
  have h : MeasurePreserving Prod.snd (w.piece d i).base (w.piece d i).right :=
    measurePreserving_snd
  exact pushed (h.comp (w.reference_piece d i))
    (measurableSet_eq_fun (d.decoder b).right_m measurable_const)
    ((w.read_ref d i).mono fun _ hx => hx.2)

def mixture : Mixture (Stream (SymbolPair A b)) (Stream (SymbolPair A b)) ℕ where
  tile := w.piece d
  π := w.π
  positive := w.chain.pos
  total := w.choice.normalized_enn w.tiny
  L := (d.decoder b).left
  R := (d.decoder b).right
  mL := (d.decoder b).left_m
  mR := (d.decoder b).right_m
  left := w.readL d
  right := w.readR d

end Weights

end CutOverlaps.History.Tail
end

/-! A projected likelihood is one on a specified event when weighting preserves every test supported on that event. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem conditional_one {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    {π : Y → X} (a : MeasurePreserving π ν μ) {r : X → ℝ≥0∞} (mr : Measurable r)
    {k : Y → ℝ≥0∞} (mk : Measurable k) (h : (ν.withDensity k).map π = μ.withDensity r)
    {U : Set X} (mU : MeasurableSet U)
    (test : ∀ f : X → ℝ≥0∞, Measurable f → (∀ x ∉ U, f x = 0) →
      ∫⁻ y, k y * f (π y) ∂ν = ∫⁻ y, f (π y) ∂ν) :
    ∀ᵐ y ∂ν, π y ∈ U → r (π y) = 1 := by
  have eq : (μ.withDensity r).restrict U = μ.restrict U := by
    refine Measure.ext_of_lintegral _ (fun f mf => ?_)
    have mi := mf.indicator mU
    rw [←lintegral_indicator mU,←lintegral_indicator mU,←h,lintegral_map mi a.measurable,
      lintegral_withDensity_eq_lintegral_mul _ mk (show Measurable
        (fun y => U.indicator f (π y)) from mi.comp a.measurable),←a.lintegral_comp mi]
    exact test _ mi (fun _ hx => indicator_of_notMem hx _)
  have he : r =ᵐ[μ.restrict U] 1 := by
    rw [←withDensity_eq_iff_of_sigmaFinite mr.aemeasurable measurable_one.aemeasurable,
      withDensity_one,←restrict_withDensity mU]
    exact eq
  exact a.quasiMeasurePreserving.ae ((ae_restrict_iff' mU).mp he)

end CutOverlaps.History.Tail
end
