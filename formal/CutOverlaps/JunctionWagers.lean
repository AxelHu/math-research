import CutOverlaps.JunctionRewards

/-! Choosing one block length and one cap for a whole family of
admissible directions. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

/-- A lower bound shared by all directions after observing the same past. -/
def MeanFloor (S : Similarities A E) (p : Law A) (K : Set (Submodule ℝ E)) (ξ : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ g : Stream A → ℝ, Measurable g ∧ Integrable g p.pasts ∧
    ξ * S.precision p m ≤ (∫ z, g z ∂p.pasts) ∧
      ∀ᵐ z ∂p.pasts, ∀ V ∈ K, g z ≤ S.pastLabel p V m z

structure BlockPrice (S : Similarities A E) (p : Law A) (K : Set (Submodule ℝ E))
    (a C : ℝ) where
  m : ℕ
  long : 0 < m
  cap : ℝ
  pos : 0 ≤ cap
  g : Stream A → ℝ
  meas : Measurable g
  bound : ∀ z, g z ∈ Icc 0 cap
  mean : a * S.precision p m + C + 2 < ∫ z, g z ∂p.pasts
  lower : ∀ᵐ z ∂p.pasts, ∀ V ∈ K, g z ≤ ∫ x, S.reward (p.fresh z) V m cap x ∂p.fresh z

end Similarities

namespace IntegrableWords
open Similarities
variable {a ξ : ℝ} {K : Set (Submodule ℝ E)}
variable (d : IntegrableWords p S)
include d

theorem invariant_mean (v : S.stable p V) (l : ξ < S.D p V) :
    S.MeanFloor p {V} ξ := by
  have b := mul_lt_mul_of_pos_left l d.positive_chi
  filter_upwards [(d.pastLabel_mean v).eventually_const_lt b,eventually_gt_atTop (0:ℕ)]
    with m hm pm
  refine ⟨S.pastLabel p V m,S.pastLabel_m _ _ _,d.pastLabel_int _ _,?_,
    ae_of_all _ fun _ _ e => le_of_eq (by rw [show _ = V from e])⟩
  have t := (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr pm)).mp hm
  unfold precision
  linarith only [t]

omit [Nonempty A] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem choose_size (l : a < ξ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, a * S.precision p m + C + 3 + S.scaleCost p m <
      ξ * S.precision p m := by
  have g := mul_pos (sub_pos.mpr l) d.positive_chi
  have h := ((tendsto_const_nhds (x := C+3)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add d.scalar_limit
  rw [zero_add] at h
  filter_upwards [h.eventually_lt_const g,eventually_gt_atTop (0:ℕ)] with m e pm
  rw [←add_div,div_lt_iff₀ (by exact_mod_cast pm : (0:ℝ) < m)] at e
  unfold precision
  linarith only [e]

theorem block_price (l : a < ξ) (C : ℝ) (k : K.Nonempty) (h : S.MeanFloor p K ξ) :
    Nonempty (S.BlockPrice p K a C) := by
  obtain ⟨m,⟨u,mu,iu,lu,vu⟩,s,pm⟩ := (h.and ((d.choose_size l C).and
    (eventually_gt_atTop (0:ℕ)))).exists
  obtain ⟨B,b⟩ := ((d.clip_loss m).eventually_lt_const one_pos).exists
  let y := fun z => u z - S.pastRatio p m z - S.clipping p m B z
  let g := fun z => max 0 (min (B:ℝ) (y z))
  have pb : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  have my : Measurable y := (mu.sub (S.pastRatio_m p m)).sub
    ((S.dropped_move p m B).stronglyMeasurable.integral_kernel (κ := p.fresh)).measurable
  have mg : Measurable g := measurable_const.max (measurable_const.min my)
  have r (z : Stream A) : g z ∈ Icc (0:ℝ) B :=
    ⟨le_max_left _ _,max_le pb (min_le_left _ _)⟩
  have t : ∀ᵐ z ∂p.pasts, ∀ V ∈ K, y z ≤ ∫ x, S.reward (p.fresh z) V m B x ∂p.fresh z := by
    filter_upwards [vu,d.lower_mean m pb] with z uz rz
    intro V hv
    exact (sub_le_sub (sub_le_sub (uz V hv) le_rfl) le_rfl).trans (rz V)
  refine ⟨⟨m,pm,B,pb,g,mg,r,?_,?_⟩⟩
  · obtain ⟨V,hV⟩ := k
    have iy := (iu.sub (d.pastRatio_int m)).sub (d.clip_int m B)
    have ig := (integrable_const (μ := p.pasts) (B:ℝ)).mono_nonneg
      mg.aestronglyMeasurable (ae_of_all _ fun z => (r z).1) (ae_of_all _ fun z => (r z).2)
    have z : ∀ᵐ z ∂p.pasts, y z ≤ g z := by
      filter_upwards [t] with z tz
      apply le_max_of_le_right
      refine le_min ((tz _ hV).trans ?_) le_rfl
      apply (integral_mono (reward_int pb) (integrable_const (B:ℝ))
        (fun x => (reward_range pb x).2)).trans
      simp
    refine lt_of_lt_of_le ?_ (integral_mono_ae iy ig z)
    rw [integral_sub' (iu.sub (d.pastRatio_int m)) (d.clip_int m B),
      integral_sub' iu (d.pastRatio_int m)]
    linarith only [b,lu,s,d.pastRatio_mean m]
  filter_upwards [t] with z tz
  intro V hV
  exact max_le (integral_nonneg (fun x => (reward_range pb x).1))
    ((min_le_right _ _).trans (tz V hV))

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Pulling a target back through a prefix. An angular error at
block start is harmless whenever the block ratio exceeds that error. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

namespace Similarities
open Mesh Report

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u : List A}

/-- A direction usable for the reward after a specified prefix. -/
def Fits (S : Similarities A E) (u : List A) (J V : Submodule ℝ E) (ε : ℝ) : Prop :=
  ∀ x y, Trip.factor S.ρ u * dist (proj V x) (proj V y) ≤
    dist (proj J (points S.f u x)) (proj J (points S.f u y)) +
      ε * (Trip.factor S.ρ u * dist x y)

def Allows (S : Similarities A E) (K : Set (Submodule ℝ E)) (J : Submodule ℝ E)
    (ε : ℝ) : Prop := ∀ u : List A, ∃ V ∈ K, S.Fits u J V ε

theorem fits_near (v : S.stable p V) (near : ‖proj V - proj J‖ ≤ ε) :
    S.Allows {V} J ε := by
  refine fun w => ⟨V,rfl,fun x y => ?_⟩
  rw [←step_word v.2,←S.multiply]
  generalize points S.f w x = a, points S.f w y = b
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,←map_sub,←map_sub]
  have h := ((proj V - proj J).le_opNorm (a-b)).trans
    (mul_le_mul_of_nonneg_right near (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,←dist_eq_norm] at h
  rw [←dist_zero_right,←dist_zero_right (proj J _),add_comm]
  exact (dist_triangle _ _ _).trans (add_le_add h le_rfl)

omit [FiniteDimensional ℝ E] in
theorem factor_append (S : Similarities A E) (u w : List A) :
    Trip.factor S.ρ (u ++ w) = Trip.factor S.ρ u * Trip.factor S.ρ w := by
  simp [Trip.factor]

omit [FiniteDimensional ℝ E] in
theorem factor_mono (S : Similarities A E) (x : Path A) (l : i ≤ n) :
    Trip.factor S.ρ (chunk n x) ≤ Trip.factor S.ρ (chunk i x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [chunk_add,S.factor_append]
  apply mul_le_of_le_one_right (Trip.factor_pos S.pos _).le
  cases k with
  | zero => simp [Trip.factor,chunk]
  | succ k => exact (Trip.factor_small S.pos S.small _ (by simp)).le

theorem tails_close (h : ∀ x, ‖S.Y x‖ ≤ R) (pc : 0 ≤ C)
    (fit : S.Fits (chunk i x) J V (Real.exp (-B)))
    (same : chunk i x = chunk i y) (short : S.activeWord B (chunk m (shift i x)))
    (early : Real.exp (-t) ≤ Trip.factor S.ρ (chunk (i+m) x))
    (e : dist (S.project J x) (S.project J y) ≤ 2*C*Real.exp (-t)) :
    dist (S.project V (shift i x)) (S.project V (shift i y)) ≤
      Trip.factor S.ρ (chunk m (shift i x)) * (2*C + 2*R) := by
  rw [chunk_add,S.factor_append] at early
  have a := fit (S.Y (shift i x)) (S.Y (shift i y))
  rw [←S.code.iterate x i,same,←S.code.iterate y i,←same] at a
  have u := mul_le_mul_of_nonneg_left early (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) pc)
  have d := (dist_le_norm_add_norm (S.Y (shift i x)) (S.Y (shift i y))).trans
    (add_le_add (h _) (h _))
  have r := (Trip.factor_pos S.pos (chunk i x))
  have b := mul_le_mul (show Real.exp (-B) ≤ _ from short)
    (mul_le_mul_of_nonneg_left d r.le) (mul_nonneg r.le dist_nonneg)
    (Trip.factor_pos S.pos _).le
  apply (mul_le_mul_iff_right₀ r).mp
  exact a.trans ((add_le_add (e.trans u) b).trans_eq (by ring))

end Similarities

end CutOverlaps.History.Junction
end

/-! A conditional list is made by choosing one witness for each
prefix and exact ratio. No measurability selection on a Grassmannian
or on the space of centers is required. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u q : List A} {a : E}

def Seen (S : Similarities A E) (J : Submodule ℝ E) (i m : ℕ)
    (C t : ℝ) (a : E) (u q : List A) (x : Path A) : Prop :=
  chunk i x = u ∧ S.scaleLabel m (shift i x) = q ∧
    Real.exp (-t) ≤ Trip.factor S.ρ (chunk (i+m) x) ∧
      dist (S.project J x) a ≤ C * Real.exp (-t)

omit [Nonempty A] [BorelSpace E] in
theorem Seen.close (h : ∀ x, ‖S.Y x‖ ≤ R) (pc : 0 ≤ C)
    (fit : S.Fits u J V (Real.exp (-B))) (hx : S.Seen J i m C t a u q x)
    (hy : S.Seen J i m C t a u q y) (active : S.activeWord B (chunk m (shift i x))) :
    dist (S.mark V m (shift i x)) (S.mark V m (shift i y)) ≤ 2*C + 4*R := by
  have e := (dist_triangle_right (S.project J x) (S.project J y) a).trans
    (add_le_add hx.2.2.2 hy.2.2.2)
  have b := tails_close h pc (show S.Fits (chunk i x) J V _ from hx.1.symm ▸ fit)
    (hx.1.trans hy.1.symm) active hx.2.2.1 (e.trans_eq (by ring))
  have r := (S.scalar_iff (chunk m (shift i x)) (chunk m (shift i y))).mp
    (hx.2.1.trans hy.2.1.symm)
  have d := offset_error h V m (shift i x)
  have f := offset_error h V m (shift i y)
  rw [←r] at f
  have c := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add
    ((dist_comm _ _).le.trans d) b) f)
  rw [dist_smul₀,Real.norm_of_nonneg (Trip.factor_pos S.pos _).le] at c
  apply (mul_le_mul_iff_right₀ (Trip.factor_pos S.pos (chunk m (shift i x)))).mp
  exact c.trans_eq (by ring)

def menuAt (S : Similarities A E) (J V : Submodule ℝ E) (i m : ℕ)
    (C R t : ℝ) (a : E) (u q : List A) :=
  box (key 0 (S.mark V m (shift i (Classical.epsilon (S.Seen J i m C t a u q)))))
    (side E (2*C + 4*R) 0)

def listFee (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (C R : ℝ) := overhead E (2*C + 4*R) + Real.log 2

theorem listed (h : ∀ x, ‖S.Y x‖ ≤ R) (pc : 0 ≤ C)
    (fit : S.Fits u J V (Real.exp (-B))) (hx : S.Seen J i m C t a u q x)
    (active : S.activeWord B (chunk m (shift i x))) :
    S.signalGrid V m (shift i x) ∈ S.menuAt J V i m C R t a u q := by
  have e := Seen.close h pc fit hx (Classical.epsilon_spec ⟨x,hx⟩) active
  exact reaches (t := 0) (R := 2*C+4*R) (g := 0) (by simpa using e)

omit [BorelSpace E] in
theorem list_cost (pr : 0 ≤ R) (pc : 0 ≤ C) :
    Real.log (S.menuAt J V i m C R t a u q).card + Real.log 2 ≤ listFee E C R := by
  unfold menuAt listFee
  apply add_le_add_left
  simpa using (box_price (key 0 (S.mark V m (shift i
    (Classical.epsilon (S.Seen J i m C t a u q))))) (R := 2*C + 4*R) (g := 0)
      (by positivity) le_rfl)

end Similarities

end CutOverlaps.History.Junction
end

/-! Tests indexed by the already seen prefix and by the fresh past
are admissible even when parameters were fixed using that starting past. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

namespace Clock

variable {n k m i j : ℕ} {x y : Path A}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

abbrev Test (A : Type*) := ℕ → List A → Stream A → Path A → ℝ

def adapt (f : Test A) (i : ℕ) (x : Path A) := f i (chunk i x) (atCut i x) (shift i x)

variable {f : Test A} {z : Stream A}

theorem adapted (r : Regular p z)
    (mf : ∀ i u, Measurable (fun x => f i u (past x) x))
    (mr : ∀ i u v, Measurable (f i u v))
    (reads : ∀ i u v x y, chunk m x = chunk m y → f i u v x = f i u v y)
    (limit : ∀ i, ∀ᵐ x ∂p.fresh z, ∀ u, (∫⁻ y, weight (f i u (atCut i x) y)
      ∂p.fresh (atCut i x)) ≤ 1) : Fair p z m (adapt f) := by
  constructor
  · intro i
    exact Conditional.select_m (reading A i) fun u => (mf i u).comp (measurable_shift i)
  · intro i x y e
    have h := earlier (Nat.le_add_right i m) e
    rw [adapt,adapt,h,((equals i x y).mp h).2]
    exact reads _ _ _ _ _ (same le_rfl e)
  intro i
  filter_upwards [limit i,r.knows i] with x hx ex
  have b : ∀ᵐ y ∂(now p i).row x, weight (adapt f i y) =
      weight (f i (chunk i x) (atCut i x) (shift i y)) := by
    filter_upwards [ex] with y e
    rw [adapt,e,((equals _ _ _).mp e).2]
  rw [lintegral_congr_ae b,row,lintegral_map
    (show Measurable (fun y => weight (f i (chunk i x) (atCut i x) (shift i y))) from
      weight_m.comp ((mr _ _ _).comp (measurable_shift i))) (measurable_shift _)]
  simp only [ahead]
  exact hx _

end Clock

end CutOverlaps.History.Junction
end

/-! A fresh block pays its reward only on the predicted list.
The claim is exact on every early hit. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u q : List A} {a : E}

def accepts (S : Similarities A E) (J V : Submodule ℝ E) (i m : ℕ)
    (C R t : ℝ) (a : E) (u : List A) (x : Path A) :=
  S.signalGrid V m x ∈ S.menuAt J V i m C R t a u (S.scaleLabel m x)

def claim (S : Similarities A E) (ν : Measure (Path A)) (J V : Submodule ℝ E) (i m : ℕ)
    (C R B t : ℝ) (a : E) (u : List A) (x : Path A) :=
  if S.accepts J V i m C R t a u x then S.reward ν V m B x else 0

theorem accepts_m : MeasurableSet {x | S.accepts J V i m C R t a u x} :=
  (S.label V m).observe fun v => v.2 ∈ S.menuAt J V i m C R t a u v.1

theorem claim_same {ν : Measure (Path A)} (e : chunk m x = chunk m y) :
    S.claim ν J V i m C R B t a u x = S.claim ν J V i m C R B t a u y := by
  have f : S.signalGrid V m x = S.signalGrid V m y :=
    congrArg (fun w => key 0 (S.offset V w)) e
  have g : S.scaleLabel m x = S.scaleLabel m y := congrArg S.scalar e
  have z : S.accepts J V i m C R t a u x ↔ S.accepts J V i m C R t a u y := by
    unfold accepts
    rw [f,g]
  simp only [claim,reward_same e,z]

theorem claim_eq (h : ∀ x, ‖S.Y x‖ ≤ R) (pc : 0 ≤ C)
    (fit : S.Fits (chunk i x) J V (Real.exp (-B)))
    (early : Real.exp (-t) ≤ Trip.factor S.ρ (chunk (i+m) x))
    (near : dist (S.project J x) a ≤ C * Real.exp (-t)) (ν : Measure (Path A)) :
    S.claim ν J V i m C R B t a (chunk i x) (shift i x) =
    S.reward ν V m B (shift i x) := by
  by_cases b : S.activeWord B (chunk m (shift i x))
  · have e : S.Seen J i m C t a (chunk i x) (S.scaleLabel m (shift i x)) x :=
      ⟨rfl,rfl,early,near⟩
    exact if_pos (listed h pc fit e b)
  simp only [claim,reward,if_neg b,ite_self]

theorem claim_exp (ν : Measure (Path A)) [IsProbabilityMeasure ν] (pr : 0 ≤ R) (pc : 0 ≤ C) :
    (∫⁻ y, Clock.weight (S.claim ν J V i m C R B t a u y-listFee E C R) ∂ν) ≤ 1 := by
  apply Report.cancels (X := S.scaleLabel m) (Y := S.signalGrid V m)
    (B := S.menuAt J V i m C R t a u) (fun _ => box_live _ _) (fun _ => list_cost pr pc)
    (Measurable.ite accepts_m (reward_m _ _ _ _) measurable_const)
  filter_upwards with x
  split
  · next hx =>
      unfold reward
      split
      · apply or_iff_not_imp_left.mpr
        intro hh
        have l := lt_of_not_ge hh
        rw [max_eq_right (lt_max_iff.mp l |>.resolve_left (lt_irrefl _)).le]
        exact ⟨hx,min_le_right _ _⟩
      exact Or.inl le_rfl
  exact Or.inl le_rfl

end Similarities

end CutOverlaps.History.Junction
end

/-! Two fair tests at every cut. The first is independent of the
target, the second is paid for by menu cancellation. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u q : List A} {a : E}

namespace BlockPrice
open Clock

variable {K : Set (Submodule ℝ E)} {α : ℝ} {z : Stream A}
    (b : S.BlockPrice p K α (listFee E C R)) (L : List A → Submodule ℝ E)

def Ready (z : Stream A) : Prop :=
  Regular p z ∧ ∀ i, ∀ᵐ x ∂p.fresh z, ∀ V ∈ K,
    b.g (atCut i x) ≤ ∫ y, S.reward (p.fresh (atCut i x)) V b.m b.cap y ∂p.fresh (atCut i x)

theorem ready : ∀ᵐ z ∂p.pasts, b.Ready z :=
  (regular p).and (ongoing b.lower)

def centered : Test A := fun _ u v x =>
  slope b.cap * (b.g v - S.reward (p.fresh v) (L u) b.m b.cap x - 1)

def offered (J : Submodule ℝ E) (a : E) (t : ℝ) : Test A := fun i u v x =>
  S.claim (p.fresh v) J (L u) i b.m C R b.cap t a u x - listFee E C R

theorem fair_center (hz : b.Ready z) (hL : ∀ u, L u ∈ K) :
    Fair p z b.m (adapt (b.centered L)) := by
  apply adapted hz.1
  · intro i u
    exact (((b.meas.comp past_m).sub (S.reward_move p (L u) b.m b.cap)).sub_const _).const_mul _
  · intro i u v
    exact ((measurable_const.sub (reward_m (p.fresh v) (L u) b.m b.cap)).sub_const _).const_mul _
  · intro i u v x y e
    rw [centered,centered,reward_same e]
  intro i
  filter_upwards [hz.2 i] with x hx
  intro u
  exact Clock.center (reward_m _ _ _ _) (b.bound _) (fun _ => reward_range b.pos _)
    (hx _ (hL u))

theorem fair_offer (hz : b.Ready z) (pr : 0 ≤ R) (pc : 0 ≤ C) (J : Submodule ℝ E)
    (a : E) (t : ℝ) : Fair p z b.m (adapt (b.offered L J a t)) := by
  apply adapted hz.1
  · intro i u
    exact (Measurable.ite accepts_m (S.reward_move p (L u) b.m b.cap)
      measurable_const).sub_const _
  · intro i u v
    exact (Measurable.ite accepts_m (reward_m (p.fresh v) (L u) b.m b.cap)
      measurable_const).sub_const _
  · intro i u v x y e
    rw [offered,offered,claim_same e]
  exact fun _ => ae_of_all _ fun _ _ => claim_exp _ pr pc

end BlockPrice

end Similarities

end CutOverlaps.History.Junction
end

/-! The two deletions use exactly a deterministic number of starts
on the common event. Rejecting earlier crossings preserves observability. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u q : List A} {a : E}

def Before (S : Similarities A E) (t : ℝ) (G : Set (Path A)) : Prop :=
  MeasurableSet G ∧ ∀ x y n, Clock.atCut n x = Clock.atCut n y →
    Trip.factor S.ρ (chunk n x) ≤ Real.exp (-t) → (x ∈ G ↔ y ∈ G)

def early (S : Similarities A E) (t : ℝ) (n : ℕ) :=
  {x : Path A | Real.exp (-t) < Trip.factor S.ρ (chunk n x)}

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem before {G : Set (Path A)} (mG : MeasurableSet G)
    (known : ∀ x y, Clock.atCut n x = Clock.atCut n y → (x ∈ G ↔ y ∈ G)) :
    S.Before t (S.early t n ∩ G) := by
  refine ⟨(chunk_m n (fun w => Real.exp (-t) < Trip.factor S.ρ w)).inter mG,?_⟩
  intro x y i e l
  rcases le_total n i with h|h
  · have a := Clock.earlier h e
    simp only [mem_inter_iff,early,mem_setOf_eq,((Clock.equals _ _ _).mp a).2,known _ _ a]
  have f := ((Clock.equals _ _ _).mp e).2
  have a := not_lt_of_ge ((S.factor_mono x h).trans l)
  have b := not_lt_of_ge ((S.factor_mono y h).trans (f ▸ l))
  simp only [mem_inter_iff,early,mem_setOf_eq,a,b,false_and]

namespace BlockPrice
open Clock

variable {K : Set (Submodule ℝ E)} {α : ℝ} {z : Stream A}
    (b : S.BlockPrice p K α (listFee E C R)) (L : List A → Submodule ℝ E)

variable {k : ℕ}

def needed := α * S.precision p b.m + listFee E C R + 2

def income (i : ℕ) (x : Path A) := b.g (atCut i x)

def good (t : ℝ) (k : ℕ) : Set (Path A) :=
  S.early t (k*b.m+b.m) ∩ {x | (k:ℝ) * b.m * b.needed ≤ score (k*b.m) b.income x}

def bad (t : ℝ) (k : ℕ) : Set (Path A) :=
  S.early t (k*b.m+b.m) ∩ {x | b.m * (slope b.cap * k) ≤
    score (k*b.m) (adapt (b.centered L)) x}

theorem good_before (t : ℝ) (k : ℕ) : S.Before t (b.good t k) := by
  apply before (measurableSet_le measurable_const (Finset.measurable_sum _
    (fun i _ => b.meas.comp (Clock.measurable _))))
  intro x y e
  have a : score (k*b.m) b.income x = score (k*b.m) b.income y := by
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg b.g (earlier ((Finset.mem_range.mp hi).le.trans (Nat.le_add_right _ _)) e)
  exact iff_of_eq (congrArg (_ ≤ ·) a)

theorem bad_bound (hz : b.Ready z) (hL : ∀ u, L u ∈ K) (t : ℝ) (k : ℕ) :
    S.Before t (b.bad L t k) ∧ (p.fresh z).real (b.bad L t k) ≤
      b.m * Real.exp (-(slope b.cap * k)) := by
  have f := b.fair_center L hz hL
  refine ⟨before (measurableSet_le measurable_const (score_m f _)) ?_,
    (measureReal_mono inter_subset_right).trans (score_tail hz.1 f b.long k _)⟩
  intro x y e
  simp only [mem_setOf_eq,score_eq f e]

end BlockPrice

end Similarities

end CutOverlaps.History.Junction
end

/-! At a hit all retained block rewards can be claimed. Centering
and the mean budget leave a uniform margin over the requested exponent. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {J : Submodule ℝ E} {ε C B R t : ℝ} {i m n : ℕ} {x y : Path A} {u q : List A} {a : E}

namespace BlockPrice
open Clock

variable {K : Set (Submodule ℝ E)} {α : ℝ} {z : Stream A}
    (b : S.BlockPrice p K α (listFee E C R)) (L : List A → Submodule ℝ E)

variable {k : ℕ}

theorem book (h : ∀ x, ‖S.Y x‖ ≤ R) (pc : 0 ≤ C)
    (fit : ∀ u, S.Fits u J (L u) (Real.exp (-b.cap)))
    (e : x ∈ S.early t (k*b.m+b.m))
    (near : dist (S.project J x) a ≤ C * Real.exp (-t)) :
    score (k*b.m) (adapt (b.centered L)) x =
      slope b.cap * (score (k*b.m) b.income x - score (k*b.m) (adapt (b.offered L J a t)) x -
        (k:ℝ)*b.m*(listFee E C R + 1)) := by
  have q : (k:ℝ)*b.m*(listFee E C R + 1) =
      ∑ _i ∈ Finset.range (k*b.m), (listFee E C R + 1) := by simp [mul_add]
  unfold score
  rw [q,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have d := (show Real.exp (-t) < _ from e).le.trans
    (S.factor_mono x (Nat.add_le_add_right (Finset.mem_range.mp hi).le b.m))
  rw [adapt,adapt,centered,offered,income,claim_eq h pc (fit _) d near]
  ring

theorem hit (h : ∀ x, ‖S.Y x‖ ≤ R) (pc : 0 ≤ C)
    (fit : ∀ u, S.Fits u J (L u) (Real.exp (-b.cap)))
    (e : x ∈ b.good t k \ b.bad L t k)
    (near : dist (S.project J x) a ≤ C * Real.exp (-t)) :
    b.m * (k * (α * S.precision p b.m)) ≤ score (k*b.m) (adapt (b.offered L J a t)) x := by
  have xg : (k:ℝ) * b.m * b.needed ≤ score (k*b.m) b.income x := e.1.2
  have u : ¬ b.m * (slope b.cap * k) ≤ score (k*b.m) (adapt (b.centered L)) x :=
    fun a => e.2 ⟨e.1.1,a⟩
  rw [b.book L h pc fit e.1.1 near,mul_left_comm] at u
  have l := (mul_lt_mul_iff_right₀ (slope_pos b.pos)).mp (lt_of_not_ge u)
  unfold needed at xg
  linarith only [xg,l]

theorem test (h : ∀ x, ‖S.Y x‖ ≤ R) (pr : 0 ≤ R) (pc : 0 ≤ C)
    (hz : b.Ready z) (fit : ∀ u, S.Fits u J (L u) (Real.exp (-b.cap)))
    (t : ℝ) (k : ℕ) (a : E) :
    (p.fresh z).real ((b.good t k \ b.bad L t k) ∩
      {x | dist (S.project J x) a ≤ C * Real.exp (-t)}) ≤
      b.m * Real.exp (-(k * (α * S.precision p b.m))) :=
  (measureReal_mono (fun _ hx => b.hit L h pc fit hx.1 hx.2) (measure_ne_top _ _)).trans
    (score_tail hz.1 (b.fair_offer L hz pr pc J a t) b.long k _)

end BlockPrice

end Similarities

end CutOverlaps.History.Junction
end

/-! Budgeting a deterministic number of starts below the first
loss crossing, and absorbing the fixed number of residue classes. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

namespace Clock

variable {n k m i j : ℕ} {x y : Path A}

variable {q a c : ℝ}

def turns (q t : ℝ) : ℕ := ⌊t*q⌋₊

theorem turns_large (hq : 0 < q) : Tendsto (turns q) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_mul_const hq)

theorem turns_rate (hq : 0 < q) : Tendsto (fun t => (turns q t:ℝ)/t) atTop (𝓝 q) := by
  have l := (tendsto_nat_floor_div_atTop.comp (tendsto_id.atTop_mul_const hq)).mul_const q
  rw [one_mul] at l
  apply l.congr'
  filter_upwards with t
  change (turns q t:ℝ)/(t*q)*q = _
  rw [←div_div,div_mul_cancel₀ _ hq.ne']

theorem sessions (hq : 0 < q) (hm : 0 < m) :
    Tendsto (fun t => turns q t*m) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hm) (turns_large hq)

theorem full_time (hq : 0 < q) (m : ℕ) :
    Tendsto (fun t => ((turns q t*m+m:ℕ):ℝ)/t) atTop (𝓝 (q*m)) := by
  have e := ((turns_rate hq).mul_const (m:ℝ)).add
    ((tendsto_const_nhds (x := (m:ℝ))).div_atTop tendsto_id)
  rw [add_zero] at e
  exact e.congr (fun t => by push_cast; rw [add_div,div_mul_eq_mul_div,id_eq])

theorem absorb (hq : 0 < q) (hm : 0 < m) (e : c < q*a) :
    ∀ᶠ t : ℝ in atTop, m * Real.exp (-(turns q t * a)) ≤ Real.exp (-(c*t)) := by
  have l := ((turns_rate hq).mul_const a).sub
    ((tendsto_const_nhds (x := Real.log m)).div_atTop tendsto_id)
  rw [sub_zero] at l
  filter_upwards [l.eventually_const_lt e,eventually_gt_atTop (0:ℝ)] with t ht pt
  rw [div_mul_eq_mul_div,id_eq,←sub_div,lt_div_iff₀ pt] at ht
  have u : (0:ℝ) < m := by exact_mod_cast hm
  rw [←Real.exp_log u,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [ht])

theorem eventually_full {μ : Measure (Path A)} [IsProbabilityMeasure μ]
    {G : ℝ → Set (Path A)} (mG : ∀ t, MeasurableSet (G t))
    (hG : ∀ᵐ x ∂μ, ∀ᶠ t in atTop, x ∈ G t) :
    Tendsto (fun t => μ.real (G t)ᶜ) atTop (𝓝 0) := by
  let f := fun t => (G t)ᶜ.indicator (fun _ => (1:ℝ))
  have m (t : ℝ) : Measurable (f t) := measurable_const.indicator (mG t).compl
  have l : ∀ᵐ x ∂μ, Tendsto (fun t => f t x) atTop (𝓝 0) := by
    filter_upwards [hG] with x hx
    exact tendsto_nhds_of_eventually_eq (hx.mono fun _ he =>
      Set.indicator_of_notMem (notMem_compl_iff.mpr he) _)
  have t := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := f)
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ)) (Eventually.of_forall fun u =>
      (m u).aestronglyMeasurable) (Eventually.of_forall fun u => ae_of_all _ fun x =>
        by by_cases e : x ∈ G u <;> simp [f,e]) (integrable_const _) l
  rw [integral_zero] at t
  exact t.congr fun u => by simp [f,integral_indicator (mG u).compl]

end Clock

end CutOverlaps.History.Junction
end
