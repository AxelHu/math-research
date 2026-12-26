import CutOverlaps.JunctionExtraction
import CutOverlaps.JunctionTrials

/-! An event constant on all prefixes that reach a loss threshold has a measurable decision rule from the starting past and the word at the first crossing. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Delete

open Similarities Clock Flight
variable {A E : Type*} [MeasurableSpace A] {p : Law A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {x y : Path A} {G : Set (Path A)} {t u a : ℝ}
    {W J : Submodule ℝ E} {K : Set (Submodule ℝ E)} {C κ α c : ℝ}

def fill (w : List A) (z : Stream A) : Path A :=
  fun i => if i < 0 then z (-i-1).toNat else
    if h : i.toNat < w.length then w[i.toNat] else z 0

theorem fill_m (w : List A) : Measurable (fill w) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i < 0
  · simpa only [fill,if_pos h] using
      (measurable_pi_apply (-i-1).toNat : Measurable (fun z : Stream A => z (-i-1).toNat))
  by_cases k : i.toNat < w.length
  · simpa only [fill,if_neg h,dif_pos k] using
      (measurable_const : Measurable (fun _ : Stream A => w[i.toNat]))
  simpa only [fill,if_neg h,dif_neg k] using
    (measurable_pi_apply 0 : Measurable (fun z : Stream A => z 0))

omit [MeasurableSpace A] in
theorem fill_agree (n : ℕ) (x : Path A) :
    atCut n x = atCut n (fill (chunk n x) (past x)) := by
  apply (Clock.equals _ _ _).mpr
  constructor
  · funext i
    have b : -(i:ℤ)-1 < 0 := by omega
    change past x i = fill _ (past x) (-(i:ℤ)-1)
    rw [fill,if_pos b,show (-(-(i:ℤ)-1)-1).toNat = i by omega]
  unfold chunk
  apply congrArg List.ofFn
  funext i
  simp [fill,i.isLt]

def AtFirst (S : Similarities A E) (t : ℝ) (G : Set (Path A)) : Prop :=
  MeasurableSet G ∧ ∃ R : List A → Set (Stream A), (∀ w, MeasurableSet (R w)) ∧
    ∀ x : Path A, x ∈ G ↔ past x ∈ R (chunk (hit (front S) t x) x)

theorem first_read (h : Ladder (front S) a) (m : S.Before u G) (le : u ≤ t) :
    AtFirst S t G := by
  refine ⟨m.1,fun w => fill w ⁻¹' G,fun w => m.1.preimage (fill_m w),fun x => ?_⟩
  refine m.2 _ _ _ (fill_agree (hit (front S) t x) x) ?_
  rw [←exp_cost]
  exact Real.exp_le_exp.mpr (neg_le_neg (le.trans (h.reaches t x)))

end CutOverlaps.History.Junction.Delete
end

/-! The approximating directions are chosen from the actual kernel class. Taking the first successful index makes the choice measurable for arbitrary past-dependent directions. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Delete

open Similarities Clock Flight
variable {A E : Type*} [MeasurableSpace A] {p : Law A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
     {x y : Path A} {G : Set (Path A)} {t u a : ℝ}
    {W J : Submodule ℝ E} {K : Set (Submodule ℝ E)} {C κ α c : ℝ}

variable [FiniteDimensional ℝ E]

def Visible (J : Stream A → Submodule ℝ E) : Prop :=
  ∀ V : Submodule ℝ E, Measurable fun z => dist (proj (J z)) (proj V)

theorem visible_const (V : Submodule ℝ E) : Visible (fun _ : Stream A => V) :=
  fun _ => measurable_const

theorem visible_of_borel {f : Stream A → Submodule ℝ E}
    (m : @Measurable _ _ _ (borel (E →L[ℝ] E)) (fun z => proj (f z))) : Visible f := by
  letI := borel (E →L[ℝ] E)
  haveI : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  exact fun V => (continuous_id.dist (continuous_const (y:=proj V))).measurable.comp m

theorem dense (ne : K.Nonempty) :
    ∃ U : ℕ → Submodule ℝ E, (∀ i, U i ∈ K) ∧
      ∀ J ∈ K, ∀ ε : ℝ, 0 < ε → ∃ i, dist (proj J) (proj (U i)) < ε := by
  let R := proj '' K
  haveI : Nonempty R := (ne.image proj).to_subtype
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq R
  choose U hu eq using fun i => (show (r i).val ∈ proj '' K from (r i).property)
  refine ⟨U,hu,?_⟩
  intro J j ε pe
  obtain ⟨_,⟨i,rfl⟩,le⟩ := Metric.mem_closure_iff.mp (hr ⟨proj J,mem_image_of_mem _ j⟩) ε pe
  refine ⟨i,?_⟩
  rw [eq]
  exact le

variable (U : ℕ → Submodule ℝ E) (ε : ℝ)

def near (J : Submodule ℝ E) (i : ℕ) : Prop := dist (proj J) (proj (U i)) < ε

def test (J : Submodule ℝ E) (i : ℕ) : Prop :=
  near U ε J i ∨ ¬ ∃ n, near U ε J n

theorem total (J : Submodule ℝ E) : ∃ i, test U ε J i := by
  by_cases h : ∃ i, near U ε J i
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr h⟩

def pick (J : Submodule ℝ E) : ℕ := Nat.find (total U ε J)

theorem pick_close (h : ∃ i, dist (proj J) (proj (U i)) < ε) :
    dist (proj J) (proj (U (pick U ε J))) < ε :=
  (Nat.find_spec (total U ε J)).resolve_right (not_not.mpr h)

theorem pick_m {f : Stream A → Submodule ℝ E} (m : Visible f) :
    Measurable fun z => pick U ε (f z) := by
  have h (i) : MeasurableSet {z | near U ε (f z) i} :=
    measurableSet_lt (m _) measurable_const
  refine measurable_find (fun z => total U ε (f z)) ?_
  intro i
  have b : MeasurableSet {z | ∃ n, near U ε (f z) n} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion h
  exact (h i).union b.compl

end CutOverlaps.History.Junction.Delete
end

/-! Switching among a countable family using the starting past preserves decision by the stopping cut. A bounded point changes by at most the projection error times the radius bound. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Delete

open Similarities Clock Flight
variable {A E : Type*} [MeasurableSpace A] {p : Law A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {x y : Path A} {G : Set (Path A)} {t u a : ℝ}
    {W J : Submodule ℝ E} {K : Set (Submodule ℝ E)} {C κ α c : ℝ}

theorem switch_before {F : ℕ → Set (Path A)} (r : ∀ i, S.Before t (F i))
    {I : Stream A → ℕ} (m : Measurable I) :
    S.Before t {x | x ∈ F (I (past x))} := by
  have eq : {x | x ∈ F (I (past x))} =
      ⋃ i, (I ∘ past) ⁻¹' {i} ∩ F i := by
    ext x
    simp
  constructor
  · rw [eq]
    exact MeasurableSet.iUnion fun i =>
      (((m.comp past_m) (measurableSet_singleton i)).inter (r i).1)
  intro x y n e ht
  simp only [mem_setOf_eq,←((Clock.equals _ _ _).mp e).1]
  exact (r _).2 x y n e ht

variable [FiniteDimensional ℝ E]

theorem projected {V : Submodule ℝ E} {R : ℝ} {v : E}
    (h : ‖S.Y x‖ ≤ R) (nearby : dist (proj J) (proj V) < Real.exp (-u))
    (small : C * Real.exp (-t) ≤ Real.exp (-u))
    (hit : dist (S.project J x) v ≤ C * Real.exp (-t)) :
    dist (S.project V x) v ≤ (R+1) * Real.exp (-u) := by
  have q : dist (S.project V x) (S.project J x) ≤ Real.exp (-u) * R := by
    rw [dist_comm,project,project,dist_eq_norm]
    rw [dist_eq_norm] at nearby
    exact ((proj J - proj V).le_opNorm (S.Y x)).trans
      (mul_le_mul nearby.le h (norm_nonneg _) (Real.exp_pos _).le)
  exact (dist_triangle _ (S.project J x) _).trans
    ((add_le_add q (hit.trans small)).trans_eq (by ring))

end CutOverlaps.History.Junction.Delete
end

/-! Read only countably many thresholds. Shrinking by a fixed factor close to one leaves enough room for any fixed enlargement of the target radius, with the same exceptional events. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Delete

open Similarities Clock Flight
variable {A E : Type*} [MeasurableSpace A] {p : Law A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {x y : Path A} {G : Set (Path A)} {t u a : ℝ}
    {W J : Submodule ℝ E} {K : Set (Submodule ℝ E)} {C κ α c : ℝ}

variable {q : ℝ}

theorem choose_fraction (e : κ < α) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ κ < α*q := by
  by_cases p : 0 < α
  · have h : max 0 (κ/α) < 1 := max_lt zero_lt_one ((div_lt_one p).mpr e)
    obtain ⟨q,hq,lq⟩ := exists_between h
    exact ⟨q,(le_max_left _ _).trans_lt hq,lq,
      (div_lt_iff₀' p).mp ((le_max_right _ _).trans_lt hq)⟩
  exact ⟨1/2,by norm_num,by norm_num,by linarith⟩

def index (q t : ℝ) : ℤ := ⌊min t (q*t)⌋

def phase (q t : ℝ) := ((index q t):ℝ)

theorem phase_le (q t : ℝ) : phase q t ≤ t :=
  (Int.floor_le _).trans (min_le_left _ _)

theorem phase_upper (q t : ℝ) : phase q t ≤ q*t :=
  (Int.floor_le _).trans (min_le_right _ _)

theorem phase_lower (lq : q < 1) (ht : 0 ≤ t) : q*t-1 ≤ phase q t := by
  unfold phase index
  rw [min_eq_right (mul_le_of_le_one_left ht lq.le)]
  exact (Int.sub_one_lt_floor _).le

theorem phase_infty (pq : 0 < q) (lq : q < 1) : Tendsto (phase q) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop pq).eventually (eventually_ge_atTop (b+1))] with t ht h
  exact (le_sub_iff_add_le.mpr h).trans (phase_lower lq ht)

theorem phase_limit (lq : q < 1) :
    Tendsto (fun t => phase q t / t) atTop (𝓝 q) := by
  have lower := (tendsto_const_nhds (x:=q)).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id)
  rw [sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [le_div_iff₀ ht,sub_mul,id_eq,div_mul_cancel₀ _ ht.ne']
    exact phase_lower lq ht.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (div_le_iff₀ ht).mpr (phase_upper q t)

theorem pay (lq : q < 1) (l : κ < α*q) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-(α * phase q t)) ≤ Real.exp (-(κ*t)) := by
  have a := (phase_limit lq).const_mul α
  filter_upwards [a.eventually (lt_mem_nhds l),eventually_gt_atTop (0:ℝ)] with t h ht
  rw [←mul_div_assoc] at h
  exact Real.exp_le_exp.mpr (neg_le_neg ((lt_div_iff₀ ht).mp h).le)

theorem enlarge (lq : q < 1) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * Real.exp (-t) ≤ Real.exp (-phase q t) := by
  have h := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr lq))
  filter_upwards [h.eventually (eventually_ge_atTop C)] with t ht
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans ?_
  change Real.exp ((1-q)*t) * Real.exp (-t) ≤ _
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [phase_upper q t]

end CutOverlaps.History.Junction.Delete
end

/-! A single conull measurable set of pasts works for every integer test level. On it the posterior rows recover the past and give the actual conditional future law. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Delete

open Similarities Clock Flight
variable {A E : Type*} [MeasurableSpace A] {p : Law A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {x y : Path A} {G : Set (Path A)} {t u a : ℝ}
    {W J : Submodule ℝ E} {K : Set (Submodule ℝ E)} {C κ α c : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

open ProbabilityTheory

def Correct (p : Law A) (z : Stream A) :=
  (∀ᵐ x ∂p.fresh z, past x = z) ∧ (p.fresh z).map future = condDistrib future past p.μ z

theorem correct (p : Law A) : ∀ᵐ z ∂p.pasts, Correct p z := by
  letI := upgradeStandardBorel (Stream A)
  have law := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable past_m future_m
    (Density.posterior_joint (μ:=p.μ) past_m future_m).symm
  filter_upwards [law,Slice.realized (μ:=p.μ) past_m] with z hz r
  refine ⟨r,?_⟩
  rw [hz,ProbabilityTheory.Kernel.map_apply _ future_m]

theorem rows {P : ℝ → Stream A → Prop}
    (h : ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂p.pasts, P t z) :
    ∃ (Ω : Set (Stream A)) (b : ℝ), MeasurableSet Ω ∧ p.pasts Ωᶜ = 0 ∧
      (∀ z ∈ Ω, Correct p z) ∧
      ∀ i : ℤ, b ≤ i → ∀ z ∈ Ω, P i z := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  have a : ∀ᵐ z ∂p.pasts, ∀ i : ℤ, b ≤ i → P i z := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases e : b ≤ i
    · exact (hb i e).mono fun _ h _ => h
    exact ae_of_all _ fun _ k => (e k).elim
  let F := {z | ¬(Correct p z ∧ ∀ i : ℤ, b ≤ i → P i z)}
  have f : p.pasts F = 0 := ae_iff.mp ((correct p).and a)
  let Ω := (toMeasurable p.pasts F)ᶜ
  have g (z) (hz : z ∈ Ω) : Correct p z ∧ ∀ i : ℤ, b ≤ i → P i z :=
    of_not_not fun e => hz (subset_toMeasurable _ F e)
  refine ⟨Ω,b,(measurableSet_toMeasurable _ _).compl,?_,fun z hz => (g z hz).1,
    fun i ei z hz => (g z hz).2 i ei⟩
  unfold Ω
  rw [compl_compl,measure_toMeasurable,f]

end CutOverlaps.History.Junction.Delete
end

/-! Quantifiers of the common deletion lemma. All constants, events and the conull set of pasts are chosen before the radius multiplier. Directions may be read from the starting past. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Delete

open Similarities Clock Flight
variable {A E : Type*} [MeasurableSpace A] {p : Law A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {x y : Path A} {G : Set (Path A)} {t u a : ℝ}
    {W J : Submodule ℝ E} {K : Set (Submodule ℝ E)} {C κ α c : ℝ}

variable [FiniteDimensional ℝ E]

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def Bound (S : Similarities A E) (ν : Measure (Path A))
    (G B : Set (Path A)) (J : Submodule ℝ E) (κ c C t : ℝ) : Prop :=
  ν.real B ≤ Real.exp (-(c*t)) ∧ ∀ v : E,
    ν.real ((G \ B) ∩ {x | dist (S.project J x) v ≤ C * Real.exp (-t)}) ≤ Real.exp (-(κ*t))

def adapt (B : Submodule ℝ E → Set (Path A)) (f : Stream A → Submodule ℝ E) :=
  {x : Path A | x ∈ B (f (past x))}

structure Result (S : Similarities A E) (p : Law A)
    (K : Set (Submodule ℝ E)) (κ : ℝ) where
  c : ℝ
  Ω : Set (Stream A)
  G : ℝ → Set (Path A)
  B : ℝ → Submodule ℝ E → Set (Path A)
  pos : 0 < c
  meas : MeasurableSet Ω
  full : p.pasts Ωᶜ = 0
  correct : ∀ z ∈ Ω, Correct p z
  keep : Tendsto (fun t => p.μ.real (G t)ᶜ) atTop (𝓝 0)
  common : ∀ t, AtFirst S t (G t)
  decision : ∀ t f, Visible f → AtFirst S t (adapt (B t) f)
  estimate : ∀ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ z ∈ Ω, ∀ J ∈ K,
    Bound S (p.fresh z) (G t) (B t J) J κ c C t

namespace Result

variable (d : Result S p K κ)

theorem fixed (t : ℝ) (J : Submodule ℝ E) : AtFirst S t (d.B t J) :=
  d.decision t _ (visible_const J)

theorem adaptive (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ z ∈ d.Ω, ∀ f : Stream A → Submodule ℝ E, f z ∈ K →
      Bound S (p.fresh z) (d.G t) (adapt (d.B t) f) (f z) κ d.c C t := by
  filter_upwards [d.estimate C] with t ht z hz f hf
  obtain ⟨s,h⟩ := ht z hz (f z) hf
  have e : adapt (d.B t) f =ᵐ[p.fresh z] d.B t (f z) := by
    filter_upwards [(d.correct z hz).1] with x hx
    change (x ∈ d.B t (f (past x))) = (x ∈ d.B t (f z))
    rw [hx]
  refine ⟨(congrArg ENNReal.toReal (measure_congr e)).trans_le s,fun v => ?_⟩
  apply le_trans _ (h v)
  apply le_of_eq
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [e] with x hx
  exact congrArg (fun a : Prop => (x ∈ d.G t ∧ ¬a) ∧
    dist (S.project (f z) x) v ≤ C * Real.exp (-t)) hx

end Result

end CutOverlaps.History.Junction.Delete
end

/-! Upgrade the fixed-radius bound to one common conull set before all sufficiently large real depths and all fixed radius multiples. Use just one event for the common restriction, and choose the rare events from countably many actual tests. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Delete

open Similarities Clock Flight
variable {A E : Type*} [MeasurableSpace A] {p : Law A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {x y : Path A} {G : Set (Path A)} {t u a : ℝ}
    {W J : Submodule ℝ E} {K : Set (Submodule ℝ E)} {C κ α c : ℝ}

variable [FiniteDimensional ℝ E]

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem promote (d : IntegrableWords p S) (ne : K.Nonempty)
    (room : κ < α)
    (h : ∀ C : ℝ, 0 ≤ C → S.Deletion p K α C) :
    Nonempty (Result S p K κ) := by
  obtain ⟨R,pr,hR⟩ := d.bounded
  obtain ⟨c,G,B,pc,mg,mb,kept,limit⟩ := h (R+1) (by positivity)
  obtain ⟨Ω,b,mΩ,fΩ,cΩ,est⟩ := rows limit
  obtain ⟨q,pq,lq,gap⟩ := choose_fraction room
  obtain ⟨c',p',l'⟩ := exists_between (mul_pos pc pq)
  obtain ⟨U,inside,close⟩ := dense ne
  obtain ⟨a,ladder,_⟩ := crossings d
  let r := fun t => Real.exp (-phase q t)
  let I := fun t => pick U (r t)
  let F := fun t J => B (phase q t) (U (I t J))
  refine ⟨⟨c',Ω,G ∘ phase q,F,p',mΩ,fΩ,cΩ,kept.comp (phase_infty pq lq),?_,?_,?_⟩⟩
  · exact fun t => first_read ladder.here (mg _) (phase_le q t)
  · intro t f vis
    refine first_read ladder.here ?_ (phase_le q t)
    exact switch_before (F:=fun i => B (phase q t) (U i))
      (fun i => mb _ _ (inside i)) (pick_m U (r t) vis)
  intro C
  filter_upwards [(phase_infty pq lq).eventually (eventually_ge_atTop b),
    pay lq gap,pay lq l',enlarge lq C] with t high price rare small z hz J j
  let V := U (I t J)
  obtain ⟨bad,good⟩ := est (index q t) high z hz V (inside _)
  refine ⟨bad.trans rare,fun v => le_trans ?_ ((good v).trans price)⟩
  refine measureReal_mono (fun x hx => ⟨hx.1,?_⟩)
  have near : dist (proj J) (proj V) < r t := pick_close U (r t)
    (close J j _ (Real.exp_pos _))
  exact projected (hR x) near small hx.2

end CutOverlaps.History.Junction.Delete
end

/-! The common deletion lemma for an invariant quotient, then in intrinsic ambient coordinates. No absolute-continuity constant, bridge family or auxiliary entropy bound is an input. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Delete

open Similarities Clock Flight
variable {A E : Type*} [MeasurableSpace A] {p : Law A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {x y : Path A} {G : Set (Path A)} {t u a : ℝ}
    {W J : Submodule ℝ E} {K : Set (Submodule ℝ E)} {C κ α c : ℝ}

variable [FiniteDimensional ℝ E]

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E]

theorem quotient (d : IntegrableWords p S)
    (w : S.stable p W) (l : W < (S.carrier p).direction) (strict : S.StrictAt p W) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ κ < S.D p W, Nonempty (Result S p {W} κ)) ∧
      (∀ κ < S.D p W - 1 + ρ, Nonempty (Result S p (S.Lines p W) κ)) := by
  obtain ⟨ρ,r,single,lines⟩ := d.deletion w l strict d.pieces
  refine ⟨ρ,r,?_,?_⟩
  · intro κ k
    obtain ⟨α,hk,ha⟩ := exists_between k
    exact promote d (singleton_nonempty W) hk fun C pc => single α C pc ha
  intro κ k
  obtain ⟨α,hk,ha⟩ := exists_between k
  exact promote d (lines_nonempty w l) hk fun C pc => lines α C pc ha

theorem deletion [Nontrivial E] (d : IntegrableWords p S)
    (ambient : (S.carrier p).direction = ⊤)
    (strict : ∀ V : Submodule ℝ E, (∀ i, direction (S.f i) V = V) → V ≠ ⊥ →
      S.D p ⊥ < (Module.finrank ℝ V : ℝ) + S.D p V) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ κ < S.D p ⊥, Nonempty (Result S p {⊥} κ)) ∧
      (∀ κ < S.D p ⊥ - 1 + ρ, Nonempty (Result S p {J | Module.finrank ℝ J = 1} κ)) := by
  have w : S.stable p ⊥ := ⟨bot_le,fun a => by
    change (⊥ : Submodule ℝ E).map (S.f a).linear.toLinearMap = _
    rw [Submodule.map_bot]⟩
  have l : ⊥ < (S.carrier p).direction := by
    rw [ambient]
    exact bot_lt_top
  have h : S.StrictAt p ⊥ := by
    intro V hv ne
    simpa only [dimension,finrank_bot,Nat.cast_zero,sub_zero] using
      strict V hv.2 ne.ne'
  have e : S.Lines p ⊥ = {J : Submodule ℝ E | Module.finrank ℝ J = 1} := by
    ext J
    simp [Lines,ambient]
  rw [←e]
  exact quotient d w l h

end CutOverlaps.History.Junction.Delete
end
