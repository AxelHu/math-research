import CutOverlaps.StepsMotion

/-! Exact dimension leaves arbitrarily large fractions in the fixed projection. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {μ : Measure E} [IsProbabilityMeasure μ]

theorem keep_most (h : Mesh.Bounded μ R) (e : Ball.Exact μ D)
    (gap : θ < D) (pe : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, μ.real (lightCells μ θ b)ᶜ ≤ ε := by
  have pd := sub_pos.mpr gap
  filter_upwards [(Mesh.variation_limit h e).eventually_lt_const (mul_pos pd pe),
    eventually_gt_atTop (0:ℝ)] with b hb pb
  let g := fun x => |Mesh.cost μ b x / b - D|
  have i : Integrable g μ := (((h.finite b).div_const b).sub (integrable_const D)).abs
  have j : (lightCells μ θ b)ᶜ ⊆ {x | D-θ ≤ g x} := by
    intro x hx
    change ¬ θ*b ≤ Mesh.cost μ b x at hx
    exact le_trans (by linarith only [(div_lt_iff₀ pb).mpr (not_le.mp hx)] :
      D - θ ≤ -(Mesh.cost μ b x / b - D)) (neg_le_abs _)
  apply (mul_le_mul_iff_right₀ pd).mp
  exact (mul_le_mul_of_nonneg_left (measureReal_mono j (measure_ne_top _ _)) pd.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) i _).trans hb.le)

theorem single (d : Data p S) (w : Profile p S W D) (k : κ < D) (pe : 0 < ε) :
    Spreads p S {W} κ ε := by
  obtain ⟨θ,lt,gt⟩ := exists_between k
  refine ⟨?_,?_⟩
  · rintro _ rfl
    exact fits_near w.stable (by simp)
  intro C pc δ pd
  let G := fun b => {z | (row p S W z).real (lightCells (row p S W z) θ b)ᶜ ≤ ε}
  have m : ∀ b, MeasurableSet (G b) :=
    fun b => measurableSet_le (dark_m p S W θ b) measurable_const
  have h : ∀ᵐ z ∂p.pasts, ∀ᶠ b in atTop, z ∈ G b := by
    obtain ⟨R,r,bd⟩ := d.bounded
    filter_upwards [S.pointLaw_ac p] with z ac
    have mp := (proj W).continuous.measurable
    haveI : IsProbabilityMeasure ((S.measure p).map (proj W)) :=
      Measure.isProbabilityMeasure_map mp.aemeasurable
    exact keep_most (bounded_row bd r.le p W z) (Density.sub_exact (ac.map mp) w.pointwise) gt pe
  have small : Tendsto (fun b => p.pasts.real (G b)ᶜ) atTop (𝓝 0) := by
    have a := Clock.eventually_full (μ:=p.μ) (G:=fun b => past ⁻¹' G b)
      (fun b => past_m (m b)) (ae_of_ae_map past_m.aemeasurable h)
    refine a.congr (fun b => ?_)
    exact (show MeasurePreserving past p.μ p.pasts from ⟨past_m,rfl⟩).measureReal_preimage
      (m b).compl.nullMeasurableSet
  filter_upwards [small.eventually_lt_const pd,
    eventually_ge_atTop (overhead E C / (θ-κ))] with b hb large
  refine ⟨(G b)ᶜ,(m b).compl,hb.le,ae_of_all _ ?_⟩
  rintro z hz _ rfl
  exact restrict_row pc (((div_le_iff₀ (sub_pos.mpr lt)).mp large).trans_eq (mul_comm _ _))
    (show z ∈ G b from not_not.mp hz)
end Exchange
end CutOverlaps.History.Junction
end

/-! Most fine cells carry at least the predicted mass relative to their parents, uniformly in the coarse depth. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

theorem very_short (d : Data p S) (w : Profile p S W D)
    (l : θ < D) (pe : 0 < ε) :
    ∀ᶠ b in atTop, Scale b → ∀ u : ℝ, 0 ≤ u → p.μ.real (likely p S W u b θ) ≤ ε := by
  obtain ⟨κ,k,l⟩ := exists_between l
  obtain ⟨R,_,bd⟩ := d.bounded
  obtain ⟨a,r,_⟩ := crossings d
  have p₃ : 0 < ε/3 := by positivity
  have ev := prepare r (single d w l p₃) bd W p₃
  have z := dying (a := countFactor E 1 0 R) (sub_neg.mpr k)
  filter_upwards [ev,z.eventually_lt_const p₃] with b hb small s u pu
  obtain ⟨F,mf,c,f⟩ := hb u pu
  have ss : Slide W 1 0 (u+b) 1 0 :=
    ⟨one_pos,le_rfl,map_zero _,Or.inl le_rfl,by simp⟩
  have a := Flight.trial_total ((pass r.here u 0).total p) mf c f p₃ ss le_rfl rfl s.nonneg
    (by rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr s.nonneg) (s.nested _ _ _) θ
  rw [Finset.sum_range_one,Nat.cast_one,one_mul] at a
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (a.trans ?_)
  · intro x hx
    exact ⟨x,hx,by simp [Real.exp_pos]⟩
  linarith only [small]

theorem common (d : Data p S) (w : Profile p S W D)
    (l : D < θ) (pe : 0 < ε) :
    ∀ᶠ b in atTop, Scale b → ∀ u : ℝ, 0 ≤ u →
      p.μ.real (likely p S W u b θ)ᶜ ≤ ε := by
  let η := (θ-D)*ε/(2+|D|)
  have g : 0 < θ-D := sub_pos.mpr l
  have e : 0 < η := by unfold η; positivity
  have z : η * (2+|D|) = (θ-D)*ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [very_short d w (sub_lt_self D e) e,translated_window d w e,
    eventually_gt_atTop (0:ℝ)] with b h a pb s u pu
  let q := p.μ.real (likely p S W u b θ)ᶜ
  have u₀ : D-η ≤ |D| := (sub_le_self _ e.le).trans (le_abs_self D)
  have x := Forecast.spread (s.nested W S u) (translates d W 0 (u+b)).1
    (translates d W 0 u).1 (b := θ*b) (mul_nonneg (abs_nonneg D) pb.le)
    (mul_le_mul_of_nonneg_right u₀ pb.le)
  have y := x.trans (a u pu 0)
  change (D-η)*b + (θ*b-(D-η)*b)*q -
    |D| * b*p.μ.real (likely p S W u b (D-η)) ≤ (D+η)*b at y
  have f : (θ-D)*q ≤ (θ-D)*ε := by
    apply (mul_le_mul_iff_left₀ pb).mp
    linarith only [y,congrArg (· * b) z,
      mul_le_mul_of_nonneg_left (h s u pu) (mul_nonneg (abs_nonneg D) pb.le),
      mul_nonneg (mul_nonneg e.le pb.le) (show 0 ≤ q from measureReal_nonneg)]
  exact (mul_le_mul_iff_right₀ g).mp f
end Exchange
end CutOverlaps.History.Junction
end

/-! Uniform exclusion of translations follows from the entropy hypotheses alone. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

def Lower (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (D : ℝ) :=
  ∃ κ : ℝ, D-1 < κ ∧ Floor p S W κ

variable {c : ℝ}

theorem rigid (d : Data p S) (w : Profile p S W D)
    (f : Lower p S W D)
    (pc : 0 < c) (pC : 0 ≤ C) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop,
      p.pasts.real {y | ¬Rigid p S W t c C δ y} ≤ ε := by
  obtain ⟨R,_,bd⟩ := d.bounded
  obtain ⟨a,r,_⟩ := crossings d
  obtain ⟨ξ,lo,F⟩ := f
  obtain ⟨κ,pk,hi⟩ := exists_between lo
  obtain ⟨η,ph,cap,h⟩ := axes d w.stable F hi
  obtain ⟨θ,f,g⟩ := exists_between (show D < κ+1 by linarith only [pk])
  have x := prepare r h bd W (show (0:ℝ) < η*(ε/2) by positivity)
  have y := common d w f (show (0:ℝ) < η*(ε/2) by positivity)
  have v := dying (a := countFactor E c C R) (show θ-κ-1 < 0 by linarith only [g])
  have z := v.eventually_lt_const ph
  have s := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,⟨e₁,e₂,e₃⟩,pm⟩ :=
    ((s.eventually (x.and (y.and z))).and (eventually_gt_atTop (0:ℕ))).exists
  let b := Real.log M
  have pM : (0:ℝ) < M := by exact_mod_cast pm
  have eb : Real.exp b = M := Real.exp_log pM
  have tight : countFactor E c C R * Real.exp ((θ-κ)*b) < (M:ℝ)*η := by
    change countFactor E c C R * Real.exp ((θ-κ-1)*b) < η at e₃
    rw [sub_mul,one_mul,Real.exp_sub,eb,←mul_div_assoc,div_lt_iff₀ pM] at e₃
    linarith only [e₃]
  let δ := η/M
  have pd : 0 < δ := by unfold δ; positivity
  have low : M*δ ≤ η := by unfold δ; exact le_of_eq (by field_simp)
  refine ⟨δ,pd,?_⟩
  filter_upwards [eventually_ge_atTop b] with t ht
  let u := t-b
  have pu := sub_nonneg.mpr ht
  obtain ⟨U,mU,cU,q⟩ := e₁ u pu
  have o := stop_motion pc pC pd pm eb low ph cap pe mU cU q (e₂ ⟨_,pm,eb⟩ u pu) tight
  rwa [show u+b=t from sub_add_cancel _ _] at o
end Exchange
end CutOverlaps.History.Junction
end

/-! The uniform projected entropy hypothesis, with the bounded error in the paper. The error functions need only have vanishing means. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

def Projected (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (D : ℝ) :=
  ∃ κ C : ℝ, D-1 < κ ∧ ∃ f : ℝ → Stream A → ℝ,
    Tendsto (fun b => ∫ z, f b z ∂p.pasts) atTop (𝓝 0) ∧
    ∀ᶠ b in atTop, Measurable (f b) ∧ Integrable (f b) p.pasts ∧
      ∀ᵐ z ∂p.pasts, 0 ≤ f b z ∧ ∀ J ∈ S.Lines p W,
        κ*b - b*f b z - C ≤ Views.rate (S.pointLaw p z) J b

theorem Projected.lower (h : Projected p S W D) : Lower p S W D := by
  obtain ⟨κ,C,pk,f,lim,est⟩ := h
  refine ⟨κ,pk,?_⟩
  intro θ lt ε pe
  let η := (κ-θ)/2
  have ph := half_pos (sub_pos.mpr lt)
  filter_upwards [lim.eventually_lt_const (mul_pos ph pe),est,
    eventually_ge_atTop (C/η),eventually_ge_atTop (0:ℝ)]
    with b hb h big pb
  obtain ⟨m,i,a⟩ := h
  refine ⟨{z | η ≤ f b z},measurableSet_le measurable_const m,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ ph).mp
    exact (mul_meas_ge_le_integral_of_nonneg (a.mono fun _ hx => hx.1) i η).trans hb.le
  filter_upwards [a] with z hz nz J j
  have c : f b z ≤ η := (not_le.mp (show ¬ η ≤ f b z from nz)).le
  have e : θ + η + η = κ := by unfold η; ring
  exact le_trans (by linarith only [(div_le_iff₀ ph).mp big,
    mul_le_mul_of_nonneg_left c pb,congrArg (· * b) e]) (hz.2 J j)

theorem below_one (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (h : D < 1) : Lower p S W D := by
  refine ⟨0,sub_neg.mpr h,fun θ lt ε pe => ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b pb
  refine ⟨∅,MeasurableSet.empty,by simp [pe.le],ae_of_all _ fun z _ J _ => ?_⟩
  exact (mul_nonpos_of_nonpos_of_nonneg lt.le pb).trans (Mesh.H_nonneg (row p S J z) b)
end Exchange
end CutOverlaps.History.Junction
end

/-! The same stationary depth excludes all simultaneous exchanges. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {c : ℝ}

theorem inflexible (d : Data p S) (w : Profile p S W D)
    (f : Lower p S W D)
    (pc : 0 < c) (pC : 0 ≤ C) (pe : 0 < ε) (pB : 0 ≤ B) :
    Inflexible p S W B c C ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨δ,pd,h⟩ := rigid d w f pc pC e
  obtain ⟨T,th⟩ := eventually_atTop.1 h
  let α := δ/7
  have pa : 0 < α := by unfold α; positivity
  obtain ⟨q,M,β,l,pb,tb,pl,el,step,big,co,fine⟩ := parameters E B C T pa
  obtain ⟨N,s⟩ := universal d w pl el pa pB (fun j : Fin q => jitter E j) e
  let b := (N:ℝ)*l+β
  have nb : 0 ≤ b := by unfold b; positivity
  obtain ⟨L,U,mU,uU,v⟩ := close_rows d (mul_pos pa (Real.exp_pos (-b))) pa e
  refine ⟨α,b,L,pa,nb,fun u pu => ?_⟩
  obtain ⟨i,hi,H,mH,uH,g⟩ := s u pu
  have lo : β ≤ i*l+β := le_add_of_nonneg_left (by positivity)
  have up : (i:ℝ)*l+β ≤ b := add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) pl.le) _
  obtain ⟨G,mG,uG,r⟩ := usable (th _ (tb.trans lo))
  refine ⟨i*l+β,⟨pb.trans lo,up⟩,G ∪ H ∪ U,(mG.union mH).union mU,?_,
    excludeSwap r g v ?_ co fine big step ?_ pa⟩
  · refine (measureReal_union_le _ _).trans ?_
    linarith only [measureReal_union_le (μ := p.μ) G H,uG,uH,uU]
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg up)) pa.le
  · unfold α
    linarith
end Exchange
end CutOverlaps.History.Junction
end

/-! One exceptional set pays for all late annuli of a painted list. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {c α : ℝ} {v₁ v₂ : List A} {z o : E}
    {r s : List A} {c₁ C₁ : ℝ} {T : ℝ} {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
    {G H U : Set (Path A)} {F : Set (Word A n)} {Q : ℝ}
open Metric

theorem probed (d : Data p S) (po : o ∈ S.carrier p)
    {color : Word A n → Fin L} (q : Painted p S o F color c C τ)
    (hv : w₁ ∈ F) (w₂ : Word A n) (W : Submodule ℝ E) :
    12*τ ≤ Bridge.outside p w₁ {x | 2*c*distance S p W o (List.ofFn w₁) (List.ofFn w₂) ≤
      ‖diff S W (List.ofFn w₁) (List.ofFn w₂) (S.Y x)‖} := by
  have h := (q _ hv).1 (diff S W (List.ofFn w₁) (List.ofFn w₂) o)
    (slope S p W (List.ofFn w₁) (List.ofFn w₂)) (off S p W _ _)
  convert h using 2
  ext x
  simp only [mem_setOf_eq]
  rw [affine_diff (all_carrier d po x) po]
  rfl

variable {color : Word A n → Fin N}

theorem cover_pair (d : Data p S) (w : S.stable p W) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (pc : 0 < c) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (low : R * Real.exp (-T) ≤ c) (rot : C₁ * R * Real.exp (-T) ≤ α)
    (f : Outbound p S a)
    (no : NoSwap p S W u B t (c * c₁) ((1+R) * C₁ * Real.exp b) α L G)
    (far : T ≤ level j-t)
    (early : spanCost S (List.ofFn w₁) + (level j-t+b) ≤ u)
    (q : Painted p S o F color c C τ) (pt : 0 < τ) (pC : 1 ≤ C)
    (left : w₁ ∈ F) (right : w₂ ∈ F) (same : color w₁ = color w₂)
    (small : C * p.μ.real (miss (front S) (level j-t) b) ≤ τ)
    (m : MeasurableSet G) (pair : band S p W o c₁ C₁ j w₁ w₂) :
    let H := penalty S L T u B G
    w₁ ∈ vertices p S F t b τ H j ∨ w₂ ∈ vertices p S F t b τ H j := by
  exact substantial q pt pC left right same f.here small (penalty_m f.away _ _ _ _ m)
    (probed d po q left w₂ W)
    (fun _ hx _ el => bad_partner d w po tr pc p1 p2 low rot f.away no far early pair el hx)

theorem vertex_families (d : Data p S) (w : Profile p S W D)
    (floor : Lower p S W D)
    (po : 0 ∈ S.carrier p) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (pc : 0 < c) (pC : 1 ≤ C) (pt : 0 < τ) (pe : 0 < ε)
    (f : Outbound p S a) (r : Inbound p S a) (_pb : 0 ≤ b)
    (small : ∀ t, 0 ≤ t → C * p.μ.real (miss (front S) t b) ≤ τ) :
    CoversBy p S W 0 c₁ C₁ c C b τ ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨R,hR⟩ := d.trap
  obtain ⟨B,hB,pB⟩ := ((enough r e).and (eventually_ge_atTop (0:ℝ))).exists
  have pR : 0 < R := zero_lt_one.trans_le hR.pos
  obtain ⟨α,H,L,pa,_,choose⟩ := inflexible d w floor (mul_pos pc p1)
    (show 0 ≤ (1+R)*C₁*Real.exp b by positivity) e pB
  obtain ⟨T,pT,low,rot,short⟩ := pick_collar p r.here L R C₁ pc pa e
  obtain ⟨J,hJ⟩ := late (T+H)
  refine ⟨J,fun {_ _} F color fin paint => ?_⟩
  obtain ⟨u,pu,cap⟩ := depth_cap S p W 0 fin p1 p2 b
  obtain ⟨t,ht,G,m,g,no⟩ := choose u pu
  refine ⟨t,penalty S L T u B G,penalty_m r.here _ _ _ _ m,penalty_small g short (hB u pu),?_⟩
  intro j hj v hv y hy same pair
  have far : T ≤ level j - t := by linarith only [ht.2,hJ j hj]
  exact cover_pair d w.stable po hR pc p1 p2 low rot f no far
    (cap t ht.1 j v hv y hy pair) paint pt pC hv hy same (small _ (pT.trans far)) m pair

theorem paid_covers (d : Data p S) (w : Profile p S W D)
    (floor : Lower p S W D)
    (po : 0 ∈ S.carrier p) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (pc : 0 < c) (pC : 1 ≤ C) (pt : 0 < τ) (pe : 0 < ε) (Q : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : ℕ} (F : Set (Word A n)) (color : Word A n → Fin L),
      F.Finite → Painted p S 0 F color c C τ → (∀ v ∈ F, spanCost S (List.ofFn v) ≤ Q*n) →
        ∃ V, covers S p W 0 c₁ C₁ F color V ∧
          ∀ I : Finset ℕ, ∑ j ∈ I, Flight.price p (V j) ≤ ε*n := by
  obtain ⟨a,f,r⟩ := crossings d
  have pC' : 0 < C := zero_lt_one.trans_le pC
  obtain ⟨b,hb,pb⟩ :=
    ((enough f (div_pos pt pC')).and (eventually_ge_atTop (0:ℝ))).exists
  have small (t : ℝ) (ht : 0 ≤ t) : C * p.μ.real (miss (front S) t b) ≤ τ := by
    rw [mul_comm]
    exact (le_div_iff₀ pC').mp (hb t ht)
  obtain ⟨l,pl,space⟩ := spacing pb Q
  obtain ⟨P,η,ph,cap,pay,late⟩ := class_budget pl f.here.pos pb pC pt pe
  obtain ⟨J,h⟩ := vertex_families d w floor po p1 p2 pc pC pt ph f r pb small
  filter_upwards [late J,eventually_gt_atTop 0] with n ln pn L F col fin paint length
  obtain ⟨t,G,mG,g,hG⟩ := h F col fin paint
  let V := vertices p S F t b τ G
  have z (I : Finset ℕ) (gap : Separated b (Q*n) I) :
      ∑ i ∈ I, Flight.price p (V i) ≤ P :=
    class_fee f pb mG fin paint pC pt length rfl (pay _ g) cap gap
  refine ⟨initial J F V,initial_cover (fun _ _ y => y.1) hG,fun I => ?_⟩
  exact (subsidy p J F V I).trans
    ((add_le_add_right (class_sum (Nat.mul_pos pl pn) (space n pn) z I) _).trans ln)
end Exchange
end CutOverlaps.History.Junction
end

/-! For each fixed list there are only finitely many nonempty graphs. Choose all minimum-mass vertex covers before specifying the asymptotic tolerance. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {c α : ℝ} {v₁ v₂ : List A} {z o : E}
    {r s : List A} {c₁ C₁ : ℝ} {T : ℝ} {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
    {G H U : Set (Path A)} {F : Set (Word A n)} {Q : ℝ}
open Metric

variable {color : Word A n → Fin L}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem inactive (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (fin : F.Finite) (p1 : 0 < c₁) (p2 : 0 < C₁) :
    ∃ J : ℕ, ∀ j, J ≤ j → ∀ v ∈ F, ∀ w ∈ F, ¬ band S p W 0 c₁ C₁ j v w := by
  obtain ⟨u,_,h⟩ := depth_cap S p W 0 fin p1 p2 0
  obtain ⟨M,m⟩ := (fin.image (fun v => -spanCost S (List.ofFn v))).bddAbove
  obtain ⟨J,H⟩ := late (u+M+1)
  refine ⟨J,fun j hj v hv w hw pair => ?_⟩
  have l : -spanCost S (List.ofFn v) ≤ M := m (mem_image_of_mem _ hv)
  linarith only [h 0 le_rfl j v hv w hw pair,H j hj,l]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem select_covers (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (fin : F.Finite) (color : Word A n → Fin L) (p1 : 0 < c₁) (p2 : 0 < C₁) :
    ∃ V : ℕ → Set (Word A n), covers S p W 0 c₁ C₁ F color V ∧
      (∃ J : ℕ, ∀ j, J ≤ j → V j = ∅) ∧
      ∀ V', covers S p W 0 c₁ C₁ F color V' →
        ∀ j, Flight.price p (V j) ≤ Flight.price p (V' j) := by
  obtain ⟨J,H⟩ := inactive S p W fin p1 p2
  let pool := fun j => {U : Set (Word A n) | U ⊆ F ∧ ∀ v ∈ F, ∀ w ∈ F, color v = color w →
    band S p W 0 c₁ C₁ j v w → v ∈ U ∨ w ∈ U}
  have q (j) : ∃ U ∈ pool j, ∀ V ∈ pool j, Flight.price p U ≤ Flight.price p V := by
    have f : (pool j).Finite := fin.powerset.subset (fun _ h => h.1)
    have h : F ∈ f.toFinset := f.mem_toFinset.mpr
      ⟨Subset.rfl,fun _ hv _ _ _ _ => Or.inl hv⟩
    obtain ⟨U,m,g⟩ := Finset.exists_min_image f.toFinset (Flight.price p) ⟨F,h⟩
    exact ⟨U,f.mem_toFinset.mp m,fun _ hz => g _ (f.mem_toFinset.mpr hz)⟩
  choose U hit best using q
  let V := fun j => if j < J then U j else ∅
  have mem (j) : V j ∈ pool j := by
    unfold V
    split_ifs with h
    · exact hit j
    exact ⟨empty_subset _,fun v hv w hw _ k => (H j (not_lt.mp h) v hv w hw k).elim⟩
  refine ⟨V,⟨fun j => (mem j).1,fun j => (mem j).2⟩,⟨J,fun j hj =>
    if_neg (not_lt.mpr hj)⟩,?_⟩
  intro B h j
  unfold V
  split_ifs
  · exact best j _ ⟨h.1 j,h.2 j⟩
  simp [Flight.price]
end Exchange
end CutOverlaps.History.Junction
end

/-! One fixed sequence of finitely supported covers. A common probability bin for the two words is unnecessary. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {c α : ℝ} {v₁ v₂ : List A} {z o : E}
    {r s : List A} {c₁ C₁ : ℝ} {T : ℝ} {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
    {G H U : Set (Path A)} {F : Set (Word A n)} {Q : ℝ}
open Metric

def Sublinear (p : Law A) (V : ∀ n : ℕ, ℕ → Set (Word A n)) :=
  (∀ n, ∃ J : ℕ, ∀ j, J ≤ j → V n j = ∅) ∧
    Tendsto (fun n => (∑' j, Flight.price p (V n j)) / n) atTop (𝓝 0)

theorem annuli (d : Data p S) (code : Spelling p N)
    (w : Profile p S W D) (f : Lower p S W D)
    (p1 : 0 < c₁) (p2 : 0 < C₁) (pz : 0 < ζ) :
    ∃ (L : ℕ) (Q : ℝ) (F : ∀ n, Set (Word A n)) (col : ∀ n, Word A n → Fin L)
      (V : ∀ n, ℕ → Set (Word A n)), 0 < Q ∧
      (∀ n, chosen S code Q ζ (F n)) ∧
      (∀ n, covers S p W 0 c₁ C₁ (F n) (col n) (V n)) ∧ Sublinear p V := by
  have po : (0:E) ∈ S.carrier p := by rw [d.carrier]; trivial
  obtain ⟨L,Q,c,C,τ,F,col,pQ,pc,pC,pt,k,paint⟩ := painted_lists d code po pz
  choose V h using fun n => select_covers S p W (k n).1 (col n) p1 p2
  refine ⟨L,Q,F,col,V,pQ,k,fun n => (h n).1,fun n => (h n).2.1,?_⟩
  apply tendsto_order.mpr
  refine ⟨fun r hr => Eventually.of_forall fun n => hr.trans_le
    (div_nonneg (tsum_nonneg fun _ => measureReal_nonneg) (Nat.cast_nonneg _)),?_⟩
  intro ε pe
  filter_upwards [paint,paid_covers d w f po p1 p2 pc pC pt (half_pos pe) Q,
    eventually_gt_atTop (0:ℕ)] with n pn v hn
  obtain ⟨B,b,kb⟩ := v (F n) (col n) (k n).1 pn (fun _ hv =>
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans ((k n).2.2 _ hv).1)
  obtain ⟨J,late⟩ := (h n).2.1
  have e (i) (hi : i ∉ Finset.range J) : Flight.price p (V n i) = 0 := by
    rw [late i (not_lt.mp (mt Finset.mem_range.mpr hi))]
    simp [Flight.price]
  rw [tsum_eq_sum e]
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  apply lt_of_le_of_lt _ (half_lt_self pe)
  exact (div_le_iff₀ pos).mpr
    ((Finset.sum_le_sum (fun j _ => (h n).2.2 B b j)).trans (kb _))
end Exchange
end CutOverlaps.History.Junction
end

/-! Exchanges from a stationary endpoint, with independent assumptions on spelling length and on the contraction losses. The graph may include every pair in the annulus of equal ratio and color. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Flight Clock Forecast Mesh Report Views
namespace Exchange

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {n k m i j : ℕ} {x y : Path A} {a u b t ε δ l : ℝ} {M : ℕ}
    {W J : Submodule ℝ E} {v : E} {C B R D κ θ : ℝ}

variable {N : ℕ} {c₁ C₁ ζ : ℝ}

/-- The translation of the rescaled affine action. -/
def offset (S : Similarities A E) (v : List A) :=
  (Trip.factor S.ρ v)⁻¹ • points S.f v 0

/-- Maximum of translation and operator norm differences. -/
def gap (S : Similarities A E) (v w : List A) :=
  max ‖offset S v - offset S w‖ ‖Flight.turn S v - Flight.turn S w‖

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem project_zero (μ : Measure E) : μ.map (proj ⊥) = μ := by
  have e : (proj (⊥ : Submodule ℝ E) : E → E) = id := by
    ext x
    simp [proj,Submodule.starProjection_top]
  rw [e,Measure.map_id]

theorem band_iff (d : Data p S) (j : ℕ) (v w : Word A n) :
    band S p ⊥ 0 c₁ C₁ j v w ↔
    Trip.factor S.ρ (List.ofFn v) = Trip.factor S.ρ (List.ofFn w) ∧
    gap S (List.ofFn v) (List.ofFn w) ∈ Icc (c₁*(4⁻¹)^j) (C₁*(4⁻¹)^j) := by
  have e : Real.exp (-level j) = (4:ℝ)⁻¹^j := by
    rw [Real.exp_neg,level,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4),inv_pow]
  simp [band,e,distance,action,d.direction_top,place,gap,offset,proj,
    Submodule.starProjection_top]

/-- Proposition 2.11.1. The lower entropy condition is redundant for D < 1.
There is no restriction on common information. All mass bins may be combined. -/
theorem backward (d : Data p S) (code : Spelling p N) (exactDim : Ball.Exact (S.measure p) D)
    (window : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
      Mesh.H (S.measure p) (u+b) - Mesh.H (S.measure p) u ≤ (D+ε)*b)
    (h : D < 1 ∨ Projected p S ⊥ D)
    (p1 : 0 < c₁) (p2 : 0 < C₁) (pz : 0 < ζ) :
    ∃ (L : ℕ) (Q : ℝ) (F : ∀ n, Set (Word A n)) (col : ∀ n, Word A n → Fin L)
      (V : ∀ n, ℕ → Set (Word A n)), 0 < Q ∧
      (∀ n, chosen S code Q ζ (F n)) ∧
      (∀ n j, V n j ⊆ F n) ∧
      (∀ n j, ∀ v ∈ F n, ∀ w ∈ F n, col n v = col n w →
        Trip.factor S.ρ (List.ofFn v) = Trip.factor S.ρ (List.ofFn w) →
        gap S (List.ofFn v) (List.ofFn w) ∈ Icc (c₁*(4⁻¹)^j) (C₁*(4⁻¹)^j) →
        v ∈ V n j ∨ w ∈ V n j) ∧ Sublinear p V := by
  have q : Profile p S ⊥ D :=
    ⟨bottom p S,by rwa [project_zero],by simpa only [Views.rate,project_zero] using window⟩
  have l := h.elim (below_one p S ⊥) Projected.lower
  obtain ⟨L,Q,F,col,V,pos,k,c,t⟩ := annuli d code q l p1 p2 pz
  exact ⟨L,Q,F,col,V,pos,k,fun n => (c n).1,fun n j v hv w hw e a b =>
    (c n).2 j v hv w hw e ((band_iff d j v w).mpr ⟨a,b⟩),t⟩
end Exchange
end CutOverlaps.History.Junction
end
