import CutOverlaps.BorderStateMaps
import CutOverlaps.JunctionCompatibility
import CutOverlaps.JunctionInteger

/-! Attach the corresponding k-dimensional block to each active common
state. This is a compatible family on the actual state graph. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

open Module

variable {m k B N : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Axes
variable (F : Axes m k E)

def slab (s : Fin m) := Submodule.span ℝ (range (F.side s))

theorem slab_rank (s : Fin m) : finrank ℝ (F.slab s) = k := by
  have l : LinearIndependent ℝ (F.side s) :=
    F.orthonormal.linearIndependent.comp (fun j => some (s,j)) (by
      intro i j e
      exact (Prod.mk.inj (Option.some.inj e)).2)
  exact (finrank_span_eq_card l).trans (Fintype.card_fin _)

variable [NeZero m]

theorem rotate (s t : Fin m) :
    (F.slab t).map (F.turn (s-t)).toLinearEquiv.toLinearMap = F.slab s := by
  rw [slab,Submodule.map_span,←Set.range_comp,slab]
  congr 2
  funext j
  exact (F.turn_side (s-t) t j).trans (by rw [sub_add_cancel])

theorem fresh_mem (P : Finset (Record.Code N)) (s : Fin m) (x : Letter m k B N)
    (u : Noise m k B) : F.fresh P s x u ∈ F.slab s := by
  rw [fresh]
  split
  · exact (F.slab s).smul_mem _ (Submodule.subset_span (mem_range_self _))
  · exact (F.slab s).zero_mem

variable {a J : ℕ} [NeZero k] [NeZero B] {ε τ : ℝ} {Ω : ℝ → ℝ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : Scale m k N B a) (o : Data m k B N J ε τ (exponent B a) Ω)
    {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)
    {b : ℕ → Fin m} (hb : Identifies o p b) (fin : p.active.Finite)

include realize hb fin in
theorem slabs : ∃ V : Family p (F.maps h o.P).system.Y (F.maps h o.P).system.f,
    ∀ i ∈ p.active, V.val i = F.slab (b i) := by
  let V := fun i => if i ∈ p.active then F.slab (b i) else ⊥
  have e (i : ℕ) (hi : i ∈ p.active) : V i = F.slab (b i) := if_pos hi
  refine ⟨⟨V,?_,?_,fun _ hi => if_neg hi⟩,e⟩
  · intro i hi
    change V i ≤ (p.room (F.maps h o.P).Y i).direction
    rw [Cost.rooms (full o realize) (F.spans h o.P o.two) fin hi,AffineSubspace.direction_top]
    exact le_top
  intro i x t edge
  rw [e i (p.route_left edge),e t (p.route_right edge)]
  change direction ((F.maps h o.P).f x) _ = _
  rw [SimInput.rotation]
  change (F.slab (b t)).map (F.turn (delta x)).toLinearEquiv.toLinearMap = _
  rw [hb.edge realize edge,rotate]

end Axes
end CutOverlaps.History.Junction.Border
end

/-! Invariant quotients which retain one axis in block zero retain the
same axis in every block. On every fibre the quotient report separates
all strings on these positions. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ : ℝ} {Ω : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (o : Data m k B N J ε τ (exponent B a) Ω)
    {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)
    (carrier : (F.maps h o.P).system.carrier p = ⊤) {V : Submodule ℝ E}

theorem live_all (s : (F.maps h o.P).system.stable p V)
    {j : Fin k} (live : F.side 0 j ∉ V) (t : Fin m) : F.side t j ∉ V := by
  intro bad
  let x := (Classical.arbitrary (A m k B o.P)).2
  have r : direction ((F.maps h o.P).f (-t,x)) V = V := s.2 _
  apply live
  rw [←r,SimInput.rotation]
  exact Submodule.mem_map.mpr ⟨F.side t j,bad,(F.turn_side (-t) t j).trans (by rw [neg_add_cancel])⟩

include carrier in
theorem inject {j : Fin m → Fin k} (live : ∀ t, F.side t (j t) ∉ V)
    (x : SideInfo m k B N) (n : ℕ) (z : Path (Fin B)) :
    Function.Injective (fun d =>
      (F.maps h o.P).system.observable p V n
        (observe o.P (assemble x (Ribbon.write (Sites.place o.P j n x) z d)))) := by
  let sites := Sites.place o.P j n x
  have hs := Sites.distinct o.P j n x
  intro d e eq
  have u := ((F.maps h o.P).system.observe_eq p V n _ _).mp eq 0
    (by rw [carrier]; exact AffineSubspace.mem_top _ _ _)
  have agree (i : Fin n) (hi : x ∉ Sites.selected o.P j i.val) :
      Ribbon.write sites z d i.val = Ribbon.write sites z e i.val := by
    have out : (i.val:ℤ) ∉ range sites := by
      rintro ⟨l,hl⟩
      apply hi
      rw [←hl]
      exact Sites.chosen _ _ _ _ _
    rw [Ribbon.write_out _ _ _ out,Ribbon.write_out _ _ _ out]
  have hit := F.reveal h o.P live x n _ _ agree u
  apply (Ribbon.code B _).symm.injective
  funext l
  exact (Ribbon.write_in sites hs z d l).symm.trans
    ((hit (Sites.index o.P j n x l)).trans (Ribbon.write_in sites hs z e l))

end Axes
end CutOverlaps.History.Junction.Border
end

/-! Conditional on the two endpoint states, the block of records fixes
the action on the quotient by the initial slab, as a map on all of E. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a : ℕ} [NeZero m]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (P : Finset (Record.Code N))

theorem endpoint (z : Tracks m k B N) (n : ℕ) (y : E) :
    points (F.maps h P).f (chunk n (observe P z)) y =
      points (F.maps h P).f (chunk n (observe P z)) 0 +
        ratio B a ^ n • F.turn ((z.2 0).1 - (z.2 n).1) y := by
  let s := fun i : ℕ => F.turn (z.2 i).1
  have step (i : ℕ) (_hi : i < n) :
      (F.maps h P).U (observe P z i) = s i * (s (i+1))⁻¹ := by
    simp only [maps,delta,observe,emit,s,Nat.cast_add,Nat.cast_one,turn_sub]
  rw [Peel.expand _ (r := ratio B a) (fun _ => rfl) _ s step y,
    Peel.expand _ (r := ratio B a) (fun _ => rfl) _ s step 0,
    map_zero,smul_zero,add_zero,turn_sub]
  simp only [s,Nat.cast_zero]

theorem agrees {n : ℕ} {x y : Tracks m k B N}
    (start : (x.2 0).1 = (y.2 0).1) (stop : (x.2 n).1 = (y.2 n).1)
    (record : block 0 n x.1 = block 0 n y.1) (z : E) :
    points (F.maps h P).f (chunk n (observe P x)) z -
      points (F.maps h P).f (chunk n (observe P y)) z ∈ F.slab (x.2 0).1 := by
  have e : F.turn ((x.2 0).1 - (x.2 n).1) = F.turn ((y.2 0).1 - (y.2 n).1) := by
    rw [start,stop]
  rw [F.endpoint h P x n z,F.endpoint h P y n z,e,add_sub_add_right_eq_sub,
    F.expand h P,F.expand h P,←smul_sub,←Finset.sum_sub_distrib]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  have r : x.1 i.val = y.1 i.val := by simpa [block] using congrFun record i
  rw [←smul_sub,term,term,←start,r,add_sub_add_left_eq_sub]
  exact (F.slab _).smul_mem _ ((F.slab _).sub_mem (F.fresh_mem P _ _ _) (F.fresh_mem P _ _ _))

end Axes
end CutOverlaps.History.Junction.Border
end

/-! The exact finite-block entropy charge follows by resampling the
selected positions conditionally and then integrating their count. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ : ℝ} {Ω : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (o : Data m k B N J ε τ (exponent B a) Ω)
    {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)
    (carrier : (F.maps h o.P).system.carrier p = ⊤) {V : Submodule ℝ E}

include realize carrier

theorem average {j : Fin m → Fin k} (live : ∀ t, F.side t (j t) ∉ V) (n : ℕ) :
    (∫ x, (Sites.count o.P j n x:ℝ) * Real.log B / Real.log 2 ∂sideLaw o.p) ≤
      Report.H p.μ ((F.maps h o.P).system.observable p V n) := by
  let R := (F.maps h o.P).system.observable p V n
  let L := Report.info p.μ R
  let ν := sideLaw o.p
  let μ := Ribbon.iid B
  let U := fun z : SideInfo m k B N × Path (Fin B) => observe o.P (assemble z.1 z.2)
  have paid : Integrable L p.μ := Peel.paid _ _ _ _
  have mp : MeasurePreserving U (ν.prod μ) p.μ := realize.comp (assemble_mp o.p)
  have it : Integrable (fun z => L (U z)) (ν.prod μ) := mp.integrable_comp_of_integrable paid
  have eq : (∫ z, L (U z) ∂ν.prod μ) = Report.H p.μ R := by
    rw [←integral_map mp.measurable.aemeasurable
      (show AEStronglyMeasurable L ((ν.prod μ).map U) from
        (Report.info_m p.μ R).aestronglyMeasurable),mp.map_eq]
    rfl
  rw [integral_prod _ it] at eq
  have pos := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae (Report.live p.μ R))
  refine le_trans ?_ eq.le
  refine integral_mono_ae (((Sites.count_integrable o.P j n o.p).mul_const _).div_const _)
    it.integral_prod_left ?_
  filter_upwards [pos,it.prod_right_ae] with x hx ix
  let b := B ^ Sites.count o.P j n x
  have unif (i : Fin b) : (Digit.flat b).real {i} = (Fintype.card (Fin b):ℝ)⁻¹ :=
    by rw [Fintype.card_fin,Sharp.Weight.rate]
  have r := Peel.resample (μ := p.μ) (R := R) (fun z => U (x,z)) unif
    (Ribbon.refresh (Sites.place o.P j n x) (Sites.distinct o.P j n x)) ix hx
    (Eventually.of_forall (F.inject h o carrier live x n))
  rw [Fintype.card_fin,show b = B^Sites.count o.P j n x from rfl,
    Nat.cast_pow,Real.log_pow] at r
  exact r

theorem transverse_speed (s : (F.maps h o.P).system.stable p V)
    {j : Fin k} (live : F.side 0 j ∉ V) :
    o.p.μ.real (good o.P) / k * Real.log B ≤ (F.maps h o.P).system.speed p V := by
  apply Peel.lower carrier s
  intro n _
  have l := F.average h o realize carrier (j := fun _ => j) (F.live_all h o s live) n
  rw [integral_div,integral_mul_const,div_le_iff₀ log_two_pos,Sites.expected] at l
  rwa [mul_comm _ (n:ℝ),←mul_assoc]

end Axes
end CutOverlaps.History.Junction.Border
end

/-! The endpoint charge of the actual compatible family is bounded, at
every finite length, by the information in the record block alone. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

theorem given_pull {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable I] [Countable J] {μ : Measure X} {ν : Measure Y} {u : X → Y}
    (mp : MeasurePreserving u μ ν) (R : Report Y I) (S : Report Y J) :
    Report.given μ (R.pull mp.measurable) (S.pull mp.measurable) = Report.given ν R S := by
  have e : (R.pull mp.measurable).pair (S.pull mp.measurable) =
      (R.pair S).pull mp.measurable := rfl
  simp only [Report.given,Report.conditionalInfo,e,Report.info_pull mp]
  have h := integral_map mp.measurable.aemeasurable
    (show AEStronglyMeasurable (Report.conditionalInfo ν R S) (μ.map u) from
      ((Report.info_m ν (R.pair S)).sub (Report.info_m ν S)).aestronglyMeasurable)
  rw [mp.map_eq] at h
  exact h.symm

variable {m k B N a J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ : ℝ} {Ω : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (o : Data m k B N J ε τ (exponent B a) Ω)
    {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)
    {b : ℕ → Fin m} (hb : Identifies o p b)
    (V : Family p (F.maps h o.P).system.Y (F.maps h o.P).system.f)
    (hv : ∀ i ∈ p.active, V.val i = F.slab (b i))

include realize hb hv

theorem charge (n : ℕ) : ((F.maps h o.P).system.scheme V).charge p.μ n ≤
    Report.H o.p.μ (Scheme.raw (Letter m k B N) n) := by
  let d := (F.maps h o.P).system.scheme V
  have fst : MeasurePreserving Prod.fst (input o.p) o.p.μ := measurePreserving_fst
  rw [Scheme.charge,←given_pull realize,←Report.h_pull fst]
  refine Report.conditional_finer (Report.uniform _ _).1 (Report.uniform _ _).1 ?_
  filter_upwards [hb,hb.at_time n] with x hx tx
  filter_upwards [hb,hb.at_time n,realize.quasiMeasurePreserving.ae p.active_ae]
    with y hy ty active ends record
  change Scheme.ends p n (observe o.P y) = Scheme.ends p n (observe o.P x) at ends
  change block 0 n y.1 = block 0 n x.1 at record
  have l : (y.2 0).1 = (x.2 0).1 :=
    hy.symm.trans ((congrArg b (congrArg Prod.fst ends)).trans hx)
  have r : (y.2 n).1 = (x.2 n).1 :=
    ty.symm.trans ((congrArg b (congrArg Prod.snd ends)).trans tx)
  apply (d.representative_eq n ends).mpr
  apply d.same_iff.mpr
  intro z _
  change _ ∈ V.val (p.state (observe o.P y))
  rw [hv _ active,hy]
  exact F.agrees h o.P l r record z

theorem rate_upper (proof : (F.maps h o.P).system.Conclusion p) :
    (F.maps h o.P).system.rate V ≤ exponent B a := by
  refine le_of_tendsto_of_tendsto (proof.rate V) o.joint_rate
    (Eventually.of_forall fun n => ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (F.charge h o realize hb V hv n) log_two_pos.le) (Nat.cast_nonneg n)

end Axes
end CutOverlaps.History.Junction.Border
end

/-! The ordinary minimum is the ambient dimension. For a proper kernel,
either the common coordinate alone pays its missing dimension or the
transverse cost already pays for the whole space. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

open Module Similarities

variable {m k B N a J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ : ℝ} {Ω : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (P : Finset (Record.Code N))
theorem chi (p : Law (A m k B P)) :
    Trip.chi p (F.maps h P).system.ρ = exponent B a := by
  change (∫ _ : Path (A m k B P), exponent B a ∂p.μ) = _
  rw [integral_const,probReal_univ,one_smul]

variable (o : Data m k B N J ε τ (exponent B a) Ω)
    {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)

include realize in
theorem ordinary (hd : finrank ℝ E = m*k+1) (high : 1/(N:ℝ)+2*τ < 1/2)
    (fin : p.active.Finite) : Cost.B p (F.maps h o.P).system = finrank ℝ E := by
  have f := full o realize
  have a := F.spans h o.P o.two
  have c := Cost.carrier f a fin
  have e := Cost.ambient f a fin
  apply le_antisymm (Cost.capped e)
  obtain ⟨V,_,stable,price⟩ := (Cost.ordinary e).1
  rw [←price]
  by_cases top : V = ⊤
  · subst V
    simp [Cost.top_rate e,dimension]
  rw [F.chi,hd]
  simp only [dimension,finrank_bot,Nat.cast_zero,sub_zero]
  rcases F.split h o.P stable top with ⟨j,hj⟩|⟨ht,hc⟩
  · apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [le_div_iff₀ h.exponent_pos]
    refine h.paid.trans (le_trans ?_ (F.transverse_speed h o realize c stable hj))
    have pm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
    have pk := NeZero.pos k
    have pb : (1:ℝ) ≤ B := by exact_mod_cast NeZero.pos B
    have l : (1:ℝ)/(2*m) ≤ o.p.μ.real (good o.P) :=
      (one_div_le_one_div_of_le (by norm_num) (show (2:ℝ) ≤ 2*m by linarith only [pm])).trans
        (frequency o high).le
    rw [gain,show Real.log B / (2*m*k) = (1/(2*m) / (k:ℝ)) * Real.log B by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l (by positivity))
      (Real.log_nonneg pb)
  · rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.cast_le.mpr (F.transverse_rank V ht))
      ((one_le_div h.exponent_pos).mpr (F.common_speed h o realize c ht hc stable))

end Axes
end CutOverlaps.History.Junction.Border
end

/-! The compatible slab candidate and the integer lower bound meet.
In particular, the endpoint rate of this candidate must equal the
Lyapunov exponent, rather than merely being bounded above by it. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

open Module Similarities

variable {m k B N a J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ : ℝ} {Ω : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (o : Data m k B N J ε τ (exponent B a) Ω)
    {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)

include realize

theorem candidate (high : 1/(N:ℝ)+2*τ < 1/2) (fin : p.active.Finite)
    (proof : (F.maps h o.P).system.Conclusion p) :
    ∃ V : Family p (F.maps h o.P).system.Y (F.maps h o.P).system.f,
      (∀ i ∈ p.active, finrank ℝ (V.val i) = k) ∧
      (F.maps h o.P).system.rate V ≤ exponent B a ∧
      Cost.actual p (F.maps h o.P).system ≤
        (k:ℝ) + (F.maps h o.P).system.rate V / exponent B a := by
  obtain ⟨b,hb⟩ := labels o realize high
  obtain ⟨V,hv⟩ := F.slabs h o realize hb fin
  have rank (i : ℕ) (hi : i ∈ p.active) : finrank ℝ (V.val i) = k := by
    rw [hv i hi,slab_rank]
  refine ⟨V,rank,F.rate_upper h o realize hb V hv proof,?_⟩
  obtain ⟨x,hx⟩ := p.active_ae.exists
  apply (proof.least _ hx).2
  exact ⟨V,by rw [dimension,rank _ hx,F.chi]⟩

theorem dimension (hd : finrank ℝ E = m*k+1) (high : 1/(N:ℝ)+2*τ < 1/2)
    (count : p.active.Finite ∧ p.active.ncard = m)
    (proof : (F.maps h o.P).system.Conclusion p)
    (ordinary : Cost.B p (F.maps h o.P).system = finrank ℝ E) :
    Cost.actual p (F.maps h o.P).system = (k:ℝ)+1 ∧
    ∃ V : Family p (F.maps h o.P).system.Y (F.maps h o.P).system.f,
      (∀ i ∈ p.active, finrank ℝ (V.val i) = k) ∧ (F.maps h o.P).system.rate V = exponent B a := by
  have lower := (Cost.bounds (full o realize) (F.spans h o.P o.two) count.1 proof).lower ordinary
  rw [count.2,hd] at lower
  have pm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have l : k < ⌈((m*k+1:ℕ):ℝ) / m⌉₊ := by
    rw [Nat.lt_ceil,lt_div_iff₀ pm,Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_comm]
    exact lt_add_one _
  have low : (k:ℝ)+1 ≤ Cost.actual p (F.maps h o.P).system :=
    le_trans (by exact_mod_cast (show k+1 ≤ ⌈((m*k+1:ℕ):ℝ) / m⌉₊ from l)) lower
  obtain ⟨V,rank,cost,up⟩ := F.candidate h o realize high count.1 proof
  exact ⟨le_antisymm (up.trans (add_le_add le_rfl ((div_le_one h.exponent_pos).mpr cost))) low,
    V,rank,le_antisymm cost ((one_le_div h.exponent_pos).mp
      (le_of_add_le_add_left (low.trans up)))⟩

end Axes
end CutOverlaps.History.Junction.Border
end

/-! Equality in dimension mk+1. All inputs of the geometric part now
refer to the actual record process and its visible law. The compatible
dimension formula is invoked directly on the constructed similarities. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

open Module

variable {m k B N a J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ : ℝ} {Ω : ℝ → ℝ}

theorem geometry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : finrank ℝ E = m*k+1)
    (h : Scale m k N B a) (o : Data m k B N J ε τ (exponent B a) Ω)
    (high : 1/(N:ℝ)+2*τ < 1/2)
    {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)
    (count : p.active.Finite ∧ p.active.ncard = m) :
    ∃ g : SimInput (A m k B o.P) E,
    Function.Injective g.f ∧ Cost.Spans g ∧ Cost.Full p ∧
    (∀ x, g.r x = (a:ℝ)/(B+1)) ∧ Cost.B p g.system = finrank ℝ E ∧
      Cost.actual p g.system = (k:ℝ)+1 := by
  let F := axes hd
  let g := F.maps h o.P
  have ordinary := F.ordinary h o realize hd high count.1
  exact ⟨g,F.injective h o.P,F.spans h o.P o.two,full o realize,fun _ => rfl,ordinary,
    (F.dimension h o realize hd high count (g.compatible p) ordinary).1⟩

end CutOverlaps.History.Junction.Border
end
