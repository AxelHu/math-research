import PeakCoeff.Link.LimitCone
import PeakCoeff.Link.ClockSemigroup

/-! Common integer coordinates for the whole peak space. Only the
frequency maps are restricted. Their adjoints are the generators of
the primal group, avoiding any choice of extensions to the complement. -/

noncomputable section
namespace PeakLink
open PeakBridge PeakFlat.DiscreteLogarithmicClock PeakFlat.ScaledSimilarityClosure
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

structure Presentation (T : PeakSystem I V) (G : Type*) [Group G] where
  C : ClockSemigroup G
  S : ScaledAction G (peakSpace T)
  gen : I → G
  gen_closure : C.S = Submonoid.closure (Set.range gen)
  gen_time : ∀ i, 0 < C.time (gen i)
  gen_scale : ∀ i, S.scale (gen i) = T.r i
  gen_action : ∀ i, ∀ x : peakSpace T, ((S.rep (gen i)).adjoint x : V) = T.L i x
  ratio : ∀ g, adjointRatio (S.rep g) (S.scale g)
  step : G
  step_time : C.time step = 1
  step_lt : S.scale step < 1
  antitone : ∀ g h, C.time g ≤ C.time h → S.scale h ≤ S.scale g

theorem separated_maps (T : PeakSystem I V)
    (S : ScaledAction G (peakSpace T)) {B : ℝ} (hB : 0 < B)
    (hsep : ∀ u ∈ limits T, T.Separated u B)
    (hinj : Function.Injective S.rep) (hR : ∀ a, adjointRatio (S.rep a) (S.scale a))
    (g : I → G)
    (hrep : ∀ i, ∀ x : peakSpace T, ((S.rep (g i)).adjoint x : V)=T.L i x)
    (a : G) (ha : a ∈ Submonoid.closure (Set.range g))
    (b : G) (hb : b ∈ Submonoid.closure (Set.range g)) (hn : S.Near B a b) : a=b := by
  let W := peakSpace T
  obtain ⟨f,hf,hfa⟩ := T.lift_positive W S g hrep ha
  obtain ⟨k,hk,hkb⟩ := T.lift_positive W S g hrep hb
  apply hinj
  apply ContinuousLinearMap.adjoint.injective
  ext x
  rw [hfa,hkb]
  have hx : (x:V) ∈ Submodule.span ℝ (limits T) := x.property
  generalize (x : V) = z at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz =>
    exact T.agree_on_orbit W S hB (hsep z hz) (hR a) hn hf hk hfa hkb
      ⟨z,Submodule.subset_span hz⟩ ⟨1,T.positive.one_mem,rfl⟩
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

theorem present (T : PeakSystem I V) (S : ScaledAction G (peakSpace T))
    (g : I → G) (hgen : Subgroup.closure (Set.range g)=⊤)
    (hinj : Function.Injective S.rep) (hR : ∀ a, adjointRatio (S.rep a) (S.scale a))
    (hscale : ∀ i, S.scale (g i) = T.r i)
    (hrep : ∀ i, ∀ x : peakSpace T, ((S.rep (g i)).adjoint x : V)=T.L i x) :
    Nonempty (Presentation T G) := by
  let P := Submonoid.closure (Set.range g)
  have htop : Subgroup.closure (P : Set G)=⊤ :=
    top_unique (hgen.ge.trans (Subgroup.closure_mono Submonoid.subset_closure))
  obtain ⟨B,hB,hsep⟩ := limits_separated T
  have hpos := separated_maps T S hB hsep hinj hR g hrep
  have hall := S.group_separated P htop hB hpos
  haveI := S.discrete_log hB hall
  have hl (i : I) : 0 < Multiplicative.toAdd (S.logScale (g i)) := by
    apply neg_pos.mpr
    apply Real.log_neg (S.pos _)
    rw [hscale]
    exact (T.upper i).trans_lt T.β_lt
  obtain ⟨i₀⟩ := T.nonempty
  obtain ⟨τ,c,A,hτ,_,hA,hLaw⟩ := exists_discrete_logarithmic_clock S.logScale _ (hl i₀)
  let f (a : G) := Multiplicative.toAdd (c a)
  have h1 : f 1=0 := congrArg Multiplicative.toAdd (map_one c)
  have hm (a b : G) : f (a*b)=f a+f b := congrArg Multiplicative.toAdd (map_mul c a b)
  have ht : f A=1 := congrArg Multiplicative.toAdd hA
  have hf (i : I) : 0 < f (g i) := by
    have h := hl i
    rw [hLaw] at h
    have hu : 0 < (f (g i) : ℝ) := pos_of_mul_pos_right h hτ.le
    exact_mod_cast hu
  let ρ (k : ℤ) := Real.exp (-(τ*(k:ℝ)))
  have hρ : Antitone ρ := by
    intro a b hab
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hab : (a:ℝ) ≤ (b:ℝ)) hτ.le))
  have hr (x : G) : S.scale x=ρ (f x) := by rw [← S.recover_scale,hLaw]
  have hn (x : G) (hx : x ∈ P) : 0 ≤ f x := by
    change x ∈ Submonoid.closure (Set.range g) at hx
    induction hx using Submonoid.closure_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact (hf i).le
    | one => exact h1.ge
    | mul a b _ _ ha hb => rw [hm]; exact add_nonneg ha hb
  have hfin (a b : ℤ) : {x | a ≤ f x ∧ f x ≤ b}.Finite := by
    apply (S.finite_interval hB hall (show 0<ρ b from Real.exp_pos _) (ρ a)).subset
    intro x hx
    change ρ b ≤ S.scale x ∧ S.scale x ≤ ρ a
    rw [hr]
    exact ⟨hρ hx.2,hρ hx.1⟩
  let C : ClockSemigroup G := {
    S := P
    time := f
    time_one := h1
    time_mul := hm
    nonneg := hn
    positive := ⟨_,Submonoid.subset_closure ⟨i₀,rfl⟩,hf i₀⟩
    finite := hfin
    clear := S.clear_denominator P htop hB hpos
    meet := fun a ha b hb he => S.powers_meet P hB hpos a b ha hb (by rw [hr,hr,he])
  }
  refine ⟨C,S,g,rfl,hf,hscale,hrep,hR,A,ht,?_,?_⟩
  · rw [hr,ht]
    simp only [ρ,Int.cast_one,mul_one]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  · intro a b hab
    rw [hr,hr]
    exact hρ hab

theorem exists_presentation (T : PeakSystem I V) {x : ℕ → V} (hx : T.Extremal x) :
    ∃ H : Subgroup (peakSpace T →L[ℝ] peakSpace T)ˣ, Nonempty (Presentation T H) := by
  obtain ⟨u,hu,hu'⟩ := unit_limit T hx
  let W := peakSpace T
  haveI : Nontrivial W := by
    refine ⟨⟨⟨u,Submodule.subset_span hu⟩,0,?_⟩⟩
    intro he
    have hu0 : u=0 := congrArg Subtype.val he
    simp [hu0] at hu'
  let L (i : I) := ((T.L i).comp W.subtypeL).codRestrict W
    (fun y => preserved T i y.property)
  have hratio (i : I) : adjointRatio (L i).adjoint (T.r i) := by
    intro z
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact T.ratio i z
  obtain ⟨H,g,S,hgen,hinj,hrep,hsc,hR⟩ :=
    similarity_group (fun i => (L i).adjoint) T.r
      (fun i => T.a_pos.trans_le (T.lower i)) hratio
  refine ⟨H,present T S g hgen hinj hR hsc ?_⟩
  intro i z
  have h : ∀ y : W, ((S.rep (g i)).adjoint y : V)=T.L i y := by
    intro y
    rw [hrep,ContinuousLinearMap.adjoint_adjoint]
    rfl
  exact h z

end PeakLink
