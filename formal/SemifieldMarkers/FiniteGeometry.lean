import SemifieldMarkers.ProgressionApplications
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Quotient.Card

namespace SemifieldMarkers.FiniteGeometry

open scoped LinearAlgebra.Projectivization
open Module

variable {k U V Z W : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [AddCommGroup W] [Module k W]

abbrev Directions (H : Submodule k U) := ℙ k H

noncomputable def direction {H : Submodule k U} (i : Directions H) : U :=
  (i.rep : U)

theorem direction_ne_zero {H : Submodule k U} (i : Directions H) : direction i ≠ 0 :=
  fun h => i.rep_nonzero (Subtype.ext h)

theorem direction_unique {H : Submodule k U} (i j : Directions H) (b d : k)
    (hb : b ≠ 0) (_hd : d ≠ 0) (he : b • direction i = d • direction j) : i=j := by
  rw [← i.mk_rep,← j.mk_rep,Projectivization.mk_eq_mk_iff']
  have hs : (d/b) • direction j = direction i := by
    calc
      _ = b⁻¹ • (d • direction j) := by rw [smul_smul]; congr 1; rw [div_eq_mul_inv,mul_comm]
      _ = _ := by rw [← he,smul_smul,inv_mul_cancel₀ hb,one_smul]
  exact ⟨d/b,Subtype.ext hs⟩

abbrev LineQuot (h : U) := U ⧸ (k ∙ h)

noncomputable def origin {h : U} (l : LineQuot (k := k) h) : U :=
  ((k ∙ h).mkQ_surjective l).choose

@[simp] theorem quot_origin {h : U} (l : LineQuot (k := k) h) :
    (k ∙ h).mkQ (origin l) = l :=
  ((k ∙ h).mkQ_surjective l).choose_spec

noncomputable def lineAt {h : U} (l : LineQuot (k := k) h) (t : k) : U :=
  origin l + t • h

@[simp] theorem line_at_quot {h : U} (l : LineQuot (k := k) h) (t : k) :
    (k ∙ h).mkQ (lineAt l t) = l := by
  have h0 : (k ∙ h).mkQ h = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact Submodule.mem_span_singleton_self h
  rw [lineAt,map_add,map_smul,quot_origin,h0,smul_zero,add_zero]

theorem line_at_injective {h : U} (hh : h ≠ 0) (l : LineQuot (k := k) h) :
    Function.Injective (lineAt l) := by
  intro b d he
  have hbd : (b-d) • h = 0 := by rw [sub_smul,add_left_cancel he,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hbd).resolve_right hh)

theorem line_at_add {h : U} (l : LineQuot (k := k) h) (b d : k) :
    lineAt l (b+d) = lineAt l b + d • h := by simp [lineAt,add_smul,add_assoc]

theorem line_at_sub {h : U} (l : LineQuot (k := k) h) (b d : k) :
    lineAt l (b-d) = lineAt l b - d • h := by simp [lineAt,sub_smul,add_sub_assoc]

noncomputable def lineEquiv (h : U) (hh : h ≠ 0) : (LineQuot (k := k) h × k) ≃ U := by
  refine Equiv.ofBijective (fun x => lineAt x.1 x.2) ⟨?_,?_⟩
  · rintro ⟨l,b⟩ ⟨l',d⟩ hEq
    have hL : l=l' := by simpa only [line_at_quot] using congrArg (k ∙ h).mkQ hEq
    subst l'
    exact Prod.ext rfl (line_at_injective hh l hEq)
  · intro y
    let l := (k ∙ h).mkQ y
    have hm : y-origin l ∈ k ∙ h := by
      rw [← Submodule.ker_mkQ (k ∙ h),LinearMap.mem_ker,map_sub,quot_origin]
      exact sub_self _
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨(l,t),by simp [lineAt,ht]⟩

theorem line_count [Finite U] [Finite k] (h : U) (hh : h ≠ 0) :
    Nat.card (LineQuot (k := k) h) * Nat.card k = Nat.card U := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (lineEquiv h hh)

theorem direction_count {H : Submodule k U} :
    Nat.card (Directions H) * (Nat.card k-1) = Nat.card H-1 :=
  (Projectivization.card k H).symm

section Geometry

variable [FiniteDimensional k V] [FiniteDimensional k W]

noncomputable def upperCentre (B : V →ₗ[k] V →ₗ[k] W) (F : U →ₗ[k] U →ₗ[k] Z)
    (J : U →ₗ[k] V) (L : Z →ₗ[k] W) (C : U →ₗ[k] W)
    (hJ : Function.Injective J) (hd : finrank k V = finrank k W)
    (hB : ∀ v x, v ≠ 0 → x ≠ 0 → B v x ≠ 0) (y h : U) (hh : h ≠ 0) : V :=
  (midpoint_exists_unique B F J L C hJ hd hB y h hh).choose

theorem upper_centre_eq (B : V →ₗ[k] V →ₗ[k] W) (F : U →ₗ[k] U →ₗ[k] Z)
    (J : U →ₗ[k] V) (L : Z →ₗ[k] W) (C : U →ₗ[k] W)
    (hJ : Function.Injective J) (hd : finrank k V = finrank k W)
    (hB : ∀ v x, v ≠ 0 → x ≠ 0 → B v x ≠ 0) (y h : U) (hh : h ≠ 0) :
    B (J h) (upperCentre B F J L C hJ hd hB y h hh) = L (F h y)+C h :=
  (midpoint_exists_unique B F J L C hJ hd hB y h hh).choose_spec.1

theorem upper_centre_scale (B : V →ₗ[k] V →ₗ[k] W) (F : U →ₗ[k] U →ₗ[k] Z)
    (J : U →ₗ[k] V) (L : Z →ₗ[k] W) (C : U →ₗ[k] W)
    (hJ : Function.Injective J) (hd : finrank k V = finrank k W)
    (hB : ∀ v x, v ≠ 0 → x ≠ 0 → B v x ≠ 0) (y h : U) (hh : h ≠ 0)
    (a : k) (ha : a ≠ 0) :
    upperCentre B F J L C hJ hd hB y (a • h) (smul_ne_zero ha hh) =
      upperCentre B F J L C hJ hd hB y h hh := by
  apply (midpoint_exists_unique B F J L C hJ hd hB y h hh).choose_spec.2
  exact (midpoint_scale B F J L C _ y h a ha).mp (upper_centre_eq B F J L C hJ hd hB y _ _)

end Geometry


/-- The actual two nonsingular symmetric products and the embedded
lower graph. These premises are those used for the geometric counting. -/
structure Graphs (k U V Z W : Type*) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
    [AddCommGroup W] [Module k W] where
  H : Submodule k U
  F : U →ₗ[k] U →ₗ[k] Z
  B : V →ₗ[k] V →ₗ[k] W
  J : U →ₗ[k] V
  L : Z →ₗ[k] W
  C : U →ₗ[k] W
  hsymF : ∀ x y, F x y = F y x
  hsymB : ∀ x y, B x y = B y x
  hF : ∀ h y, h ≠ 0 → y ≠ 0 → F h y ≠ 0
  hB : ∀ h x, h ≠ 0 → x ≠ 0 → B h x ≠ 0
  hJ : Function.Injective J
  hL : Function.Injective L
  hdim : finrank k V = finrank k W
  h2 : (2:k) ≠ 0

variable (g : Graphs k U V Z W)

def lowPoint (y : U) : V × W := lowGraph g.F g.J g.L g.C y
def highPoint (x : V) : V × W := (x,g.B x x)

noncomputable def centre [FiniteDimensional k V] [FiniteDimensional k W]
    (i : Directions g.H) (y : U) : V :=
  upperCentre g.B g.F g.J g.L g.C g.hJ g.hdim g.hB y (direction i) (direction_ne_zero i)

def MarkChart (q : ℕ) :=
  Σ i : Directions g.H, LineQuot (k := k) (direction i) × Fin q

noncomputable instance (H : Submodule k U) [Finite U] : Fintype (Directions H) :=
  Fintype.ofFinite _

noncomputable instance [Finite U] (h : U) : Fintype (LineQuot (k := k) h) :=
  @Fintype.ofFinite _ (Finite.of_surjective _ (k ∙ h).mkQ_surjective)

noncomputable instance [Finite U] (q : ℕ) : Fintype (MarkChart g q) := by
  unfold MarkChart
  infer_instance

theorem lowDiff_first (h y : U) (b : k) :
    (lowPoint g (y+b • h) - lowPoint g (y-b • h)).1 = g.J ((2*b) • h) := by
  change g.J (y+b • h) - g.J (y-b • h) = _
  rw [← map_sub]
  congr 1
  module

theorem matching_pair [FiniteDimensional k V] [FiniteDimensional k W]
    (i : Directions g.H) (y : U) (b : k) :
    lowPoint g (y+b • direction i) - lowPoint g (y-b • direction i) =
      highPoint g (centre g i y+b • g.J (direction i)) -
        highPoint g (centre g i y-b • g.J (direction i)) := by
  apply Prod.ext
  · rw [lowDiff_first]
    change g.J ((2 * b) • direction i) =
      (centre g i y + b • g.J (direction i)) - (centre g i y-b • g.J (direction i))
    rw [map_smul]
    module
  · exact (matched_step g.B g.F g.L g.C g.hsymB g.hsymF _ _ _ _ b
      (upper_centre_eq g.B g.F g.J g.L g.C g.hJ g.hdim g.hB y (direction i) (direction_ne_zero i))).symm

section Marks

open SemifieldMarkers.Progressions

variable {p a b t s q : ℕ} [Fact p.Prime]
variable [Algebra (ZMod p) k] [Module (ZMod p) V] [IsScalarTower (ZMod p) k V]
variable [FiniteDimensional k V] [FiniteDimensional k W]

/-- The scalar field and the larger graph's input space are given
prime-field coordinates. Filters and labels are expressed in these coordinates. -/
structure Marking (p a b t s q : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    [Module (ZMod p) V] where
  scalar : Vec p b ≃ₗ[ZMod p] k
  upper : Vec p a ≃ₗ[ZMod p] V
  keepLow : Set U
  lowLabels : U → Fin q
  keepHigh : Set (Fin t → ZMod p)
  Theta : Fin t → MvPolynomial (Fin a) (ZMod p)
  Psi : Fin s → MvPolynomial (Fin a) (ZMod p)

variable (cfg : Marking (k := k) (U := U) (V := V) p a b t s q)

noncomputable def chartPoint (c : MarkChart g q) (v : Vec p b) : U :=
  lineAt c.2.1 (cfg.scalar v)

omit [IsScalarTower (ZMod p) k V] [FiniteDimensional k V] [FiniteDimensional k W] in
theorem chart_point_add (c : MarkChart g q) (v d : Vec p b) :
    chartPoint g cfg c (v+d) = chartPoint g cfg c v + cfg.scalar d • direction c.1 := by
  rw [chartPoint,map_add,line_at_add,chartPoint]

omit [IsScalarTower (ZMod p) k V] [FiniteDimensional k V] [FiniteDimensional k W] in
theorem chart_point_sub (c : MarkChart g q) (v d : Vec p b) :
    chartPoint g cfg c (v-d) = chartPoint g cfg c v - cfg.scalar d • direction c.1 := by
  rw [chartPoint,map_sub,line_at_sub,chartPoint]

noncomputable def highOf (c : MarkChart g q) (v : Vec p b) : Vec p a :=
  cfg.upper.symm (centre g c.1 (chartPoint g cfg c v))

noncomputable def filterOf (v : V) : Fin t → ZMod p :=
  fun i => MvPolynomial.eval (cfg.upper.symm v) (cfg.Theta i)

noncomputable def labelOf (v : V) : Fin s → ZMod p :=
  fun i => MvPolynomial.eval (cfg.upper.symm v) (cfg.Psi i)

noncomputable def picked (c : MarkChart g q) : Set (Vec p b) :=
  {v | chartPoint g cfg c v ∈ cfg.keepLow ∧ cfg.lowLabels (chartPoint g cfg c v) = c.2.2 ∧
    filterOf cfg (centre g c.1 (chartPoint g cfg c v)) ∈ cfg.keepHigh}

noncomputable instance (c : MarkChart g q) : Fintype (picked g cfg c) := Fintype.ofFinite _

noncomputable def stepLin (i : Directions g.H) :
    Vec p b →ₗ[ZMod p] Vec p a :=
  cfg.upper.symm.toLinearMap.comp
    ((((LinearMap.id : k →ₗ[k] k).smulRight (g.J (direction i))).restrictScalars (ZMod p)).comp
      cfg.scalar.toLinearMap)

omit [FiniteDimensional k V] [FiniteDimensional k W] in
@[simp] theorem stepLin_val (i : Directions g.H) (v : Vec p b) :
    stepLin g cfg i v = cfg.upper.symm (cfg.scalar v • g.J (direction i)) := rfl

noncomputable def Common : Set (V × W) :=
  {z | z ≠ 0 ∧ (∃ h : g.H, z.1 = g.J h.val) ∧
    (∃ l r : U, l ∈ cfg.keepLow ∧ r ∈ cfg.keepLow ∧ cfg.lowLabels l = cfg.lowLabels r ∧
      lowPoint g l - lowPoint g r = z) ∧
    (∃ l r : V, filterOf cfg l ∈ cfg.keepHigh ∧ filterOf cfg r ∈ cfg.keepHigh ∧
      labelOf cfg l = labelOf cfg r ∧ highPoint g l - highPoint g r = z) }

noncomputable def GoodLocal (c : MarkChart g q) :=
  LineMatches (picked g cfg c) (fun x => highOf g cfg c x.val) (stepLin g cfg c.1) cfg.Theta cfg.Psi

theorem good_local_is_common (c : MarkChart g q) (e : GoodLocal g cfg c) :
    let y := chartPoint g cfg c e.val.1.val
    let h := direction c.1
    let z := cfg.scalar e.val.2
    lowPoint g (y+z • h) - lowPoint g (y-z • h) ∈ Common g cfg := by
  classical
  dsimp only
  let y := chartPoint g cfg c e.val.1.val
  let i := c.1
  let h := direction i
  let b' := cfg.scalar e.val.2
  let x := centre g i y
  rcases e.property with ⟨hv,hl,hr,hfl,hfr,hlab⟩
  have hb' : b' ≠ 0 := fun e0 => hv (cfg.scalar.injective (e0.trans cfg.scalar.map_zero.symm))
  have hf₁ : filterOf cfg (x+b' • g.J h)=filterOf cfg x := by
    funext i'
    simpa only [filterOf,highOf,stepLin_val,map_add] using hfl i'
  have hf₂ : filterOf cfg (x-b' • g.J h)=filterOf cfg x := by
    funext i'
    simpa only [filterOf,highOf,stepLin_val,map_sub] using hfr i'
  have hs : labelOf cfg (x+b' • g.J h)=labelOf cfg (x-b' • g.J h) := by
    funext i'
    simpa only [labelOf,highOf,stepLin_val,map_add,map_sub] using hlab i'
  have hk : filterOf cfg x ∈ cfg.keepHigh := e.val.1.property.2.2
  have hlow (v : Vec p b) (hv : v ∈ picked g cfg c) :
      chartPoint g cfg c v ∈ cfg.keepLow ∧ cfg.lowLabels (chartPoint g cfg c v)=c.2.2 :=
    ⟨hv.1,hv.2.1⟩
  have hd₁ := hlow _ hl
  have hd₂ := hlow _ hr
  rw [chart_point_add] at hd₁
  rw [chart_point_sub] at hd₂
  have hfirst := lowDiff_first g h y b'
  refine ⟨?_,⟨(2*b') • i.rep,hfirst⟩,⟨y+b' • h,y-b' • h,hd₁.1,hd₂.1,hd₁.2.trans hd₂.2.symm,rfl⟩,
    ⟨x+b' • g.J h,x-b' • g.J h,hf₁.symm ▸ hk,hf₂.symm ▸ hk,hs,(matching_pair g i y b').symm⟩⟩
  intro eq
  have hJ : g.J ((2*b') • h) = 0 := hfirst.symm.trans (congrArg Prod.fst eq)
  have hh : (2*b') • h = 0 := g.hJ (hJ.trans g.J.map_zero.symm)
  exact smul_ne_zero (mul_ne_zero g.h2 hb') (direction_ne_zero i) hh


noncomputable def sendDiff (e : Σ c : MarkChart g q, GoodLocal g cfg c) : Common g cfg :=
  ⟨_,good_local_is_common g cfg e.1 e.2⟩

omit [IsScalarTower (ZMod p) k V] [FiniteDimensional k V] [FiniteDimensional k W] in
theorem chart_point_injective (c : MarkChart g q) : Function.Injective (chartPoint g cfg c) :=
  (line_at_injective (direction_ne_zero c.1) c.2.1).comp cfg.scalar.injective

theorem sendDiff_injective : Function.Injective (sendDiff g cfg) := by
  rintro ⟨⟨i,l,j⟩,e⟩ ⟨⟨i',l',j'⟩,e'⟩ hd
  have hv (v : Vec p b) (hv : v ≠ 0) : cfg.scalar v ≠ 0 :=
    fun h0 => hv (cfg.scalar.injective (h0.trans cfg.scalar.map_zero.symm))
  have hd' := low_difference_unique g.F g.J g.L g.C g.hsymF g.hF g.hJ g.hL g.h2 direction
    direction_ne_zero direction_unique i i'
    (chartPoint g cfg ⟨i,l,j⟩ e.val.1.val)
    (chartPoint g cfg ⟨i',l',j'⟩ e'.val.1.val)
    (cfg.scalar e.val.2) (cfg.scalar e'.val.2) (hv _ e.property.1) (hv _ e'.property.1)
    (congrArg Subtype.val hd)
  obtain ⟨rfl,hy,hb'⟩ := hd'
  have hl : l=l' := by
    simpa only [chartPoint,line_at_quot] using congrArg (k ∙ direction i).mkQ hy
  subst l'
  have hj : j=j' :=
    e.val.1.property.2.1.symm.trans
      ((congrArg cfg.lowLabels hy).trans e'.val.1.property.2.1)
  subst j'
  exact congrArg (fun v : GoodLocal g cfg ⟨i,l,j⟩ => (⟨⟨i,l,j⟩,v⟩ : Σ c, GoodLocal g cfg c)) <| Subtype.ext <| Prod.ext
    (Subtype.ext ((chart_point_injective g cfg ⟨i,l,j⟩) hy)) (cfg.scalar.injective hb')

noncomputable def GoodCentre : Set (Directions g.H × U) :=
  {iy | iy.2 ∈ cfg.keepLow ∧ filterOf cfg (centre g iy.1 iy.2) ∈ cfg.keepHigh}

noncomputable def sendCentre (e : Σ c : MarkChart g q, picked g cfg c) : GoodCentre g cfg :=
  ⟨(e.1.1,chartPoint g cfg e.1 e.2.val),e.2.property.1,e.2.property.2.2⟩

omit [IsScalarTower (ZMod p) k V] in
theorem sendCentre_bijective : Function.Bijective (sendCentre g cfg) := by
  constructor
  · rintro ⟨⟨i,l,j⟩,e⟩ ⟨⟨i',l',j'⟩,e'⟩ he
    have hi : i=i' := congrArg (fun z : GoodCentre g cfg => z.val.1) he
    subst i'
    have hy : chartPoint g cfg ⟨i,l,j⟩ e.val = chartPoint g cfg ⟨i,l',j'⟩ e'.val :=
      congrArg (fun z : GoodCentre g cfg => z.val.2) he
    have hl : l=l' := by
      simpa only [chartPoint,line_at_quot] using congrArg (k ∙ direction i).mkQ hy
    subst l'
    have hj : j=j' := e.property.2.1.symm.trans ((congrArg cfg.lowLabels hy).trans e'.property.2.1)
    subst j'
    exact congrArg (fun v : picked g cfg ⟨i,l,j⟩ => (⟨⟨i,l,j⟩,v⟩ : Σ c, picked g cfg c))
      (Subtype.ext ((chart_point_injective g cfg ⟨i,l,j⟩) hy))
  · intro y
    let i := y.val.1
    obtain ⟨⟨l,z⟩,hz⟩ := (lineEquiv (k := k) (direction i) (direction_ne_zero i)).surjective y.val.2
    change lineAt l z = y.val.2 at hz
    let c : MarkChart g q := ⟨i,l,cfg.lowLabels y.val.2⟩
    let v := cfg.scalar.symm z
    have hpt : chartPoint g cfg c v = y.val.2 := by
      simpa only [chartPoint,c,v,LinearEquiv.apply_symm_apply] using hz
    have hv : v ∈ picked g cfg c := by
      change chartPoint g cfg c v ∈ cfg.keepLow ∧ cfg.lowLabels (chartPoint g cfg c v) = c.2.2 ∧
        filterOf cfg (centre g c.1 (chartPoint g cfg c v)) ∈ cfg.keepHigh
      rw [hpt]
      exact ⟨y.property.1,rfl,y.property.2⟩
    exact ⟨⟨c,⟨v,hv⟩⟩,Subtype.ext (Prod.ext rfl hpt)⟩

omit [IsScalarTower (ZMod p) k V] in
theorem sum_good_centres [Finite U] :
    (∑ c : MarkChart g q, Fintype.card (picked g cfg c)) = Nat.card (GoodCentre g cfg) := by
  classical
  letI : Fintype (GoodCentre g cfg) := by unfold GoodCentre; exact Fintype.ofFinite _
  let e : (Σ c : MarkChart g q, picked g cfg c) ≃ GoodCentre g cfg :=
    Equiv.ofBijective _ (sendCentre_bijective g cfg)
  simpa only [Fintype.card_sigma,Fintype.card_eq_nat_card (α := GoodCentre g cfg)] using
    Fintype.card_congr e

theorem finite_graph_bound_classes [Finite U] [Finite V] [Finite W] {u : ℕ} (d : ℕ)
    (hTheta : ∀ i, (cfg.Theta i).totalDegree ≤ d)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree ≤ d) (hu : 1 ≤ u) (hub : u ≤ b) :
    ((p:ℚ)^b-1)/((p:ℚ)^u-1) *
      ((Nat.card (GoodCentre g cfg) : ℚ) -
        (Fintype.card (MarkChart g q) : ℚ) *
          ((p:ℚ)^b/(p:ℚ)^u * (progressionCap p u (d*(2*t+s)) : ℚ))) ≤
        (Nat.card (Common g cfg) : ℚ) := by
  classical
  letI : Fintype (Common g cfg) := by unfold Common; exact Fintype.ofFinite _
  have h := sum_line_marked_count d (picked g cfg) (fun c x => highOf g cfg c x.val)
    (fun c => stepLin g cfg c.1) cfg.Theta cfg.Psi hTheta hPsi hu hub
    (sendDiff g cfg) (sendDiff_injective g cfg)
  rw [Fintype.card_eq_nat_card (α := Common g cfg)] at h
  push_cast [← Nat.cast_sum] at h
  simpa only [← Nat.cast_sum,sum_good_centres g cfg] using h


omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem chart_count [Finite U] [Finite k] (q : ℕ) :
    Fintype.card (MarkChart g q) * Nat.card k =
      Fintype.card (Directions g.H) * (Nat.card U * q) := by
  classical
  change Fintype.card (Σ i : Directions g.H, LineQuot (k := k) (direction i) × Fin q) * Nat.card k = _
  rw [Fintype.card_sigma,Finset.sum_mul]
  calc
    _ = ∑ _ : Directions g.H, Nat.card U * q := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_eq_nat_card,
        mul_right_comm, line_count (k := k) (direction i) (direction_ne_zero i)]
    _ = _ := by simp

theorem field_card_of_coords (κ : Vec p b ≃ₗ[ZMod p] k) : Nat.card k = p^b := by
  classical
  rw [← Nat.card_congr κ.toEquiv,← Fintype.card_eq_nat_card,vec_card]

/-- The finite geometric lower bound in terms of any verified lower
bound on the fraction of eligible centres. The Section 3 Fourier
estimate supplies this one numerical input; it is not assumed as a
statement about the target difference count. -/
theorem finite_graph_bound_of_density [Finite U] [Finite V] [Finite W] {u : ℕ} (d : ℕ)
    (hTheta : ∀ i, (cfg.Theta i).totalDegree ≤ d)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree ≤ d) (hu : 1 ≤ u) (hub : u ≤ b)
    (δ : ℚ) (hGood : (Fintype.card (Directions g.H) : ℚ) * (Nat.card U : ℚ) * δ ≤
      (Nat.card (GoodCentre g cfg) : ℚ)) :
    ((Nat.card g.H : ℚ)-1)*(Nat.card U : ℚ)/((p:ℚ)^u-1) *
      (δ - (q:ℚ) * ((progressionCap p u (d*(2*t+s)) : ℚ)/(p:ℚ)^u)) ≤
        (Nat.card (Common g cfg) : ℚ) := by
  classical
  letI : Finite k := Finite.of_equiv _ cfg.scalar.toEquiv
  have hQ   : Fintype.card (MarkChart g q) * p^b =
      Fintype.card (Directions g.H) * (Nat.card U * q) := by
    simpa only [field_card_of_coords cfg.scalar] using chart_count g q
  have hQ' : (Fintype.card (MarkChart g q) : ℚ) * (p:ℚ)^b =
      (Fintype.card (Directions g.H) : ℚ) * ((Nat.card U : ℚ) * q) := by exact_mod_cast hQ
  have hKNat : 1 ≤ p^b := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hHN : 1 ≤ Nat.card g.H := Nat.card_pos
  have hD : Fintype.card (Directions g.H) * (p^b-1) = Nat.card g.H-1 := by
    simpa only [field_card_of_coords cfg.scalar, Fintype.card_eq_nat_card (α := Directions g.H)] using
      direction_count (H := g.H)
  have hD' : (Fintype.card (Directions g.H) : ℚ) * ((p:ℚ)^b-1) =
      (Nat.card g.H : ℚ)-1 := by exact_mod_cast hD
  have hp : (1:ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hbu : (0:ℚ) ≤ ((p:ℚ)^b-1)/((p:ℚ)^u-1) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hKNat))
      (sub_nonneg.mpr (one_lt_pow₀ hp (Nat.ne_of_gt hu)).le)
  have hCore := finite_graph_bound_classes g cfg d hTheta hPsi hu hub
  have he :
      ((Nat.card g.H : ℚ)-1)*(Nat.card U : ℚ)/((p:ℚ)^u-1) *
        (δ - (q:ℚ)*((progressionCap p u (d*(2*t+s)) : ℚ)/(p:ℚ)^u)) =
      ((p:ℚ)^b-1)/((p:ℚ)^u-1) *
        ((Fintype.card (Directions g.H) : ℚ) * (Nat.card U : ℚ) * δ -
          (Fintype.card (MarkChart g q) : ℚ) *
            ((p:ℚ)^b/(p:ℚ)^u * (progressionCap p u (d*(2*t+s)) : ℚ))) := by
    have hAux :
        (Fintype.card (MarkChart g q) : ℚ) *
            ((p:ℚ)^b/(p:ℚ)^u * (progressionCap p u (d*(2*t+s)) : ℚ)) =
          (Fintype.card (Directions g.H) : ℚ) * (Nat.card U : ℚ) *
            (q:ℚ) * ((progressionCap p u (d*(2*t+s)) : ℚ)/(p:ℚ)^u) := by
      calc
        _ = ((Fintype.card (MarkChart g q) : ℚ) * (p:ℚ)^b) *
          ((progressionCap p u (d*(2*t+s)) : ℚ)/(p:ℚ)^u) := by ring
        _ = _ := by rw [hQ']; ring
    rw [hAux,← hD']
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hGood _) hbu).trans hCore

end Marks

end SemifieldMarkers.FiniteGeometry
