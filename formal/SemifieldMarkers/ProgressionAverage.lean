import SemifieldMarkers.ProgressionBound
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.BigOperators

namespace SemifieldMarkers.Progressions

open Finset MvPolynomial
open scoped BigOperators

variable {p u a : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem nz_coordinate {v : Vec p a} (hv : v ≠ 0) :
    ∃ j, v j ≠ 0 := by
  contrapose! hv
  ext j
  exact hv j

/-- The nonzero ambient directions form a single orbit. The map is an
explicit invertible rank-one modification of the identity. -/
theorem linear_transitive (x y : Vec p a) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ E : Vec p a ≃ₗ[ZMod p] Vec p a, E x = y := by
  obtain ⟨j,hj⟩ := nz_coordinate hx
  obtain ⟨f,hfx,hfy⟩ : ∃ f : Vec p a →ₗ[ZMod p] ZMod p, f x = 1 ∧ f y ≠ 0 := by
    by_cases hjy : y j = 0
    · obtain ⟨k,hk⟩ := nz_coordinate hy
      refine ⟨((1-x k)/x j) • LinearMap.proj j + LinearMap.proj k,?_,?_⟩
      · change (1-x k)/x j*x j+x k=1
        rw [div_mul_cancel₀ _ hj]
        ring
      · change (1-x k)/x j*y j+y k≠0
        simpa [hjy] using hk
    · refine ⟨(x j)⁻¹ • LinearMap.proj j,?_,?_⟩
      · change (x j)⁻¹*x j=1
        exact inv_mul_cancel₀ hj
      · change (x j)⁻¹*y j≠0
        exact mul_ne_zero (inv_ne_zero hj) hjy
  let L : Vec p a →ₗ[ZMod p] Vec p a := LinearMap.id + f.smulRight (y-x)
  have hL (v : Vec p a) : L v = v+f v • (y-x) := rfl
  have hLf (v : Vec p a) : f (L v) = f v * f y := by
    rw [hL,map_add,map_smul,map_sub,hfx,smul_eq_mul]
    ring
  have hi : Function.Injective L := by
    intro v w h
    have hf : f v = f w := by
      exact mul_right_cancel₀ hfy (by simpa only [hLf] using congrArg f h)
    rw [hL,hL,hf] at h
    exact add_right_cancel h
  refine ⟨LinearEquiv.ofBijective L ⟨hi,Finite.surjective_of_injective hi⟩,?_⟩
  change L x = y
  rw [hL,hfx,one_smul]
  abel

/-- A linear substitution has degree at most one in each substituted
coordinate, so it preserves the total-degree budget of every test. -/
noncomputable def linearPoly (L : Vec p u →ₗ[ZMod p] Vec p a) (j : Fin a) :
    MvPolynomial (Fin u) (ZMod p) :=
  ∑ i, C (L (Pi.single i 1) j) * X i

theorem sum_coordinate_basis (v : Vec p u) :
    ∑ i : Fin u, v i • (Pi.single i (1:ZMod p) : Vec p u) = v := by
  classical
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem linearPoly_eval (L : Vec p u →ₗ[ZMod p] Vec p a) (b : Vec p u) (j : Fin a) :
    eval b (linearPoly L j) = L b j := by
  classical
  conv_rhs => rw [← sum_coordinate_basis b,map_sum]
  rw [Finset.sum_apply]
  simp only [linearPoly,map_sum,map_mul,eval_C,eval_X,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem linearPoly_degree (L : Vec p u →ₗ[ZMod p] Vec p a) (j : Fin a) :
    (linearPoly L j).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

noncomputable def pullbackPoly (L : Vec p u →ₗ[ZMod p] Vec p a)
    (Q : MvPolynomial (Fin a) (ZMod p)) :=
  bind₁ (linearPoly L) Q

theorem pullback_eval (L : Vec p u →ₗ[ZMod p] Vec p a)
    (Q : MvPolynomial (Fin a) (ZMod p)) (b : Vec p u) :
    eval b (pullbackPoly L Q) = eval (L b) Q := by
  unfold pullbackPoly eval
  rw [eval₂Hom_bind₁]
  have h : (fun i => eval b (linearPoly L i)) = (L b : Vec p a) := funext (linearPoly_eval L b)
  rw [show (fun i => (eval₂Hom (RingHom.id (ZMod p)) b) (linearPoly L i)) = L b from h]

theorem pullback_degree (L : Vec p u →ₗ[ZMod p] Vec p a)
    (Q : MvPolynomial (Fin a) (ZMod p)) :
    (pullbackPoly L Q).totalDegree ≤ Q.totalDegree := by
  classical
  unfold pullbackPoly
  conv_lhs => rw [Q.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  have hd : (∑ i ∈ e.support, (linearPoly L i ^ e i).totalDegree) ≤ ∑ i ∈ e.support, e i :=
    sum_le_sum fun i _ => (totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left (e i) (linearPoly_degree L i))
  exact hd.trans (le_totalDegree he)


def Inj (p u a : ℕ) [Fact p.Prime] :=
  {L : Vec p u →ₗ[ZMod p] Vec p a // Function.Injective L}

noncomputable instance : Fintype (Inj p u a) := by
  classical
  letI : Finite (Vec p u →ₗ[ZMod p] Vec p a) :=
    Finite.of_injective (fun L : Vec p u →ₗ[ZMod p] Vec p a => (L : Vec p u → Vec p a)) LinearMap.coe_injective
  unfold Inj
  exact Fintype.ofFinite _

def NZ (p a : ℕ) := {v : Vec p a // v ≠ 0}

noncomputable instance : Fintype (NZ p a) := by
  classical
  unfold NZ
  infer_instance

def imageStep (e : Inj p u a × NZ p u) : NZ p a :=
  ⟨e.1.val e.2.val,fun hz => e.2.property (e.1.property (hz.trans e.1.val.map_zero.symm))⟩

def StepFiber (b : NZ p a) (u : ℕ) [Fact p.Prime] :=
  {e : Inj p u a × NZ p u // imageStep e = b}

noncomputable instance (b : NZ p a) : Fintype (StepFiber b u) := by
  classical
  unfold StepFiber
  infer_instance

def post (E : Vec p a ≃ₗ[ZMod p] Vec p a) (L : Inj p u a) : Inj p u a :=
  ⟨E.toLinearMap.comp L.val,E.injective.comp L.property⟩

@[simp] theorem post_apply (E : Vec p a ≃ₗ[ZMod p] Vec p a) (L : Inj p u a)
    (z : Vec p u) : (post E L).val z = E (L.val z) := rfl

theorem post_inverse (E : Vec p a ≃ₗ[ZMod p] Vec p a) (L : Inj p u a) :
    post E.symm (post E L) = L := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact E.symm_apply_apply (L.val x)

theorem post_fiber (E : Vec p a ≃ₗ[ZMod p] Vec p a) (b c : NZ p a) (hE : E b.val = c.val)
    (e : StepFiber b u) : imageStep (post E e.val.1,e.val.2) = c := by
  apply Subtype.ext
  change E (e.val.1.val e.val.2.val) = c.val
  exact (congrArg E (congrArg Subtype.val e.property)).trans hE

noncomputable def fiberEquiv (b c : NZ p a) : StepFiber b u ≃ StepFiber c u := by
  classical
  let E := (linear_transitive b.val c.val b.property c.property).choose
  have hE : E b.val = c.val := (linear_transitive b.val c.val b.property c.property).choose_spec
  have hE' : E.symm c.val = b.val := by rw [← hE,E.symm_apply_apply]
  exact
    { toFun := fun e => ⟨(post E e.val.1,e.val.2),post_fiber E b c hE e⟩
      invFun := fun e => ⟨(post E.symm e.val.1,e.val.2),post_fiber E.symm c b hE' e⟩
      left_inv := fun e => Subtype.ext (Prod.ext (post_inverse E e.val.1) rfl)
      right_inv := fun e => Subtype.ext (Prod.ext (post_inverse E.symm e.val.1) rfl) }

theorem step_fiber_total (b : NZ p a) :
    Fintype.card (NZ p a) * Fintype.card (StepFiber b u) =
      Fintype.card (Inj p u a) * Fintype.card (NZ p u) := by
  classical
  have hc := Fintype.card_congr
    (Equiv.sigmaFiberEquiv (@imageStep p u a _))
  change Fintype.card (Σ b' : NZ p a, StepFiber b' u) =
    Fintype.card (Inj p u a × NZ p u) at hc
  simpa only [Fintype.card_sigma,Fintype.card_prod,
    show (∀ b' : NZ p a, Fintype.card (StepFiber b' u) = Fintype.card (StepFiber b u)) from
      fun b' => Fintype.card_congr (fiberEquiv b' b),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hc


def Chart (p u a : ℕ) [Fact p.Prime] := Inj p u a × Vec p a

noncomputable instance : Fintype (Chart p u a) := by
  unfold Chart
  infer_instance

def point (e : Chart p u a) (x : Vec p u) := e.2+e.1.val x

def preSet (e : Chart p u a) (S : Set (Vec p a)) : Set (Vec p u) :=
  fun x => point e x ∈ S

noncomputable instance (e : Chart p u a) (S : Set (Vec p a)) : Fintype (preSet e S) :=
  Fintype.ofFinite _

def globalCenter (e : Chart p u a) (S : Set (Vec p a)) (x : preSet e S) : S :=
  ⟨point e x.val,x.property⟩

noncomputable def liftTests {ι : Type*} (e : Chart p u a) (S : Set (Vec p a))
    (R : S → ι → MvPolynomial (Fin a) (ZMod p)) (x : preSet e S) (i : ι) :=
  pullbackPoly e.1.val (R (globalCenter e S x) i)

def shiftAt (L : Inj p u a) (y : Vec p a) (x : Vec p u) : Chart p u a :=
  (L,y-L.val x)

@[simp] theorem shifted_point (L : Inj p u a) (y : Vec p a) (x : Vec p u) :
    point (shiftAt L y x) x = y := by
  unfold point shiftAt
  simp

@[simp] theorem recreated_shift (e : Chart p u a) (x : Vec p u) :
    shiftAt e.1 (point e x) x = e := by
  unfold point shiftAt
  simp

@[simp] theorem point_add (e : Chart p u a) (x b : Vec p u) :
    point e (x+b) = point e x + e.1.val b := by
  simp [point,map_add,add_assoc]

@[simp] theorem point_sub (e : Chart p u a) (x b : Vec p u) :
    point e (x-b) = point e x - e.1.val b := by
  simp [point,map_sub,add_sub_assoc]

def sumCentresEquiv (S : Set (Vec p a)) :
    (Σ e : Chart p u a, preSet e S) ≃ (S × Inj p u a × Vec p u) where
  toFun := fun z => (globalCenter z.1 S z.2,z.1.1,z.2.val)
  invFun := fun z => ⟨shiftAt z.2.1 z.1.val z.2.2,⟨z.2.2, by
    change point (shiftAt z.2.1 z.1.val z.2.2) z.2.2 ∈ S
    simpa only [shifted_point] using z.1.property⟩⟩
  left_inv := by
    rintro ⟨e,x⟩
    apply Sigma.ext (recreated_shift e x.val)
    have hp (v : Vec p u) : v ∈ preSet (shiftAt e.1 (point e x.val) x.val) S ↔ v ∈ preSet e S := by
      rw [recreated_shift]
    apply (Subtype.heq_iff_coe_eq hp).2
    rfl
  right_inv := by
    intro z
    exact Prod.ext (Subtype.ext (shifted_point z.2.1 z.1.val z.2.2)) rfl

theorem survives_image {ι : Type*} (e : Chart p u a) (S : Set (Vec p a))
    (R : S → ι → MvPolynomial (Fin a) (ZMod p)) (x : preSet e S) (b : Vec p u) :
    survives (preSet e S) (liftTests e S R) x b ↔
      survives S R (globalCenter e S x) (e.1.val b) := by
  have hb : e.1.val b ≠ 0 ↔ b ≠ 0 := by
    rw [← e.1.val.map_zero]
    exact not_congr e.1.property.eq_iff
  simp only [survives,liftTests,pullback_eval,hb]
  change (b ≠ 0 ∧ point e (x.val+b) ∈ S ∧ point e (x.val-b) ∈ S ∧ _) ↔ _
  rw [point_add,point_sub]
  rfl

noncomputable instance {ι : Type*} (S : Set (Vec p a))
    (R : S → ι → MvPolynomial (Fin a) (ZMod p)) : Fintype (Survivors S R) := by
  unfold Survivors
  exact Fintype.ofFinite _

def survivingStep {ι : Type*} {S : Set (Vec p a)}
    {R : S → ι → MvPolynomial (Fin a) (ZMod p)} (w : Survivors S R) : NZ p a :=
  ⟨w.val.2,w.property.1⟩


def AllLocal {ι : Type*} (S : Set (Vec p a)) (R : S → ι → MvPolynomial (Fin a) (ZMod p)) (u : ℕ) :=
  Σ e : Chart p u a, Survivors (preSet e S) (liftTests e S R)

def AllGlobal {ι : Type*} (S : Set (Vec p a)) (R : S → ι → MvPolynomial (Fin a) (ZMod p)) (u : ℕ) :=
  Σ z : Survivors S R, StepFiber (survivingStep z) u × Vec p u

noncomputable def sendSurvivor {ι : Type*} (S : Set (Vec p a)) (R : S → ι → MvPolynomial (Fin a) (ZMod p))
    (z : AllLocal S R u) : AllGlobal S R u := by
  let e := z.fst
  let g : Survivors S R :=
    ⟨(globalCenter e S z.snd.val.1,e.1.val z.snd.val.2),
      (survives_image e S R z.snd.val.1 z.snd.val.2).mp z.snd.property⟩
  exact ⟨g,(⟨(e.1,survivingStep z.snd),rfl⟩,z.snd.val.1.val)⟩

theorem chart_surv_ext {ι : Type*} {S : Set (Vec p a)} {R : S → ι → MvPolynomial (Fin a) (ZMod p)}
    {z w : AllLocal S R u} (he : z.fst=w.fst)
    (hx : z.snd.val.1.val=w.snd.val.1.val) (hb : z.snd.val.2=w.snd.val.2) : z=w := by
  obtain ⟨e,z⟩ := z
  obtain ⟨f,w⟩ := w
  change e=f at he
  subst f
  exact congrArg (Sigma.mk e) (Subtype.ext (Prod.ext (Subtype.ext hx) hb))

theorem global_surv_ext {ι : Type*} {S : Set (Vec p a)} {R : S → ι → MvPolynomial (Fin a) (ZMod p)}
    {z w : AllGlobal S R u} (he : z.fst=w.fst) (hx : z.snd.2=w.snd.2)
    (hl : z.snd.1.val.1=w.snd.1.val.1) (hb : z.snd.1.val.2=w.snd.1.val.2) : z=w := by
  obtain ⟨e,z⟩ := z
  obtain ⟨f,w⟩ := w
  change e=f at he
  subst f
  exact congrArg (Sigma.mk e) (Prod.ext (Subtype.ext (Prod.ext hl hb)) hx)

theorem sendSurvivor_injective {ι : Type*} (S : Set (Vec p a))
    (R : S → ι → MvPolynomial (Fin a) (ZMod p)) :
    Function.Injective (sendSurvivor S R (u := u)) := by
  intro z w hg
  have hx : z.snd.val.1.val=w.snd.val.1.val := congrArg (fun q : AllGlobal S R u => q.snd.2) hg
  have hb : z.snd.val.2=w.snd.val.2 := congrArg (fun q : AllGlobal S R u => q.snd.1.val.2.val) hg
  have hL : z.fst.1=w.fst.1 := congrArg (fun q : AllGlobal S R u => q.snd.1.val.1) hg
  have hY : point z.fst z.snd.val.1.val = point w.fst w.snd.val.1.val :=
    congrArg (fun q : AllGlobal S R u => q.fst.val.1.val) hg
  apply chart_surv_ext _ hx hb
  have he : shiftAt z.fst.1 (point z.fst z.snd.val.1.val) z.snd.val.1.val =
      shiftAt w.fst.1 (point w.fst w.snd.val.1.val) w.snd.val.1.val := by
    rw [hL,hY,hx]
  simpa only [recreated_shift] using he

theorem sendSurvivor_surjective {ι : Type*} (S : Set (Vec p a))
    (R : S → ι → MvPolynomial (Fin a) (ZMod p)) :
    Function.Surjective (sendSurvivor S R (u := u)) := by
  intro w
  let y := w.fst.val.1
  let L := w.snd.1.val.1
  let b := w.snd.1.val.2
  let v := w.snd.2
  let e := shiftAt L y.val v
  let x : preSet e S := ⟨v,by change point e v ∈ S; simpa only [e,shifted_point] using y.property⟩
  have hy : globalCenter e S x = y := Subtype.ext (shifted_point L y.val v)
  have hb : e.1.val b.val = w.fst.val.2 := congrArg Subtype.val w.snd.1.property
  have hGood : survives (preSet e S) (liftTests e S R) x b.val := by
    apply (survives_image e S R x b.val).mpr
    rw [hy,hb]
    exact w.fst.property
  let z : AllLocal S R u := ⟨e,⟨(x,b.val),hGood⟩⟩
  refine ⟨z,global_surv_ext ?_ rfl rfl ?_⟩
  · exact Subtype.ext (Prod.ext hy hb)
  · rfl

noncomputable def sumSurvEquiv {ι : Type*} (S : Set (Vec p a))
    (R : S → ι → MvPolynomial (Fin a) (ZMod p)) :
    AllLocal S R u ≃ AllGlobal S R u :=
  Equiv.ofBijective (sendSurvivor S R) ⟨sendSurvivor_injective S R,sendSurvivor_surjective S R⟩


theorem inj_nonempty (hua : u ≤ a) : Nonempty (Inj p u a) := by
  let L : Vec p u →ₗ[ZMod p] Vec p a :=
    LinearMap.pi (fun j => if h : j.val < u then LinearMap.proj (⟨j.val,h⟩ : Fin u) else 0)
  have hi (x : Vec p u) (i : Fin u) : L x (i.castLE hua) = x i := by
    change (if h : i.val < u then LinearMap.proj (⟨i.val,h⟩ : Fin u) else
      (0 : Vec p u →ₗ[ZMod p] ZMod p)) x = x i
    rw [dif_pos i.isLt]
    rfl
  exact ⟨⟨L,fun x y hy => funext (fun i =>
    (hi x i).symm.trans ((congrFun hy (i.castLE hua)).trans (hi y i)))⟩⟩

theorem nz_nonempty (ha : 0 < a) : Nonempty (NZ p a) := by
  classical
  let i : Fin a := ⟨0,ha⟩
  have h1 : (1:ZMod p) ≠ 0 := one_ne_zero
  refine ⟨⟨Pi.single i (1:ZMod p), fun h => h1 ?_⟩⟩
  simpa only [Pi.single_eq_same,Pi.zero_apply] using congrFun h i

theorem vec_card : Fintype.card (Vec p a) = p^a := by
  simp [Vec,ZMod.card]

theorem nz_card : Fintype.card (NZ p a) = p^a-1 := by
  classical
  have h := Fintype.card_subtype_compl (fun x : Vec p a => x=0)
  have h1 : Fintype.card {x : Vec p a // x=0} = 1 := by
    let e : {x : Vec p a // x=0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0,rfl⟩
        left_inv := fun x => Subtype.ext x.property.symm
        right_inv := fun _ => rfl }
    simp
  change Fintype.card (NZ p a) = _ at h
  rw [vec_card,h1] at h
  exact h

def progressionCap (p u D : ℕ) :=
  3 * Fintype.card (Code p u) * Fintype.card (BoundedCode p u ((p-1)*D))

/-- The exact affine-averaged lower bound, with denominators cleared and
no subtraction in natural numbers. Each ordered pair carries the same
number of affine parametrizations, not just the same number on average. -/
theorem progression_count_cleared {ι : Type*} [Fintype ι] (D : ℕ)
    (S : Set (Vec p a)) [Fintype S]
    (R : S → ι → MvPolynomial (Fin a) (ZMod p))
    (hzero : ∀ x i, eval 0 (R x i) = 0)
    (hdeg : ∀ x, (∑ i, (R x i).totalDegree) ≤ D)
    (hu : 0 < u) (hua : u ≤ a) :
    Fintype.card S * p^u * (p^a-1) ≤
      (p^u-1)*p^u*Nat.card (Survivors S R) + p^a*(p^a-1)*progressionCap p u D := by
  classical
  let b : NZ p a := (nz_nonempty (p := p) (hu.trans_le hua)).some
  let J := Fintype.card (Inj p u a)
  let C := Fintype.card (StepFiber b u)
  let U := Fintype.card (Vec p u)
  let A := Fintype.card (Vec p a)
  let Q := progressionCap p u D
  let N := Nat.card (Survivors S R)
  letI : Nonempty (Inj p u a) := inj_nonempty hua
  have hJ : 0 < J := Fintype.card_pos
  have hSE : (∑ e : Chart p u a, Fintype.card (preSet e S)) = Fintype.card S*J*U := by
    simpa only [Fintype.card_sigma,Fintype.card_prod,J,U,mul_assoc] using
      Fintype.card_congr (sumCentresEquiv (u := u) S)
  have hNE : (∑ e : Chart p u a, Nat.card (Survivors (preSet e S) (liftTests e S R))) = N*C*U := by
    letI : Fintype (AllLocal S R u) := by unfold AllLocal; infer_instance
    letI : Fintype (AllGlobal S R u) := by unfold AllGlobal; infer_instance
    have he := Fintype.card_congr (sumSurvEquiv (u := u) S R)
    change Fintype.card (Σ e : Chart p u a, Survivors (preSet e S) (liftTests e S R)) =
      Fintype.card (Σ q : Survivors S R, StepFiber (survivingStep q) u × Vec p u) at he
    simpa only [Fintype.card_sigma,Fintype.card_prod,
      show (∀ q : Survivors S R, Fintype.card (StepFiber (survivingStep q) u) = C) from
        fun q => Fintype.card_congr (fiberEquiv (survivingStep q) b),
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card (α := Survivors S R),
      Fintype.card_eq_nat_card (α := Survivors (preSet _ _) (liftTests _ _ _)),N,U,mul_assoc] using he
  have hLocal (e : Chart p u a) : Fintype.card (preSet e S) ≤
      Nat.card (Survivors (preSet e S) (liftTests e S R)) + Q := by
    have hl := progression_count_local D (preSet e S) (liftTests e S R)
      (fun x i => by rw [liftTests,pullback_eval,map_zero,hzero])
      (fun x => (sum_le_sum (fun i _ => pullback_degree e.1.val (R (globalCenter e S x) i))).trans
        (hdeg (globalCenter e S x)))
    exact Nat.sub_le_iff_le_add.mp hl
  have hChart : Fintype.card (Chart p u a) = J*A := Fintype.card_prod _ _
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Chart p u a))) (fun e _ => hLocal e)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hChart,hSE,hNE] at hh
  change Fintype.card S*J*U ≤ N*C*U + (J*A)*Q at hh
  have hFib : (p^a-1)*C = J*(p^u-1) := by
    simpa only [nz_card,J,C] using step_fiber_total (u := u) b
  have hMul := Nat.mul_le_mul_left (p^a-1) hh
  have hAux :
      (p^a-1)*(N*C*U + J*A*Q) = J*((p^u-1)*U*N + A*(p^a-1)*Q) := by
    calc
      _ = (p^a-1)*C*(U*N) + J*(A*(p^a-1)*Q) := by ring
      _ = _ := by rw [hFib]; ring
  rw [hAux] at hMul
  have hRes : Fintype.card S*U*(p^a-1) ≤ (p^u-1)*U*N + A*(p^a-1)*Q := by
    apply Nat.le_of_mul_le_mul_left (c := J) _ hJ
    calc
      _ = (p^a-1)*(Fintype.card S*J*U) := by ring
      _ ≤ _ := hMul
  simpa only [U,A,N,Q,vec_card] using hRes


/-- Section 4's ordered progression-count inequality, in the paper's
rational form. No incidence or randomness premise is added. -/
theorem progression_count {ι : Type*} [Fintype ι] (D : ℕ)
    (S : Set (Vec p a)) [Fintype S]
    (R : S → ι → MvPolynomial (Fin a) (ZMod p))
    (hzero : ∀ x i, eval 0 (R x i) = 0)
    (hdeg : ∀ x, (∑ i, (R x i).totalDegree) ≤ D)
    (hu : 0 < u) (hua : u ≤ a) :
    ((p:ℚ)^a-1)/((p:ℚ)^u-1) *
        ((Fintype.card S : ℚ) - (p:ℚ)^a/(p:ℚ)^u * (progressionCap p u D : ℚ)) ≤
      (Nat.card (Survivors S R) : ℚ) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have haN : 1 ≤ p^a := Nat.one_le_pow _ _ (by omega)
  have huN : 1 ≤ p^u := Nat.one_le_pow _ _ (by omega)
  have H := progression_count_cleared D S R hzero hdeg hu hua
  have H' :
      (Fintype.card S : ℚ) * (p:ℚ)^u * ((p:ℚ)^a-1) ≤
      ((p:ℚ)^u-1)*(p:ℚ)^u*(Nat.card (Survivors S R) : ℚ) +
        (p:ℚ)^a*((p:ℚ)^a-1)*(progressionCap p u D : ℚ) := by
    exact_mod_cast H
  have hP : (1:ℚ) < (p:ℚ) := by exact_mod_cast hp
  have hU : (1:ℚ) < (p:ℚ)^u := one_lt_pow₀ hP hu.ne'
  have hU₀ : (0:ℚ) < (p:ℚ)^u := zero_lt_one.trans hU
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hU)]
  apply (mul_le_mul_iff_of_pos_right hU₀).mp
  calc
    _ = (Fintype.card S : ℚ) * p^u * (p^a-1) -
      p^a*(p^a-1)*(progressionCap p u D : ℚ) := by field_simp
    _ ≤ _ := by linarith only [H']

end SemifieldMarkers.Progressions
