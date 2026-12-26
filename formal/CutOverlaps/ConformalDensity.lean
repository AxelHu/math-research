import CutOverlaps.ConformalRepresentation

/-! Homogenize in the actual complex frame, with an arbitrary real
linear denominator nonzero on the defining chart. The scaling law
also holds at scaling factor zero. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

open MvPolynomial
namespace Frame
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
variable (d : Frame B)

def linearRead (f : V →ₗ[ℝ] ℝ) : MvPolynomial (Idx V) ℂ :=
  ∑ i, MvPolynomial.X i * C ((d.root i)⁻¹ * (f (d.basis i) : ℂ))

theorem linearRead_eval (f : V →ₗ[ℝ] ℝ) (x : V) (a : ℂ) :
    eval (a • d.coord x) (d.linearRead f) = a * (f x : ℂ) := by
  conv_rhs => rw [←d.basis.sum_repr x,map_sum,Complex.ofReal_sum,Finset.mul_sum]
  rw [linearRead,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,Complex.ofReal_mul,map_mul,eval_X,eval_C,Pi.smul_apply,
    smul_eq_mul,d.coord_apply]
  field_simp [d.nz]

theorem homogenize {σ : Type*} (p : MvPolynomial σ ℂ) (f : σ → V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ) :
    ∃ n : ℕ, ∃ q : MvPolynomial (Idx V) ℂ, ∀ x : V, b x ≠ 0 → ∀ a : ℂ,
      eval (a • d.coord x) q =
        (a * (b x : ℂ)) ^ n * eval (fun j => (f j x : ℂ) / (b x : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,C c,fun _ _ _ => by rw [pow_zero,one_mul,eval_C,eval_C]⟩
  | add p q hp hq =>
    obtain ⟨n,s,hs⟩ := hp
    obtain ⟨m,t,ht⟩ := hq
    refine ⟨n+m,(d.linearRead b)^m * s + (d.linearRead b)^n * t,?_⟩
    intro x hx a
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hs x hx,ht x hx,d.linearRead_eval,pow_add,map_add]
    ring
  | mul_X p j hp =>
    obtain ⟨n,s,hs⟩ := hp
    refine ⟨n+1,s * d.linearRead (f j),?_⟩
    intro x hx a
    rw [map_mul,hs x hx,d.linearRead_eval,pow_succ,map_mul,eval_X]
    field_simp [Complex.ofReal_ne_zero.mpr hx]
end Frame

end CutOverlaps.Lorentz
end

/-! A criterion for either the original family or selected word
subfamilies. A single expanding axis suffices if the attracting orbit
linearly spans the representation, the repelling point stays off the
invariant set, and there is no global fixed point. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open Axis

namespace Frame

variable (d : Coordinates K) (f : A → Lift E) (h : ∀ i, (f i).forward K)

theorem read_orth (i : A) : (d.letters f h i)ᵀ * d.letters f h i = identityOp _ :=
  (d.letters_orth f h i).trans (identityOp_eq _).symm

theorem letters_power (i : A) (n : ℕ) :
    d.matrix (((f i).onHull (h i)) ^ n) ∈ Set.range (read (d.letters f h)) := by
  induction n with
  | zero =>
    refine ⟨[],?_⟩
    exact (identityOp_eq _).trans d.matrix_one.symm
  | succ n ih =>
    obtain ⟨w,e⟩ := ih
    refine ⟨i::w,?_⟩
    rw [read_cons,e,pow_succ']
    exact (d.matrix_mul ..).symm

theorem criterion [FiniteDimensional ℝ E] (rich : Rich K) (i : A)
    {x : E} (hx : x ∈ K) (fix : (f i).act (some x) = some x)
    (expands : ∀ y ∈ K, (f i).act (some y) = some y → 1 < (f i).weight (some y))
    (moves : ¬ ∃ p : Option E, ∀ a, (f a).act p = p)
    (span : Submodule.span ℂ {v | ∃ M ∈ range (read (d.letters f h)),
      M *ᵥ d.coord (pointRay hx) = v} = ⊤) :
    ∀ M, SO M → M ∈ Axis.closed (range (read (d.letters f h))) := by
  obtain ⟨v,p,rep,outside,s⟩ := Lift.poles (h i) rich hx fix expands
  have compact := d.compact_images _ s.bounded
  have dil := s.lifted d compact (d.letters_power f h i)
  let S := range (read (d.letters f h))
  have moving {z : hull K} {q : Option E} (a : Represents z q) :
      ∃ M ∈ S, (M *ᵥ d.coord z) ⬝ᵥ d.coord z ≠ 0 := by
    by_contra! bad
    apply moves
    refine ⟨q,fun j => ?_⟩
    apply ((a.act (f j) (h j)).dot d a).mp
    rw [←d.apply]
    refine bad _ ⟨[j],?_⟩
    change d.letters f h j * identityOp _ = d.letters f h j
    rw [identityOp_eq,mul_one]
  have xr := pointRay_rep hx
  refine Axis.orbit words_mul ?_ dil ?_ ?_ ?_ ?_ ?_ (moving xr) (moving rep) span
  · rintro _ ⟨w,rfl⟩
    exact words_orth (d.read_orth f h) w
  · exact (xr.dot d xr).mpr rfl
  · exact (rep.dot d rep).mpr rfl
  · rw [d.coord_pair,s.cross,Complex.ofReal_one]
  · rintro _ ⟨w,rfl⟩ z
    rw [d.read_coord] at z
    have a := ((xr.act (product f w) (product_forward f h w)).dot d rep).mp z
    obtain ⟨y,hy,e⟩ := product_forward f h w _ hx
    exact outside ⟨y,hy,e.symm.trans a⟩
  rintro _ ⟨w,rfl⟩
  rw [d.read_coord]
  have t := rep.act (product f w) (product_forward f h w)
  by_cases a : (product f w).act p = p
  · exact Or.inr (fun e => outside ⟨x,hx,((t.dot d xr).mp e).symm.trans a⟩)
  exact Or.inl (fun e => a ((t.dot d rep).mp e))
end Frame

end CutOverlaps.Lorentz
end

/-! Lemma 6.1.1 for the orientation-preserving positive words on the
actual restricted representation. Arbitrary fixed blocking follows
from the stronger, uniform statement at every sufficiently large even length. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}

open Axis Escape

theorem dense_block {ι : Type*} [Fintype ι] {g : A → Op ι} (density : Dense g 2)
    {m : ℕ} (pos : 0 < m) (p : Test ι)
    (zero : ∀ w : List A, 0 < w.length → m ∣ w.length → SO (read g w) → evalP p (read g w) = 0) :
    ∀ X, SO X → evalP p X = 0 := by
  intro X x
  by_contra nz
  obtain ⟨N,good⟩ := density p.totalDegree 1
  let n := 2 * (m * (N+1))
  have hn : N+1 ≤ n := (Nat.le_mul_of_pos_left _ pos).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨w,l,o,a⟩ := good n (by omega) (dvd_mul_right ..) (fun _ => p) (fun _ => le_rfl)
    (fun _ => ⟨X,x,nz⟩)
  exact a 0 (zero w (by omega) (by rw [l]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _) o)

namespace Core
variable [FiniteDimensional ℝ E] [Nonempty A]
variable (q : Core Ω f) (ho : o ∈ Ω) (K_eq : K = range (point f o))

include q ho K_eq in
theorem dense_words (d : Coordinates K) (h : ∀ i, (f i).forward K) (rich : Rich K)
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    ZDense (oriented (d.letters f h)) := by
  let i := Classical.arbitrary A
  obtain ⟨x,hx,e⟩ := q.fixed ho i
  rw [←K_eq] at hx
  apply oriented_dense (d.read_orth f h)
  apply d.criterion f h rich i hx e _ moves (d.orbit_total hx h q ho K_eq)
  intro y hy eq
  rw [K_eq] at hy
  exact q.growth (q.range_inside ho hy) eq
end Core

theorem OpenFamily.dense_representation [FiniteDimensional ℝ E] [Nontrivial E]
    [Finite A] [Nonempty A] {g : A → Option E → Option E}
    (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p) :
    ∃ (f : A → Lift E) (h : ∀ i, (f i).forward (attractor g o))
      (d : Coordinates (attractor g o)), (∀ i, ⇑(f i).act = g i) ∧
      3 ≤ Fintype.card (Axes (attractor g o)) ∧
      (∀ i, (d.letters f h i)ᵀ * d.letters f h i = 1) ∧
      (∀ v w : List A, read (d.letters f h) v = read (d.letters f h) w ↔
        ∀ x ∈ attractor g o, (product f v).act (some x) = (product f w).act (some x)) ∧
      ZDense (oriented (d.letters f h)) ∧ Dense (d.letters f h) 2 := by
  have rich := rich_infinite (family.infinite ho
    (by rintro ⟨x,_,hx⟩; exact moves ⟨some x,hx⟩))
  obtain ⟨f,fg,⟨q⟩⟩ := family.realize
  have eq : attractor g o = range (Core.point f o) := by rw [attractor,code_eq fg]
  have h : ∀ i, (f i).forward (attractor g o) := by rw [eq]; exact q.range_forward ho
  obtain ⟨d⟩ := hull_frame rich
  have fm : ¬ ∃ p : Option E, ∀ i, (f i).act p = p := by simpa only [fg] using moves
  have z := q.dense_words ho eq d h rich fm
  exact ⟨f,h,d,fg,axes_card rich,d.letters_orth f h,fun v w =>
    (d.letters_eq f h rich v w).trans (Lift.restriction_iff _ _ rich).symm,z,
    d.letters_dense f h rich z⟩

end CutOverlaps.Lorentz
end

/-! Projective density in the full complex null cone, phrased as
polynomial density of the union of complex lines over K. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MvPolynomial Escape

def QuadricDense (d : Coordinates K) : Prop :=
  ∀ p : MvPolynomial (Axes K) ℂ, (∀ x : K, ∀ r : ℂ, eval (r • d.pt x) p = 0) →
    ∀ y : Col (Axes K), y ⬝ᵥ y = 0 → eval y p = 0

namespace Frame
variable (d : Coordinates K)

theorem projective [FiniteDimensional ℝ E] (rich : Rich K)
    (f : A → Lift E) (h : ∀ i, (f i).forward K)
    (z : ZDense (oriented (d.letters f h))) : QuadricDense d := by
  intro p hp y hy
  obtain ⟨x,hx⟩ := rich.1
  let a : K := ⟨x,hx⟩
  by_cases yy : y = 0
  · rw [yy]
    simpa only [zero_smul] using hp a 0
  obtain ⟨M,m,e⟩ := Axis.transport_null (axes_card rich) (d.pt_ne a) yy
    ((d.pt_dot a a).mpr rfl) hy
  let u := fun i : Axes K => ∑ j, MvPolynomial.X (i,j) * C (d.pt a j)
  have sub (X : Op (Axes K)) : evalP (aeval u p) X = eval (X *ᵥ d.pt a) p := by
    simp only [evalP,substitute_eval,u,map_sum,map_mul,eval_X,eval_C]
    rfl
  rw [←e,←sub]
  apply z _ _ _ m
  rintro n _ ⟨_,_,w,_,rfl⟩
  obtain ⟨b,hb,t⟩ := product_forward f h w _ hx
  rw [sub,d.read_pt f h w a ⟨b,hb⟩ t]
  exact hp _ _
end Frame

theorem OpenFamily.quadric_dense [FiniteDimensional ℝ E] [Nontrivial E] [Finite A] [Nonempty A]
    {Ω : Set E} {g : A → Option E → Option E} {o : E} (family : OpenFamily Ω g)
    (ho : o ∈ Ω) (moves : ¬ ∃ p : Option E, ∀ i, g i p = p) (d : Coordinates (attractor g o)) :
    QuadricDense d := by
  have rich := rich_infinite (family.infinite ho
    (by rintro ⟨x,_,hx⟩; exact moves ⟨some x,hx⟩))
  obtain ⟨f,fg,⟨q⟩⟩ := family.realize
  have eq : attractor g o = range (Core.point f o) := by rw [attractor,code_eq fg]
  have h : ∀ i, (f i).forward (attractor g o) := by rw [eq]; exact q.range_forward ho
  have fm : ¬ ∃ p : Option E, ∀ i, (f i).act p = p := by simpa only [fg] using moves
  exact d.projective rich f h (q.dense_words ho eq d h rich fm)

end CutOverlaps.Lorentz
end

/-! A polynomial in affine readings extends its vanishing set to all
real isotropic vectors in the same chart of the restricted sphere. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MvPolynomial
variable {σ : Type*} {d : Coordinates K}

theorem QuadricDense.ratio (z : QuadricDense d)
    (p : MvPolynomial σ ℂ) (f : σ → hull K →ₗ[ℝ] ℝ) (b : hull K →ₗ[ℝ] ℝ)
    (nz : ∀ x : K, b (pointRay x.property) ≠ 0)
    (hp : ∀ x : K, eval (fun i => (f i (pointRay x.property) : ℂ) /
      (b (pointRay x.property) : ℂ)) p = 0)
    {v : hull K} (iso : restrictedForm K v v = 0) (hv : b v ≠ 0) :
    eval (fun i => (f i v : ℂ) / (b v : ℂ)) p = 0 := by
  obtain ⟨n,q,e⟩ := d.homogenize p f b
  have r : eval ((1:ℂ) • d.coord v) q = 0 := by
    apply z
    · intro x a
      rw [Frame.pt,e _ (nz x),hp x,mul_zero]
    rw [one_smul,d.coord_pair,iso,Complex.ofReal_zero]
  rw [e v hv,one_mul] at r
  exact (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hv))

theorem QuadricDense.real_ratio (z : QuadricDense d)
    (p : MvPolynomial σ ℝ) (f : σ → hull K →ₗ[ℝ] ℝ) (b : hull K →ₗ[ℝ] ℝ)
    (nz : ∀ x : K, b (pointRay x.property) ≠ 0)
    (hp : ∀ x : K, eval (fun i => f i (pointRay x.property) / b (pointRay x.property)) p = 0)
    {v : hull K} (iso : restrictedForm K v v = 0) (hv : b v ≠ 0) :
    eval (fun i => f i v / b v) p = 0 := by
  have cast (u : hull K) : eval (fun i => (f i u : ℂ) / (b u : ℂ))
      (MvPolynomial.map Complex.ofRealHom p) = (eval (fun i => f i u / b u) p : ℂ) := by
    rw [eval_map]
    have t := eval₂_comp Complex.ofRealHom (fun i => f i u / b u) p
    simpa only [Function.comp_def,Complex.ofRealHom_eq_coe,Complex.ofReal_div] using t.symm
  apply Complex.ofReal_eq_zero.mp
  rw [←cast]
  apply z.ratio _ f b nz _ iso hv
  intro x
  rw [cast,hp,Complex.ofReal_zero]

end CutOverlaps.Lorentz
end

/-! Polynomial density in finite coordinates, on the actual generalized
sphere first, then on the entire ambient space under full span. -/

noncomputable section
open Set Matrix Module CutOverlaps.PlaceSelect.Flags
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MvPolynomial
variable {σ : Type*} {d : Coordinates K}

theorem QuadricDense.finite (z : QuadricDense d)
    (p : MvPolynomial σ ℝ) (f : σ → E →ₗ[ℝ] ℝ)
    (hp : ∀ x ∈ K, eval (fun i => f i x) p = 0)
    {y : E} (hy : some y ∈ sphere (hull K)) :
    eval (fun i => f i y) p = 0 := by
  let a := (LinearMap.fst ℝ E (ℝ × ℝ)).comp (hull K).subtype
  let b := (LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.snd ℝ E (ℝ × ℝ)).comp (hull K).subtype)
  let v : hull K := ⟨ray (some y),hy⟩
  have t (x : E) (hx : some x ∈ sphere (hull K)) :
      (fun i => (f i).comp a ⟨ray (some x),hx⟩ / b ⟨ray (some x),hx⟩) = fun i => f i x := by
    funext i
    exact div_one _
  have k : restrictedForm K v v = 0 := null (some y)
  have nz : b v ≠ 0 := one_ne_zero
  rw [←t y hy]
  apply z.real_ratio p (fun i => (f i).comp a) b (fun _ => one_ne_zero) _ k nz
  intro x
  rw [pointRay,t]
  exact hp x.val x.property

theorem QuadricDense.full [Finite σ] (z : QuadricDense d)
    (span : hull K = ⊤) (basis : Basis σ ℝ E)
    (p : MvPolynomial σ ℝ) (hp : ∀ x ∈ K, eval (basis.equivFun x) p = 0) : p = 0 := by
  apply MvPolynomial.funext
  intro a
  obtain ⟨y,rfl⟩ := basis.equivFun.surjective a
  rw [map_zero]
  exact z.finite p basis.coord hp (y := y) (by rw [span]; change ray (some y) ∈ (⊤ : Submodule ℝ (Space E)); exact Submodule.mem_top)

theorem OpenFamily.affine_dense [FiniteDimensional ℝ E] [Nontrivial E] [Finite A] [Nonempty A]
    {Ω : Set E} {g : A → Option E → Option E} {o : E} (family : OpenFamily Ω g)
    (ho : o ∈ Ω) (moves : ¬ ∃ p : Option E, ∀ i, g i p = p)
    (span : hull (attractor g o) = ⊤) [Finite σ] (basis : Basis σ ℝ E)
    (p : MvPolynomial σ ℝ) (hp : ∀ x ∈ attractor g o, eval (basis.equivFun x) p = 0) :
    p = 0 := by
  have rich := rich_infinite (family.infinite ho
    (by rintro ⟨x,_,hx⟩; exact moves ⟨some x,hx⟩))
  obtain ⟨d⟩ := hull_frame rich
  exact (family.quadric_dense ho moves d).full span basis p hp

end CutOverlaps.Lorentz
end
