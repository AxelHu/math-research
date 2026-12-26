import CutOverlaps.JunctionProjection
import CutOverlaps.JunctionSurvival

/-! Invert after projection. No assumption about the affine position of the actual carrier is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}

theorem commute (w : S.stable p W) (r : List A) (x : E) :
    S.unturn r (proj W x) = proj W (S.unturn r x) := by
  let U := (S.inverseRotation r).toLinearIsometryEquiv rfl
  have q (z : E) : U z ∈ W ↔ z ∈ W := by
    change S.unturn r z ∈ W ↔ _
    rw [S.unturn_mem,fixed_word w]
  have same : W.starProjection (U x) = U (W.starProjection x) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((q _).mpr (W.starProjection_apply_mem _))
    intro v hv
    have h := (q (U.symm v)).mp (by rw [U.apply_symm_apply];exact hv)
    rw [← map_sub,← U.apply_symm_apply v,U.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero x _ h
  change U (proj W x) = proj W (U x)
  rw [proj,Submodule.starProjection_orthogonal_val,Submodule.starProjection_orthogonal_val,
    same,map_sub]

theorem unwind (w : S.stable p W) (r : List A) (x y : E) :
    S.unturn r (place S W x r - place S W y r) = proj W (x-y) := by
  rw [place,place,←smul_sub,←map_sub,←S.word_linear,←map_smul,commute w]
  rw [unturn,map_smul (Trip.product S.f r).linear.symm,LinearEquiv.symm_apply_apply,smul_inv_smul₀ (Trip.factor_pos S.pos _).ne']

omit [FiniteDimensional ℝ E] in
theorem undo_word (S : Similarities A E) (r : List A) (x y : E) :
    S.unturn r (points S.f r x - points S.f r y) = Trip.factor S.ρ r • (x-y) := by
  rw [←S.word_linear,unturn,LinearEquiv.symm_apply_apply]

end Aim
end CutOverlaps.History.Junction
end

/-! A proposed center assigns one rescaled terminal point to each observation. The formula uses only the projected observation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}

section
omit [FiniteDimensional ℝ E]

theorem distribute (S : Similarities A E) (r : List A) (a b : E) :
    S.unturn r (a+b) = S.unturn r a + S.unturn r b := by
  simp only [unturn,map_add,smul_add]

theorem factor (S : Similarities A E) (r : List A) (c : ℝ) (a : E) :
    S.unturn r (c • a) = c • S.unturn r a := by
  rw [unturn,unturn,map_smul,smul_comm]

end

def answer (S : Similarities A E) (W : Submodule ℝ E) (j : ℕ) (s G : List A) (x : E) :=
  (4:ℝ)^j • S.unturn (s++G)
    ((Trip.factor S.ρ s)⁻¹ • x - place S W (points S.f G 0) s)

def offset (S : Similarities A E) (W : Submodule ℝ E) (j : ℕ)
    (r s G : List A) (x : E) :=
  S.unturn (s++G) ((4:ℝ)^j • diff S W r s x)

theorem answer_eq (w : S.stable p W) (eq : Trip.factor S.ρ r = Trip.factor S.ρ s)
    (j : ℕ) (G : List A) (z : E) :
    answer S W j s G (proj W (points S.f (r++G) z)) =
      ((4:ℝ)^j * Trip.factor S.ρ G) • proj W z + offset S W j r s G (points S.f G z) := by
  rw [answer,apply_append,←eq]
  let y := points S.f G z
  let y₀ := points S.f G 0
  have diff_eq :
      (Trip.factor S.ρ r)⁻¹ • proj W (points S.f r y) - place S W y₀ s =
        (place S W y s - place S W y₀ s) + diff S W r s y := by
    change place S W y r - _ = _ + (place S W y r - place S W y s)
    abel
  rw [diff_eq,distribute,smul_add,S.unturn_more,unwind w,commute w]
  unfold y y₀
  rw [undo_word,sub_zero,map_smul,mul_smul,offset,factor]

end Aim
end CutOverlaps.History.Junction
end

/-! The exact mesh conversion for a packet of half-width h. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}

theorem fine (h : ℕ) : period (h+h) = ((4:ℝ)^h)⁻¹ := by
  rw [Orbit.mesh,period,tolerance_nat,←mul_pow,show (1:ℝ)/2 * (1/2) = (4:ℝ)⁻¹ by norm_num,inv_pow]

theorem packet {d : ℝ} (near : (4:ℝ)^(j+h)*d ≤ C) :
    (4:ℝ)^j * d ≤ C * period (h+h) := by
  rw [fine,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [pow_add,mul_right_comm] at near
  exact near

def residual (j : ℕ) (r : ℝ) := max (Real.log ((4:ℝ)^j * r)) 0

theorem residual_nn (j : ℕ) (r : ℝ) : 0 ≤ residual j r := le_max_right _ _

omit [FiniteDimensional ℝ E] in
theorem residual_eq (valid : spanCost S G ≤ Flight.level j) :
    Real.exp (residual j (Trip.factor S.ρ G)) = (4:ℝ)^j * Trip.factor S.ρ G := by
  have pr := Trip.factor_pos S.pos G
  have eq : 0 ≤ Real.log ((4:ℝ)^j * Trip.factor S.ρ G) := by
    rw [Real.log_mul (by positivity) pr.ne',Real.log_pow]
    unfold spanCost Flight.level at valid
    linarith
  rw [residual,max_eq_left eq,Real.exp_log (by positivity)]

end Aim
end CutOverlaps.History.Junction
end

/-! Displacement is bounded by the coefficient distance throughout the trapped carrier. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}

theorem fitted {y : E} (po : o ∈ S.carrier p)
    (py : y ∈ S.carrier p) (bound : dist y o ≤ R)
    (r s : List A) (W : Submodule ℝ E) :
    ‖diff S W r s y‖ ≤ (1+R) * distance S p W o r s := by
  have le : ‖diff S W r s o‖ ≤ distance S p W o r s := le_max_left _ _
  have h := (slope_dist py po W o r s).trans
    (mul_le_mul_of_nonneg_left bound (distance_nn ..))
  rw [dist_eq_norm] at h
  linarith only [h,le,norm_sub_norm_le (diff S W r s y) (diff S W r s o)]

theorem dist_off (S : Similarities A E) (W : Submodule ℝ E) (j : ℕ) (s G : List A)
    (r t : List A) (x y : E) :
    dist (offset S W j r s G x) (offset S W j t s G y) =
      (4:ℝ)^j * dist (diff S W r s x) (diff S W t s y) := by
  rw [offset,offset,S.unturn_dist,dist_eq_norm,←smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity),dist_eq_norm]

theorem norm_off (S : Similarities A E) (W : Submodule ℝ E) (j : ℕ) (r s G : List A)
    (x : E) : ‖offset S W j r s G x‖ = (4:ℝ)^j * ‖diff S W r s x‖ := by
  rw [offset,S.unturn_norm,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem compare {x y : E} (po : o ∈ S.carrier p)
    (px : x ∈ S.carrier p) (py : y ∈ S.carrier p) (bound : dist x o ≤ R)
    (r s t : List A) (W : Submodule ℝ E) :
    dist (diff S W r s x) (diff S W t s y) ≤
      (1+R)*distance S p W o r t + distance S p W o t s * dist x y := by
  apply (dist_triangle _ (diff S W t s x) _).trans
  refine add_le_add ?_ (slope_dist px py W o t s)
  rw [dist_eq_norm,diff,diff,sub_sub_sub_cancel_right]
  exact fitted po px bound r t W

end Aim
end CutOverlaps.History.Junction
end

/-! Insert the three fixed bridges. The scale is constant on each ratio class. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
abbrev Tag (A : Type*) := List A × List A × List A

namespace Tag
variable {q : Tag A}

def pilot (q : Tag A) (l : List A) := q.1 ++ l
def early (q : Tag A) (l : List A) := q.pilot l ++ q.2.1
def fill (q : Tag A) (l r : List A) := q.early l ++ (r ++ q.2.2)

def price (S : Similarities A E) (q : Tag A) (j : ℕ) (l : List A) (d : ℝ) :=
  residual j (Trip.factor S.ρ (q.early l) * (d * Trip.factor S.ρ q.2.2))

section
omit [FiniteDimensional ℝ E]

theorem price_eq (S : Similarities A E) (q : Tag A) (j : ℕ) (l r : List A) :
    q.price S j l (Trip.factor S.ρ r) = residual j (Trip.factor S.ρ (q.fill l r)) := by
  rw [price,fill,S.factor_append,S.factor_append]

theorem read_ratio (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (u : Word A g) :
    (readWord (marker S e) u).ratio = Trip.factor S.ρ (List.ofFn u) := by
  rw [readWord,Shuffle.ratio]
  rfl

end
end Tag
end Aim
end CutOverlaps.History.Junction
end

/-! The moving output, as an affine test in the original coordinates. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
variable {F : Plane K}

def moving (e : E ≃ₗᵢ[ℝ] Space K) (F : Plane K) : E →L[ℝ] E :=
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    (F.starProjection.comp e.toLinearIsometry.toContinuousLinearMap)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem projection (e : E ≃ₗᵢ[ℝ] Space K) (F : Plane K) (v : E) :
    e (moving e F v) = active F (e v) := by
  change e (e.symm (F.starProjection (e v))) = _
  rw [e.apply_symm_apply,Orbit.active,perpendicular,Submodule.starProjection_orthogonal_val,
    sub_sub_cancel]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem contraction (e : E ≃ₗᵢ[ℝ] Space K) (F : Plane K) (v : E) : ‖moving e F v‖ ≤ ‖v‖ := by
  change ‖e.symm (F.starProjection (e v))‖ ≤ _
  rw [e.symm.norm_map]
  exact (F.norm_starProjection_apply_le _).trans_eq (e.norm_map _)

def test (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (F : Plane K) (r s : List A) : Detect.Form E :=
  (moving e F (diff S W r s o),(moving e F).comp (slope S p W r s))

theorem test_kill (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (F : Plane K) (r s : List A) :
    ∀ z ∈ (S.carrier p).directionᗮ, (test S p W e o F r s).2 z = 0 := by
  intro z hz
  rw [test,ContinuousLinearMap.comp_apply,off _ _ _ _ _ _ hz,map_zero]

theorem exact_test (po : o ∈ S.carrier p) (pz : z ∈ S.carrier p)
    (W : Submodule ℝ E) (e : E ≃ₗᵢ[ℝ] Space K) (F : Plane K) (r s : List A) :
    Relay.evalAt o (test S p W e o F r s) z = moving e F (diff S W r s z) := by
  rw [affine_diff pz po,map_add]
  rfl

end Aim
end CutOverlaps.History.Junction
end

/-! The expected displacement is fixed before the rotation word is drawn. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
variable {q : Tag A} {u v₁ v₂ : List A}

structure Safe (S : Similarities A E) (o : E) (R : ℝ) : Prop where
  trap : Trap S o R
  forwards : ∀ w y, dist y o ≤ R → dist (points S.f w y) o ≤ R

theorem safe (d : IntegrableWords p S) (o : E) :
    ∃ R, Safe S o R := by
  obtain ⟨R,h,b,g,_⟩ := d.trapping o
  refine ⟨R,⟨⟨h,b,fun w => g w o ?_⟩,g⟩⟩
  rw [dist_self]
  linarith only [h]

omit [FiniteDimensional ℝ E] in
theorem close (tr : Safe S o R) (q : Tag A) (l r : List A) (x : Path A) :
    dist (points S.f (q.fill l r) (S.Y x)) (points S.f (q.pilot l) o) ≤
      Trip.factor S.ρ l * R := by
  rw [Tag.fill,Tag.early,List.append_assoc,apply_append,S.multiply]
  refine mul_le_mul ?_ (tr.forwards _ _ (tr.trap.bound _)) dist_nonneg (Trip.factor_pos S.pos _).le
  rw [Tag.pilot,S.factor_append]
  exact mul_le_of_le_one_left (Trip.factor_pos S.pos _).le (Relay.ratio_le _ _)

def vector (S : Similarities A E) (W : Submodule ℝ E) (o : E) (j : ℕ)
    (r s : List A) (q : Tag A) (l : List A) :=
  offset S W j r s (q.early l) (points S.f (q.pilot l) o)

def last (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (q : Tag A) :=
  (Shuffle.rotation (marker S e) q.2.2)⁻¹

omit [FiniteDimensional ℝ E] in
theorem last_mem (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (q : Tag A) :
    last S e q ∈ hull (marker S e) := (hull _).inv_mem (Shuffle.rotation_mem _ _)

theorem slide_eq (S : Similarities A E) (W : Submodule ℝ E) (o : E)
    (e : E ≃ₗᵢ[ℝ] Space K) (j : ℕ) (r s : List A) (q : Tag A) (l : List A)
    (u : Word A g) :
    slide e (last S e q) (vector S W o j r s q l)
        (readWord (marker S e) u).unitaryPart =
      offset S W j r s (q.fill l (List.ofFn u)) (points S.f (q.pilot l) o) := by
  apply e.injective
  rw [slide,last,readWord,Shuffle.turn,e.apply_symm_apply,vector,offset,offset,
    Tag.fill,←List.append_assoc,←List.append_assoc,S.unturn_more _ q.2.2,
    reverse_word, S.unturn_more _ (List.ofFn u)]
  simp only [reverse_word]

variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]

theorem vector_bound (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (size : (4:ℝ)^j * distance S p W o r s ≤ C) :
    ‖vector S W o j r s q l‖ ≤ (1+R) * C := by
  rw [vector,norm_off]
  have cap := fitted po (d.maps_carrier (q.pilot l) po) (tr.base _) r s W
  have hR := tr.pos
  refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ (4:ℝ)^j)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left size (by linarith)

end Aim
end CutOverlaps.History.Junction
end

/-! Every moving coefficient is dominated by the affine test norm. Changes of centers cost at most their coefficient distance. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
variable {F : Plane K}

theorem test_le (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (F : Plane K) (r s : List A) :
    ‖test S p W e o F r s‖ ≤ distance S p W o r s := by
  apply max_le_max (contraction _ _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  exact (contraction _ _ _).trans ((Flight.slope S p W r s).le_opNorm z)

theorem test_triangle (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (F : Plane K) (r s t : List A) :
    ‖test S p W e o F r s‖ ≤ distance S p W o r t + ‖test S p W e o F t s‖ := by
  have a : test S p W e o F r s = test S p W e o F r t + test S p W e o F t s := by
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun z => ?_)
    · simp only [test,Prod.fst_add,diff,map_sub,sub_add_sub_cancel]
    · simp only [test,Prod.snd_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
        Flight.slope,ContinuousLinearMap.sub_apply,map_sub,sub_add_sub_cancel]
  rw [a]
  exact (norm_add_le _ _).trans (add_le_add (test_le ..) le_rfl)

theorem motion_bound {Ω : Type*} (w : Ω → Word A n) (x y : Ω) (i : K × Option K)
    (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (F : Plane K) :
    |Ledger.moving S p W e o F w i x - Ledger.moving S p W e o F w i y| ≤
      ‖test S p W e o F (List.ofFn (w x)) (List.ofFn (w y))‖ := by
  let a := test S p W e o F (List.ofFn (w x)) (List.ofFn (w y))
  have le (z : E) : |e (moving e F z) i.1| ≤ ‖moving e F z‖ :=
    (PiLp.norm_apply_le (e (moving e F z)) i.1).trans_eq (e.norm_map _)
  unfold Ledger.moving
  cases he : i.2 with
  | none =>
    have b := (le (diff S W (List.ofFn (w x)) (List.ofFn (w y)) o)).trans (Relay.left a)
    rw [diff,map_sub,map_sub,projection,projection,PiLp.sub_apply] at b
    exact b
  | some j =>
    let z := e.symm (EuclideanSpace.single j 1)
    have b := (le (Flight.slope S p W (List.ofFn (w x)) (List.ofFn (w y)) z)).trans (a.2.le_opNorm z)
    have one : ‖z‖ = 1 := by simp [z]
    rw [Flight.slope,ContinuousLinearMap.sub_apply,map_sub,map_sub,projection,projection,PiLp.sub_apply,
      one,mul_one] at b
    exact b.trans (Relay.right a)

end Aim
end CutOverlaps.History.Junction
end

/-! The displacement of two equal-ratio words belongs to the effective quotient. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
variable {q : Tag A} {u v₁ v₂ : List A}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]

theorem valid_diff (d : IntegrableWords p S) (stable : S.stable p W)
    (eq : Trip.factor S.ρ r = Trip.factor S.ρ s) (pz : z ∈ S.carrier p) :
    diff S W r s z ∈ ArcTest.field p S W := by
  apply ((ArcTest.field p S W).smul_mem_iff (Trip.factor_pos S.pos r).ne').mp
  rw [scaled_diff eq,←map_sub]
  have h : points S.f r z - points S.f s z ∈ (S.carrier p).direction :=
    AffineSubspace.vsub_mem_direction (d.maps_carrier _ pz) (d.maps_carrier _ pz)
  refine ⟨?_,Wᗮ.starProjection_apply_mem _⟩
  rw [proj,Submodule.starProjection_orthogonal_val]
  exact (S.carrier p).direction.sub_mem h (stable.1 (W.starProjection_apply_mem _))

theorem effective (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (stable : S.stable p W) (eq : Trip.factor S.ρ r = Trip.factor S.ρ s)
    (e : E ≃ₗᵢ[ℝ] Space K) (j : ℕ) (q : Tag A) (l : List A) :
    vector S W o j r s q l ∈ ArcTest.field p S W := by
  let U := Shuffle.rotation (marker S e) (s ++ q.early l)
  have mem : U ∈ hull (marker S e) := Shuffle.rotation_mem _ _
  have inside := valid_diff d stable eq (d.maps_carrier (q.pilot l) po)
  have a := zone (e := e) d stable ((hull _).inv_mem mem)
    ((ArcTest.field p S W).smul_mem ((4:ℝ)^j) inside)
  unfold U at a
  rw [←reverse_word,e.symm_apply_apply] at a
  exact a

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSingletonClass A] [Countable A] in
theorem unspin (w : S.stable p W) (e : E ≃ₗᵢ[ℝ] Space K) (s : List A) (v : E) :
    speed S e W (S.unturn s v) = speed S e W v := by
  let t := marker S e
  let F := ArcTest.split t (chart e W)
  have f : invariant t F := (CompactTurn.carries _).plane (chart_inv e w)
  let U := (Shuffle.rotation t s)⁻¹
  have mem : U ∈ hull t := (hull _).inv_mem (Shuffle.rotation_mem _ _)
  have h : active F (U (e v)) = U (active F (e v)) := by
    rw [Orbit.active,rotate_plane _ _ (fun _ hz => keep f mem hz),Orbit.active,map_sub]
  unfold ArcTest.speed
  rw [reverse_word]
  exact (congrArg norm h).trans (U.norm_map _)

end Aim
end CutOverlaps.History.Junction
end

/-! On a true packet, every candidate center is predicted to within the same one-mesh error. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
variable {q : Tag A} {u v₁ v₂ : List A}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]

def radius (C R : ℝ) := (1+R)*C + C*R

theorem shifted (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (tr : Safe S o R) (short : Trip.factor S.ρ l ≤ period (h+h))
    (near : (4:ℝ)^(j+h) * distance S p W o r t ≤ C)
    (size : (4:ℝ)^j * distance S p W o t s ≤ C)
    (e : E ≃ₗᵢ[ℝ] Space K) (q : Tag A) (u : Word A g) (x : Path A) :
    let G := q.fill l (List.ofFn u)
    dist (offset S W j r s G (points S.f G (S.Y x)))
      (slide e (last S e q) (vector S W o j t s q l) (readWord (marker S e) u).unitaryPart) ≤
      radius C R * period (h+h) := by
  intro G
  rw [slide_eq,dist_off]
  have cmp := compare po (d.maps_carrier G (all_carrier d po x)) (d.maps_carrier (q.pilot l) po)
    (tr.forwards _ _ (tr.trap.bound _)) r s t W
  have hR := tr.trap.pos
  have small := (close tr q l (List.ofFn u) x).trans
    (mul_le_mul_of_nonneg_right short (zero_le_one.trans hR))
  apply (mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ (4:ℝ)^j)).trans
  rw [radius,mul_add,add_mul ((1+R)*C) (C*R)]
  refine add_le_add ?_ ?_
  · rw [mul_left_comm, mul_assoc (1+R) C]
    exact mul_le_mul_of_nonneg_left (packet near) (by linarith)
  rw [←mul_assoc,mul_assoc C]
  exact mul_le_mul size (small.trans_eq (mul_comm _ _)) dist_nonneg
    ((mul_nonneg (by positivity) (distance_nn ..)).trans size)

theorem expected (d : IntegrableWords p S) (po : o ∈ S.carrier p) (w : S.stable p W)
    (tr : Safe S o R) (short : Trip.factor S.ρ l ≤ period (h+h))
    (eq : Trip.factor S.ρ r = Trip.factor S.ρ s)
    (near : (4:ℝ)^(j+h) * distance S p W o r t ≤ C)
    (size : (4:ℝ)^j * distance S p W o t s ≤ C)
    (e : E ≃ₗᵢ[ℝ] Space K) (q : Tag A) (u : Word A g) (x : Path A)
    (valid : spanCost S (q.fill l (List.ofFn u)) ≤ Flight.level j) :
    let G := q.fill l (List.ofFn u)
    let a := q.price S j l (readWord (marker S e) u).ratio
    dist (answer S W j s G (proj W (points S.f (r++G) (S.Y x))))
      (blown S W a x + slide e (last S e q) (vector S W o j t s q l)
        (readWord (marker S e) u).unitaryPart) ≤ radius C R * period (h+h) := by
  dsimp only
  rw [answer_eq w eq,blown,Tag.read_ratio,Tag.price_eq,residual_eq valid]
  unfold Similarities.project
  rw [dist_add_left]
  exact shifted d po tr short near size e q u x

end Aim
end CutOverlaps.History.Junction
end

/-! A witness of separation inside two packets forces the affine test of their centers to be large. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}

theorem separation {x y u v a b : ℝ} (first : (4:ℝ)^(j+h)*|x-u| ≤ 1)
    (second : (4:ℝ)^(j+h)*|y-v| ≤ 1)
    (far : tolerance ((a+a)+(a+a)) < 4^j*|u-v|)
    (room : (a+a)+(a+a)+2 ≤ b) (small : (a+a)+(a+a)+2 ≤ (h:ℝ)+h) :
    tolerance b ≤ 4^j*|x-y| := by
  have e : tolerance ((a+a)+(a+a)+2) = tolerance ((a+a)+(a+a))/4 := by
    rw [Grid.tolerance_add,show tolerance 2 = 1/4 by norm_cast; norm_num [tolerance]]
    ring
  have cost := (tolerance_anti room).trans_eq e
  have tiny : period (h+h) ≤ tolerance ((a+a)+(a+a))/4 := by
    rw [period,Nat.cast_add]
    exact (tolerance_anti small).trans_eq e
  have bnd := dist_triangle4 u x y v
  rw [dist_comm u x] at bnd
  simp only [Real.dist_eq] at bnd
  have r := mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ (4:ℝ)^j)
  linarith only [cost,tiny,packet first,packet second,far,r,tolerance_pos ((a+a)+(a+a))]

theorem apart {Ω T : Type*} {w : Ω → Word A n} {F : Plane K} {X : T → Ω → ℝ}
    {x y u v : Ω} {a b : ℝ}
    (xu : Weave.close (Ledger.moving S p W e o F w) X (j+h) x u)
    (yv : Weave.close (Ledger.moving S p W e o F w) X (j+h) y v)
    (far : Ledger.far (Ledger.moving S p W e o F w) j a u v)
    (room : (a+a)+(a+a)+2 ≤ b) (small : (a+a)+(a+a)+2 ≤ (h:ℝ)+h) :
    tolerance b ≤ 4^j * ‖test S p W e o F (List.ofFn (w x)) (List.ofFn (w y))‖ := by
  obtain ⟨i,hi⟩ := far
  exact (separation (xu.1 i) (yv.1 i) hi room small).trans
    (mul_le_mul_of_nonneg_left (motion_bound ..) (by positivity))

end Aim
end CutOverlaps.History.Junction
end

/-! Compute the moving displacement before the two independent words. Its size is tested by just one affine map. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Aim
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
variable {q : Tag A} {u v₁ v₂ : List A}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]
def plane (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (W : Submodule ℝ E) :=
  ArcTest.split (marker S e) (chart e W)

def pretest (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (r s : List A) (q : Tag A) :=
  Relay.pull S o (test S p W e o (plane S e W) r s) q.1

theorem pretest_kill (d : IntegrableWords p S) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (r s : List A) (q : Tag A) :
    ∀ z ∈ (S.carrier p).directionᗮ, (pretest S p W e o r s q).2 z = 0 :=
  Relay.pull_kill d.carrier_stable o (test_kill S p W e o (plane S e W) r s) _

theorem speed_eq (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (w : S.stable p W) (e : E ≃ₗᵢ[ℝ] Space K)
    (r s : List A) (q : Tag A) (j : ℕ) (l : List A) :
    ArcTest.speed S e W (vector S W o j r s q l) =
      (4:ℝ)^j * ‖Relay.evalAt o (pretest S p W e o r s q) (points S.f l o)‖ := by
  rw [vector,offset,unspin w,pretest,Relay.pull_eval,←apply_append,
    exact_test po (d.maps_carrier _ po),ArcTest.speed]
  rw [←projection,map_smul,e.norm_map,norm_smul,Real.norm_of_nonneg (by positivity)]
  rfl

omit [BorelSpace E] [Countable A] [MeasurableSingletonClass A] in
theorem affordable (tr : Trap S o R) (q : Tag A) (e : E ≃ₗᵢ[ℝ] Space K)
    (p : Law A) (W : Submodule ℝ E) (r s : List A)
    (tiny : tolerance (δ/2*h)*(1+R) ≤ Trip.factor S.ρ q.1)
    (large : tolerance (δ/4*h) ≤ (4:ℝ)^j * ‖test S p W e o (plane S e W) r s‖) :
    tolerance (δ*h) ≤ (4:ℝ)^j * (tolerance (δ/4*h) * ‖pretest S p W e o r s q‖) := by
  let T := test S p W e o (plane S e W) r s
  have b := (mul_le_mul_of_nonneg_right tiny (norm_nonneg T)).trans (Relay.lower tr T q.1)
  have a : tolerance (δ/2*h)*‖T‖ ≤ ‖pretest S p W e o r s q‖ := by
    rw [mul_comm _ (1+R),mul_assoc] at b
    exact le_of_mul_le_mul_left b (by linarith only [tr.pos])
  have eq : tolerance (δ*h) =
      tolerance (δ/4*h)*(tolerance (δ/2*h)*tolerance (δ/4*h)) := by
    rw [←Grid.tolerance_add,←Grid.tolerance_add]
    ring_nf
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left large
    (tolerance_pos _).le) (tolerance_pos _).le).trans ?_
  rw [mul_left_comm _ ((4:ℝ)^j),mul_left_comm _ ((4:ℝ)^j)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a
    (tolerance_pos _).le) (by positivity)

end Aim
end CutOverlaps.History.Junction
end
