import CutOverlaps.RotationProducts
import CutOverlaps.RotationSmoothing

/-! The finite estimate is uniform over L¹-bounded tests with any prescribed polynomial Lipschitz growth. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u

def Estimate {Γ : Type u} [Group Γ] [MetricSpace Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) (M C : ℝ) (D : ℕ) : Prop :=
  ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ η : ℝ, 0 < η → ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R →
    ∀ k : ℕ, l ≤ k → ∀ (I : Type u) [Fintype I] (q : Fin k → I → ℝ) (p : Fin k → I → Γ),
      (∀ i, Offer.law (q i)) →
      (∀ i x, Sieve.broad μ (1/(8*R)) (q i) (p i) x ≤ M) →
      ∀ F : Γ → ℝ, (∫ x, |F x| ∂μ) ≤ 1 → (∀ x y, |F x-F y| ≤ C*R^D * dist x y) →
        |Offer.mean (Offer.product q) (fun w => F (Pool.read p w)) - ∫ x, F x ∂μ| ≤ η
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! A dyadic factor chosen from the original radius, independently of the demanded error. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

theorem dyadic {R : ℝ} {d : ℕ} (pd : 0 < d) (big : ((2:ℝ)^d)^m ≤ R) (pm : 1 ≤ m) :
    ∃ j ≥ m, ((2:ℝ)^j)^d ≤ R ∧ R ≤ ((2:ℝ)^j)^(2*d) := by
  have two : 1 < (2:ℝ)^d := one_lt_pow₀ (by norm_num) pd.ne'
  have one := (one_le_pow₀ two.le (n := m)).trans big
  obtain ⟨j,lo,hi⟩ := exists_nat_pow_near one two
  have mj : m ≤ j := by
    by_contra! lt
    exact hi.not_ge ((pow_le_pow_right₀ two.le lt).trans big)
  refine ⟨j,mj,?_,?_⟩
  · rwa [←pow_mul,mul_comm,pow_mul]
  apply hi.le.trans
  rw [←pow_mul,←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  have hj := pm.trans mj
  nlinarith [Nat.mul_le_mul_left d hj]

theorem iterate_bound {R X r : ℝ} {d : ℕ} (pr : 0 < r) (sr : r ≤ 1)
    (one : 1 ≤ R) (two : 2 ≤ X) (big : R ≤ X^(2*d)) (D e : ℕ) :
    let s := (X⁻¹)^(2*d*D+e)*r
    0 < s ∧ s ≤ (1/2:ℝ)^e ∧ R^D*s ≤ (1/2:ℝ)^e := by
  have px : 0 < X := by linarith
  have i : X⁻¹ ≤ 1/2 := by rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) two
  intro s
  have p : 0 < s := by unfold s;positivity
  have t : R^D*s ≤ (1/2:ℝ)^e := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) big D) p.le).trans
    calc
      _ = (X⁻¹)^e * r := by
        dsimp only [s]
        rw [pow_add,←pow_mul, inv_pow (n := 2*d*D)]
        field_simp
      _ ≤ _ := (mul_le_of_le_one_right (by positivity) sr).trans
        (pow_le_pow_left₀ (by positivity) i _)
  exact ⟨p,(le_mul_of_one_le_left p.le (one_le_pow₀ one)).trans t,t⟩
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Compare an unsmoothed expectation to integration against its double cone, using a one-sided shift bound. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

theorem compare (q : I → ℝ) (p : I → Γ) (pr : 0 < r) (cf : Continuous f)
    (cost : ∀ t, dist t 1 ≤ 2*r → mean q (fun i => diff t f (p i)) ≤ η) :
    mean q (fun i => f (p i)) - (∫ z, broad μ r q p z * f z ∂μ) ≤ η := by
  let a := mean q (fun i => f (p i))
  let b (t) := mean q (fun i => f (t*p i))
  let k := double μ r 1
  have ck : Density μ k := double_density μ _ _
  have cb : Continuous b := mean_cont q (u := fun i t => f (t*p i))
    (fun _ => cf.comp (continuous_id.mul continuous_const))
  have lo (t : Γ) : k t * (a - η) ≤ k t * b t := by
    rcases le_or_gt (dist t 1) (2*r) with le|gt
    · have d : a - b t ≤ η := by unfold a b;rw [difference];exact cost t le
      exact mul_le_mul_of_nonneg_left (by linarith only [d]) (ck.nn t)
    have zero : k t = 0 := double_zero μ pr (gt.le.trans_eq (dist_comm _ _))
    rw [zero,zero_mul,zero_mul]
  have le := integral_mono (integ μ (ck.cont.mul continuous_const))
    (integ μ (ck.cont.mul cb)) lo
  simp only [Pi.mul_apply,integral_mul_const,ck.mean,one_mul] at le
  rw [broad_average q p cf]
  change a - (∫ t, k t * b t ∂μ) ≤ η
  linarith only [le]
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! A uniform density error pairs with the L¹ norm of a signed test. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

omit [IsTopologicalGroup Γ] [Group Γ] [Bi Γ] [μ.IsHaarMeasure] in
theorem integral_error (cf : Continuous f) (cg : Continuous g)
    (size : (∫ x, |f x| ∂μ) ≤ 1) (pe : 0 ≤ ε) (bound : ∀ y, |g y - 1| ≤ ε) :
    |(∫ y, g y * f y ∂μ) - ∫ y, f y ∂μ| ≤ ε := by
  have prod : Integrable (fun x => g x * f x) μ := integ μ (cg.mul cf)
  rw [←integral_sub prod (integ μ cf)]
  apply abs_integral_le_integral_abs.trans
  have h : Integrable (fun y => |g y*f y - f y|) μ := integ μ ((cg.mul cf).sub cf).abs
  have l := integral_mono h (show Integrable (fun y => ε*|f y|) μ from (integ μ cf.abs).const_mul ε) (fun y => by
    rw [←sub_one_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (bound y) (abs_nonneg _))
  rw [integral_const_mul] at l
  exact l.trans (mul_le_of_le_one_right pe size)
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! A connected orbit contains arbitrarily long lists of points with controlled separation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [PreconnectedSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (co : ∀ x, Continuous (fun g => ρ g x))
    {m : ℕ} {M : ℝ}

include co in
theorem spaced (y : E) (zero : (∫ g, ⟪y,ρ g y⟫ ∂μ) = 0) :
    ∃ a : Fin m → Γ, ∀ i j : Fin m, i < j →
      ‖y‖ ≤ (m:ℝ) * dist (ρ (a i) y) (ρ (a j) y) := by
  obtain ⟨g,orth⟩ := find_zero μ (continuous_const.inner (co y))
    (show 0 ≤ ⟪y,ρ 1 y⟫ by rw [map_one];exact real_inner_self_nonneg) zero
  have far : ‖y‖ ≤ dist y (ρ g y) := by
    rw [dist_eq_norm]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,orth]
    nlinarith [sq_nonneg ‖ρ g y‖]
  let F : Γ → ℝ := fun h => (m:ℝ) * dist y (ρ h y)
  have c : Continuous F := continuous_const.mul (continuous_const.dist (co y))
  have point (i : Fin m) : ∃ h, F h = (i:ℕ)*‖y‖ := by
    apply intermediate_value_univ 1 g c
    constructor
    · unfold F
      rw [map_one]
      change (m:ℝ) * dist y y ≤ _
      rw [dist_self,mul_zero]
      positivity
    exact mul_le_mul (Nat.cast_le.mpr i.isLt.le) far (norm_nonneg _) (by positivity)
  choose a ha using point
  refine ⟨a, fun i j hij => ?_⟩
  have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  have t := mul_le_mul_of_nonneg_right l (norm_nonneg y)
  have d := mul_le_mul_of_nonneg_left (dist_triangle y (ρ (a i) y) (ρ (a j) y))
    (Nat.cast_nonneg (α := ℝ) m)
  have h1 := ha i
  have h2 := ha j
  unfold F at h1 h2
  linarith only [t,d,h1,h2]
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! A bounded density cannot place too much weight at the unique point near a specified center. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [PreconnectedSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (co : ∀ x, Continuous (fun g => ρ g x))
    {m : ℕ} {M : ℝ}

variable {m : ℕ} {M : ℝ}
theorem packing {X : Type*} [PseudoMetricSpace X] (x : X) {r : ℝ}
    (a : Fin m → X) (sep : ∀ i j : Fin m, i < j → r ≤ (m:ℝ) * dist (a i) (a j))
    (w : Fin m → ℝ) (nn : ∀ i, 0 ≤ w i) (top : ∀ i, w i ≤ M) (nr : 0 ≤ r)
    (pm : 0 < m) :
    ∑ i, w i * r^2 ≤ M*r^2 + (2*(m:ℝ))^2 * ∑ i, w i * dist x (a i)^2 := by
  letI : Nonempty (Fin m) := ⟨⟨0,pm⟩⟩
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ (fun j => dist x (a j))
    Finset.univ_nonempty
  have far (j : Fin m) (h : i ≠ j) : r ≤ 2*(m:ℝ) * dist x (a j) := by
    have d : r ≤ (m:ℝ) * dist (a i) (a j) := by
      rcases h.lt_or_gt with lt|gt
      · exact sep i j lt
      rw [dist_comm]
      exact sep j i gt
    have z := (dist_triangle_left (a i) (a j) x).trans
      (add_le_add (least j (Finset.mem_univ _)) le_rfl)
    apply d.trans
    apply (mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ m)).trans
    exact le_of_eq (by ring)
  have aux (j : Fin m) :
      w j * r^2 ≤ (if i = j then M*r^2 else 0) +
        (2*(m:ℝ))^2 * (w j * dist x (a j)^2) := by
    have v := nn j
    by_cases h : i = j
    · rw [if_pos h]
      exact (mul_le_mul_of_nonneg_right (top j) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    rw [if_neg h,zero_add]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nr (far j h) 2) v).trans
    exact le_of_eq (by ring)
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    ← Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! A double cone on an arbitrary independent product factors into two single cone averages. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool

theorem convolve (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (q : Fin n → I → ℝ) (p : Fin n → I → Γ) (s : ℝ) (x y : Γ) :
    march q p (double μ s y) x = ∫ z, cone μ s x z * march q p (cone μ s y) z ∂μ := by
  change _ = ∫ z, cone μ s x z * act (Offer.product q) (Pool.read p) (cone μ s y) z ∂μ
  rw [action_mean μ _ _ (cone_cont _ _ _) (cone_cont _ _ _)]
  apply congrArg (mean (Offer.product q))
  funext w
  unfold coeff
  rw [exchange]
  exact double_symm μ s y (x*Pool.read p w)

theorem pairing (q : Fin (n+1) → I → ℝ) (p : Fin (n+1) → I → Γ) (s : ℝ) (y : Γ) :
    broad μ s (Offer.product q) (Pool.read p) y =
      ∫ z, narrow μ s (q 0) (p 0) z *
        march (fun i : Fin n => q i.succ) (fun i => p i.succ) (cone μ s y) z ∂μ := by
  let u := fun i : Fin n => q i.succ
  let v := fun i : Fin n => p i.succ
  have cf : Continuous (march u v (cone μ s y)) :=
    mean_cont (Offer.product u) (u := fun w z => cone μ s y (z*Pool.read v w))
      (fun _ => (cone_cont _ _ _).comp (continuous_id.mul continuous_const))
  change _ = ∫ z, narrow μ s (q 0) (p 0) z * march u v (cone μ s y) z ∂μ
  unfold narrow
  rw [mean_cost μ (q 0) (fun i => cone_cont μ s (p 0 i)) cf]
  have e : broad μ s (Offer.product q) (Pool.read p) y = march q p (double μ s y) 1 := by
    simp only [broad,march,one_mul,double_symm μ s y]
  rw [e,march_cons]
  apply congrArg (mean (q 0))
  funext i
  rw [one_mul]
  exact convolve μ u v s (p 0 i) y
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! The dyadic scale for the last step may depend on the required error. The initial scale never does. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

theorem final_band (m : ℕ) (pe : 0 < ε) :
    ∃ j ≥ m, ∃ l : ℕ, 2 * (2 * (3/4:ℝ)^l + 8*((2:ℝ)^j)⁻¹) ≤ ε^2 := by
  have hj := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨j,mj,small⟩ := ((eventually_ge_atTop m).and
    (hj.eventually (ge_mem_nhds (show (0:ℝ) < ε^2/32 by positivity)))).exists
  obtain ⟨l,low⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ε^2/8 by positivity)
    (by norm_num : (3/4:ℝ) < 1)
  refine ⟨j,mj,l,?_⟩
  rw [one_div,inv_pow] at small
  linarith only [low,small]

theorem fine_enough (d j : ℕ) {C : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∃ e : ℕ, (1/2:ℝ)^e ≤ 1 / ((2:ℝ)^j)^d ∧ C*(2*(1/2:ℝ)^e) ≤ ε := by
  let a := 1 / ((2:ℝ)^j)^d
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨e,h⟩ := exists_pow_lt_of_lt_one (lt_min pa
    (show 0 < ε / (2*C) by positivity)) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨x,y⟩ := lt_min_iff.mp h
  refine ⟨e,x.le,?_⟩
  exact le_trans (le_of_eq (by ring)) ((lt_div_iff₀ (by positivity)).mp y).le
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Averaging the packing inequality against right-invariant Haar measure. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [IsTopologicalGroup Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (co : ∀ x, Continuous (fun g => ρ g x))
    {m : ℕ} {M : ℝ}

theorem sum_shifts (a : Fin m → Γ) {F : Γ → ℝ} (cf : Continuous F) :
    (∫ g, ∑ i, F (g*a i) ∂μ) = (m:ℝ) * ∫ g, F g ∂μ := by
  have int (i : Fin m) (_ : i ∈ Finset.univ) : Integrable (fun g => F (g*a i)) μ :=
    integ μ (cf.comp (continuous_id.mul continuous_const))
  rw [integral_finset_sum _ int]
  simp only [integral_mul_right_eq_self,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem average (a : Fin m → Γ) {r : ℝ}
    {h d : Γ → ℝ} (hh : Density μ h) (cd : Continuous d)
    (pack : ∀ g : Γ, ∑ i, h (g*a i) * r^2 ≤ M*r^2 +
      (2*(m:ℝ))^2 * ∑ i, h (g*a i) * d (g*a i)^2) :
    (m:ℝ) * r^2 ≤ M*r^2 + (2*(m:ℝ))^2 * ((m:ℝ) * ∫ g, h g * d g^2 ∂μ) := by
  let F := fun g => h g*r^2
  let G := fun g => h g*d g^2
  have cf : Continuous F := hh.cont.mul continuous_const
  have cg : Continuous G := hh.cont.mul (cd.pow 2)
  have cont {f : Γ → ℝ} (c : Continuous f) :
      Continuous (fun g => ∑ i, f (g*a i)) :=
    continuous_finset_sum _ fun i _ => c.comp (continuous_id.mul continuous_const)
  have le := integral_mono (integ μ (cont cf)) (integ μ (continuous_const.add
    (continuous_const.mul (cont cg)))) pack
  simp only [Pi.add_apply,Pi.mul_apply] at le
  rw [sum_shifts μ a cf,integral_add (integrable_const _)
    ((integ μ (cont cg)).const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,sum_shifts μ a cg] at le
  dsimp only [F,G] at le
  rwa [integral_mul_const,hh.mean,one_mul] at le
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! An explicit displacement bound under any bounded density, uniform in the representation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [IsTopologicalGroup Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (co : ∀ x, Continuous (fun g => ρ g x))
    {m : ℕ} {M : ℝ}

def loss (m : ℕ) : ℝ := 1/(2*(2*(m:ℝ))^2)

theorem loss_pos (pm : 0 < m) : 0 < loss m := by unfold loss; positivity

theorem loss_one (pm : 0 < m) : loss m ≤ 1 := by
  have u : (1:ℝ) ≤ m := by exact_mod_cast pm
  unfold loss
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [u]

variable [PreconnectedSpace Γ]

include co in
theorem gap (x y : E) (zero : (∫ g, ⟪y,ρ g y⟫ ∂μ) = 0)
    {h : Γ → ℝ} (hh : Density μ h) (high : ∀ g, h g ≤ M) (pm : 0 < m) (hm : 2*M ≤ m) :
    loss m * ‖y‖^2 ≤ ∫ g, h g * dist x (ρ g y)^2 ∂μ := by
  obtain ⟨a,sep⟩ := spaced μ ρ co y zero (m := m)
  let d := fun g => dist x (ρ g y)
  have cont : Continuous d := continuous_const.dist (co y)
  have h := average μ a hh cont (r := ‖y‖) (M := M) (fun g =>
    packing x (fun i => ρ (g*a i) y) (fun i j hij => by
      simp only [map_mul]
      change ‖y‖ ≤ (m:ℝ) * dist (ρ g (ρ (a i) y)) (ρ g (ρ (a j) y))
      rw [(ρ g).isometry.dist_eq]
      exact sep i j hij) (fun i => h (g*a i)) (fun _ => hh.nn _) (fun _ => high _)
        (norm_nonneg _) pm)
  have t := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖y‖)
  rw [loss,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m)
  dsimp only [d] at h
  linarith only [h,t]
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Contraction at any prescribed height for real densities on a connected compact group. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Type*} [Group Γ] [MetricSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [IsTopologicalGroup Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (co : ∀ x, Continuous (fun g => ρ g x))
    {m : ℕ} {M : ℝ}

variable [PreconnectedSpace Γ]

include co in
theorem weighted (x y : E) (zero : (∫ g, ⟪y,ρ g y⟫ ∂μ) = 0)
    {h : Γ → ℝ} (hh : Density μ h) (high : ∀ g, h g ≤ M) (pm : 0 < m) (hm : 2*M ≤ m) :
    2 * (∫ g, h g * ⟪x,ρ g y⟫ ∂μ) ≤ ‖x‖^2 + (1-loss m)*‖y‖^2 := by
  have t := gap μ ρ co x y zero hh high pm hm
  have eq (g : Γ) : h g * dist x (ρ g y)^2 =
      h g * (‖x‖^2+‖y‖^2) - 2*(h g * ⟪x,ρ g y⟫) := by
    rw [dist_eq_norm,norm_sub_sq_real,(ρ g).norm_map]
    ring
  have int : Integrable (fun g => h g * ⟪x,ρ g y⟫) μ :=
    integ μ (hh.cont.mul (continuous_const.inner (co y)))
  simp only [eq] at t
  rw [integral_sub ((integ μ hh.cont).mul_const _) (int.const_mul _),
    integral_mul_const,integral_const_mul,hh.mean] at t
  linarith only [t]

variable [μ.IsMulLeftInvariant]

theorem contraction {f g h : Γ → ℝ} (hf : Density μ f) (hg : Density μ g)
    (hh : Density μ h) (high : ∀ z, h z ≤ M) (pm : 0 < m) (hm : 2*M ≤ m) :
    2 * ((∫ x, h x * coeff μ f g x ∂μ) - 1) ≤
      variance μ f + (1-loss m)*variance μ g := by
  have cf := continuous_fluct hf.cont
  have cg := continuous_fluct hg.cont
  have zero : (∫ x, ⟪vec μ cg,rep μ x (vec μ cg)⟫ ∂μ) = 0 := by
    simp only [coeff_simple μ cg cg,coeff_mean μ cg cg,hg.centered,zero_mul]
  have t := weighted μ (rep μ) (strong μ) (vec μ cf) (vec μ cg) zero hh high pm hm
  simp only [coeff_simple μ cf cg,hf.centered_coeff hg,norm_sq,fluct,mul_sub,mul_one] at t
  have int : Integrable (fun x => h x * coeff μ f g x) μ :=
    integ μ (hh.cont.mul (hf.coefficient hg).cont)
  rw [integral_sub int (integ μ hh.cont),hh.mean] at t
  exact t
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! The initial factors may have any common density bound. Broad and narrow averages use the original double cone and cone. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

structure Wide (μ : Measure Γ) (M r : ℝ) (q : I → ℝ) (p : I → Γ) : Prop where
  prob : Offer.law q
  high : ∀ x, broad μ r q p x ≤ M

namespace Wide
variable (h : Wide μ M r q p)
include h

theorem wide : Density μ (broad μ r q p) :=
  mean_density h.prob fun _ => double_density _ _ _

theorem thin (s : ℝ) : Density μ (narrow μ s q p) :=
  mean_density h.prob fun _ => cone_density _ _ _

omit [IsProbabilityMeasure μ] [CompactSpace Γ] in
theorem pre (a : Γ) : Wide μ M r q (fun i => a*p i) := by
  refine ⟨h.prob,fun x => ?_⟩
  have t := h.high (a⁻¹*x)
  have eq (i : I) : double μ r (a*p i) x = double μ r (p i) (a⁻¹*x) := by
    simpa only [mul_inv_cancel_left] using double_left μ r (p i) (a⁻¹*x) a
  simpa only [broad,eq] using t

omit [IsProbabilityMeasure μ] in
theorem inverse : Wide μ M r q (fun i => (p i)⁻¹) := by
  refine ⟨h.prob,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := inv_surjective x
  simpa only [broad,double_inv] using h.high y

end Wide
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Relative Lipschitz control of a narrower regularization costs a factor proportional to the initial bound. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

theorem Wide.test (h : Wide μ M r q p) (hm : 1 ≤ M)
    (pr : 0 < r) (pd : 0 < D) (pt : 0 < θ) (dom : Dominance μ θ D) :
    Sieve.Test μ (M * Sieve.price D θ) r (narrow μ (θ*r) q p) := by
  have pm := zero_lt_one.trans_le hm
  have high (x : Γ) := mul_le_mul_of_nonneg_left (h.high x) pd.le
  have le : D + D/θ ≤ Sieve.price D θ :=
    le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 5/2)
  refine ⟨h.thin _,fun x => ?_,fun x y => ?_⟩
  · have cmp : narrow μ (θ*r) q p x ≤ D * broad μ r q p x := by
      unfold broad narrow mean
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm D]
      exact mul_le_mul_of_nonneg_left (dominate_value pd pt dom pr _ _) (h.prob.1 i)
    apply (cmp.trans (high x)).trans
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans le) pm.le
  have small : narrow μ (θ*r) q p x - narrow μ (θ*r) q p y ≤
      (dist x y / r / θ) * (D * broad μ r q p x) := by
    unfold narrow broad
    rw [difference]
    unfold mean
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm D (q i),mul_left_comm _ (q i)]
    exact mul_le_mul_of_nonneg_left (dominate_change pd pt dom pr _ _ _) (h.prob.1 i)
  apply (small.trans (mul_le_mul_of_nonneg_left (high x) (by positivity))).trans
  have u : D/θ ≤ Sieve.price D θ := (le_add_of_nonneg_left pd.le).trans le
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u pm.le)
    (by positivity : 0 ≤ dist x y / r))
  exact le_of_eq (by ring)
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Shifting an arbitrary initial factor in a correlation costs at most the initial height times the stability tolerance. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

theorem Wide.move (h : Wide μ M r q p) (hm : 1 ≤ M) (st : Stable μ B η r)
    (hf : Sieve.Test μ B r f) (hg : Sieve.Test μ B r g) (t : Γ) (near : dist t 1 ≤ 2*r) :
    mean q (fun i => diff t (coeff μ f g) (p i)) ≤ M*η := by
  obtain ⟨pr,pb,pe,θ,D,pt,pd,small,dom,ok⟩ := st
  have pm := zero_lt_one.trans_le hm
  have ht := hg.correlate hf.prob
  have co : Continuous (diff t (coeff μ f g)) :=
    ht.prob.cont.sub (ht.prob.cont.comp (continuous_const.mul continuous_id))
  have a : mean q (fun i => diff t (coeff μ f g) (p i)) -
      (∫ z, narrow μ (θ*r) q p z * diff t (coeff μ f g) z ∂μ) ≤ 2*B*θ :=
    Sieve.estimate h.prob (fun i => cone_cont μ (θ*r) (p i)) co _
      (fun i => local_loss pr pt (by positivity) co (ht.diff_bound t) (p i))
  have u := h.test hm pr pd pt dom
  have key : M*η/2/(M*Sieve.price D θ) = η/2/Sieve.price D θ := by
    have z := Sieve.price_pos pd pt
    field_simp
  have b := small_pairing co u.prob.cont u.abs (mul_pos pm (Sieve.price_pos pd pt))
    (half_pos (mul_pos pm pe)) (by rw [key]; exact ok t near f g hf hg)
  linarith only [a,b,small,le_mul_of_one_le_left pe.le hm]
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! The first fixed block converts an arbitrary height into the absolute height required for fine-scale gains. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

variable [PreconnectedSpace Γ]

theorem improve (h : Wide μ M r q p) (hm : 1 ≤ M) (st : Stable μ B η r)
    (hg : Sieve.Test μ B r g) (pm : 0 < m) (large : 2*M ≤ m) :
    variance μ (act q p g) ≤ (1-loss m)*variance μ g + 2*(M*η) := by
  have hf := hg.act_test h.prob p
  have lo := contraction μ hf.prob hg.prob h.wide h.high pm large
  have hi := Cascade.compare q p (μ := μ) st.1 (hf.prob.coefficient hg.prob).cont
    (h.move hm st hf hg)
  have eq : variance μ (act q p g) = mean q (fun i => coeff μ (act q p g) g (p i)) - 1 := by
    rw [hf.prob.var_eq,action_mean μ q p hf.prob.cont hg.prob.cont]
  linarith only [lo,hi,eq]
end Cascade
end CutOverlaps.Dictionary.MetricCode
end
