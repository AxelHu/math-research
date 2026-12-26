import CutOverlaps.PassageCovariance

/-! A polynomially fast sequence makes every conjugating correction vanish. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

variable {j : ℕ → ℕ} {e : ∀ i, Peak H (Fin (j i))}

theorem Rapid.vanish [PreconnectedSpace H] (a : Rapid e)
    {y : ℕ → H} (near : ∀ i, Rotor.step (y i).val ≤ (e i).radius) (h : H) :
    Tendsto (fun i => dist ((e i).rep (e i).x)
      ((e i).rep ((e i).x * correction h (y i)))) atTop (𝓝 0) := by
  have sq := (a.scales.const_mul 29).sqrt
  rw [mul_zero,Real.sqrt_zero] at sq
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ sq
  have t := (a.radius.1.const_mul (4*factor K)).sqrt
  rw [mul_zero,Real.sqrt_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with i hi
  have b : 0 < 4 * factor K * (e i).radius :=
    mul_pos (mul_pos (by norm_num) (factor_pos K)) (e i).positive
  have est := slow_orbit (e i).rep (e i).cont ((e i).rep (y i))
    (Real.sqrt_pos.mpr b) hi.le (fun w => by
      rw [Real.sq_sqrt b.le]
      exact (e i).switch_bound _ w (near i)) h
  rw [Fintype.card_fin,mul_assoc (29:ℝ)] at est
  let ρ := (e i).rep
  have eq : dist (ρ (e i).x) (ρ ((e i).x * correction h (y i))) =
      dist (ρ (y i)) (ρ h * ρ (y i) * (ρ h)⁻¹) := by
    rw [dist_comm,correction,map_mul,map_mul,map_mul,map_mul,map_inv,map_inv]
    have r := Rotor.left (ρ (e i).x) (ρ h * ρ (y i) * (ρ h)⁻¹ * (ρ (y i))⁻¹) 1
    rw [mul_one] at r
    exact r.trans ((step_quotient _ _).trans (dist_comm _ _))
  rw [eq]
  exact Real.le_sqrt_of_sq_le est

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! The limiting source direction of a rapidly growing sequence is fixed by every conjugation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

variable {j : ℕ → ℕ} {e : ∀ i, Peak H (Fin (j i))}

theorem compare_variable {v : ℕ → H}
    (h : Approach (fun i => (e i).radius) (fun i => (e i).x.val) X)
    (k : Approach (fun i => (e i).radius) (fun i => (v i).val) Y)
    (lim : Tendsto (fun i => dist ((e i).rep (e i).x)
      ((e i).rep (v i))) atTop (𝓝 0)) : cost X ≤ cost Y := by
  have l := ((continuous_cost.tendsto _).comp h.dir)
  have r := ((continuous_cost.tendsto _).comp k.dir)
  have r' := r.add (lim.const_mul (4 * factor K))
  rw [mul_zero,add_zero] at r'
  refine le_of_tendsto_of_tendsto' l r' fun i => ?_
  simp only [Function.comp_apply,normalized (e i).positive]
  exact (e i).compare _

theorem Rapid.rigidity [CompactSpace H] [PreconnectedSpace H]
    (fast : Rapid e)
    (lim : Tendsto (fun i => Rotor.direction (e i).x.val) atTop (𝓝 X))
    (unit : ‖X‖ = 1) (W : Turn K) (mem : W ∈ H) :
    rotate W X = X := by
  have small := fast.radius.1
  have pos (i) := (e i).positive
  have original : Approach (fun i => (e i).radius) (fun i => (e i).x.val) X :=
    ⟨tendsto_iff_dist_tendsto_zero.mpr small,lim⟩
  have good := CompactTurn.reach (u := fun i => (e i).x) pos small lim
  obtain ⟨y,near,k⟩ := half good unit pos small
  let h : H := ⟨W,mem⟩
  have z := fast.vanish near h
  exact cost_rigid _ _ (compare_variable (v := fun i => (e i).x * correction h (y i))
    original (original.perturb k W) z)

theorem Rapid.subsequence (fast : Rapid e) {a : ℕ → ℕ} (inc : StrictMono a) :
    Rapid (j := j ∘ a) (fun i => e (a i)) := by
  intro i
  have le : (i:ℝ) ≤ (a i:ℝ) := by exact_mod_cast inc.id_le i
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_left le 1)
    (by positivity : 0 ≤ ((j (a i):ℝ)+1)^10)) (fast (a i))

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Polynomially excessive target speeds imply nontrivial central elements arbitrarily near the identity. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

variable {j : ℕ → ℕ} {e : ∀ i, Peak H (Fin (j i))}

variable [CompactSpace H] [PreconnectedSpace H]

theorem Rapid.obstruction (fast : Rapid e)
    (lim : Tendsto (fun i => Rotor.direction (e i).x.val) atTop (𝓝 X))
    (pt : 0 < t) (lt : t < 1) :
    ∃ V ∈ H, Center.central H V ∧ dist V 1 ≤ t ∧ V ≠ 1 := by
  have small := fast.radius.1
  let u (i : ℕ) := (e i).x
  have pos (i) := (e i).positive
  have unit : ‖X‖ = 1 := tendsto_nhds_unique lim.norm
    (tendsto_const_nhds.congr fun i => (direction_norm (pos i)).symm)
  have fixed := fast.rigidity lim unit
  let j (i : ℕ) := Rotor.count t (u i).val
  obtain ⟨V,a,inc,conv⟩ := CompactSpace.tendsto_subseq (fun i => u i ^ j i)
  have vl : Tendsto (fun i => (u (a i)).val ^ j (a i)) atTop (𝓝 V.val) :=
    (continuous_subtype_val.tendsto _).comp conv
  have dt := (CompactTurn.times (u := u) pos small pt.le).comp inc.tendsto_atTop
  have dl := lim.comp inc.tendsto_atTop
  have central := central_power (u := u ∘ a) (j := j ∘ a) (fun i => pos (a i)) dl fixed dt vl
  refine ⟨V.val,V.property,central,?_,?_⟩
  · exact le_of_tendsto_of_tendsto' ((continuous_step.tendsto _).comp vl) dt
      (fun i => step_pow _ _)
  intro eq
  rw [eq] at vl
  exact nonzero_power (u := u ∘ a) (j := j ∘ a) (fun i => pos (a i)) dl unit pt lt dt vl

theorem Rapid.unbounded (fast : Rapid e)
    (pt : 0 < t) (lt : t < 1) :
    ∃ V ∈ H, Center.central H V ∧ dist V 1 ≤ t ∧ V ≠ 1 := by
  have bound (i : ℕ) : Rotor.direction (e i).x.val ∈ Metric.closedBall (0 : Endo K) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,direction_norm (e i).positive]
  obtain ⟨X,_,a,inc,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  exact (fast.subsequence inc).obstruction lim pt lt

end Speed
end CutOverlaps.Dictionary.MetricCode
end

/-! Polynomial Lipschitz bounds in variable target dimension, with an explicit exponent independent of the source. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Speed
open Orbit Rotor CompactTurn
variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)}
    {U V W : Turn K} {x y : Space K} {X Y Z : Endo K} {t b ε δ : ℝ}
variable {J : Type*} [Fintype J]

theorem polynomial [CompactSpace H] [PreconnectedSpace H]
    (discrete : ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ H, Center.central H U → dist U 1 < ε → U = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, Covar.Speeds H m (C*((m:ℝ)+1)^10) := by
  have bounded : ∃ n : ℕ, ∀ j : ℕ, ∀ ρ : H →* Turn (Fin j), Continuous ρ →
      ∀ u : H, Rotor.step (ρ u) ≤ 1/4 + (((n:ℝ)+1)*((j:ℝ)+1)^10) * toll u.val := by
    by_contra! bad
    have sel (n : ℕ) : ∃ j : ℕ, ∃ e : Peak H (Fin j),
        ((n:ℝ)+1)*((j:ℝ)+1)^10 < e.L := by
      obtain ⟨j,ρ,co,u,gt⟩ := bad n
      exact ⟨j,peak ρ co u (by positivity) gt⟩
    choose j e high using sel
    obtain ⟨δ,pd,ok⟩ := discrete
    obtain ⟨t,pt,ht⟩ := exists_between (lt_min pd zero_lt_one)
    obtain ⟨V,mem,h,le,ne⟩ := (show Rapid e from high).unbounded pt (lt_min_iff.mp ht).2
    exact ne (ok _ mem h (le.trans_lt (lt_min_iff.mp ht).1))
  obtain ⟨n,bd⟩ := bounded
  refine ⟨factor K * ((n:ℝ)+1),mul_pos (factor_pos _) (by positivity),?_⟩
  intro m j hj ρ co u
  have z := lip ρ (by positivity) (bd j ρ co) u
  rw [←mul_assoc] at z
  have f := factor_pos K
  have e : dist u (1:H) = Rotor.step u.val := rfl
  rw [e]
  refine z.trans (mul_le_mul_of_nonneg_right ?_ (Rotor.step_nn _))
  gcongr

end Speed

namespace Covar
open Orbit CompactTurn

theorem polynomial_speeds {K : Type*} [Fintype K] (G : Subgroup (Turn K)) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ m : ℕ, Speeds (CompactTurn.derived G) m (C*((m:ℝ)+1)^d) := by
  letI : CompactSpace (derived G) :=
    isCompact_iff_compactSpace.mp (derived_closed _).isCompact
  letI : PreconnectedSpace (derived G) :=
    isPreconnected_iff_preconnectedSpace.mp (derived_connected _)
  obtain ⟨C,pos,ok⟩ := Speed.polynomial (H := derived G) (Center.discrete _)
  exact ⟨C,10,pos,ok⟩

end Covar
end CutOverlaps.Dictionary.MetricCode
end
