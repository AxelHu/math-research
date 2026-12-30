module
public import PriceTriangle.Minimum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Attainment of the geometric minimum

The distance sum is continuous on the barycentric simplex by dominated
convergence. In particular the optimal price for the elementary blocks
requires no auxiliary attainment assumption.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle.Projection
open MeasureTheory

/-- Closed simplex of convex combinations. -/
def simplex : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (0,0,0) (1,1,1) ∩ {q | q.1 + q.2.1 + q.2.2 = 1}

theorem compact_simplex : IsCompact simplex := by
  apply isCompact_Icc.inter_right
  exact isClosed_eq ((continuous_fst.add continuous_snd.fst).add continuous_snd.snd)
    continuous_const

theorem in_simplex {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z=1) : (x,y,z) ∈ simplex :=
  ⟨⟨⟨hx,hy,hz⟩,show x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 from ⟨by linarith,by linarith,by linarith⟩⟩,hs⟩

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} (A B C : Projection μ)

theorem distance_continuous (D : Projection μ) :
    ContinuousOn (fun q => length μ (A.affine B C q.1 q.2.1 q.2.2).val D.val) simplex := by
  let F := fun (q : ℝ × ℝ × ℝ) (θ : Θ) => |(A.affine B C q.1 q.2.1 q.2.2).val θ - D.val θ|
  let bound := fun θ => |A.val θ| + |B.val θ| + |C.val θ| + |D.val θ|
  apply continuousOn_of_dominated (F := F) (bound := bound)
  · intro q _
    exact ((A.affine B C q.1 q.2.1 q.2.2).integrable.sub D.integrable).abs.aestronglyMeasurable
  · rintro ⟨x,y,z⟩ ⟨⟨⟨hx,hy,hz⟩,hx',hy',hz'⟩,_⟩
    refine Filter.Eventually.of_forall fun θ => ?_
    have aux (a u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : |u*a| ≤ |a| := by
      rw [abs_mul,abs_of_nonneg hu]
      exact mul_le_of_le_one_left (abs_nonneg _) hu'
    rw [Real.norm_eq_abs]
    unfold F bound
    rw [abs_abs]
    apply (abs_sub _ _).trans
    apply add_le_add_left
    apply (abs_add_le _ _).trans
    apply add_le_add _ (aux _ z hz hz')
    exact (abs_add_le _ _).trans (add_le_add (aux _ x hx hx') (aux _ y hy hy'))
  · exact ((A.integrable.abs.add B.integrable.abs).add C.integrable.abs).add D.integrable.abs
  · refine Filter.Eventually.of_forall fun θ => ?_
    change ContinuousOn (fun q : ℝ × ℝ × ℝ =>
      |q.1 * A.val θ + q.2.1 * B.val θ + q.2.2 * C.val θ - D.val θ|) simplex
    fun_prop

theorem gap_continuous :
    ContinuousOn (fun q => A.distanceGap B C q.1 q.2.1 q.2.2) simplex :=
  (((A.distance_continuous B C A).add (A.distance_continuous B C B)).add
    (A.distance_continuous B C C)).sub continuousOn_const

/-- Minimum excess over the half perimeter. -/
def fermat : ℝ :=
  sInf ((fun q : ℝ × ℝ × ℝ => A.distanceGap B C q.1 q.2.1 q.2.2) '' simplex)

theorem minimizes_fermat : A.Minimizes B C (A.fermat B C) := by
  have hn : simplex.Nonempty := ⟨(1,0,0),in_simplex zero_le_one le_rfl le_rfl (by simp)⟩
  obtain ⟨q,hq,hmin⟩ := compact_simplex.exists_isMinOn hn (A.gap_continuous B C)
  have he : IsLeast ((fun z : ℝ × ℝ × ℝ => A.distanceGap B C z.1 z.2.1 z.2.2) '' simplex)
      (A.distanceGap B C q.1 q.2.1 q.2.2) := by
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hmin hu
  rw [fermat,he.csInf_eq]
  exact ⟨⟨q.1,q.2.1,q.2.2,hq.1.1.1,hq.1.1.2.1,hq.1.1.2.2,hq.2,rfl⟩,
    fun _ _ _ hx hy hz hs => hmin (in_simplex hx hy hz hs)⟩

/-- Exact integrated rank price with arbitrary affine reading sites and
arbitrary factors mixing all the copies. -/
theorem optimum (p n r : ℕ) [Fact p.Prime] :
    IsLeast (A.costs B C p n r) ((n : ℝ) * r * A.fermat B C * Real.log p) :=
  A.optimum_of_minimizer B C p n r (A.minimizes_fermat B C)

end PhasePrices.Triangle.Projection
