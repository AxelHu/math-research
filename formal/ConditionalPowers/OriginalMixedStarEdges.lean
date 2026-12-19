import ConditionalPowers.OriginalMixedStarExit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped RealInnerProductSpace NNReal
namespace ConditionalPowers.OriginalMixedStarEdges
open OriginalMixedStarArms OriginalMixedStarMaps OriginalStarMotion OriginalMixedUnsquare FibreMeasure
variable {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
/-- An actual length, not a squared observation in disguise. Smoothness at collisions of the norm itself is not required. Each arm is independent of the other norms. -/
inductive Edge (Y:Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  | dot
  | length (N:Y→ℝ) (C:ℝ≥0) (lip:LipschitzWith C N) (positive:∀ v,0≤N v)
      (hom:∀ (a:ℝ) v,N (a • v)=|a| * N v) (zero:∀ v,N v=0 ↔ v=0)
      (J:Y→Y→L[ℝ]ℝ) (an:∀ v,v≠0 → AnalyticAt ℝ J v) (der:∀ v,HasFDerivAt (fun u=>(N u)^2) (J v) v)
def arm (E:Edge Y):Arm Y:=match E with
  | .dot=>.dot
  | .length N _ _ _ hom zero J an der=>.square (fun u=>(N u)^2) J (fun a v=>by change (N (a • v))^2=a^2*(N v)^2;rw [hom,mul_pow,sq_abs]) (fun v=>by simp [zero]) an der
def mask (E:Edge Y):Bool:=match E with | .dot=>false | .length ..=>true
def val (E:Edge Y) (p y:Y):ℝ:=match E with | .dot=>⟪p,y⟫ | .length N ..=>N (y-p)
def actual {s:ℕ} (E:Fin s→Edge Y) (p:Fin s→Y) (y:Y) (i:Fin s):ℝ:=val (E i) (p i) y
theorem lip {s:ℕ} (E:Fin s→Edge Y) (p:Fin s→Y):∃ K:ℝ≥0,LipschitzWith K (actual E p):=by
  classical
  have each (i:Fin s):∃ K:ℝ≥0,LipschitzWith K (fun y=>val (E i) (p i) y):=by
    cases E i with
    | dot=>exact ⟨_,(innerSL ℝ (p i)).lipschitz⟩
    | length N C l nn hom zero J an der=>exact ⟨_,l.comp (LipschitzWith.id.sub (LipschitzWith.const (p i)))⟩
  choose C hC using each
  refine ⟨∑ i,C i,LipschitzWith.of_dist_le_mul fun x y=>?_⟩
  apply (dist_pi_le_iff (by positivity)).2;intro i
  exact ((hC i).dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.single_le_sum (fun j _=>zero_le (C j)) (Finset.mem_univ i))) dist_nonneg)
theorem square {s:ℕ} (E:Fin s→Edge Y) (p:Fin s→Y) (y:Y):WithLp.ofLp (out (arm ∘ E) p y)=polynomial (mask ∘ E) (actual E p y):=by
  funext i;change read (arm (E i)) (p i) y=if mask (E i) then (val (E i) (p i) y)^2 else val (E i) (p i) y
  cases E i <;> rfl
/-- The genuine squared star is locally Lipschitz everywhere, including when a centre hits a pin. Only the length representation and its basic Lipschitz bound are needed. -/
theorem loc {s:ℕ} (E:Fin s→Edge Y) (p:Fin s→Y):LocallyLipschitzOn univ (out (arm ∘ E) p):=by
  obtain ⟨K,hl⟩:=lip E p
  have poly:ContDiff ℝ 1 (polynomial (mask ∘ E)):=by
    apply contDiff_pi.mpr;intro i;by_cases h:mask (E i)=true
    · simpa [polynomial,h] using (contDiff_apply ℝ ℝ i).pow 2
    · simpa [polynomial,h] using contDiff_apply ℝ ℝ i
  let eqv:=(EuclideanSpace.equiv (Fin s) ℝ).symm
  have rep:out (arm ∘ E) p=eqv ∘ polynomial (mask ∘ E) ∘ actual E p:=by
    funext x;exact congrArg eqv (square E p x)
  rw [rep]
  exact (eqv.toContinuousLinearMap.lipschitz.locallyLipschitz.comp (poly.locallyLipschitz.comp hl.locallyLipschitz)).locallyLipschitzOn
theorem original {s:ℕ} [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (E:Fin s→Edge Y) (p:Fin s→Y) (μ:Measure Y) [IsFiniteMeasure μ] {d:ℝ}
    (ac:μ.map (out (arm ∘ E) p)≪volume) (ed:∀ᵐ v ∂μ.map (out (arm ∘ E) p),exactLocal (condDistrib id (out (arm ∘ E) p) μ v) d):
    μ.map (actual E p)≪volume ∧ ∀ᵐ u ∂μ.map (actual E p),exactLocal (condDistrib id (actual E p) μ u) d:=by
  obtain ⟨K,hl⟩:=lip E p
  apply OriginalMixedStarExit.exitLaw μ (mask ∘ E) (actual E p) hl.continuous.measurable _ (out (arm ∘ E) p) ((mout _).comp measurable_prodMk_left) (square E p) ac ed
  intro y i h;change mask (E i)=true at h
  change 0≤val (E i) (p i) y
  cases eq:E i with
  | dot=>simp [eq,mask] at h
  | length N C l nn hom zero J an der=>exact nn _
#print axioms loc
#print axioms original
end ConditionalPowers.OriginalMixedStarEdges
