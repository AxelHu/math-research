import ConditionalPowers.OriginalFrostmanRoot
import ConditionalPowers.OriginalFrostmanWindow
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric
open scoped ENNReal NNReal BigOperators
namespace ConditionalPowers.OriginalFrostmanAtomic
open OriginalFrostmanDyadic OriginalFrostmanFront OriginalFrostmanFlow OriginalFrostmanWindow TubeGridLabels
theorem mesh {b:ℕ} {K:Set (E b)} {p:ℝ} (hp:0≤p) (mass:hausdorffMeasure p K≠0):
    ∃ (R:ℝ) (D:ℝ≥0∞) (μ:ℕ→ProbabilityMeasure K),0<R ∧ D≠⊤ ∧
      ∀ (z:E b) (k n:ℕ), (μ (k+n):Measure K) ((↑) ⁻¹' ball z (side R k))≤D*ENNReal.ofReal ((((b:ℝ)+1)*side R k)^p):=by
  classical
  obtain ⟨R,i,v,pos,h0,vp,cut,live,cap⟩:=OriginalFrostmanRoot.data hp mass
  have nk:Nonempty K:=by obtain ⟨x,h⟩:=live [] h0.ne';exact ⟨x,h.1⟩
  let base:K:=Classical.choice nk
  let pick:List (Bits b)→K:=fun w=>if h:v w≠0 then ⟨(live w h).choose,(live w h).choose_spec.1⟩ else base
  let S:=fun w:List (Bits b)=>(Subtype.val:K→E b) ⁻¹' cell K R i w
  have ok (w) (h:v w≠0):pick w∈S w:=by simpa [pick,S,h] using (live w h).choose_spec
  have nested (a) (w):S (a::w)⊆S w:=preimage_mono (by intro x hx;rw [children K R i w];exact mem_iUnion.mpr ⟨a,hx⟩)
  let Z:ℝ≥0∞:=ENNReal.ofReal (v [])
  have z0:Z≠0:=(ENNReal.ofReal_pos.mpr h0).ne'
  let μ:ℕ→ProbabilityMeasure K:=fun n=>⟨Z⁻¹ • atoms v pick [] n,⟨by
    rw [Measure.smul_apply,total v vp cut];change Z⁻¹*Z=1;exact ENNReal.inv_mul_cancel z0 ENNReal.ofReal_ne_top⟩⟩
  let D:=Z⁻¹*((3^b:ℕ):ℝ≥0∞)
  refine ⟨R,D,μ,pos,ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr z0) (by finiteness),?_⟩
  intro z k n
  obtain ⟨J,jc,miss⟩:=windows K pos i k z (le_refl _)
  have q:=OriginalFrostmanFront.ball v vp cut S nested pick ok k n [] ((Subtype.val:K→E b) ⁻¹' ball z (side R k))
    (measurable_subtype_coe measurableSet_ball) J (ENNReal.ofReal ((((b:ℝ)+1)*side R k)^p))
    (fun j ne=>Set.disjoint_left.mpr (fun _ hx hy=>Set.disjoint_left.mp (miss j ne) hx hy)) (fun j _=>ENNReal.ofReal_le_ofReal (by simpa [length] using cap (label k j [])))
  change (Z⁻¹ • atoms v pick [] (k+n)) _≤_
  rw [Measure.smul_apply,smul_eq_mul];dsimp only [D];rw [mul_assoc]
  have card:(J.card:ℝ≥0∞)≤((3^b:ℕ):ℝ≥0∞):=by exact_mod_cast jc
  have more:(J.card:ℝ≥0∞)*ENNReal.ofReal ((((b:ℝ)+1)*side R k)^p)≤((3^b:ℕ):ℝ≥0∞)*ENNReal.ofReal ((((b:ℝ)+1)*side R k)^p):=by gcongr
  gcongr; exact q.trans more
#print axioms mesh
end ConditionalPowers.OriginalFrostmanAtomic
