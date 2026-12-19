import ConditionalPowers.OriginalSharpGP
import ConditionalPowers.OriginalChartStrictness
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Complex Real
open scoped ENNReal
namespace ConditionalPowers.OriginalGPRotations
open GaussianPins OriginalSharpGP OriginalChartStrictness FibreMeasure
def rotations:Set Circle:=closure (range (fun n:ℕ=>tiny.unit⁻¹^n))
def connected:Set Circle:=connectedComponentIn rotations 1
theorem all_rotations:connected=univ:=by
  have g:rotations=univ:=(tiny.rotation_dense tiny_residue).closure_range
  let e:=AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ)≠0)
  letI : ConnectedSpace Circle:=e.surjective.connectedSpace e.continuous
  rw [connected,g,connectedComponentIn_univ,PreconnectedSpace.connectedComponent_eq_univ]
/-- The single planar rotation class for the explicit GP source has only the zero and whole real invariant subspaces. -/
theorem trivial (V:Submodule ℝ ℂ) (inv:∀ w∈connected,∀ x∈V,(w:ℂ)*x∈V):V=⊥ ∨ V=⊤:=by
  by_cases z:V=⊥
  · exact Or.inl z
  right
  obtain ⟨x,hx,nx⟩:=Submodule.exists_mem_ne_zero_of_ne_bot z
  let j:Circle:=⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have ix:Complex.I*x∈V:=inv j (all_rotations ▸ mem_univ _) _ hx
  apply eq_top_iff.mpr
  intro y _
  let u:=y/x
  have h : u.re • x + u.im • (Complex.I*x) ∈V:=V.add_mem (V.smul_mem u.re hx) (V.smul_mem u.im ix)
  have eq:u.re • x+u.im • (Complex.I*x)=y:=by
    rw [Complex.real_smul,Complex.real_smul,←mul_assoc,←add_mul,Complex.re_add_im]
    exact div_mul_cancel₀ _ nx
  rwa [eq] at h
def P (v:Circle):ℂ→L[ℝ]ℝ:=Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (v:ℂ))
theorem onto (v:Circle):Surjective (P v):=by
  intro y;refine ⟨(v:ℂ)⁻¹*(y:ℂ),?_⟩
  change ((v:ℂ)*((v:ℂ)⁻¹*(y:ℂ))).re=y
  rw [←mul_assoc,mul_inv_cancel₀ v.coe_ne_zero,one_mul,Complex.ofReal_re]
theorem topRank (v:Circle):rk (P v) ⊤=1:=by
  have sur:Surjective ((P v).comp (⊤:Submodule ℝ ℂ).subtypeL):=by
    intro y;obtain ⟨x,hx⟩:=onto v y;exact ⟨⟨x,Submodule.mem_top⟩,hx⟩
  rw [rk,LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self]
def wStable (V:Submodule ℝ ℂ):Prop:=∀ w∈connected,∀ x∈V,(w:ℂ)*x∈V
/-- Given the *same* actual attained rank-plus-cost formula from Section 2, all GP projected dimensions equal one. This route uses no separate all-directions Hochman–Shmerkin assertion. -/
theorem formula {ι:Type*} (V:ι→Submodule ℝ ℂ) (h:ι→ℝ) (whole:ι) (vt:V whole=⊤) (hw:h whole=0) (hn:∀ i,0≤h i)
    (stable:∀ i,wStable (V i)) {s:ℝ} (big:1<s) (identity:∀ i,s≤Module.finrank ℝ (V i)+h i)
    (D:Circle→ℝ) (ed:∀ v,exactLocal (sigma v) (D v)) (lo:∀ v i,D v≤rk (P v) (V i)+h i)
    (att:∀ v,∃ i,D v=rk (P v) (V i)+h i):∀ v,exactLocal (sigma v) 1:=by
  intro v
  have upper:=lo v whole;rw [vt,hw,topRank,Nat.cast_one,add_zero] at upper
  have lower:1≤D v:=by
    obtain ⟨i,eq⟩:=att v
    rcases trivial (V i) (stable i) with bot|top
    · have less:=identity i;rw [bot,finrank_bot,Nat.cast_zero,zero_add] at less
      have nonneg:0≤(rk (P v) (V i):ℝ):=Nat.cast_nonneg _
      linarith
    · rw [eq,top,topRank,Nat.cast_one];linarith [hn i]
  simpa only [le_antisymm upper lower] using ed v
#print axioms all_rotations
#print axioms trivial
#print axioms formula
end ConditionalPowers.OriginalGPRotations
