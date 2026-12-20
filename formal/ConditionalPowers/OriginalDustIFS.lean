import ConditionalPowers.OriginalDustBlocks
import Mathlib.Tactic
noncomputable section
open Set Function Real Metric MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustIFS
open OriginalDustWords OriginalDustSource OriginalDustBlocks
def prepend (a:Pair) (x:Omega):Omega
  | 0=>a
  | j+1=>x j
theorem branches (t:ℝ) (w:Word 1) (u v:ℝ):
    dist (place t w u) (place t w v)=(1/4:ℝ)*dist u v:=by
  rw [Real.dist_eq,Real.dist_eq];simp only [place,pow_one]
  rw [show (3*OriginalDustSource.score t w+u)/4-(3*OriginalDustSource.score t w+v)/4=(1/4)*(u-v) by ring,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<1/4)]
theorem cut (t:ℝ) (x:Omega):πₜ t x=place t (wordAt 1 x) (πₜ t (drop 1 x)):=by
  unfold place
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm,physical];rfl
theorem join (t:ℝ) (w:Word 1) (x:Omega):place t w (πₜ t x)=πₜ t (prepend (w 0) x):=by
  have first:wordAt 1 (prepend (w 0) x)=w:=by funext j;have e:j=0:=Subsingleton.elim _ _;subst j;rfl
  have rest:drop 1 (prepend (w 0) x)=x:=by funext j;change prepend (w 0) x (1+j)=_;rw [Nat.add_comm];rfl
  rw [cut t (prepend (w 0) x),first,rest]
/-- The very scalar law used in the endpoint, not a proxy of the same dimension, is the equal-weight invariant probability of four real similarities of ratio 1/4 and its compact carrier is their actual invariant attractor. -/
theorem system (t:ℝ):
    Fintype.card (Word 1)=4 ∧ IsCompact (K t) ∧ IsProbabilityMeasure (law t) ∧
    (∀ (w:Word 1) (u v:ℝ),dist (place t w u) (place t w v)=(1/4:ℝ)*dist u v) ∧
    K t=⋃ w:Word 1,place t w '' K t ∧ law t=∑ w:Word 1,(4:ℝ≥0∞)⁻¹ • (law t).map (place t w):=by
  refine ⟨by simp [Word,Pair,Bit],compact t,inferInstance,branches t,?_,by simpa only [pow_one] using original t 1⟩
  ext y;constructor
  · rintro ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨_,⟨_,mem_range_self (drop 1 x),(cut t x).symm⟩⟩
  · intro hy;obtain ⟨w,z,⟨x,rfl⟩,rfl⟩:=mem_iUnion.mp hy
    rw [join];exact mem_range_self _
#print axioms system
end ConditionalPowers.OriginalDustIFS
