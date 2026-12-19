import MultiplicativeConvolutions.FrostmanGridInformation
import MultiplicativeConvolutions.SetProductReduction
import MultiplicativeConvolutions.ApproximateBySeparatedSubsystem

/-! On each compact self-similar attractor, produce an actual uniform affine code supported on it with the prescribed lower information dimension; a zero-dimensional factor uses an explicit nonzero one-letter code. -/
noncomputable section
namespace MultiplicativeConvolutions.AttractorEntropyFactors
open MeasureTheory Set Metric
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.CompactSubsystemDimension
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.FrostmanGridInformation
open MultiplicativeConvolutions.SetProductReduction MultiplicativeConvolutions.ApproximateBySeparatedSubsystem
open MultiplicativeConvolutions.PrefixFrostmanMass MultiplicativeConvolutions.SeparatedSubsystemCylinders
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.CanonicalRateParameters
open scoped ENNReal NNReal
structure Factor (E : Set ℝ) (s : ℝ) where
  n : ℕ
  carrier : Set ℝ
  code : CodingData carrier (n+1)
  pos : ∀ j,0<(code.S j).ratio
  carries : codedLaw code E=1
  nonzero : codedLaw code {0}≠1
  information : s≤lowerDimension (codedLaw code)

def singletonMap (c : ℝ) : Similarity ({c} : Set ℝ) where
  map x:=c/2+x/2
  ratio:=1/2
  stays := by intro x hx;change x=c at hx;change c/2+x/2=c;rw [hx];ring
  dist_mul := by intro x y;rw [Real.dist_eq,Real.dist_eq,show c/2+x/2-(c/2+y/2)=(1/2)*(x-y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
def singleCode (c : ℝ) : CodingData ({c} : Set ℝ) 1 :=
  ⟨fun _=>singletonMap c,c,rfl,isCompact_singleton,1/2,by norm_num,by norm_num,
    fun _=>⟨by norm_num [singletonMap],by rfl⟩,0,by intro x hx y hy;simp only [Set.mem_singleton_iff.mp hx,Set.mem_singleton_iff.mp hy,dist_self,le_refl]⟩
theorem singleCode_law (c : ℝ) : codedLaw (singleCode c)=Measure.dirac c:=by
  let h : (singleCode c).code=(fun _=>c):=funext (fun w=>(singleCode c).code_mem w)
  simp [codedLaw,h]

theorem choose_factor (E : Set ℝ) (A : Attractor E) (hnz : ∃ x∈E,x≠(0:ℝ)) (s : ℝ≥0)
    (hs : s=0 ∨ (s:ℝ≥0∞)<dimH E) : Nonempty (Factor E s) := by
  by_cases hs0 : s=0
  · obtain ⟨x,hx,hx0⟩:=hnz
    refine ⟨⟨0,{x},singleCode x,fun _=>by norm_num [singleCode,singletonMap],?_,?_,?_⟩⟩
    · rw [singleCode_law,Measure.dirac_apply' _ A.compact.measurableSet];simp [hx]
    · rw [singleCode_law]; simp [hx0]
    · rw [singleCode_law,dirac_dimension,hs0];simp
  · obtain ⟨m,hm,C,hpos,R,K,hR,_hK,hKf,hAtom,hBall⟩:=separated_subsystem_with_frostman E A.compact A.maps A.center A.center_mem
      A.a_pos A.a_le_one A.β_nonneg A.β_lt_one A.bounds A.covers A.D_nonneg A.diameter s (pos_of_ne_zero hs0) (hs.resolve_left hs0)
    cases m with
    | zero=>exact (hm rfl).elim
    | succ n=>
      refine ⟨⟨n,E,C,hpos,codedLaw_carries C,by rw [hAtom];norm_num,?_⟩⟩
      have hB := original_bound C (symbol (n+1)) ⌈C.D+|C.center|⌉₊ (Nat.le_ceil _)
      exact frostman_information (codedLaw C) _ hB _ hR hKf hBall
end MultiplicativeConvolutions.AttractorEntropyFactors
