import ConditionalPowers.OriginalRankGate
import Mathlib.Tactic
noncomputable section
open Function Set
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalAttainedStrictness
open PhysicalJointRows
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι:Type*} {Y:Type*} [AddCommGroup Y] [Module ℝ Y]
def testRank (P:F→ₗ[ℝ]Y) (V:Submodule ℝ F):=Module.finrank ℝ (P.domRestrict V).range
omit [FiniteDimensional ℝ F] in
theorem top {Z:Type*} [AddCommGroup Z] [Module ℝ Z] (Q:F→ₗ[ℝ]Z) (hs:Surjective Q):
    testRank Q ⊤=Module.finrank ℝ Z:=by
  have h:(Q.domRestrict ⊤).range=⊤:=LinearMap.range_eq_top.mpr (fun z=>by obtain ⟨x,hx⟩:=hs z;exact ⟨⟨x,Submodule.mem_top⟩,hx⟩)
  rw [testRank,h,finrank_top]
theorem monotone_joint {k:ℕ} (P:F→L[ℝ](Fin k→ℝ)) (L:F→L[ℝ]ℝ) (V:Submodule ℝ F):
    testRank P.toLinearMap V≤testRank (join P L).toLinearMap V:=by
  let f:(Option (Fin k)→ℝ)→ₗ[ℝ](Fin k→ℝ):=LinearMap.pi (fun j=>LinearMap.proj (some j))
  let J:=(join P L).toLinearMap.domRestrict V
  have eq:P.toLinearMap.domRestrict V=f.comp J:=by ext x i;rfl
  rw [testRank,eq,LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _
/-- Outside the simultaneous rank obstructions, verify source strictness
for the *actual* linear map and every unit kernel row. Only the cited
attained dimension formulas and the original proper tests are inputs. -/
theorem strict {k:ℕ} (P:F→L[ℝ]E k) (hs:Surjective P) (S:ι→Submodule ℝ F) (whole:ι) (all:S whole=⊤)
    (h:ι→ℝ) (hw:h whole=0) (d:ℝ) (j:F→ℝ)
    (prop:∀ i,i≠whole → (k:ℝ)<testRank (((EuclideanTailCap.supMap k).comp P).toLinearMap) (S i)+h i)
    (low:∀ i,d≤testRank (((EuclideanTailCap.supMap k).comp P).toLinearMap) (S i)+h i)
    (att:∃ i,d=testRank (((EuclideanTailCap.supMap k).comp P).toLinearMap) (S i)+h i)
    (joint:∀ v:F,‖v‖=1 → P v=0 → ∃ i,j v=testRank (join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).toLinearMap (S i)+h i):
    d=k ∧ ∀ v:F,‖v‖=1 → P v=0 → (k:ℝ)<j v := by
  let B:=(EuclideanTailCap.supMap k).comp P
  have hB:Surjective B:=(EuclideanSpace.equiv (Fin k) ℝ).surjective.comp hs
  have e:testRank B.toLinearMap (S whole)=k:=by rw [all,top _ hB];simp
  have dEq:d=k:=by
    have hd:d≤testRank B.toLinearMap (S whole)+h whole:=low whole
    rw [e,hw,add_zero] at hd
    apply le_antisymm hd
    obtain ⟨i,hi⟩:=att
    by_cases h':i=whole
    · subst i;change d=testRank B.toLinearMap (S whole)+h whole at hi;rw [e,hw,add_zero] at hi;exact hi.ge
    · exact hi ▸ (prop i h').le
  refine ⟨dEq,?_⟩
  intro v hv hp
  let A:=join B (innerSL ℝ v)
  have he:testRank A.toLinearMap (S whole)=k+1:=by
    rw [all,top _ (OriginalRankGate.joint_onto P hs v hv hp)];simp
  exact (OriginalRankGate.attained whole k h (fun i=>testRank B.toLinearMap (S i))
    (fun i=>testRank A.toLinearMap (S i)) d (j v) e he hw prop (fun i=>monotone_joint B _ (S i)) low att (joint v hv hp)).2
#print axioms strict
end ConditionalPowers.OriginalAttainedStrictness
