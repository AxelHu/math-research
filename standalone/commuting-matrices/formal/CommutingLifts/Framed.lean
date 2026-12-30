module
public import CommutingLifts.Parity
public import Mathlib.Tactic.Abel

/-!
# The framed quotient of the tangent space
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Module
variable {I J K : Type*} [Field K] [Fintype I]

/-- Every vector can be built from the columns by linear combinations
and by the three operators. -/
def Generates (T : Triple I K) (F : Matrix I J K) : Prop :=
  ∀ p : (I → K) → Prop, p 0 → (∀ j, p (fun i => F i j)) →
    (∀ v w, p v → p w → p (v+w)) → (∀ a : K, ∀ v, p v → p (a • v)) →
    (∀ v, p v → p (T.1 *ᵥ v)) → (∀ v, p v → p (T.2.1 *ᵥ v)) →
    (∀ v, p v → p (T.2.2 *ᵥ v)) → ∀ v, p v

/-- Infinitesimal conjugation. -/
def orbit (T : Triple I K) (Z : Matrix I I K) : Triple I K :=
  (commutator Z T.1,commutator Z T.2.1,commutator Z T.2.2)

private lemma jacobi (Z A B : Matrix I I K) (h : Commute A B) :
    cross A B (commutator Z A) (commutator Z B) = 0 := by
  simp only [cross,commutator,mul_sub,sub_mul,← mul_assoc]
  rw [h.eq,mul_assoc Z A B,mul_assoc Z B A,h.eq]
  abel

lemma orbit_tangent {T : Triple I K} (h : IsCommuting T) (Z : Matrix I I K) :
    deriv T (orbit T Z) = 0 :=
  Prod.ext (jacobi Z _ _ h.1) (Prod.ext (jacobi Z _ _ h.2.1) (jacobi Z _ _ h.2.2))

lemma generated_free {T : Triple I K} {F : Matrix I J K} (hg : Generates T F)
    {Z : Matrix I I K} (hz : orbit T Z = 0) (hf : Z*F = 0) : Z = 0 := by
  have hu : ∀ A : Matrix I I K, commutator Z A = 0 →
      ∀ v, Z *ᵥ v = 0 → Z *ᵥ (A *ᵥ v) = 0 := by
    intro A ha v hv
    rw [mulVec_mulVec,sub_eq_zero.mp ha,← mulVec_mulVec,hv,mulVec_zero]
  have hw : ∀ v, Z *ᵥ v = 0 := by
    apply hg (fun v => Z *ᵥ v = 0) (mulVec_zero _)
    · intro j
      funext i
      exact congrArg (fun m : Matrix I J K => m i j) hf
    · intro v w hv hw
      rw [mulVec_add,hv,hw,add_zero]
    · intro a v hv
      rw [mulVec_smul,hv,smul_zero]
    · exact hu _ (congrArg Prod.fst hz)
    · exact hu _ (congrArg (fun p => p.2.1) hz)
    · exact hu _ (congrArg (fun p => p.2.2) hz)
  classical
  ext i j
  simpa using congrFun (hw (Pi.single j 1)) i

variable [CharP K 2]

abbrev FramedSpace (T : Triple I K) (J : Type*) :=
  (linearPart T).ker × Matrix I J K

def orbitMap {T : Triple I K} (h : IsCommuting T) (F : Matrix I J K) :
    Matrix I I K →ₗ[K] FramedSpace T J where
  toFun Z := (⟨orbit T Z, by
    rw [LinearMap.mem_ker]
    exact (deriv_eq _ _).symm.trans (orbit_tangent h Z)⟩, Z*F)
  map_add' Z W := by
    apply Prod.ext
    · apply Subtype.ext
      change orbit T (Z+W) = orbit T Z + orbit T W
      simp only [orbit,commutator,add_mul,mul_add,Prod.mk_add_mk]
      congr 1
      · abel
      congr 1 <;> abel
    · exact Matrix.add_mul _ _ _
  map_smul' a Z := by
    apply Prod.ext
    · apply Subtype.ext
      change orbit T (a • Z) = a • orbit T Z
      simp only [orbit,commutator,smul_mul_assoc,mul_smul_comm,Prod.smul_mk,smul_sub]
    · change (a • Z) * F = a • (Z * F)
      ext i j
      simp only [Matrix.mul_apply,Matrix.smul_apply,Finset.smul_sum,smul_mul_assoc]

abbrev QuotTangent {T : Triple I K} (h : IsCommuting T) (F : Matrix I J K) :=
  FramedSpace T J ⧸ (orbitMap h F).range

theorem quotient_dimension [Fintype J] {T : Triple I K} (h : IsCommuting T)
    {F : Matrix I J K} (hg : Generates T F) :
    finrank K (QuotTangent h F) + Fintype.card I ^ 2 =
      finrank K (linearPart T).ker + Fintype.card J * Fintype.card I := by
  classical
  have hi : Function.Injective (orbitMap h F) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro Z hz
    exact generated_free hg (congrArg (fun p => p.1.val) hz) (congrArg Prod.snd hz)
  have hs := (orbitMap h F).range.finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hi] at hs
  simpa only [QuotTangent,FramedSpace,finrank_prod,finrank_matrix,finrank_self,mul_one,
    sq,mul_comm (Fintype.card J)] using hs

theorem quotient_parity [Fintype J] {T : Triple I K} (h : IsCommuting T)
    {F : Matrix I J K} (hg : Generates T F) :
    finrank K (QuotTangent h F) % 2 = (Fintype.card J * Fintype.card I) % 2 := by
  have hs := quotient_dimension h hg
  have hr := framed_parity T (Fintype.card J)
  omega

end Jets

end
end CommutingLifts
