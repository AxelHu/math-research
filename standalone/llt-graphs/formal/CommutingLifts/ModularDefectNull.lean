module
public import CommutingLifts.ModularDefectDivision

/-!
# The zero fiber of a free image and stability under the corrected operator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open MvPolynomial Matrix

variable {K σ V I : Type*} [Field K] [Fintype I] {a b : I → ℕ}
    {M N L L' : Space σ K V} {x y P : Pol σ K} (z : σ → K)
    {u v : V → Pol σ K}

omit [Fintype I] in
theorem valAt_add (v w : I → Pol σ K) :
    valAt z (v + w) = valAt z v + valAt z w := by
  ext
  simp [valAt]

omit [Fintype I] in
theorem valAt_zero : valAt z (0 : I → Pol σ K) = 0 := by
  ext
  simp [valAt]

namespace Frame

variable (F : Frame M a) (G : Frame N b)

/-- Vanishing on the fiber means that the *coordinates* vanish. -/
def null : Space σ K V where
  carrier := {v | ∃ w, F.F *ᵥ w = v ∧ valAt z w = 0}
  zero_mem' := ⟨0,mulVec_zero _,valAt_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    exact ⟨u+v,mulVec_add _ _ _,by rw [valAt_add,hu,hv,add_zero]⟩
  smul_mem' := by
    rintro c _ ⟨v,rfl,hv⟩
    exact ⟨c • v,mulVec_smul _ _ _,by rw [valAt_smul,hv,smul_zero]⟩

theorem null_iff (w : I → Pol σ K) :
    F.F *ᵥ w ∈ F.null z ↔ valAt z w = 0 := by
  constructor
  · rintro ⟨w',e,h⟩
    rwa [F.regular e] at h
  · exact fun h => ⟨w,rfl,h⟩

theorem null_scalar (hv : v ∈ M) {r : Pol σ K} (h : eval z r = 0) : r • v ∈ F.null z := by
  obtain ⟨w,rfl⟩ := (F.image _).mp hv
  rw [← mulVec_smul,F.null_iff,valAt_smul,h,zero_smul]

theorem null_lift {w : I → Pol σ K} (hw : valAt z w = 0)
    (S : Switch M L L' x y P) (hz : eval z x = 0) (hy : eval z y = 0)
    (G : Frame (M ⊓ L) b) :
    x • S.T (G.F *ᵥ w) ∈ G.null z := by
  have gen : G.F *ᵥ w = ∑ i, w i • G.F.col i := by
    funext i
    rw [Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    exact mul_comm (G.F i j) (w j)
  rw [gen]
  suffices aux : ∀ s : Finset I, x • S.T (∑ i ∈ s, w i • G.F.col i) ∈ G.null z from aux _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,S.zero,smul_zero]
    exact (G.null z).zero_mem
  | @insert i s hi ih =>
    have h : eval z (w i) = 0 := congrFun hw i
    have hρ : eval z (S.ρ (w i)) = 0 := by
      obtain ⟨t,ht⟩ := S.fixed (w i)
      have hm := congrArg (eval z) ht
      simpa only [map_sub,h,map_mul,hz,hy,sub_self,zero_mul,zero_sub,neg_eq_zero] using hm
    have hc := G.col i
    have hr : (∑ i ∈ s, w i • G.F.col i) ∈ M :=
      M.sum_mem (fun j _ => M.smul_mem _ (G.col j).1)
    obtain ⟨t,ht⟩ := S.mul hc.1 (w i)
    rw [sum_insert hi,S.add (M.smul_mem _ hc.1) hr,smul_add,ht,smul_add,
      smul_comm x (S.ρ _)]
    refine (G.null z).add_mem ((G.null z).add_mem ?_ ?_) ih
    · exact G.null_scalar z ⟨M.smul_mem _ (S.inside hc.1),S.unlock _ (S.inside hc.1)⟩ hρ
    · exact G.null_scalar z ((M ⊓ L).smul_mem t hc) hz

end Frame

end ModularDefect

end
end CommutingLifts
