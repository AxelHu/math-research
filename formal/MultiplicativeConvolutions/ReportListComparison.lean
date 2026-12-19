import MultiplicativeConvolutions.FiniteReportEntropy
import MultiplicativeConvolutions.FiniteEntropyComparison
import MultiplicativeConvolutions.ShiftedGridCoarseLists

/-! Entropy comparison for arbitrary finite-input reports, with no
ambient finiteness or clipping restriction on their output alphabets. -/
noncomputable section
namespace MultiplicativeConvolutions.ReportListComparison
open Set
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyCapacity
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open scoped Classical BigOperators

variable {W A B : Type*} [Fintype W]
theorem H_le_of_list (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1)
    (f : W→A) (g : W→B) (L : A→Finset B) (hL : ∀ w,g w∈L (f w)) (K : ℕ) (hK : ∀ a,(L a).card≤K) :
    H p g≤H p f+Real.log K := by
  let u := restricted f
  let v := restricted g
  let j (a : Support f) (b : Support g) := mass p (fun w=>(u w,v w)) (a,b)
  have hn (a b) : 0≤j a b := Finset.sum_nonneg fun x _=>hp x
  have hM : marginal j=mass p u := funext (pair_mass_marginal p u v)
  have hFlip (b : Support g) (a : Support f) :
      j a b=mass p (fun w=>(v w,u w)) (b,a) := by
    unfold j mass
    congr 1
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq,and_comm]
  have hN : marginal (fun b a=>j a b)=mass p v := by
    funext b
    unfold marginal
    simp_rw [hFlip]
    exact pair_mass_marginal p v u b
  let T (a : Support f) := Finset.univ.filter (fun b : Support g=>b.val∈L a.val)
  have hT (a : Support f) : (T a).card≤K := (Finset.card_le_card_of_injOn (fun z : Support g=>z.val)
    (fun _ hz=>(Finset.mem_filter.mp hz).2) Subtype.val_injective.injOn).trans (hK a.val)
  have hZero (a b) (hb : b∉T a) : j a b=0 := by
    apply Finset.sum_eq_zero
    intro w hw
    exfalso
    apply hb
    have hh : (u w,v w)=(a,b) := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hw
    rw [←(Prod.mk.inj hh).1,←(Prod.mk.inj hh).2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL w⟩
  have hTot : ∑ a,marginal j a=1 := by rw [hM,mass_sum,h1]
  have hB := cond_entropy_le_log_of_lists j hn hTot T hZero hT
  have h₂ := entropy_marginal_le_joint (fun b a=>j a b) (fun b a=>hn a b)
  rw [hN,flipped_joint_entropy_eq,entropy_joint_chain j hn,hM] at h₂
  rw [←H_restrict p g,←H_restrict p f,H_finite,H_finite]
  rw [hM] at hB
  exact h₂.trans (add_le_add le_rfl hB)

theorem H_pair_extra [Fintype B] (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1)
    (f : W→A) (g : W→B) :
    H p f≤H p (fun w=>(g w,f w)) ∧
    H p (fun w=>(g w,f w))≤H p f+Real.log (Fintype.card B) := by
  constructor
  · simpa using H_le_of_list p hp h1 (fun w=>(g w,f w)) f (fun t=>{t.2})
      (fun _=>Finset.mem_singleton_self _) 1 (fun _=>by simp)
  · apply H_le_of_list p hp h1 f _ (fun a=>Finset.univ.image (fun b : B=>(b,a)))
    · intro w; exact Finset.mem_image_of_mem _ (Finset.mem_univ (g w))
    · intro a; exact Finset.card_image_le.trans_eq Finset.card_univ

theorem grid_comparison {J : Type*} [Fintype J] (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1)
    (X : W→J→ℝ) (u v : J→ℝ) (t t' : ℝ) (ht : 0≤t) (ht' : 0<t') (hScale : t≤t') :
    H p (fun w=>shiftedIndex t u (X w))≤H p (fun w=>shiftedIndex t' v (X w))+Real.log (5^(Fintype.card J):ℕ) := by
  obtain ⟨L,hK,hL⟩ := coarse_list_given_fine_index ht ht' hScale u v (Set.range X)
  exact H_le_of_list p hp h1 _ _ L (fun w=>hL (X w) ⟨w,rfl⟩) _ hK

end MultiplicativeConvolutions.ReportListComparison
