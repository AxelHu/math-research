import MultiplicativeConvolutions.FairBitCoarsenedInformation
import MultiplicativeConvolutions.FinitePathEntropy
import MultiplicativeConvolutions.SelectedChannelConditionalEntropy

/-! The mean fair-bit information gain along a nested pair of grids
is bounded by the information gain about the originally selected
prefix, regardless of which law generated the pair. -/
noncomputable section
namespace MultiplicativeConvolutions.SelectedPairJumpChain
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteEntropyRefinement
open MultiplicativeConvolutions.FairBitCoarsenedInformation
open MultiplicativeConvolutions.FinitePathEntropy
open MultiplicativeConvolutions.SelectedChannelConditionalEntropy
open scoped Classical BigOperators

variable {A W F C : Type*} [Fintype A] [Fintype W] [Fintype F] [Fintype C]

def nestedTable (p : F→ℝ) (coarse : F→C) (c : C) (f : F) : ℝ :=
  if coarse f=c then p f else 0

theorem deterministic_grid_increment (p : F→ℝ) (hp : ∀ f,0≤p f) (coarse : F→C) :
    conditionalEntropy (nestedTable p coarse)=entropy p-entropy (pushWeight p coarse) := by
  let j := nestedTable p coarse
  have hJ (c f) : 0≤j c f := by unfold j nestedTable; split <;> simp [hp]
  have hM : marginal j=pushWeight p coarse := by
    funext c
    unfold j nestedTable marginal pushWeight
    rw [Finset.sum_filter]
  have hCol : column j=p := by
    funext f
    unfold column j nestedTable
    rw [Finset.sum_eq_single (coarse f)]
    · simp
    · intro c _ h
      simp [Ne.symm h]
    · simp
  have hN : entropy (fun cf : C×F=>j cf.1 cf.2)=entropy p := by
    unfold entropy
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_eq_single (coarse f)]
    · simp [j,nestedTable]
    · intro c _ hc
      simp [j,nestedTable,Ne.symm hc,entropyTerm]
    · simp
  have hK := entropy_joint_chain j hJ
  change entropy (fun cf : C×F=>j cf.1 cf.2)=entropy (marginal j)+conditionalEntropy j at hK
  rw [hN,hM] at hK
  linarith only [hK]

theorem nested_mixture_increment (p : A→ℝ) (hp : ∀ a,0≤p a)
    (K : A→F→ℝ) (hK : ∀ a f,0≤K a f) (c : F→C) :
    ∑ a,p a*(entropy (K a)-entropy (pushWeight (K a) c))≤
      entropy (fun f=>∑ a,p a*K a f)-entropy (pushWeight (fun f=>∑ a,p a*K a f) c) := by
  have h := average_conditional_entropy_le_mixture p hp (fun a=>nestedTable (K a) c)
    (fun a v f=>by by_cases h : c f=v <;> simp [nestedTable,h,hK])
  have hP : (fun v f=>∑ a,p a*nestedTable (K a) c v f)=nestedTable (fun f=>∑ a,p a*K a f) c := by
    funext v f
    unfold nestedTable
    by_cases h : c f=v <;> simp [h]
  rw [hP] at h
  simp only [deterministic_grid_increment _ (hK _) c] at h
  have hM (f : F) : 0≤∑ a,p a*K a f := Finset.sum_nonneg fun a _=>mul_nonneg (hp a) (hK a f)
  rw [deterministic_grid_increment _ hM c] at h
  exact h

theorem weighted_pair_bit_increment (p : A→ℝ) (hp : ∀ a,0≤p a)
    (z : A→Bool→W) (K : W→F→ℝ) (hK : ∀ w f,0≤K w f)
    (hMass : ∀ w,∑ f,K w f=1) (c : F→C) :
    let Fw (w : W) := K w
    let Cw (w : W) := pushWeight (Fw w) c
    let X (w : W) := pushWeight (fun a : A×Bool=>p a.1/2) (fun a=>z a.1 a.2) w
    let pF (f : F) := ∑ w,X w*Fw w f
    let pC (v : C) := ∑ w,X w*Cw w v
    ∑ a,p a*(fairBitInformation (Fw (z a true)) (Fw (z a false))-
      fairBitInformation (Cw (z a true)) (Cw (z a false)))≤
      (entropy pF-∑ w,X w*entropy (Fw w))-(entropy pC-∑ w,X w*entropy (Cw w)) := by
  intro Fw Cw X pF pC
  let S (a : A) (f : F) := (Fw (z a true) f+Fw (z a false) f)/2
  have hS (a f) : 0≤S a f := div_nonneg (add_nonneg (hK _ _) (hK _ _)) (by norm_num)
  have hCNon (w : W) (v : C) : 0≤Cw w v := Finset.sum_nonneg fun f _=>hK w f
  have hCM (w : W) : ∑ v,Cw w v=1 := (by
    have h := pushing_weight_sum (K w) c (fun _=>1)
    simp only [mul_one] at h
    exact h.trans (hMass w))
  have hPush (a : A) : pushWeight (S a) c=(fun v=>(Cw (z a true) v+Cw (z a false) v)/2) := by
    funext v
    unfold Cw S pushWeight
    simp only [div_eq_mul_inv,add_mul,Finset.sum_add_distrib,←Finset.sum_mul]
  have hPF (f : F) : pF f=∑ a,p a*S a f := by
    unfold pF X
    rw [pushing_weight_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_bool]
    unfold S
    ring
  have hPC (v : C) : pC v=pushWeight (fun f=>∑ a,p a*S a f) c v := by
    unfold pC X Cw pushWeight
    rw [show (∑ w, (∑ a : A×Bool with z a.1 a.2=w,p a.1/2)*
          (∑ f with c f=v,Fw w f))=
        ∑ f with c f=v,∑ w,(∑ a : A×Bool with z a.1 a.2=w,p a.1/2)*Fw w f by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    exact hPF f
  have hBit (a : A) :
      fairBitInformation (Fw (z a true)) (Fw (z a false))-
        fairBitInformation (Cw (z a true)) (Cw (z a false)) =
      (entropy (S a)-entropy (pushWeight (S a) c))-
        ((entropy (Fw (z a true))+entropy (Fw (z a false)))/2-
          (entropy (Cw (z a true))+entropy (Cw (z a false)))/2) := by
    rw [entropy_half F _ _ (hK _) (hK _) (hMass _) (hMass _),
      entropy_half C _ _ (hCNon _) (hCNon _) (hCM _) (hCM _),hPush]
    unfold S
    ring
  have hFcond : (∑ w,X w*entropy (Fw w))=
      ∑ a,p a*((entropy (Fw (z a true))+entropy (Fw (z a false)))/2) := by
    unfold X
    rw [pushing_weight_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_bool]
    ring
  have hCcond : (∑ w,X w*entropy (Cw w))=
      ∑ a,p a*((entropy (Cw (z a true))+entropy (Cw (z a false)))/2) := by
    unfold X
    rw [pushing_weight_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_bool]
    ring
  simp_rw [hBit,hFcond,hCcond,mul_sub,Finset.sum_sub_distrib]
  have h := nested_mixture_increment p hp S hS c
  rw [←funext hPC,←funext hPF] at h
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  linarith only [h]

end MultiplicativeConvolutions.SelectedPairJumpChain
