import PeakFlat.IntegerPhaseTails
import PeakFlat.LocalizedBlockRankOne
import PeakFlat.TransferProbeTail

/-! The paper's central single-peak block approaches the rank-one
operator when the unweighted ends mix and the actual infinite
single-peak probe converges. -/
noncomputable section
namespace PeakFlat.CentralTransferSandwich
open Filter Topology Finset PeakFlat.LabeledPhaseTransfer PeakFlat.FiniteTransferResidual
  PeakFlat.IntegerPhaseTails PeakFlat.LocalizedBlockRankOne PeakFlat.TransferProbeTail
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem products_congr_window (a b : ℕ→X→L[ℂ] X) (t r : ℕ)
    (h : ∀ j<r,a (t+j)=b (t+j)) : products a t r=products b t r := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
      rw [products,products,show a t=b t by simpa using h 0 (Nat.zero_lt_succ r)]
      congr 1
      apply ih
      intro j hj
      rw [show t+1+j=t+(j+1) by omega]
      exact h (j+1) (by omega)

def raw (A : ℤ→X→L[ℂ] X) (m : ℕ) (n : ℕ) := A ((m:ℤ)-n)

def clipped (A : ℤ→X→L[ℂ] X) (P : X→L[ℂ] X) (r : ℕ) (n : ℕ) :=
  if r+1≤(((2*r+1:ℕ):ℤ)-n).natAbs then P else raw A (2*r+1) n

theorem clip_sandwich_exact (A : ℤ→X→L[ℂ] X) (P : X→L[ℂ] X) (r : ℕ) :
    products (clipped A P r) 0 (4*r+3) =
      (products (fun _=>P) 0 (r+1)).comp
        ((products (clipped A P r) (r+1) (2*r+1)).comp
          (products (fun _=>P) (3*r+2) (r+1))) := by
  rw [show 4*r+3=(r+1)+((2*r+1)+(r+1)) by omega,
    products_concat (clipped A P r) 0 (r+1) (2*r+1+(r+1)),zero_add,
    products_concat (clipped A P r) (r+1) (2*r+1) (r+1),
    show r+1+(2*r+1)=3*r+2 by omega]
  congr 1
  · apply products_congr_window
    intro j hj
    simp only [zero_add,clipped]
    apply if_pos
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,abs_of_nonneg (by push_cast; omega : 0 ≤ (((2*r+1:ℕ):ℤ)-j))]
    push_cast
    omega
  · congr 1
    apply products_congr_window
    intro j _
    simp only [clipped]
    apply if_pos
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,abs_of_nonpos (by push_cast; omega : (((2*r+1:ℕ):ℤ)-((3*r+2+j:ℕ):ℤ))≤0)]
    push_cast
    omega

theorem trim_local_center_block (A : ℤ→X→L[ℂ] X) (P : X→L[ℂ] X)
    (hA : ∀ j,‖A j‖≤1) (hP : ‖P‖≤1) (C q : ℝ) (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1)
    (hD : ∀ j,‖A j-P‖≤C*q^j.natAbs) (r : ℕ) :
    ‖products (raw A (2*r+1)) 0 (4*r+3)-products (clipped A P r) 0 (4*r+3)‖≤
      C*(2*(q^(r+1)/(1-q))) := by
  classical
  let c := ((2*r+1:ℕ):ℤ)
  let w (n : ℕ) := if r+1≤((n:ℤ)-c).natAbs then C*q^((n:ℤ)-c).natAbs else 0
  have hB (n : ℕ) : ‖clipped A P r n‖≤1 := by unfold clipped; split <;> simp [*,raw]
  have hE (n : ℕ) : ‖raw A (2*r+1) n-clipped A P r n‖≤w n := by
    have hx : ((n:ℤ)-c).natAbs=(c-n).natAbs := by rw [←Int.natAbs_neg,neg_sub]
    unfold clipped w
    rw [hx]
    change _ ≤ if r+1≤(c-(n:ℤ)).natAbs then C*q^(c-(n:ℤ)).natAbs else 0
    split <;> simp only [sub_self,norm_zero,le_rfl,raw]
    exact hD (c-n)
  have H := products_difference _ _ (fun n=>hA _) hB w hE 0 (4*r+3)
  refine H.trans ?_
  let S := (range (4*r+3)).image (fun n : ℕ=>(n:ℤ))
  have Hinj : Set.InjOn (fun n : ℕ=>(n:ℤ)) (range (4*r+3) : Set ℕ) := Int.ofNat_injective.injOn
  have Hsum : (∑ j∈range (4*r+3),w (0+j)) =
      C*(∑ n∈S,(if r+1≤(n-c).natAbs then q^(n-c).natAbs else 0)) := by
    rw [mul_sum,sum_image Hinj]
    exact sum_congr rfl fun n _=>by simp only [w,zero_add]; split <;> simp
  rw [Hsum,←sum_filter]
  exact mul_le_mul_of_nonneg_left
    (two_sided_geometric_tail _ q hq hq₁ c (r+1) (fun _ hj=>(mem_filter.mp hj).2)) hC


private theorem constant_products_clock (P : X→L[ℂ] X) (t r : ℕ) :
    products (fun _=>P) t r=products (fun _=>P) 0 r := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
      simp only [products]
      rw [ih (t+1),ih (0+1)]

theorem true_single_peak_block_tendsto (A : ℤ→X→L[ℂ] X) (P proj : X→L[ℂ] X)
    (v : X) (π eval : X→L[ℂ] ℂ) (θ : ℂ)
    (hA : ∀ j,‖A j‖≤1) (hP : ‖P‖≤1) (hProj : ‖proj‖≤1)
    (hv : ‖v‖≤1) (hev : ‖eval‖≤1) (hv₁ : eval (proj v)=1)
    (hProjDef : ∀ x,proj x=(π x) • v)
    (C q : ℝ) (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1)
    (hD : ∀ j,‖A j-P‖≤C*q^j.natAbs)
    (hMix : Tendsto (fun r=>products (fun _=>P) 0 r) atTop (𝓝 proj))
    (hProbe : Tendsto (fun r=>eval (products (raw A (2*r+1)) 0 (4*r+3) v)) atTop (𝓝 θ)) :
    Tendsto (fun r=>products (raw A (2*r+1)) 0 (4*r+3)) atTop (𝓝 (θ • proj)) := by
  rw [Metric.tendsto_nhds] at hProbe ⊢
  intro ε hε
  have hε' : 0<ε/8 := by positivity
  have hM := hMix.comp (tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_nhds] at hM
  have hQ := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).comp (tendsto_add_atTop_nat 1)
  have hTail : Tendsto (fun r : ℕ=>C*(2*(q^(r+1)/(1-q)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_div,mul_zero] using
      ((hQ.div_const (1-q)).const_mul 2).const_mul C
  filter_upwards [hM (ε/8) hε',hTail.eventually_lt_const hε',hProbe (ε/8) hε'] with r hm ht hp
  let B := products (raw A (2*r+1)) 0 (4*r+3)
  let P₁ := products (fun _=>P) 0 (r+1)
  let P₂ := products (fun _=>P) (3*r+2) (r+1)
  let K := products (clipped A P r) (r+1) (2*r+1)
  have hK : ‖K‖≤1 := products_norm_le_one _ (fun n=>by unfold clipped; split <;> simp [*,raw]) _ _
  have hP₂ : ‖P₂‖≤1 := products_norm_le_one _ (fun _=>hP) _ _
  have h₁ : ‖P₁-proj‖≤ε/8 := by simpa only [Function.comp_apply,dist_eq_norm] using hm.le
  have h₂ : ‖P₂-proj‖≤ε/8 := by
    dsimp only [P₂]
    rw [constant_products_clock P (3*r+2) (r+1)]
    exact h₁
  have hTrim := (trim_local_center_block A P hA hP C q hC hq hq₁ hD r).trans ht.le
  rw [clip_sandwich_exact] at hTrim
  have H := localized_block_near_rank_one B P₁ P₂ K proj v π eval θ
    (ε/8) (ε/8) (ε/8) hP₂ hK hProj hv hev hv₁ hProjDef hTrim h₁ h₂
    (by simpa only [dist_eq_norm] using hp.le)
  rw [dist_eq_norm]
  exact H.trans_lt (by linarith only [hε])

#print axioms true_single_peak_block_tendsto
#print axioms clip_sandwich_exact
#print axioms trim_local_center_block
end PeakFlat.CentralTransferSandwich
