import PeakFlat.Cone
import PeakFlat.MarkovMinorization
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Uniform small operator deviations from a positive rank-one
Markov transfer imply the required lower bound for arbitrary finite
block products, with the boundary-state loss absorbed exactly. -/
noncomputable section
namespace PeakFlat.RankOneProductLower
open PeakFlat.MarkovMinorization Finset
variable {S : Type*} [Fintype S]

def projectionLinear (π : S→ℝ) : (S→ℂ)→ₗ[ℂ](S→ℂ) where
  toFun v _ := weighted π v
  map_add' v w := by
    ext i
    simp only [weighted,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c v := by
    ext i
    simp only [weighted,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _=>by ring

def projection (π : S→ℝ) (hπ : ∀ i,0≤π i) (hMass : ∑ i,π i=1) :
    (S→ℂ)→L[ℂ](S→ℂ) :=
  (projectionLinear π).mkContinuous 1 (fun v=>by
    simp only [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [hMass,one_mul] using weighted_norm π v hπ)

theorem projection_norm (π : S→ℝ) (hπ : ∀ i,0≤π i) (hMass : ∑ i,π i=1) :
    ‖projection π hπ hMass‖≤1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem near_rank_one_product_lower (π : S→ℝ) (hπ : ∀ i,0≤π i) (hMass : ∑ i,π i=1)
    {t θ : ℝ} (ht : 0<t) (htθ : t<θ) :
    ∃ δ>0,∀ (ms : List ((S→ℂ)→L[ℂ](S→ℂ))),
      (∀ M∈ms,‖M-(θ:ℂ) • projection π hπ hMass‖≤δ) →
      ∀ i,t^ms.length≤‖(ms.foldr (fun M z=>M z) (fun _=>1)) i‖ := by
  let u := (θ+t)/2
  have htu : t<u := by dsimp [u]; linarith
  have huθ : u<θ := by dsimp [u]; linarith
  have hu : 0<u := ht.trans htu
  let η := 1-t/u
  have hη : 0<η := sub_pos.mpr ((div_lt_one hu).mpr htu)
  have hη₁ : η≤1 := sub_le_self _ (div_nonneg ht.le hu.le)
  let δ := min ((θ-u)/(1+η)) (η*u/(2*(1+η)))
  have hDen : 0<1+η := by positivity
  have hDen' : 0<2*(1+η) := by positivity
  have hd : 0<δ := lt_min (div_pos (sub_pos.mpr huθ) hDen) (div_pos (mul_pos hη hu) hDen')
  have h1 : u+δ*(1+η)≤θ := by
    have H := (le_div_iff₀ hDen).mp (min_le_left ((θ-u)/(1+η)) (η*u/(2*(1+η))))
    linarith only [H]
  have h2 : 2*δ*(1+η)≤η*u := by
    have H := (le_div_iff₀ hDen').mp (min_le_right ((θ-u)/(1+η)) (η*u/(2*(1+η))))
    nlinarith only [H]
  have hConst (c : ℂ) : weighted π (fun _=>c)=c := by
    unfold weighted
    rw [←sum_mul]
    have H : (∑ i,(π i:ℂ))=1 := by exact_mod_cast hMass
    rw [H,one_mul]
  have hMean (z : S→ℂ) (c : ℂ) (r : ℝ)
      (hz : ∀ i,‖z i-c‖≤r) : ‖weighted π z-c‖≤r := by
    have h := norm_sum_le univ (fun i=>(π i:ℂ)*(z i-c))
    have he : (∑ i,(π i:ℂ)*(z i-c))=weighted π z-c := by
      simp only [mul_sub,sum_sub_distrib]
      exact congrArg (weighted π z-·) (hConst c)
    rw [he] at h
    refine h.trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hπ _)]
    refine (sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hz i) (hπ i))).trans_eq ?_
    rw [←sum_mul,hMass,one_mul]
  refine ⟨δ,hd,fun ms hm i=>?_⟩
  let fs : List ((S→ℂ)→S→ℂ) := ms.map (fun M=>fun v=>M v)
  have Hms : ∀ M∈fs,PeakFlat.Transfer (weighted π) θ δ M := by
    intro M hM
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hM
    refine ⟨fun z r hr hz j=>?_⟩
    have hZ := (pi_norm_le_iff_of_nonneg hr).mpr hz
    change ‖((A-(θ:ℂ) • projection π hπ hMass) z) j‖≤δ*r
    exact (norm_le_pi_norm _ j).trans (((A-(θ:ℂ) • projection π hπ hMass).le_opNorm z).trans
      (mul_le_mul (hm _ hA) hZ (norm_nonneg _) hd.le))
  have H := PeakFlat.packing hMean (hConst 1) hu.le hη.le hη₁ h1 h2 fs Hms i
  simp only [fs,List.length_map,List.foldr_map] at H
  cases ms with
  | nil => simp
  | cons M ms =>
    refine le_trans ?_ H
    rw [List.length_cons,pow_succ,pow_succ,show (1-η)* (u^ms.length*u) = u^ms.length*t by
      dsimp [η]; field_simp; ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le htu.le _) ht.le

#print axioms near_rank_one_product_lower
end PeakFlat.RankOneProductLower
