import ConditionalPowers.EntropyFromLabels
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! The information inequality for a coarse reading, fine reading,
and a stopped prefix. This proves the entropy bookkeeping before
using any geometry of the stopped similarities. -/
noncomputable section
namespace ConditionalPowers.EntropyBlock
open Real Finset Set EntropyFromLabels

variable {W C F : Type*} [Fintype W] [Fintype C] [Fintype F]

def rowConditional {I : Type*} [Fintype I] (q : I→ℝ) : ℝ :=
  (∑ i,sh (q i))-sh (∑ i,q i)

theorem rowConditional_formula (q : F→ℝ) (hq : ∀ i,0≤q i) :
    rowConditional q=(∑ i,q i)*(∑ i,sh (q i/(∑ j,q j))) := by
  unfold rowConditional
  rw [conditional_entropy_row q hq]
  ring

theorem rowConditional_mixture (p : W→F→ℝ) (hp : ∀ w f,0≤p w f) :
    (∑ w,rowConditional (p w))≤rowConditional (fun f=>∑ w,p w f) := by
  classical
  let q (w : W) := ∑ f,p w f
  let Q : ℝ := ∑ w,q w
  have hq (w : W) : 0≤q w := sum_nonneg (fun f _=>hp w f)
  have hQ : 0≤Q := sum_nonneg (fun w _=>hq w)
  have hpq (w : W) (f : F) : p w f≤q w :=
    single_le_sum (fun i _=>hp w i) (mem_univ f)
  have hqQ (w : W) : q w≤Q := single_le_sum (fun i _=>hq i) (mem_univ w)
  have hSwap : (∑ f,∑ w,p w f)=Q := sum_comm
  simp only [rowConditional_formula _ (hp _),
    rowConditional_formula _ (fun f=>sum_nonneg (fun w _=>hp w f)),hSwap]
  change (∑ w,q w*(∑ f,sh (p w f/q w)))≤Q*(∑ f,sh ((∑ w,p w f)/Q))
  by_cases hZ : Q=0
  · have eq (w : W) : q w=0 := (by simpa only [hZ] using hqQ w : q w≤0).antisymm (hq w)
    simp only [eq,hZ,zero_mul,sum_const_zero,le_rfl]
  · have hP : 0<Q := lt_of_le_of_ne hQ (Ne.symm hZ)
    have hCO : ConcaveOn ℝ (Ici (0:ℝ)) sh := concaveOn_negMulLog
    have hOne : ∑ w,q w/Q=1 := by
      simp only [div_eq_mul_inv,←sum_mul]
      exact mul_inv_cancel₀ hZ
    have hCoord (f : F) :
        (∑ w,q w*sh (p w f/q w))≤Q*sh ((∑ w,p w f)/Q) := by
      have hJ := hCO.le_map_sum (t:=univ) (w:=fun w=>q w/Q)
        (p:=fun w=>p w f/q w)
        (fun w _=>div_nonneg (hq w) hQ) hOne (fun w _=>div_nonneg (hp w f) (hq w))
      simp only [smul_eq_mul] at hJ
      have eq (w : W) : q w/Q*(p w f/q w)=p w f/Q := by
        by_cases hqZ : q w=0
        · have hq' := hpq w f
          rw [hqZ] at hq'
          simp only [hqZ,hq'.antisymm (hp w f),zero_div,mul_zero]
        · field_simp
      simp only [eq,← Finset.sum_div] at hJ
      have H := mul_le_mul_of_nonneg_left hJ hQ
      rw [Finset.mul_sum] at H
      have hh (w : W) : Q*((q w/Q)*sh (p w f/q w))=q w*sh (p w f/q w) := by
        field_simp
      simpa only [hh] using H
    calc
      _ = ∑ f,∑ w,q w*sh (p w f/q w) := by simp only [Finset.mul_sum]; exact sum_comm
      _ ≤ ∑ f,Q*sh ((∑ w,p w f)/Q) := sum_le_sum fun f _=>hCoord f
      _ = _ := (Finset.mul_sum _ _ _).symm

theorem entropy_of_marginal_le_joint (p : C→F→ℝ) (hp : ∀ c f,0≤p c f) :
    (∑ f,sh (∑ c,p c f))≤∑ c,∑ f,sh (p c f) := by
  calc
    _ ≤ ∑ f,∑ c,sh (p c f) :=
      sum_le_sum fun f _=>(row_entropy_bounds (fun c=>p c f) (fun c=>hp c f)
        Finset.univ (by simp) (B:=1+Fintype.card C) (by positivity)
          (by simp only [Finset.card_univ]; linarith)).1
    _ = _ := sum_comm

theorem entropy_block_chain (p : W→C→F→ℝ) (hp : ∀ w c f,0≤p w c f) :
    let coarse (c : C) := ∑ w,∑ f,p w c f
    let fine (f : F) := ∑ w,∑ c,p w c f
    let q (c : C) (f : F) := ∑ w,p w c f
    (∑ c,sh (coarse c))+(∑ w,rowConditional (fun f=>∑ c,p w c f))-
      (∑ w,rowConditional (fun c=>∑ f,p w c f))-
      (∑ f,rowConditional (fun c=>q c f)) ≤∑ f,sh (fine f) := by
  dsimp only
  let q (c : C) (f : F) := ∑ w,p w c f
  have h1 (w : W) :
    rowConditional (fun f=>∑ c,p w c f)-rowConditional (fun c=>∑ f,p w c f)≤
      ∑ c,rowConditional (p w c) := by
    have hJ := entropy_of_marginal_le_joint (p w) (hp w)
    have hS : (∑ f,∑ c,p w c f)=∑ c,∑ f,p w c f := sum_comm
    simp only [rowConditional,Finset.sum_sub_distrib,hS]
    linarith only [hJ]
  have h₂ : (∑ w,rowConditional (fun f=>∑ c,p w c f))-
      (∑ w,rowConditional (fun c=>∑ f,p w c f))≤∑ c,rowConditional (q c) := by
    calc
      _ = ∑ w,(rowConditional (fun f=>∑ c,p w c f)-rowConditional (fun c=>∑ f,p w c f)) :=
        (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ w,∑ c,rowConditional (p w c) := sum_le_sum fun w _=>h1 w
      _ = ∑ c,∑ w,rowConditional (p w c) := sum_comm
      _ ≤ _ := sum_le_sum fun c _=>rowConditional_mixture (fun w=>p w c) (fun w=>hp w c)
  have hQc (c : C) : (∑ f,q c f)=∑ w,∑ f,p w c f := sum_comm
  have hQf (f : F) : (∑ c,q c f)=∑ w,∑ c,p w c f := sum_comm
  have hx : (∑ c,sh (∑ w,∑ f,p w c f))+(∑ c,rowConditional (q c))-
      (∑ f,rowConditional (fun c=>q c f))=∑ f,sh (∑ w,∑ c,p w c f) := by
    simp only [rowConditional,Finset.sum_sub_distrib,hQc,hQf]
    have e : (∑ c,∑ f,sh (q c f))=∑ f,∑ c,sh (q c f) := sum_comm
    linarith only [e]
  linarith only [h₂,hx]

#print axioms rowConditional_mixture
#print axioms entropy_block_chain

end ConditionalPowers.EntropyBlock
