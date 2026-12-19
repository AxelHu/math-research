import ConditionalPowers.ActualMarkedHistory
import ConditionalPowers.ActualCellCharge
import ConditionalPowers.OriginalCellAverage
import ConditionalPowers.RealizedChargeMargin
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 650000
open Set Real Finset MeasureTheory
open scoped Classical ENNReal
namespace ConditionalPowers.ActualDeficiencyBudget
open RealStopTree HistoryConcentration HistoryCounting RealizedChargeMargin
variable {X C:Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {V:ℕ→Type*} [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

private theorem one (m b a f:Bool):tag m b a f=1 → m=false ∧ b=true := by revert m b a f;decide
private theorem two (m b a f:Bool):tag m b a f=2 → m=false ∧ b=true ∧ a=true ∧ f=false := by revert m b a f;decide

/-- The few-deficient estimate at finite horizon for the actual address
law. The observations, marks and witnesses may depend on the complete
past; misses are estimated before deletion in the full conditional law.
Only the prescribed joint charge pays for the number of possible cells. -/
theorem few (μ:Measure X) [IsProbabilityMeasure μ] (W:∀ n,X→V n) (hw:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x)
    (cell:X→C) (hc:Measurable cell) (mark:∀ n,V n→V (n+1)→Bool)
    (basic:C→∀ n,V n→V (n+1)→Bool) (act:C→∀ n,V n→Bool) (miss:C→∀ n,V n→V (n+1)→Bool)
    (N:ℕ) (J k ρ δ γ τ q K:ℝ) (hJ:0≤J) (hk:0≤k) (hρ:0≤ρ) (hδ:0≤δ) (hγ:0≤γ)
    (hγτ:τ≤γ/8) (hρ':ρ≤γ/4*δ/8) (hτ:k*τ≤γ/4*δ/8) (hK:1≤K)
    (hown:∀ x n,n<N → basic (cell x) n (W n x) (W (n+1) x)=true)
    (hoff:∀ c n i,act c n i=false → ∀ j,miss c n i j=false)
    (hmark:∀ n<N,∀ i,μ.real ((W n ⁻¹' {i})∩{x|mark n i (W (n+1) x)=true})≤q*weight μ W n i)
    (hbasic:∀ c n,n<N → ∀ i,μ.real ((W n ⁻¹' {i})∩{x|mark n i (W (n+1) x)=false ∧ basic c n i (W (n+1) x)=true})
      ≤K*exp (-(J*(k-ρ)))*weight μ W n i)
    (hjoint:∀ c n,n<N → ∀ i,act c n i=true →
      μ.real ((W n ⁻¹' {i})∩{x|mark n i (W (n+1) x)=false ∧ basic c n i (W (n+1) x)=true ∧ miss c n i (W (n+1) x)=false})
      ≤K*exp (-(J*(k+δ)))*weight μ W n i)
    (hmiss:∀ c,0<μ.real (cell ⁻¹' {c}) → let ν:=ProbabilityTheory.cond μ (cell ⁻¹' {c})
      ∀ n<N,∀ i,act c n i=true → ν.real ((W n ⁻¹' {i})∩{x|miss c n i (W (n+1) x)=true})≤(1/4:ℝ)*weight ν W n i) :
    let t:=log 2
    let a:=log (1+(1:ℝ)/4*(exp t-1))
    μ.real {x|γ*N≤∑ n∈range N,bit (act (cell x) n (W n x))}≤
      exp (-(t*τ-q)*N)+exp (-(t/2-a)*γ*N)+(Fintype.card C:ℝ)*((3*K)^N*exp (-((N:ℝ)*J*(k+3*(γ/4)*δ/4)))) := by
  classical
  intro t a
  let cl:=fun c n (i:V n) j=>tag (mark n i j) (basic c n i j) (act c n i) (miss c n i j)
  let price:=charge J k δ ρ
  let b:ℝ:=(N:ℝ)*J*(k+3*(γ/4)*δ/4)
  let marks:=fun x=>∑ n∈range N,bit (mark n (W n x) (W (n+1) x))
  let active:=fun c x=>∑ n∈range N,bit (act c n (W n x))
  let missed:=fun c x=>∑ n∈range N,bit (miss c n (W n x) (W (n+1) x))
  let costs:=fun x=>∑ n∈range N,price (cl (cell x) n (W n x) (W (n+1) x))
  have hm:=ActualMarkedHistory.marked μ W hw par href mark N q τ hmark
  have hf:=OriginalCellAverage.own_cell μ cell hc (fun c=>{x|γ*N≤active c x ∧ active c x/2≤missed c x})
      (exp (-(t/2-a)*γ*N)) (by
    intro c hpos
    let B:=cell ⁻¹' {c}
    have hn:μ B≠0:=by intro eq;simp only [B,measureReal_def] at *;change 0< (μ B).toReal at hpos;rw [eq] at hpos;simp at hpos
    letI:=ProbabilityTheory.cond_isProbabilityMeasure hn
    exact ActualWitnessMiss.misses (ProbabilityTheory.cond μ B) W hw par href (act c) (miss c) N γ (hoff c) (hmiss c hpos))
  have hb:=ActualCellCharge.prescribed μ W hw par href cl cell N price K b (by linarith) (by
    intro c n hn i u
    fin_cases u
    · change _≤K*exp (-(0:ℝ))*_;rw [neg_zero,exp_zero,mul_one]
      exact (measureReal_mono (μ:=μ) Set.inter_subset_left).trans (le_mul_of_one_le_left measureReal_nonneg hK)
    · apply le_trans _ (hbasic c n hn i)
      exact measureReal_mono (fun x hx=>⟨hx.1,one _ _ _ _ hx.2⟩) (measure_ne_top _ _)
    · by_cases ea:act c n i=true
      · apply le_trans _ (hjoint c n hn i ea)
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro x hx;obtain ⟨h1,h2,_,h3⟩:=two _ _ _ _ hx.2;exact ⟨hx.1,h1,h2,h3⟩
      · have he:((W n ⁻¹' {i})∩{x|cl c n i (W (n+1) x)=2})=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr;intro x hx;exact ea (two _ _ _ _ hx.2).2.2.1
        change μ.real ((W n ⁻¹' {i})∩{x|cl c n i (W (n+1) x)=2})≤_
        rw [he,measureReal_empty];exact mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) measureReal_nonneg)
  let E₀:Set X:={x|τ*N≤marks x}
  let E₁:Set X:={x|γ*N≤active (cell x) x ∧ active (cell x) x/2≤missed (cell x) x}
  let E₂:Set X:={x|b≤costs x}
  have hs:{x|γ*N≤active (cell x) x}⊆(E₀∪E₁)∪E₂ := by
    intro x hx
    by_cases h₀:τ*N≤marks x
    · exact Or.inl (Or.inl h₀)
    by_cases h₁:active (cell x) x/2≤missed (cell x) x
    · exact Or.inl (Or.inr ⟨hx,h₁⟩)
    apply Or.inr
    have h₂:=RealizedChargeMargin.path (N:=N) (fun n=>mark n (W n x) (W (n+1) x))
      (fun n=>act (cell x) n (W n x)) (fun n=>miss (cell x) n (W n x) (W (n+1) x))
      J k ρ δ γ τ hJ hk hρ hδ hγ hγτ hρ' hτ (le_of_not_ge h₀) hx (le_of_not_ge h₁)
    exact h₂.trans_eq (sum_congr rfl (fun n hn=>by change _=price (tag _ _ _ _);rw [hown x n (mem_range.mp hn)]))
  exact (measureReal_mono (μ:=μ) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hm hf)) hb))
#print axioms few
end ConditionalPowers.ActualDeficiencyBudget
