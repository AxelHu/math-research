import ConditionalPowers.HistoryConcentration
import ConditionalPowers.ActualResidueStarts
import Mathlib.Tactic
noncomputable section
open Set Finset Real
open scoped Classical
namespace ConditionalPowers.ActualGoodRows
open HistoryConcentration
/-- Deficiency uses an existential bad direction, while the actual
Gaussian row is charged when at least half of all copies pass every
direction. The weak boundary counts an exact tie as favorable. -/
theorem half {q:ℕ} (D:Fin q→Prop) :
    (2*(∑ j,bit (decide (D j)))≤(q:ℝ)) ↔ (q:ℝ)/2≤(univ.filter (fun j=>¬D j)).card := by
  classical
  let S:=univ.filter (fun j=>D j)
  let K:=univ.filter (fun j=>¬D j)
  have h (j:Fin q):bit (decide (D j))=(if D j then (1:ℝ) else 0):=by by_cases h:D j <;> simp [bit,h]
  have e:(∑ j,bit (decide (D j)))=(S.card:ℝ):=by simp only [h,←sum_filter];simp [S]
  have ec:K.card+S.card=q:=by
    have he:K=Sᶜ:=by ext j;simp [K,S]
    rw [he,card_compl];have :=card_le_univ S;simp only [Fintype.card_fin] at *;omega
  have ec':(K.card:ℝ)+(S.card:ℝ)=(q:ℝ):=by exact_mod_cast ec
  change _ ↔ _≤(K.card:ℝ);rw [e];constructor <;> intro H <;> linarith

theorem path {q h N:ℕ} (hq:0<q) (hh:0<h) (D:Fin q→ℕ→Prop) (γ:ℝ)
    (hD:∀ j,∑ n∈range N,bit (decide (D j n))≤γ*N) :
    ∃ r:Fin h,(1-2*γ)*N/(h:ℝ)-1≤∑ t∈range ((N-r.val)/h),
      if (q:ℝ)/2≤(univ.filter (fun j=>¬D j (r.val+t*h))).card then (1:ℝ) else 0 := by
  classical
  obtain ⟨r,hr⟩:=ActualResidueStarts.favorable hq hh (fun j n=>decide (D j n)) γ hD
  exact ⟨r,by simpa only [half] using hr⟩
#print axioms path
end ConditionalPowers.ActualGoodRows
