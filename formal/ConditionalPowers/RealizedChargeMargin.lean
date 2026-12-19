import ConditionalPowers.DeficiencyBudget
import ConditionalPowers.HistoryConcentration
import Mathlib.Tactic
noncomputable section
open Finset Real
namespace ConditionalPowers.RealizedChargeMargin
open HistoryConcentration HistoryCounting

/-- Failure of the basic terminal test is free for a prescribed cell,
but it never occurs on the path's own cell. Witnesses which pass on a
marked child are not charged a second time. -/
def tag (m b a f:Bool):Fin 3:=if m || !b then 0 else if a && !f then 2 else 1
def extra (m a f:Bool):Bool:=(!m && a && !f)

theorem path {N:ℕ} (m a f:ℕ→Bool) (J k ρ δ γ τ:ℝ)
    (hJ:0≤J) (hk:0≤k) (hρ:0≤ρ) (hδ:0≤δ) (hγ:0≤γ)
    (hγτ:τ≤γ/8) (hρ':ρ≤γ/4*δ/8) (hτ:k*τ≤γ/4*δ/8)
    (hm:(∑ n∈range N,bit (m n))≤τ*N) (ha:γ*N≤∑ n∈range N,bit (a n))
    (hf:(∑ n∈range N,bit (f n))≤(∑ n∈range N,bit (a n))/2) :
    (N:ℝ)*J*(k+3*(γ/4)*δ/4)≤∑ n∈range N,charge J k δ ρ (tag (m n) true (a n) (f n)) := by
  let E:=fun n=>bit (extra (m n) (a n) (f n))
  have hsum: (∑ n∈range N,bit (a n))-(∑ n∈range N,bit (f n))-(∑ n∈range N,bit (m n))≤∑ n∈range N,E n := by
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply sum_le_sum;intro n _
    dsimp [E];cases m n <;> cases a n <;> cases f n <;> norm_num [extra,bit]
  have he:=DeficiencyBudget.unmarked_pass_threshold (N:=(N:ℝ)) (by positivity) hγ hγτ ha hf hm hsum
  have hb₀ (v:Bool):0≤bit v:=by cases v <;> norm_num [bit]
  refine DeficiencyBudget.primary_secondary_budget (N:=(N:ℝ)) (ζ:=γ/4) (τ:=τ) (by positivity) hJ hk hρ hδ hρ' hτ (sum_nonneg (fun n _=>hb₀ (m n))) (sum_nonneg (fun n _=>hb₀ (extra (m n) (a n) (f n)))) hm he ?_
  have eq (n:ℕ) : charge J k δ ρ (tag (m n) true (a n) (f n))=
      J*((1-bit (m n)-E n)*(k-ρ)+E n*(k+δ)) := by
    dsimp only [E];cases m n <;> cases a n <;> cases f n <;> norm_num [charge,tag,extra,bit,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  simp_rw [eq];rw [←mul_sum,sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib,sum_sub_distrib]
  simp [E]
#print axioms path
end ConditionalPowers.RealizedChargeMargin
