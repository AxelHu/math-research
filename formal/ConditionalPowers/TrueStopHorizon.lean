import ConditionalPowers.TransferStops
import ConditionalPowers.PhysicalSimilarityCriterion
import ConditionalPowers.HistoryConcentration
import Mathlib.Tactic
noncomputable section
open Set Real Finset MeasureTheory
open scoped Classical
namespace ConditionalPowers.TrueStopHorizon
open OrdinaryStop TransferStops HistoryConcentration
def time (J:ℝ) : ℕ→ℝ
  | 0=>0
  | n+1=>time J n+J
theorem time_eq (J:ℝ) (n:ℕ):time J n=(n:ℝ)*J:=by induction n with
  | zero=>simp [time]
  | succ n ih=>simp [time,ih,add_mul]
theorem scale (J M:ℝ) (hJ:0<J) (hM:1≤M):
    let N:=⌊log M/J⌋₊
    log M≤J*((N:ℝ)+1) ∧ ∀ n<N,exp (time J n)*exp J≤M := by
  intro N
  have hx:0≤log M/J:=div_nonneg (log_nonneg hM) hJ.le
  refine ⟨(le_of_lt (Nat.lt_floor_add_one (log M/J)) |> (div_le_iff₀ hJ).mp).trans_eq (mul_comm ..),?_⟩
  intro n hn
  have h:(n:ℝ)+1≤(N:ℝ):=by exact_mod_cast hn
  have h':(n:ℝ)+1≤log M/J:=h.trans (Nat.floor_le hx)
  rw [←exp_add,←exp_log (zero_lt_one.trans_le hM),time_eq]
  apply exp_le_exp.mpr
  nlinarith only [(le_div_iff₀ hJ).mp h']

variable {X U C:Type*} [Fintype U] {V:ℕ→Type*}
/-- Delete whole terminal prefixes, not portions of their fibres. Every
participating earlier history refines back from the true terminal word;
the predicate can involve the original measure conditioned on the cell. -/
theorem whole (W:∀ n,X→V n) (T:X→U) (cell:X→C) (N:ℕ)
    (hW:∀ n<N,∀ x y,T x=T y → W n x=W n y)
    (hc:∀ x y,T x=T y → cell x=cell y)
    (act:C→∀ n,V n→Bool) (q:ℝ) :
    ∃ bad:Finset U,∀ x,T x∈bad ↔ q≤∑ n∈range N,bit (act (cell x) n (W n x)) := by
  classical
  let E:=fun x=>q≤∑ n∈range N,bit (act (cell x) n (W n x))
  refine ⟨univ.filter (fun w=>∃ z,T z=w ∧ E z),?_⟩
  intro x
  refine ⟨fun hx=>?_,fun hx=>mem_filter.mpr ⟨mem_univ _,x,rfl,hx⟩⟩
  obtain ⟨z,he,hz⟩:=(mem_filter.mp hx).2
  have hh:(∑ n∈range N,bit (act (cell z) n (W n z)))=∑ n∈range N,bit (act (cell x) n (W n x)) := by
    exact sum_congr rfl (fun n hn=>by rw [hc z x he,hW n (mem_range.mp hn) z x he])
  exact hz.trans_eq hh
#print axioms scale
#print axioms whole
end ConditionalPowers.TrueStopHorizon
