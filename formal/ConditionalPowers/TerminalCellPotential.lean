import ConditionalPowers.HistoryBlockKernel
import ConditionalPowers.FinalCellConditioning
import ConditionalPowers.HistoryConcentration

/-! Build the harmonic terminal-cell potential from the actual finite
kernel. Conditioning via this function gives the exact law of
histories ending in the selected cell. -/
noncomputable section
namespace ConditionalPowers.TerminalCellPotential
open Finset HistoryBlockKernel FinalCellConditioning
variable {I : Type*} [Fintype I] [DecidableEq I]

def padded (K : ℕ→I→I→ℝ) (N : ℕ) (n : ℕ) (i j : I) : ℝ :=
  if n<N then K n i j else if i=j then 1 else 0

theorem padded_probability (K : ℕ→I→I→ℝ) (N : ℕ)
    (hK : ∀ n i j,0≤K n i j) (hK1 : ∀ n i,∑ j,K n i j=1) :
    (∀ n i j,0≤padded K N n i j) ∧ ∀ n i,∑ j,padded K N n i j=1 := by
  refine ⟨?_,?_⟩
  · intro n i j
    by_cases hn : n<N <;> by_cases hij : i=j <;> simp [padded,hn,hij,hK]
  · intro n i
    by_cases hn : n<N <;> simp [padded,hn,hK1]

def terminalPotential (K : ℕ→I→I→ℝ) (N : ℕ) (cell : Finset I) (n : ℕ) (i : I) : ℝ :=
  ∑ j,blockKernel (padded K N) n (N-n) i j*(if j∈cell then 1 else 0)

theorem terminal_potential_at_end (K : ℕ→I→I→ℝ) (N : ℕ) (cell : Finset I)
    (n : ℕ) (hn : N≤n) (i : I) :
    terminalPotential K N cell n i=(if i∈cell then 1 else 0) := by
  unfold terminalPotential
  rw [Nat.sub_eq_zero_of_le hn]
  simp only [blockKernel,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]

theorem terminal_potential_harmonic (K : ℕ→I→I→ℝ) (N : ℕ) (cell : Finset I)
    (n : ℕ) (i : I) :
    terminalPotential K N cell n i=
      ∑ j,padded K N n i j*terminalPotential K N cell (n+1) j := by
  by_cases hn : n<N
  · unfold terminalPotential
    rw [show N-n=N-(n+1)+1 by omega]
    simp only [blockKernel,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  · simp only [terminal_potential_at_end _ _ _ _ (show N≤n by omega),
      terminal_potential_at_end _ _ _ _ (show N≤n+1 by omega),padded,hn,if_false,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]

theorem terminal_potential_range (K : ℕ→I→I→ℝ) (N : ℕ) (cell : Finset I)
    (hK : ∀ n i j,0≤K n i j) (hK1 : ∀ n i,∑ j,K n i j=1) (n : ℕ) (i : I) :
    0≤terminalPotential K N cell n i ∧ terminalPotential K N cell n i≤1 := by
  obtain ⟨h₀,h₁⟩ := padded_probability K N hK hK1
  have H₀ := block_kernel_nonneg (padded K N) h₀ (N-n) n i
  have H₁ := block_kernel_mass (padded K N) h₁ (N-n) n i
  unfold terminalPotential
  refine ⟨Finset.sum_nonneg (fun j _=>mul_nonneg (H₀ j) (by split <;> norm_num)),?_⟩
  calc
    _ ≤ ∑ j,blockKernel (padded K N) n (N-n) i j := Finset.sum_le_sum fun j _=>
      mul_le_of_le_one_right (H₀ j) (by split <;> norm_num)
    _ = _ := H₁

theorem actual_final_cell_mass (K : ℕ→I→I→ℝ) (N : ℕ) (cell : Finset I)
    (p : ℕ→I→ℝ) (hP : ∀ n j,p (n+1) j=∑ i,p n i*padded K N n i j) :
    (∑ i,p 0 i*terminalPotential K N cell 0 i)=∑ i∈cell,p N i := by
  rw [← harmonic_mass_conserved p (terminalPotential K N cell) (padded K N) hP
    (terminal_potential_harmonic K N cell) N]
  simp_rw [terminal_potential_at_end _ _ _ _ le_rfl]
  calc
    _ = ∑ i, if i∈cell then p N i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i∈cell <;> simp [h]
    _ = _ := by rw [← Finset.sum_filter,Finset.filter_univ_mem]

/-- Conditional failures at deficient nodes, on the actual law
given the final selected cell, cost the final-cell probability
times the same exponential error as in the conditional process. -/
theorem actual_conditional_failure (K : ℕ→I→I→ℝ) (N : ℕ) (cell : Finset I)
    (p d b : ℕ→I→ℝ) (act : ℕ→I→Bool) (miss : ℕ→I→I→Bool)
    (hp : ∀ n i,0≤p n i) (hK : ∀ n i j,0≤K n i j) (hK1 : ∀ n i,∑ j,K n i j=1)
    (hP : ∀ n j,p (n+1) j=∑ i,p n i*padded K N n i j)
    (hCell : 0<∑ i∈cell,p N i)
    (hinc : ∀ n i j,conditionedTransition (padded K N) (terminalPotential K N cell) n i j≠0 →
      d (n+1) j-d n i=HistoryConcentration.bit (act n i) ∧
        b (n+1) j-b n i=HistoryConcentration.bit (miss n i j))
    (hinit : ∀ i,d 0 i=0 ∧ b 0 i=0)
    (hno : ∀ n i j,act n i=false → miss n i j=false)
    (hMiss : ∀ n i,act n i=true →
      (∑ j with miss n i j,conditionedTransition (padded K N) (terminalPotential K N cell) n i j)≤1/4)
    (γ : ℝ) :
    let ε := Real.log 2 / 2-Real.log (1+(1:ℝ)/4*(Real.exp (Real.log 2)-1))
    (∑ i∈cell.filter (fun i=>γ*N≤d N i ∧ d N i/2≤b N i),p N i)≤
      (∑ i∈cell,p N i)*Real.exp (-ε*γ*N) := by
  dsimp only
  let Q := ∑ i∈cell,p N i
  let h := terminalPotential K N cell
  let K' := conditionedTransition (padded K N) h
  let p' := conditionedMass p h Q
  obtain ⟨hPad,hPad1⟩ := padded_probability K N hK hK1
  have hh (n : ℕ) (i : I) : 0≤h n i := (terminal_potential_range K N cell hK hK1 n i).1
  have hHar := terminal_potential_harmonic K N cell
  have hK' (n : ℕ) (i : I) : ∑ j,K' n i j=1 :=
    (transition_probability _ h hPad hPad1 hh hHar n i).2
  have hQ : (∑ i,p 0 i*h 0 i)=Q := actual_final_cell_mass K N cell p hP
  have hp'₀ : ∑ i,p' 0 i≤1 := by
    dsimp only [p']
    rw [← hQ]
    exact (conditioned_mass_normalized p h _ hP hHar (hQ.symm ▸ hCell) 0).le
  have H := HistoryConcentration.predictable_miss_tail p' d b K' act miss
    (conditioned_mass_nonneg p h hCell hp hh) (fun n i=>(hK' n i).le)
    (conditional_recurrence p h _ hP hPad hh hHar hCell)
    (fun n i j hj=>(hinc n i j hj).1) (fun n i j hj=>(hinc n i j hj).2)
    hno hp'₀ hinit (q:=1/4) (t:=Real.log 2) (γ:=γ)
    (by norm_num) (Real.log_nonneg (by norm_num)) hMiss HistoryConcentration.deficient_log_margin.le N
  let E := univ.filter (fun i=>γ*N≤d N i ∧ d N i/2≤b N i)
  change (∑ i∈E,p' N i)≤_ at H
  rw [terminal_cell_mass p h cell N (terminal_potential_at_end K N cell N le_rfl) E] at H
  have e : E∩cell=cell.filter (fun i=>γ*N≤d N i ∧ d N i/2≤b N i) := by
    ext i
    simp only [E,mem_inter,mem_filter,mem_univ,true_and,and_comm]
  rw [e] at H
  exact (div_le_iff₀ hCell).mp H |>.trans_eq (mul_comm _ _)

end ConditionalPowers.TerminalCellPotential
