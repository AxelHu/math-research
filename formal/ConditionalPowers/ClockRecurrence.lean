import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! Simultaneous recurrence in a finite torus. Arbitrarily late
integer times return every chosen frequency to the integer lattice;
in particular no rational independence assumption is needed. -/
noncomputable section
namespace ConditionalPowers.ClockRecurrence
open Filter Set Topology

theorem large_nsmul_recurrence {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [FirstCountableTopology G] (x : G) :
    ∃ r : ℕ→ℕ, (∀ n,n≤r n) ∧ Tendsto (fun n=>r n • x) atTop (𝓝 0) := by
  obtain ⟨y,_,φ,hφ,hlim⟩ := isCompact_univ.isSeqCompact
    (x:=fun n : ℕ=>n • x) (fun n=>Set.mem_univ _)
  let r (n : ℕ) := φ (n+n)-φ n
  have hr (n : ℕ) : n≤r n := by
    have H := hφ.add_le_nat n n
    dsimp only [r]
    omega
  have hD : Tendsto (fun n : ℕ=>n+n) atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_add_right n n) tendsto_id
  have h₂ : Tendsto (fun n : ℕ=>φ (n+n) • x) atTop (𝓝 y) := hlim.comp hD
  have h₁ : Tendsto (fun n : ℕ=>φ n • x) atTop (𝓝 y) := hlim
  have H := h₂.sub h₁
  rw [sub_self] at H
  refine ⟨r,hr,?_⟩
  have hSub (n : ℕ) : φ (n+n) • x-φ n • x=r n • x := by
    simpa only [sub_eq_add_neg,r] using (sub_nsmul x (hφ.monotone (Nat.le_add_right n n))).symm
  simpa only [hSub] using H

/-- The simultaneous approximation needed for integer powers and
clock rates.  This produces arbitrarily late times even when the
frequencies are rationally dependent. -/
theorem simultaneous_near_integer {J : Type*} [Fintype J] (θ : J→ℝ)
    (N : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ n : ℕ, N≤n ∧ ∃ k : J→ℤ,∀ j, |(n:ℝ)*θ j-(k j:ℝ)|<ε := by
  classical
  let v : J→UnitAddCircle := fun j=>(θ j:UnitAddCircle)
  obtain ⟨r,hR,hr⟩ := large_nsmul_recurrence v
  have hLim : Tendsto (fun n=>‖r n • v‖) atTop (𝓝 0) := by simpa only [norm_zero] using hr.norm
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hLim.eventually_lt_const hε)
  let m := max N M
  refine ⟨r m,(le_max_left _ _).trans (hR m),fun j=>round ((r m:ℝ)*θ j),?_⟩
  intro j
  have hh : ‖(r m • v) j‖<ε :=
    (norm_le_pi_norm _ j).trans_lt (hM m (le_max_right _ _))
  change ‖r m • ((θ j:ℝ):UnitAddCircle)‖<ε at hh
  rwa [←AddCircle.coe_nsmul,nsmul_eq_mul,UnitAddCircle.norm_eq] at hh

/-- Simultaneous even generator powers for the real clock
construction: the rounded powers track their desired letter
frequencies and all assigned rotation angles modulo integer turns. -/
theorem simultaneous_clock_powers {I J : Type*} [Fintype I] [Fintype J]
    (c : I→ℝ) (hc : ∀ i,0<c i) (α : I→J→ℝ)
    (N : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ t : ℕ, N≤t ∧ ∃ m : I→ℕ, (∀ i,N≤m i ∧ Even (m i) ∧
      |(m i:ℝ)-(t:ℝ)*c i|<η) ∧ ∀ i j,∃ z : ℤ,|(m i:ℝ)*α i j-(z:ℝ)|<η := by
  classical
  let B := ∑ i,∑ j,|α i j|
  have hB : 0≤B := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>abs_nonneg _))
  have hB' (i : I) (j : J) : |α i j|≤B :=
    (Finset.single_le_sum (fun k _=>abs_nonneg (α i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun l _=>abs_nonneg (α k l)) (Finset.mem_univ i))
  let ε := min (1/4:ℝ) (η/(4*(B+1)))
  have hB0 : 0<4*(B+1) := by linarith
  have hε : 0<ε := lt_min (by norm_num) (div_pos hη hB0)
  have hε1 : ε≤1/4 := min_le_left _ _
  have hε2 : ε*(4*(B+1))≤η := (le_div_iff₀ hB0).mp (min_le_right _ _)
  have hSmall : (2*B+1)*ε<η := by
    have H : 0<ε*(2*B+3) := mul_pos hε (by linarith)
    nlinarith only [hε2,H]
  have hSmall2 : 2*ε<η := by
    have H : 0<ε*(4*B+2) := mul_pos hε (by linarith)
    nlinarith only [hε2,H]
  let θ : I⊕(I×J)→ℝ := Sum.elim (fun i=>c i/2) (fun q=>c q.1*α q.1 q.2)
  have hK : ∀ i,∃ v : ℕ,(N:ℝ)+1≤(v:ℝ)*c i := fun i=>by
    obtain ⟨v,hv⟩ := exists_nat_ge (((N:ℝ)+1)/c i)
    exact ⟨v,(div_le_iff₀ (hc i)).mp hv⟩
  choose v hv using hK
  let K := N+∑ i,v i
  obtain ⟨t,ht,z,hz⟩ := simultaneous_near_integer θ K hε
  let k (i : I) := z (.inl i)
  have hT (i : I) : (N:ℝ)+1≤(t:ℝ)*c i := by
    have hvi : v i≤∑ j,v j := Finset.single_le_sum (fun k _=>Nat.zero_le (v k)) (Finset.mem_univ i)
    have htk : v i≤t := (hvi.trans (Nat.le_add_left _ _)).trans ht
    exact (hv i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast htk) (hc i).le)
  have hE (i : I) : |2*(k i:ℝ)-(t:ℝ)*c i|<2*ε := by
    have H := hz (.inl i)
    change |(t:ℝ)*(c i/2)-(k i:ℝ)|<ε at H
    rw [show 2*(k i:ℝ)-(t:ℝ)*c i=-(2*((t:ℝ)*(c i/2)-(k i:ℝ))) by ring,
      abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith only [H]
  have hBig (i : I) : (N:ℝ)≤2*(k i:ℝ) := by
    have H := (abs_lt.mp (hE i)).1
    linarith only [H,hT i,hε1]
  have hNonneg (i : I) : 0≤k i := by
    exact_mod_cast (show (0:ℝ)≤(k i:ℝ) by linarith [hBig i,Nat.cast_nonneg (α:=ℝ) N])
  let m (i : I) := 2*(k i).toNat
  have hReal (i : I) : (m i:ℝ)=2*(k i:ℝ) := by
    dsimp only [m]
    rw [Nat.cast_mul,Nat.cast_ofNat,←Int.cast_natCast,Int.toNat_of_nonneg (hNonneg i)]
  refine ⟨t,(Nat.le_add_right _ _).trans ht,m,?_ ,?_⟩
  · intro i
    refine ⟨by exact_mod_cast (show (N:ℝ)≤(m i:ℝ) from (hReal i).symm ▸ hBig i),
      ⟨(k i).toNat,by dsimp only [m]; omega⟩,?_⟩
    rw [hReal i]
    exact (hE i).trans hSmall2
  · intro i j
    refine ⟨z (.inr (i,j)),?_⟩
    have h₁ := hz (.inr (i,j))
    change |(t:ℝ)*(c i*α i j)-(z (.inr (i,j)):ℝ)|<ε at h₁
    have h₂ : |((m i:ℝ)-(t:ℝ)*c i)*α i j|≤2*ε*B := by
      rw [abs_mul,hReal]
      exact mul_le_mul (hE i).le (hB' i j) (abs_nonneg _) (by positivity)
    have he : (m i:ℝ)*α i j-(z (.inr (i,j)):ℝ)=
      ((m i:ℝ)-(t:ℝ)*c i)*α i j+((t:ℝ)*(c i*α i j)-(z (.inr (i,j)):ℝ)) := by ring
    rw [he]
    refine (abs_add_le _ _).trans_lt ?_
    nlinarith only [h₂,h₁,hSmall]

#print axioms large_nsmul_recurrence
#print axioms simultaneous_near_integer
#print axioms simultaneous_clock_powers
end ConditionalPowers.ClockRecurrence
