import ConditionalPowers.PredictableHoeffding
import ConditionalPowers.PredictableNetCap
import ConditionalPowers.HistoryRestriction
import ConditionalPowers.OffsetRates

/-! A uniform cap from finite stopped label histories. A single
exceptional set is removed for an entire net of potential maps.
An arbitrary target may choose a net point and different admissible
label windows on each history after the removal. -/
noncomputable section
namespace ConditionalPowers.SimultaneousFiniteCap
open Real Finset PredictableHoeffding PredictableNetCap HistoryRestriction OffsetRates
variable {I J C : Type*} [Fintype I] [Fintype C] [DecidableEq J]
  [MeasurableSpace I] [MeasurableSingletonClass I]

theorem simultaneous_finite_cap [DecidableEq I] (p : ℕ→I→ℝ) (K : ℕ→I→I→ℝ)
    (info mean : C→ℕ→I→ℝ) (locMean : C→ℕ→I→ℝ)
    (label : C→ℕ→I→I→J) (q : C→ℕ→I→J→ℝ)
    (hp : ∀ n i,0≤p n i) (hK : ∀ n i j,0≤K n i j)
    (hK1 : ∀ n i,∑ j,K n i j=1) (hinit : ∑ i,p 0 i≤1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hq : ∀ c n i j, (∑ k,if label c n i k=j then K n i k else 0)=q c n i j)
    (h0 : ∀ c i,info c 0 i=0 ∧ mean c 0 i=0)
    (hInc : ∀ c n i j,K n i j≠0 →
      info c (n+1) j-info c n i= -log (q c n i (label c n i j)) ∧
      mean c (n+1) j-mean c n i=locMean c n i)
    (hMean : ∀ c n i,∑ j,K n i j*(-log (q c n i (label c n i j)))=locMean c n i)
    {D u δ B : ℝ} (hD : 0<D) (hδ : 0≤δ) (hB : 0<B)
    (hFloor : ∀ c n i,(u+δ)*n≤mean c n i)
    (hData : ∀ c n i j,|locMean c n i-(-log (q c n i (label c n i j)))|≤D)
    (n : ℕ) :
    ∃ bad : Finset I,
      (∑ i∈bad,p n i)≤(Fintype.card C:ℝ)*exp (-(δ^2/(2*D^2))*n) ∧
      ∀ (c : C) (windows : ℕ→I→Finset J) (_ : ∀ k i,((windows k i).card:ℝ)≤B)
      (R : ℕ→I→Bool)
      (_ : ∀ k i j,K k i j≠0 →
        R (k+1) j=(R k i && decide (label c k i j∈windows k i)))
      (S : Finset I) (_ : ∀ i∈S,R n i=true),
      (∑ i∈S.filter (fun i=>i∉bad),p n i)≤exp (-((u-log B)*n)) := by
  classical
  let F (c : C) := univ.filter (fun i=>info c n i≤u*n)
  let bad := univ.filter (fun i=>∃ c, i∈F c)
  refine ⟨bad,?_ ,?_⟩
  · apply cover_offset_mass (p n) (hp n) bad F
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro c
      exact low_surprise_exception p (info c) (mean c) K
        (fun k i j=> -log (q c k i (label c k i j))) (locMean c)
        hp hK hK1 hrec hinit (h0 c) (hInc c) (hMean c) hD hδ (hFloor c) (hData c) n
  · intro c windows hwindows R hR S hS
    let R' := restrictHistory p R
    let z (k : ℕ) (i : I) := info c k i-(k:ℝ)*log B
    let A (k : ℕ) (i j : I) : ℝ := if decide (label c k i j∈windows k i) then 1 else 0
    have hA (k : ℕ) (i j : I) : A k i j≤1 := by dsimp only [A]; split <;> norm_num
    have hA0 (k : ℕ) (i j : I) (h : label c k i j∉windows k i) : A k i j=0 := by simp [A,h]
    have hRrec := restricted_recurrence p K R (fun k i j=>decide (label c k i j∈windows k i))
      hrec hR
    have hStart : ∑ i,R' 0 i*exp (z 0 i)≤1 := by
      have H (i : I) : R' 0 i*exp (z 0 i)≤p 0 i := by
        dsimp only [R',z]
        simp only [(h0 c i).1,Nat.cast_zero,zero_mul,sub_zero,exp_zero,mul_one]
        unfold restrictHistory
        split <;> simp [hp]
      exact (Finset.sum_le_sum fun i _=>H i).trans hinit
    have hInc' (k : ℕ) (i j : I) (h : K k i j*A k i j≠0) :
        z (k+1) j-z k i= -log (q c k i (label c k i j))-log B := by
      have h' : K k i j≠0 := fun h' => h (by rw [h',zero_mul])
      have H := (hInc c k i j h').1
      dsimp only [z]
      push_cast
      linarith only [H]
    have H := predictable_low_mass_cap R' z K A (label c) (q c) windows hB
      (restrictHistory_nonneg p R hp) hK (hq c) hwindows hA hA0 hStart hRrec hInc' n ((u-log B)*n)
    let S' := S.filter (fun i=>i∉bad)
    have hS' (i : I) (hi : i∈S') : R n i=true := hS i (Finset.mem_filter.mp hi).1
    change (∑ i∈S',p n i)≤_
    rw [← sum_restrict_retained p R S' n hS']
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>restrictHistory_nonneg p R hp n i)).trans H
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have hi' := (Finset.mem_filter.mp hi).2
    have hlt : u*n < info c n i := by
      apply lt_of_not_ge
      intro hu
      exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩)
    dsimp only [z]
    nlinarith only [hlt]

end ConditionalPowers.SimultaneousFiniteCap
