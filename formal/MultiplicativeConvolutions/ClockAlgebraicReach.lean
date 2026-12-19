import MultiplicativeConvolutions.WordShiftCountVector
import MultiplicativeConvolutions.ClockWordCylinder

/-! Reach an arbitrary strict-delay algebraic target to a prescribed
accuracy, at a common arbitrarily late time, along genuinely consumed
finite words. The resulting signs agree with the target exactly. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockAlgebraicReach

open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.ClockOutgoingWeights
open MultiplicativeConvolutions.LetterCountWords
open MultiplicativeConvolutions.AlgebraicSignedClockGroup
open MultiplicativeConvolutions.ClockSignedCountApproximation
open MultiplicativeConvolutions.WordShiftCountVector
open MultiplicativeConvolutions.ClockWordCylinder
open scoped Classical BigOperators ENNReal

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]

def target (s : ∀ i,Fin (n i)→ℝ) (v : clockGroup s) (r : ℝ) (z : IntegerCounts n) :
    ClockGroup I := v.val+diagonal r+countVector s z

def travelBudget (s : ∀ i,Fin (n i)→ℝ) (i : I) : ℝ := ∑ j,clockDuration (s i) j

theorem algebraic_reach (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0<clockDuration (s i) j)
    (v : clockGroup s) (r T : ℝ) (z : IntegerCounts n) (b : ∀ i,Fin (n i)) {ε : ℝ} (hε : 0<ε)
    (hlo : ∀ i, ε*travelBudget s i≤(target s v r z i).1)
    (hhi : ∀ i,(target s v r z i).1+ε*travelBudget s i<clockDuration (s i) (b i)) :
    ∃ t : ℝ,T≤t ∧ ∃ K : ℕ,∃ w : Words n K,
      w∈goodWords s t v K ∧
      ∀ i, |delay s i (v+wordShift s t w)-(target s v r z i).1|≤ε*travelBudget s i ∧
        ((v+wordShift s t w).val i).2=(target s v r z i).2 := by
  obtain ⟨A,hA⟩ := exists_nat_gt (T+r)
  obtain ⟨m,hm,q,hq,he⟩ := positive_counts_approximate s hs z hε (max A 1)
  let t := (m:ℝ)-r
  have ht : T≤t := by
    have hAm : (A:ℝ)≤(m:ℝ) := by exact_mod_cast (le_max_left A 1).trans hm
    dsimp [t]
    linarith
  let K := Finset.univ.sup fun i => (arrangedWord (q i) (b i)).length
  let w : Words n K := fun i => ⟨arrangedWord (q i) (b i),
    boundedWords_mem.mpr (Finset.le_sup (f:=fun i=>(arrangedWord (q i) (b i)).length) (Finset.mem_univ i))⟩
  have hw (i : I) : (w i).val=arrangedWord (q i) (b i) := rfl
  have hshift := arranged_wordShift_count s t q b w hw
  have hd (i : I) : delay s i (v+wordShift s t w)-(target s v r z i).1 =
      (countVector s (fun i j=>(q i j:ℤ)) i).1-(m:ℝ)-(countVector s z i).1 := by
    change ((v+wordShift s t w).val i).1-(target s v r z i).1=_
    simp only [AddSubgroup.coe_add,hshift,target,Pi.add_apply,Pi.sub_apply,Prod.fst_add,Prod.fst_sub,
      diagonal,t]
    ring
  have hds (i : I) : |delay s i (v+wordShift s t w)-(target s v r z i).1|≤ε*travelBudget s i := by
    rw [hd]
    exact (he i).1
  have hSign (i : I) : ((v+wordShift s t w).val i).2=(target s v r z i).2 := by
    simp only [AddSubgroup.coe_add,hshift,target,Pi.add_apply,Pi.sub_apply,Prod.snd_add,Prod.snd_sub,
      diagonal,add_zero,sub_zero,(he i).2]
  refine ⟨t,ht,K,w,?_, fun i=>⟨hds i,hSign i⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>?_⟩
  have hqpos : 0<q i (b i) := (le_max_right A 1).trans (hq i (b i))
  have hp := abs_le.mp (hds i)
  have hdelay : delay s i (v+wordShift s t w) =
      delay s i v+duration (clockDuration (s i)) (w i).val-t := by
    change delay s i v+delay s i (wordShift s t w)=_
    rw [wordShift_delay]
    ring
  unfold cutGuard
  rw [hw i,last_arrangedWord _ _ hqpos,←hw i]
  simp only [Option.some.injEq,forall_eq']
  exact ⟨by linarith [hp.1,hlo i,hdelay],by linarith [hp.2,hhi i,hdelay]⟩

end MultiplicativeConvolutions.ClockAlgebraicReach
