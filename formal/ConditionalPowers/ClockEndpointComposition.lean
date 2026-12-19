import ConditionalPowers.ClockFreshTail
import ConditionalPowers.ClockStateLaw
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! The original stopped joint state itself composes across two
clock intervals, not just the length of the word. Rotation factors
are multiplied in chronological order, and the second address is
shifted by each clock's own first cut. -/
noncomputable section
namespace ConditionalPowers.ClockEndpointComposition
open MeasureTheory Set Filter Topology
open OrdinaryStop ClockComposition ProductClockStop ClockPositiveSupport ClockFreshTail
open ClockReachable ClockStateLaw ClockReturnWords JointClockSemigroup
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Group (G i)]

omit [Fintype I] [DecidableEq I] in
theorem endpoint_delay_eq
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (x : Joint G) (t : ℝ)
    (N : I→ℕ) (hN : ∀ i (y : ℕ→A i),t-delay x i≤elapsed (d i) y (N i))
    (pad : ∀ i,A i) (z : Addr A) (i : I) :
    delay (endpoint d U x t N hN pad z) i =
      delay x i+elapsed (d i) (fun k=>z (i,k))
        (cutIndex (d i) (t-delay x i) (N i) (hN i) (fun k=>z (i,k)))-t := by
  let w := decodeWord (readClock d (fun i=>t-delay x i) N hN pad z i)
  let n := cutIndex (d i) (t-delay x i) (N i) (hN i) (fun k=>z (i,k))
  have hw : w=List.ofFn (fun k : Fin n=>z (i,k)) := decode_readClock d _ N hN pad z i
  have H : wordDelay d i w=elapsed (d i) (fun k=>z (i,k)) n := by
    rw [hw]
    exact wordDelay_ofFn d (fun i k=>z (i,k)) i n
  change delay x i+(wordDelay d i w-t)=_
  rw [H]
  ring

omit [Fintype I] [DecidableEq I] in
theorem prefix_ofFn_add {A : Type*} (z : ℕ→A) (n m : ℕ) :
    List.ofFn (fun j : Fin (n+m)=>z j) =
      List.ofFn (fun j : Fin n=>z j) ++ List.ofFn (fun j : Fin m=>z (n+j)) := by
  rw [List.ofFn_add]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem endpoint_composes
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (x : Joint G) {t u : ℝ} (hu : 0≤u)
    (N : I→ℕ) (hN : ∀ i (y : ℕ→A i),t-delay x i≤elapsed (d i) y (N i))
    (pad : ∀ i,A i) (z : Addr A) :
    let x₁ := endpoint d U x t N hN pad z
    let n := fun i=>(readClock d (fun i=>t-delay x i) N hN pad z i).1.val
    ∀ (M S : I→ℕ)
      (hM : ∀ i (y : ℕ→A i),u-delay x₁ i≤elapsed (d i) y (M i))
      (hS : ∀ i (y : ℕ→A i),t+u-delay x i≤elapsed (d i) y (S i)),
      endpoint d U x₁ u M hM pad (tail n z)=endpoint d U x (t+u) S hS pad z := by
  intro x₁ n M S hM hS
  let a (i : I) := decodeWord (readClock d (fun i=>t-delay x i) N hN pad z i)
  let b (i : I) := decodeWord (readClock d (fun i=>u-delay x₁ i) M hM pad (tail n z) i)
  let c (i : I) := decodeWord (readClock d (fun i=>t+u-delay x i) S hS pad z i)
  have hWords : c=fun i=>a i++b i := by
    funext i
    let m := cutIndex (d i) (u-delay x₁ i) (M i) (hM i) (fun k=>tail n z (i,k))
    let k := cutIndex (d i) (t+u-delay x i) (S i) (hS i) (fun k=>z (i,k))
    have hni : n i=cutIndex (d i) (t-delay x i) (N i) (hN i) (fun k=>z (i,k)) := rfl
    have hthreshold : (t-delay x i)+u-elapsed (d i) (fun j=>z (i,j)) (n i)=u-delay x₁ i := by
      rw [hni,show x₁=endpoint d U x t N hN pad z from rfl,endpoint_delay_eq d U x t N hN pad z i]
      ring
    have hTotal : (t-delay x i)+u=t+u-delay x i := by ring
    have hM' : ∀ y,(t-delay x i)+u-elapsed (d i) (fun j=>z (i,j)) (n i)≤elapsed (d i) y (M i) :=
      fun y=>hthreshold.symm ▸ hM i y
    have hS' : ∀ y,(t-delay x i)+u≤elapsed (d i) y (S i) :=
      fun y=>hTotal.symm ▸ hS i y
    have hComp := cut_composes (d i) (fun j=>z (i,j)) hu (N i) (M i) (S i) (hN i) hS' hM'
    change cutIndex (d i) ((t-delay x i)+u) (S i) hS' (fun j=>z (i,j))=
       n i+cutIndex (d i) ((t-delay x i)+u-elapsed (d i) (fun j=>z (i,j)) (n i))
       (M i) hM' (fun j=>tail n z (i,j)) at hComp
    have hCongr (v w : ℝ) (hvw : v=w) (L : ℕ) (hv : ∀ y,v≤elapsed (d i) y L)
        (hw : ∀ y,w≤elapsed (d i) y L) (Z : ℕ→A i) :
        cutIndex (d i) v L hv Z=cutIndex (d i) w L hw Z := by
      subst w
      rfl
    have hk' := hCongr _ _ hTotal (S i) hS' (hS i) (fun j=>z (i,j))
    have hm' := hCongr _ _ hthreshold (M i) hM' (hM i) (fun j=>tail n z (i,j))
    rw [hk',hm'] at hComp
    have hk : k=n i+m := hComp
    have hc : c i=List.ofFn (fun j : Fin k=>z (i,j)) := decode_readClock d _ S hS pad z i
    have ha : a i=List.ofFn (fun j : Fin (n i)=>z (i,j)) := decode_readClock d _ N hN pad z i
    have hb : b i=List.ofFn (fun j : Fin m=>z (i,n i+j)) := decode_readClock d _ M hM pad (tail n z) i
    rw [hc,ha,hb,hk]
    exact prefix_ofFn_add (A:=A i) (fun j=>z (i,j)) (n i) m
  change (x*element d U t a)*element d U u b=x*element d U (t+u) c
  rw [mul_assoc,element_mul,hWords]

#print axioms endpoint_delay_eq
#print axioms endpoint_composes
end ConditionalPowers.ClockEndpointComposition
