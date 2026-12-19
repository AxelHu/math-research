import ConditionalPowers.BernoulliPrepend
import ConditionalPowers.ClockComposition
import ConditionalPowers.PhysicalSimilarityCriterion
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
namespace ConditionalPowers.UniformFreshHorizon
open TransferStops BernoulliPrepend OrdinaryStop ClockComposition
variable {I : Type*} {A : I→Type*}
def raw (H : ℕ) (x : Addr A) : ∀ i,Fin H→A i := fun i j=>x i j
def fill (H : ℕ) (pad : ∀ i,A i) (v : ∀ i,Fin H→A i) : Addr A :=
  fun i n=>if h:n<H then v i ⟨n,h⟩ else pad i

theorem measurable_raw [∀ i,MeasurableSpace (A i)] (H : ℕ) : Measurable (raw (A:=A) H) :=
  measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun j=>
    (measurable_pi_apply j.val).comp (measurable_pi_apply i)

/-- A fixed time increment requires at most ceil(l/b) fresh letters per
arm, independently of the incoming overshoot, past length and horizon.
Consequently a new full stopping word, after a past is fixed, is read
from a single uniform finite raw fresh window. -/
theorem factor (d : ∀ i,A i→ℝ) {b : ℝ} (hb : 0<b) (hd : ∀ i a,b≤d i a) (s t : I→ℝ) (l : ℝ)
    (ht : ∀ i,t i≤s i+l) (N K : I→ℕ) (hs : ∀ i x,s i≤elapsed (d i) x (N i))
    (ht' : ∀ i x,t i≤elapsed (d i) x (K i)) (pad : ∀ i,A i) (z : Addr A) :
    let W := read d s N hs pad
    let k := fun i=>(W z i).1.val
    let H := ⌈l/b⌉₊
    ∃ f : (∀ i,Fin H→A i)→Words A K,
      ∀ x:Addr A,read d t K ht' pad (prepend k z x)=f (raw H x) := by
  classical
  intro W k H
  let F := fun v=>read d t K ht' pad (prepend k z (fill H pad v))
  refine ⟨F,?_⟩
  intro x
  let y := fill H pad (raw H x)
  let v := prepend k z x
  let w := prepend k z y
  funext i
  change stoppedWord (d i) (t i) (K i) (ht' i) (pad i) (v i)=stoppedWord (d i) (t i) (K i) (ht' i) (pad i) (w i)
  apply Eq.symm
  have hlen : cutIndex (d i) (t i) (K i) (ht' i) (v i)≤k i+H := by
    apply Nat.find_min' (show ∃ n,t i≤elapsed (d i) (v i) n from ⟨K i,ht' i _⟩)
    rw [elapsed_add]
    have hp : elapsed (d i) (v i) (k i)=elapsed (d i) (z i) (k i) :=
      elapsed_eq_prefix _ _ _ _ fun j hj=>by simp [v,prepend,if_pos hj]
    rw [hp]
    have ha : s i≤elapsed (d i) (z i) (k i) := cutIndex_hits (d i) (s i) (N i) (hs i) (z i)
    have hc : l≤elapsed (d i) (drop (v i) (k i)) H := PhysicalSimilarityCriterion.horizon hb d hd l i _
    linarith only [ht i,ha,hc]
  have hh := congrArg ((w i)∈·) (stop_fiber (d i) (t i) (K i) (ht' i) (pad i) (v i))
  apply (Iff.of_eq hh).mpr
  intro j
  have hj := j.isLt.trans_le hlen
  change (if ↑j<k i then z i j else y i (↑j-k i))=(if ↑j<k i then z i j else x i (↑j-k i))
  by_cases a : ↑j<k i
  · simp [a]
  · have hr : ↑j-k i<H := by omega
    simp [a,y,fill,raw,hr]
#print axioms factor
end ConditionalPowers.UniformFreshHorizon
