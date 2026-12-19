import ConditionalPowers.OrdinaryStop
import Mathlib.Tactic
noncomputable section
namespace ConditionalPowers.TransferStops
open MeasureTheory Set OrdinaryStop
variable {I : Type*} {A : I → Type*}
abbrev Addr (A : I→Type*) := ∀ i, ℕ→A i
abbrev Words (A : I→Type*) (N : I→ℕ) := ∀ i, Word (A i) (N i)

def read (d : ∀ i,A i→ℝ) (t : I→ℝ) (N : I→ℕ)
    (hN : ∀ i x,t i ≤ elapsed (d i) x (N i)) (pad : ∀ i,A i) (x : Addr A) : Words A N :=
  fun i => stoppedWord (d i) (t i) (N i) (hN i) (pad i) (x i)

theorem measurable_read [∀ i,MeasurableSpace (A i)] [∀ i,Fintype (A i)]
    [∀ i,MeasurableSingletonClass (A i)]
    (d : ∀ i,A i→ℝ) (t : I→ℝ) (N : I→ℕ)
    (hN : ∀ i x,t i ≤ elapsed (d i) x (N i)) (pad : ∀ i,A i) : Measurable (read d t N hN pad) :=
  measurable_pi_lambda _ fun i => (stop_measurable (d i) _ _ _ _).comp (measurable_pi_apply i)

def complete (N : I→ℕ) (pad : ∀ i,A i) (w : Words A N) : Addr A :=
  fun i n => if hn : n<N i then (w i).2 ⟨n,hn⟩ else pad i

/-- Read the old stop from the new finite stopped words. This is a total map even
on unrealized pad strings; it is independent of all unread address letters. -/
theorem factors (d : ∀ i,A i→ℝ) (s t : I→ℝ) (hst : ∀ i,s i≤t i) (N K : I→ℕ)
    (hN : ∀ i x,s i ≤ elapsed (d i) x (N i)) (hK : ∀ i x,t i ≤ elapsed (d i) x (K i))
    (pad : ∀ i,A i) :
    ∃ p : Words A K → Words A N, ∀ x : Addr A,
      p (read d t K hK pad x) = read d s N hN pad x := by
  refine ⟨fun w => read d s N hN pad (complete K pad w),?_⟩
  intro x
  funext i
  let z := complete K pad (read d t K hK pad x) i
  have hm : cutIndex (d i) (s i) (N i) (hN i) (x i) ≤ cutIndex (d i) (t i) (K i) (hK i) (x i) :=
    Nat.find_min' _ ((hst i).trans (cutIndex_hits (d i) (t i) (K i) (hK i) (x i)))
  have h := congrArg (z ∈ ·) (stop_fiber (d i) (s i) (N i) (hN i) (pad i) (x i))
  apply (Iff.of_eq h).mpr
  intro k
  have hk := k.isLt.trans_le hm
  have hk' := hk.trans_le (cutIndex_le (d i) (t i) (K i) (hK i) (x i))
  simp only [z,complete,read,stoppedWord,dif_pos hk',if_pos hk]

/-- The dyadic cutoff in Lemma 5.1. For each admissible relative-scale choice
above it, the clock stop actually refines level n. The low-pass growth
bound pays only one constant dyadic step for rounding. -/
theorem cutoff {ε u : ℝ} (hε : 0 < ε) (_hu : 0 ≤ u) (hu' : u ≤ ε/(2+2*ε))
    (n j : ℕ) (hj : ⌈(1+ε)*n/Real.log 2⌉₊ ≤ j) :
    (n:ℝ) ≤ (1-u)*((j:ℝ)*Real.log 2) := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h1 := (Nat.le_ceil ((1+ε)*n/Real.log 2)).trans (show (⌈(1+ε)*n/Real.log 2⌉₊:ℝ) ≤ j by exact_mod_cast hj)
  have h2 := (div_le_iff₀ hlog).mp h1
  have h3 := (le_div_iff₀ (by linarith : 0<2+2*ε)).mp hu'
  have h4 : 0 ≤ 1-u := by
    by_contra! hn
    nlinarith [mul_pos (show 0<u-1 by linarith) hε]
  have h5 : (1:ℝ) ≤ (1-u)*(1+ε) := by nlinarith
  calc
    _ ≤ ((1-u)*(1+ε))*(n:ℝ) := by simpa using mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg n)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 h4

end ConditionalPowers.TransferStops
