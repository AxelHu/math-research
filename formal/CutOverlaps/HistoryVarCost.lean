import CutOverlaps.HistoryVarTypical
import CutOverlaps.PlaceSelectPulseCharge

/-! The mean contraction cost of a window under a stationary law
is exactly its length times the one-letter Lyapunov exponent. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open Dictionary
variable {p : Law A} {r : Schedule A} {x : Index} {k : ℕ} {ε t : ℝ}

open Guard

def fee (q : Frame A) (w : List A) := CutOverlaps.bits ‖lin q w‖

omit [MeasurableSingletonClass A] [MeasurableSpace A] [Fintype A] [Nonempty A] in
theorem fee_add (q : Frame A) (w z : List A) :
    fee q (w ++ z) = fee q w + fee q z := by
  rw [fee,fee,fee,lin_append,norm_mul,bits,bits,bits,Real.log_mul
    (Guard.norm_pos _ _).ne' (Guard.norm_pos _ _).ne']
  ring

omit [MeasurableSingletonClass A] [MeasurableSpace A] [Fintype A] [Nonempty A] in
theorem fee_nn (q : Frame A) (w : List A) : 0 ≤ fee q w :=
  bits_nonneg (norm_nonneg _) (Guard.norm_le _ _)

omit [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem fee_count (q : Frame A) : ∃ C : ℝ, ∀ w : List A, fee q w ≤ C * w.length := by
  let c := fun i => CutOverlaps.bits ‖q.a i‖
  obtain ⟨i,_,high⟩ := Finset.univ.exists_max_image c Finset.univ_nonempty
  refine ⟨c i,fun w => ?_⟩
  induction w with
  | nil => simp [fee,lin_nil,bits]
  | cons j w ih =>
    rw [←List.singleton_append,fee_add,List.length_append,List.length_singleton,Nat.cast_add,
      Nat.cast_one,mul_add,mul_one]
    refine add_le_add ?_ ih
    simpa only [fee,lin_cons,lin_nil,mul_one,c] using high j (Finset.mem_univ _)

omit [Nonempty A] in
theorem window_mean (p : Law A) (real : q.real) (n : ℕ) :
    (∫ w, fee q (List.ofFn w) ∂p.window n) = p.chi q.factor * n := by
  let f := fun i => bits |q.factor i|
  have one (j : Fin n) : (∫ w, f (w j) ∂p.window n) = p.chi q.factor := by
    let e := fun w : Path A => w 0
    have mp : MeasurePreserving e p.μ (p.μ.map e) := ⟨measurable_pi_apply _,rfl⟩
    rw [←Kernel.transfer (p.window_map n) (fun w => f (w j))]
    have link (w : Path A) : block 0 n w j = e (MobiusOverlaps.Cuts.shift j.val w) := by
      simp [e,block,MobiusOverlaps.Cuts.shift]
    simp_rw [link]
    exact (Kernel.transfer (mp.comp (p.moves j.val)) f).trans (Kernel.transfer mp f).symm
  have eq (w : Word A n) : fee q (List.ofFn w) = ∑ i, f (w i) := by
    unfold f
    rw [Pulse.charges real,fee,bits,neg_div]
    rfl
  simp_rw [eq]
  rw [integral_finset_sum _ fun _ _ => Integrable.of_finite]
  simp [one,mul_comm]

end CutOverlaps.History.Sets.Variation
