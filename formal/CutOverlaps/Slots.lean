import CutOverlaps.FiniteEnergy
import MobiusOverlaps.ConditionalPositive

/-!
# The two-sided sequence and its unobserved slots

We observe both sides of a center in a block of odd length.
All symbols off the sampling progression are visible before the
first reveal. The visible local windows increase to the full exterior.
-/

noncomputable section
open MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Slots

def stride (n : ℕ) : ℤ := 2*n+1

def positions (n : ℕ) : Finset ℤ := (Finset.Icc (-(n:ℤ)) n).erase 0

lemma position {j : ℤ} {n : ℕ} :
    j ∈ positions n ↔ j ≠ 0 ∧ -(n:ℤ) ≤ j ∧ j ≤ n := by
  simp [positions]

def kept (n : ℕ) (j : ℤ) := ∀ i : ℕ, j ≠ i * stride n

lemma kept_shift {n : ℕ} {j : ℤ} (h : kept n j) :
    kept n (j-stride n) := by
  intro i eq
  apply h (i+1)
  push_cast
  linarith

lemma kept_prev (n : ℕ) : kept n (-stride n) := by
  intro i eq
  have hp : 0 < stride n := by unfold stride; omega
  linarith [mul_nonneg (Int.natCast_nonneg i) hp.le]

lemma kept_neighbor {n : ℕ} {j : ℤ} (hj : j ∈ positions n) (i : ℕ) :
    kept n (j+i*stride n) := by
  intro k eq
  obtain ⟨nz,left,right⟩ := position.mp hj
  have hp : 0 < stride n := by unfold stride; omega
  have big : (n:ℤ) < stride n := by unfold stride; omega
  rcases lt_trichotomy i k with h|h|h
  · have s : (i:ℤ)+1 ≤ k := by omega
    nlinarith [mul_le_mul_of_nonneg_right s hp.le]
  · subst i
    exact nz (by linarith)
  · have s : (k:ℤ)+1 ≤ i := by omega
    nlinarith [mul_le_mul_of_nonneg_right s hp.le]

variable {A : Type*}

def neighbors (n : ℕ) (x : Path A) (j : ↥(positions n)) := x j.val

abbrev site (A : Type*) (j : ℤ) := cells (fun x : Path A => x j)

abbrev history (A : Type*) (n : ℕ) : MeasurableSpace (Path A) :=
  ⨆ j : ℤ, ⨆ _ : kept n j, site A j

lemma included {n : ℕ} {j : ℤ} (h : kept n j) :
    site A j ≤ history A n :=
  le_iSup_of_le j (le_iSup_of_le h le_rfl)

lemma translated {j b : ℤ} {m : MeasurableSpace (Path A)} (h : site A (j-b) ≤ m) :
    site A j ≤ MeasurableSpace.comap (shift b) m := by
  refine le_trans ?_ (MeasurableSpace.comap_mono h)
  unfold site cells
  rw [MeasurableSpace.comap_comp]
  simp [Function.comp_def,shift]

lemma later (n : ℕ) :
    history A n ≤ MeasurableSpace.comap (shift (stride n)) (history A n) := by
  refine iSup_le fun j => iSup_le fun h => ?_
  exact translated (included (kept_shift h))

lemma site_in {j : ℤ} {n : ℕ} (hj : j ∈ positions n) :
    site A j ≤ cells (neighbors (A := A) n) := by
  intro s hs
  obtain ⟨B,_,rfl⟩ := hs
  exact ⟨{v | v ⟨j,hj⟩ ∈ B},MeasurableSpace.measurableSet_top,rfl⟩

lemma coordinates {ι : Type*} {m : MeasurableSpace (Path A)}
    [Fintype A] [Finite ι] {f : ι → ℤ} (hf : ∀ i, site A (f i) ≤ m) :
    cells (fun x : Path A => fun i => x (f i)) ≤ m := by
  classical
  letI := Fintype.ofFinite ι
  apply cells_le
  intro y
  simp only [funext_iff,Set.setOf_forall]
  refine MeasurableSet.iInter ?_
  intro i
  exact hf i _ ⟨{y i},MeasurableSpace.measurableSet_top,rfl⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

lemma site_exterior {j : ℤ} (h : j ≠ 0) :
    site A j ≤ exteriorSigma A 0 1 := by
  let i : {k : ℤ // k < 0 ∨ 0+(1:ℕ) ≤ k} := ⟨j,by omega⟩
  apply cells_le
  intro a
  exact ⟨{z | z i = a}, (show Measurable (fun z : Exterior A 0 1 => z i) from
    measurable_pi_apply i) (measurableSet_singleton a),rfl⟩

lemma history_sub (n : ℕ) : history A n ≤ exteriorSigma A 0 1 := by
  refine iSup_le fun j => iSup_le fun h => site_exterior ?_
  simpa only [Nat.cast_zero,zero_mul] using h 0

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma increasing : Monotone (fun n => cells (neighbors (A := A) n)) := by
  intro i j ij
  refine coordinates (f := fun k : ↥(positions i) => k.val) fun k => site_in ?_
  have hk := position.mp k.property
  have ineq : (i:ℤ) ≤ j := by exact_mod_cast ij
  exact position.mpr ⟨hk.1,(neg_le_neg ineq).trans hk.2.1,hk.2.2.trans ineq⟩

lemma exhausted : (⨆ n, cells (neighbors (A := A) n)) = exteriorSigma A 0 1 := by
  refine le_antisymm (iSup_le fun n =>
    coordinates (f := fun j : ↥(positions n) => j.val)
      fun j => site_exterior (position.mp j.property).1) ?_
  let M := ⨆ n, cells (neighbors (A := A) n)
  suffices hx : Measurable[M] (outside (A := A) 0 1) from hx.comap_le
  refine measurable_pi_lambda _ ?_
  intro j
  have in_pos : j.val ∈ positions j.val.natAbs := by
    have hj := j.property
    rw [position]
    omega
  have led : site A j.val ≤ M := le_iSup_of_le j.val.natAbs (site_in in_pos)
  exact Measurable.of_comap_le ((MeasurableSpace.comap_mono le_top).trans led)

lemma progression (n : ℕ) :
    View (history A n) (exteriorSigma A 0 1) inferInstance (shift (stride n))
      (fun x => x 0) (neighbors n) := by
  refine ⟨history_sub n,exterior_le _ _,later n,?_,?_⟩
  · intro a
    have hp : kept n (0-stride n) := by rw [zero_sub]; exact kept_prev _
    exact translated (A := A) (included hp) _ ⟨{a},MeasurableSpace.measurableSet_top,rfl⟩
  · intro i v
    rw [shift_iterate]
    have h := coordinates (A := A) (f := fun j : ↥(positions n) => j.val + i*stride n)
      (fun j => included (kept_neighbor j.property i))
    exact h _ ⟨{v},MeasurableSpace.measurableSet_top,rfl⟩

end CutOverlaps.Slots
