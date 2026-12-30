module
public import CommutingLifts.GraphicCutsDirected

/-!
# Explicit compression and decompression of all integral anchored heights
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [Nonempty V]

def floorAt (d : Bounds (Option V)) (x : V → ℤ) : ℤ :=
  univ.sup' univ_nonempty (fun i => x i - d none (some i))

theorem floor_le (d : Bounds (Option V)) (x : V → ℤ) {z : ℤ} :
    floorAt d x ≤ z ↔ ∀ i, x i - d none (some i) ≤ z := by
  simp [floorAt, sup'_le_iff]

theorem floor_at (d : Bounds (Option V)) (x : V → ℤ) (i : V) :
    x i - d none (some i) ≤ floorAt d x := (floor_le d x).mp le_rfl i

def tailValues (x : Option V → ℤ) : V → ℤ := fun i => x (some i)

def indexAt (d : Bounds (Option V)) (x : Option V → ℤ) : ℕ :=
  (x none - floorAt d (tailValues x)).toNat

def raiseAt (d : Bounds (Option V)) (k : ℕ) (x : V → ℤ) : Option V → ℤ
  | none => floorAt d x + k
  | some i => x i

variable {d : Bounds (Option V)} {x : Option V → ℤ} {y : V → ℤ} {k : ℕ}

theorem index_eq (h : feasible d x) :
    floorAt d (tailValues x) + indexAt d x = x none := by
  have hf : floorAt d (tailValues x) ≤ x none := by
    apply (floor_le d _).mpr
    intro i
    have := h none (some i)
    unfold tailValues
    omega
  unfold indexAt
  omega

theorem encode_step (hd : Tight d) (h : feasible d x) :
    legal (width d) (indexAt d x) ∧ feasible (fold d (indexAt d x)) (tailValues x) := by
  have he := index_eq h
  have ok (i : V) := h (some i) none
  constructor
  · intro i
    have hl := floor_at d (tailValues x) i
    have hh := ok i
    have := hd.width_eq none (some i)
    simp only [tailValues] at *
    omega
  · refine (fold_iff (tailValues x)).mpr ⟨fun i j => h _ _, floorAt d (tailValues x), ?_⟩
    intro i
    have := ok i
    have := floor_at d (tailValues x) i
    simp only [tailValues] at *
    omega

theorem decode_step (hd : Tight d) (h : feasible (fold d k) y) :
    feasible d (raiseAt d k y) := by
  obtain ⟨ho,b,hb⟩ := (fold_iff y).mp h
  have h' : floorAt d y ≤ b := by
    apply (floor_le d _).mpr
    intro i
    have := (hb i).1
    omega
  rintro (_|i) (_|j)
  · simp [hd.diag]
  · have := floor_at d y j
    simp only [raiseAt]
    omega
  · have := (hb i).2
    simp only [raiseAt]
    omega
  · exact ho i j

theorem unpack (h : feasible d x) :
    raiseAt d (indexAt d x) (tailValues x) = x := by
  funext i
  cases i
  · exact index_eq h
  · rfl

theorem repack (d : Bounds (Option V)) (k : ℕ) (y : V → ℤ) :
    indexAt d (raiseAt d k y) = k := by
  have ht : tailValues (raiseAt d k y) = y := rfl
  rw [indexAt, ht, raiseAt]
  omega

end GraphicCuts

end
end CommutingLifts
