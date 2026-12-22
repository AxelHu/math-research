import CutOverlaps.GroupGainCut

/-! Prepending an independent stationary block adds one deterministic
cut. There is no conditional independence hypothesis on the original
path measure. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.GroupGain
open Angles

def front (m : ℕ) (pos : ℕ → ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => m + pos k

def fits (pos : ℕ → ℕ) (k n : ℕ) := Monotone pos ∧ ∀ i < k, pos i ≤ n

theorem fits.front {pos : ℕ → ℕ} {k n : ℕ} (h : fits pos k n) (m : ℕ) :
    fits (GroupGain.front m pos) (k+1) (m+n) := by
  constructor
  · rintro (_|i) (_|j) le
    · exact le_rfl
    · exact Nat.le_add_right _ _
    · omega
    · exact Nat.add_le_add_left (h.1 (by omega)) _
  · rintro (_|i) lt
    · exact Nat.le_add_right _ _
    · exact Nat.add_le_add_left (h.2 i (by omega)) _

variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] (p : Process U)

theorem front_weight {pos : ℕ → ℕ} {k n : ℕ} (h : fits pos k n)
    (m d : ℕ) (z : Path U) :
    pieces p (m+n) (front m pos) (k+1) {block d (m+n) z} =
      marginal p m {block d m z} * pieces p n pos k {block (d+m) n z} := by
  induction k generalizing n with
  | zero =>
    rw [last_weight p _ _ _ _ (show front m pos 0 ≤ m+n from Nat.le_add_right _ _),
      front,Nat.add_sub_cancel_left,pieces,pieces]
  | succ k ih =>
    have le := h.2 k (Nat.lt_succ_self k)
    have earlier : fits pos k (pos k) := ⟨h.1,fun i hi => h.1 hi.le⟩
    rw [last_weight p _ _ _ _ (show front m pos (k+1) ≤ m+n from Nat.add_le_add_left le _),
      last_weight p pos k _ n le,front,ih earlier,show m+n-(m+pos k) = n-pos k by omega,
      ←Nat.add_assoc d,mul_assoc]

theorem front_append [Nonempty U] {pos : ℕ → ℕ} {k n m : ℕ} (h : fits pos k n)
    (u : Word U m) (v : Word U n) :
    pieces p (m+n) (front m pos) (k+1) {Fin.append u v} =
      marginal p m {u} * pieces p n pos k {v} := by
  let z := MobiusOverlaps.Cuts.extend (Fin.append u v)
  have both : block 0 (m+n) z = Fin.append u v := read_extend _
  have first : block 0 m z = u := by
    funext i
    exact (congrFun both (Fin.castAdd n i)).trans (Fin.append_left _ _ i)
  have second : block m n z = v := by
    funext i
    simpa [block] using (congrFun both (Fin.natAdd m i)).trans (Fin.append_right _ _ i)
  simpa only [both,first,zero_add,second] using front_weight p h m 0 z

end CutOverlaps.GroupGain
