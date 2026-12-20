import AnalyticOverlaps.FieldConstant
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interpreting the comparisons as equal-length positive words

The zoomed map agrees on Ω with an explicit list of original
generators. No formula for the linear generator outside Ω is needed.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω : Set ℂ} {a : ℝ} {i : ι} {p k m : ℕ}
variable {v : Bool → List ι}

lemma word_append (φ : ι → ℂ → ℂ) (u v : List ι) :
    word φ (u ++ v) = word φ v ∘ word φ u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.cons_append, word, word, ih]
    rfl

def binaryList (v : Bool → List ι) : (m : ℕ) → (Fin m → Bool) → List ι
  | 0, _ => []
  | m + 1, w => binaryList v m (fun j => w j.succ) ++ v (w 0)

def zoomList (v : Bool → List ι) (i : ι) (k m : ℕ) (w : Fin m → Bool) : List ι :=
  List.replicate (k * m) i ++ binaryList v m w

lemma binaryList_length (hv : ∀ b, (v b).length = p) (w : Fin m → Bool) :
    (binaryList v m w).length = p * m := by
  induction m with
  | zero => simp [binaryList]
  | succ m ih => rw [binaryList, List.length_append, ih, hv, Nat.mul_succ]

lemma zoomList_length (hv : ∀ b, (v b).length = p) (w : Fin m → Bool) :
    (zoomList v i k m w).length = (k + p) * m := by
  rw [zoomList, List.length_append, List.length_replicate, binaryList_length hv, Nat.add_mul]

lemma word_binaryList (φ : ι → ℂ → ℂ) (w : Fin m → Bool) :
    word φ (binaryList v m w) = binary (word φ ∘ v) m w := by
  induction m with
  | zero => rfl
  | succ m ih => rw [binaryList, word_append, ih, binary]; rfl

lemma word_linear (hφ : Branch Ω (φ i)) (hi : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (l : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    word φ (List.replicate l i) z = (a : ℂ) ^ l * z := by
  induction l generalizing z with
  | zero => simp [word]
  | succ l ih =>
    rw [List.replicate_succ, word, Function.comp_apply, ih (hφ.maps hz), hi _ hz,
      pow_succ, mul_assoc]

lemma word_zoomList (hφ : Branch Ω (φ i)) (hi : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (w : Fin m → Bool) :
    EqOn (word φ (zoomList v i k m w)) (zoomWord (word φ ∘ v) (a ^ k) m w) Ω := by
  intro z hz
  rw [zoomList, word_append, Function.comp_apply, word_linear hφ hi _ hz,
    word_binaryList, zoomWord, shrink, Complex.ofReal_pow, pow_mul]

end AnalyticOverlaps.Field
