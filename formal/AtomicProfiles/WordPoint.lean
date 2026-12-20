import AtomicProfiles.Rotate
import SpectralThresholds.Circle

/-! The periodic word as a real number and as a point on the circle. -/

noncomputable section
namespace AtomicProfiles
open Finset SpectralThresholds MeasureTheory

def wordNumber (b n : ℕ) (s : Finset ℕ) :=
  (numeral b s:ℝ) / ((b^n-1:ℕ):ℝ)

def wordPoint (b n : ℕ) (s : Finset ℕ) : Torus :=
  (wordNumber b n s : Torus)

variable {b n k : ℕ} {s : Finset ℕ}

lemma denominator_pos (hb : 2 ≤ b) (hn : 0 < n) :
    0 < ((b^n-1:ℕ):ℝ) := by
  exact_mod_cast Nat.sub_pos_of_lt (one_lt_pow₀ hb hn.ne')

lemma wordNumber_range (hb : 2 ≤ b) (hk : k < n)
    (hs : s ∈ (range n).powersetCard k) :
    wordNumber b n s ∈ Set.Ico (0:ℝ) (0+1) := by
  rw [zero_add, wordNumber]
  exact ⟨by positivity, (div_lt_one (denominator_pos hb (by omega))).mpr
    (by exact_mod_cast numeral_lt_period hb hs hk)⟩

lemma wordPoint_injective (hb : 2 ≤ b) (hk : k < n) :
    Set.InjOn (wordPoint b n) ((range n).powersetCard k : Set (Finset ℕ)) := by
  intro s hs t ht he
  have hx := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (wordNumber_range hb hk hs) (wordNumber_range hb hk ht)).mp he
  unfold wordNumber at hx
  have hd := denominator_pos hb (show 0 < n by omega)
  have h' := (div_left_inj' hd.ne').mp hx
  apply numeral_injective hb (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1
  exact_mod_cast h'

lemma wordNumber_shift (hb : 2 ≤ b) (hn : 0 < n) (hs : s ⊆ range n) :
    b * wordNumber b n s = wordNumber b n (rotate n s) + carry n s := by
  have he : (b:ℝ) * numeral b s =
      (numeral b (rotate n s):ℝ) + carry n s * ((b^n-1:ℕ):ℝ) := by
    exact_mod_cast shift_numeral hb hs
  rw [wordNumber, wordNumber, ← mul_div_assoc, he, add_div,
    mul_div_cancel_right₀ _ (denominator_pos hb hn).ne']

lemma nat_torus_zero (n : ℕ) : ((n:ℝ):Torus) = 0 := by
  rw [← mul_one (n:ℝ), ← nsmul_eq_mul, AddCircle.coe_nsmul,
    AddCircle.coe_period, smul_zero]

lemma wordPoint_shift (hb : 2 ≤ b) (hn : 0 < n) (hs : s ⊆ range n) :
    times b (wordPoint b n s) = wordPoint b n (rotate n s) := by
  rw [times, wordPoint, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    wordNumber_shift hb hn hs, AddCircle.coe_add, nat_torus_zero, add_zero]
  rfl

lemma wordPoint_periodic (hb : 2 ≤ b) (hn : 0 < n) (s : Finset ℕ) :
    Function.IsPeriodicPt (times b) n (wordPoint b n s) := by
  have he : (b:ℝ)^n * wordNumber b n s = (numeral b s:ℝ) + wordNumber b n s := by
    have he₀ : (b:ℝ)^n = ((b^n-1:ℕ):ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (one_le_pow₀ (by omega : 1 ≤ b))).symm
    rw [he₀, add_mul, one_mul, wordNumber, mul_div_cancel₀ _ (denominator_pos hb hn).ne']
  change (times b)^[n] (wordPoint b n s) = _
  rw [iter_times, wordPoint, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow,
    he, AddCircle.coe_add, nat_torus_zero, zero_add]

end AtomicProfiles
