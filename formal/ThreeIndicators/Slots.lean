import ThreeIndicators.Expression
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
A base-2^k comparison of many natural coefficients at once.
The leading bit of each digit is reserved for the result of comparison.
-/

namespace ThreeIndicators
open Finset

variable {w n i x y : ℕ} {f g : ℕ → ℕ}

theorem top_pos (w : ℕ) : 0 < top w := by
  simp [top,Nat.shiftLeft_eq]

theorem radix_eq (w : ℕ) : radix w = 2^(w+1) := by
  simp [radix,Nat.shiftLeft_eq]

theorem radix_double (w : ℕ) : radix w = top w + top w := by
  rw [radix_eq,top,Nat.shiftLeft_eq,pow_succ]
  ring

theorem radix_gt (w : ℕ) : 1 < radix w := by
  rw [radix_double]
  have := top_pos w
  omega

def pack (w n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * radix w ^ i

def slot (w i x : ℕ) : ℕ :=
  x / radix w ^ i % radix w

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n (fun i => f i + g i) = pack w n f + pack w n g := by
  simp [pack,add_mul,sum_add_distrib]

theorem pack_mul (w n a : ℕ) (f : ℕ → ℕ) :
    pack w n (fun i => a * f i) = a * pack w n f := by
  simp [pack,mul_assoc,mul_sum]

theorem pack_cons (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n+1) f = f 0 + radix w * pack w n (fun i => f (i+1)) := by
  rw [pack,sum_range_succ',pack,mul_sum]
  simp only [pow_zero,mul_one,pow_succ]
  rw [add_comm]
  apply congrArg (f 0 + ·)
  apply sum_congr rfl
  intro i _
  ring

theorem slot_succ (w i x : ℕ) :
    slot w (i+1) x = slot w i (x / radix w) := by
  rw [slot,slot,Nat.div_div_eq_div_mul,pow_succ']

theorem slot_pack (h : ∀ i < n, f i < radix w) (hi : i < n) :
    slot w i (pack w n f) = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_cons]
    cases i with
    | zero =>
      rw [slot,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ i =>
      have h₀ : 0 < radix w := lt_trans zero_lt_one (radix_gt w)
      rw [slot_succ,Nat.add_mul_div_left _ _ h₀,Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      exact ih (fun j hj => h (j+1) (by omega)) (by omega)

theorem pack_bound (h : ∀ i < n, f i < radix w) :
    pack w n f < radix w ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih (f := fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    have hc := Nat.mul_le_mul_left (radix w) (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hc
    rw [pack_cons,pow_succ']
    have := h 0 (by omega)
    omega

theorem pack_slots (h : x < radix w ^ n) :
    pack w n (fun i => slot w i x) = x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [pack,show x = 0 by omega]
  | succ n ih =>
    have h₀ : 0 < radix w := lt_trans zero_lt_one (radix_gt w)
    have hx : x / radix w < radix w ^ n := by
      rw [Nat.div_lt_iff_lt_mul h₀]
      rwa [← pow_succ]
    rw [pack_cons]
    simp only [slot_succ]
    rw [ih hx]
    simp [slot,Nat.mod_add_div]

theorem slot_and (w i x y : ℕ) :
    slot w i (x &&& y) = slot w i x &&& slot w i y := by
  simp only [slot,radix_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem pack_trim (hf : ∀ i < n, f i < radix w) (hg : ∀ i < n, g i < radix w) :
    pack w n (fun i => trim (f i) (g i)) = trim (pack w n f) (pack w n g) := by
  let u := pack w n f &&& pack w n g
  have hu : u < radix w ^ n := lt_of_le_of_lt Nat.and_le_left (pack_bound hf)
  have hslots : pack w n (fun i => f i &&& g i) = u := by
    refine Eq.trans ?_ (pack_slots hu)
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp only [u,slot_and,slot_pack hf hi',slot_pack hg hi']
  have he : pack w n (fun i => trim (f i) (g i)) + u = pack w n f := by
    rw [← hslots,← pack_add]
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [trim,Nat.sub_add_cancel Nat.and_le_left]
  change _ = pack w n f - u
  omega

theorem pack_markers (w n : ℕ) : pack w n (fun _ => top w) = markers w n := by
  have hb := radix_gt w
  have h := geom_sum_mul_of_one_le hb.le n
  have h₀ : 0 < radix w - 1 := Nat.sub_pos_of_lt hb
  have hs : (1 <<< ((w+1)*n) : ℕ) = radix w ^ n := by
    rw [Nat.shiftLeft_eq,radix_eq,pow_mul,one_mul]
  rw [markers,hs,← h,Nat.mul_div_cancel _ h₀]
  simp [pack,mul_sum]

theorem validSlots_sound (hf : ∀ i < n, f i < top w) (hg : ∀ i < n, g i < top w)
    (hv : validSlots w n (pack w n f) (pack w n g) = true) (hi : i < n) :
    g i ≤ f i := by
  let r := fun j => top w + f j - g j
  have hr : ∀ j < n, r j < radix w := by
    intro j hj
    dsimp [r]
    rw [radix_double]
    have := hf j hj
    omega
  have he : pack w n r + pack w n g = markers w n + pack w n f := by
    rw [← pack_markers,← pack_add,← pack_add]
    apply sum_congr rfl
    intro j hj
    have := hg j (mem_range.mp hj)
    dsimp only
    rw [show r j + g j = top w + f j by dsimp [r]; omega]
  have hv' : (pack w n r &&& markers w n) = markers w n := by
    have hz := Nat.sub_eq_of_eq_add he.symm
    simpa only [validSlots,hz,beq_iff_eq] using hv
  have hb := congrArg (slot w i) hv'
  have ht : ∀ _ : ℕ, top w < radix w := by
    intro _
    rw [radix_double]
    exact lt_add_of_pos_right _ (top_pos w)
  rw [slot_and,slot_pack hr hi,← pack_markers,slot_pack (fun j _ => ht j) hi] at hb
  have hle : top w ≤ r i := hb ▸ Nat.and_le_left
  dsimp [r] at hle
  have := top_pos w
  omega

end ThreeIndicators
