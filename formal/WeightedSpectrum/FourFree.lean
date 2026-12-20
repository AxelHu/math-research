import WeightedSpectrum.FourBlock

/-! Repetition of a code with an arbitrary set of admissible digits.
Restricting the existing modular injection avoids a second proof
of digit recovery. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open Affine (step digitLabel numbers step_injective)

structure Code (S : System) (p : Law) (N : ℕ) where
  r : ℕ
  D : ℕ
  digits : Finset ℕ
  prob : ℝ
  den : 0 < D
  coprime : Nat.Coprime r D
  bound : ∀ x ∈ digits, x < D
  spelling : ∀ x ∈ digits, ∃ w : Word, w.length = N ∧
    S.output w = ((r : ℝ)/D, (x : ℝ)/D) ∧ weight p.prob w = prob

namespace Code
variable {S : System} {p : Law} {N : ℕ} (C : Code S p N)

def digitsAt : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (digitsAt n ×ˢ C.digits).image (step C.r C.D n)

def maps (n : ℕ) : Finset Label :=
  (C.digitsAt n).image (digitLabel C.r C.D n)

theorem all_digits (n : ℕ) : C.digitsAt n ⊆ numbers C.r C.D C.D n := by
  induction n with
  | zero => simp [digitsAt, numbers]
  | succ n ih =>
    rw [digitsAt, numbers]
    exact image_subset_image (product_subset_product ih (fun x hx => mem_range.mpr (C.bound x hx)))

theorem digits_card (n : ℕ) : (C.digitsAt n).card = C.digits.card^n := by
  induction n with
  | zero => simp [digitsAt]
  | succ n ih =>
    have hs : C.digitsAt n ×ˢ C.digits ⊆ numbers C.r C.D C.D n ×ˢ range C.D :=
      product_subset_product (C.all_digits n) (fun x hx => mem_range.mpr (C.bound x hx))
    rw [digitsAt, card_image_iff.mpr ((step_injective C.den C.coprime le_rfl).mono
      (coe_subset.mpr hs)), card_product, ih, pow_succ]

theorem maps_card (n : ℕ) : (C.maps n).card = C.digits.card^n := by
  refine (card_image_iff.mpr ?_).trans (C.digits_card n)
  intro i _ j _ he
  have hd := C.den
  have hp : (C.D : ℝ)^n ≠ 0 := by positivity
  have ht : (i : ℝ)/(C.D : ℝ)^n = (j : ℝ)/(C.D : ℝ)^n := congrArg Prod.snd he
  exact_mod_cast (div_left_inj' hp).mp ht

theorem slope {g : Label} {n : ℕ} (hg : g ∈ C.maps n) :
    g.1 = ((C.r : ℝ)/C.D)^n := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp hg
  rfl

private theorem extend {v w : Word} {n x i : ℕ}
    (hw : S.output w = digitLabel C.r C.D n x)
    (hv : S.output v = ((C.r : ℝ)/C.D, (i : ℝ)/C.D)) :
    S.output (w ++ v) = digitLabel C.r C.D (n+1) (step C.r C.D n (x,i)) := by
  rw [S.append_label hw hv]
  have h := C.den
  apply Prod.ext
  · exact (pow_succ _ _).symm
  · simp only [digitLabel, step, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, div_pow, pow_succ]
    field_simp

theorem realization {n : ℕ} {g : Label} (hg : g ∈ C.maps n) :
    ∃ w : Word, w.length = n*N ∧ S.output w = g ∧ weight p.prob w = C.prob^n := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  clear hg
  induction n generalizing x with
  | zero =>
    have he : x = 0 := by simpa [digitsAt] using hx
    exact ⟨[], by simp, by simp [he, System.output, digitLabel], by simp⟩
  | succ n ih =>
    obtain ⟨⟨u,i⟩,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hnum,hi⟩ := mem_product.mp hu
    obtain ⟨v,hv,hout,hp⟩ := C.spelling i hi
    obtain ⟨w,hw,hmap,hwgt⟩ := ih u hnum
    refine ⟨w ++ v, ?_, C.extend hmap hout, ?_⟩
    · rw [List.length_append, hw, hv, Nat.succ_mul]
    · rw [weight_append, hwgt, hp, pow_succ]

end Code
end WeightedSpectrum.Four
