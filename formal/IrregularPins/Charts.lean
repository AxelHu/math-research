import IrregularPins.Alphabet

/-! The angular label is joint. Projection to the direction uses the same stability event. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω F I X J B : Type*} [Fintype Ω] [Fintype I] [Fintype J] [Fintype B]

theorem projected_letters (Q : Law Ω) (u : Ω → X) (Y : Ω → I) (Z : Ω → J)
    (T : Ω → Prop) (x : Ω) (proj : J → I) (he : ∀ x, proj (Z x) = Y x) :
    letters Q u Y T x ≤ letters Q u Z T x := by
  have h : selected Q u Y T x ⊆ (selected Q u Z T x).image proj := by
    intro i hi
    obtain ⟨y,⟨hy,ht,hp⟩,h₁⟩ := mem_reached.mp hi
    exact mem_image.mpr ⟨Z y,selected_mem Q hy ht hp,(he y).trans h₁⟩
  apply log_le_log (size_pos _)
  exact max_le_max le_rfl (by exact_mod_cast (card_le_card h).trans card_image_le)

def weight (p : ℝ) := p/(p+2)
def full (p l C : ℝ) := (p+2)*l+C

theorem weight_pos {p : ℝ} (hp : 0 ≤ p) : 0 ≤ weight p :=
  div_nonneg hp (by linarith)

theorem weight_lt {p : ℝ} (hp : 0 ≤ p) : weight p < 1 := by
  rw [weight,div_lt_iff₀ (show 0 < p+2 by linarith)]
  linarith

theorem weight_eq {p : ℝ} (hp : 0 ≤ p) : weight p * (p+2) = p :=
  div_mul_cancel₀ _ (by linarith)

theorem weight_full {p C : ℝ} (l : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ C) :
    weight p * full p l C ≤ p*l+C := by
  rw [full,mul_add,←mul_assoc,weight_eq hp]
  exact add_le_add le_rfl (mul_le_of_le_one_left hc (weight_lt hp).le)

/-- The only persistent-rank data are bounds on the two actual sets of
selected children. No entropy or conditional expectation appears here. -/
structure Chart (Q : Law Ω) (f : Ω → F) (g : Ω → I) (u : Ω → X)
    (Y : Ω → B) (Z : Ω → J) (S T bad : Ω → Prop) (p l C : ℝ) : Prop where
  space : branching f g (full p l C)
  direction : branching u Y (p*l+C)
  joint : branching u Z (full p l C)
  project : ∃ proj : J → B, ∀ x, proj (Z x) = Y x
  ranks : ∀ x, 0 < Q.w x → ¬bad x → ∃ r : ℝ, 0 ≤ r ∧
    ((selected Q f g S x).card:ℝ) ≤ exp (r*l+C) ∧
    (0 < r → ((selected Q u Z T x).card:ℝ) ≤ exp ((p-r)*l+C)) ∧ r ≤ p

variable {Q : Law Ω} {f : Ω → F} {g : Ω → I} {u : Ω → X}
    {Y : Ω → B} {Z : Ω → J} {S T bad : Ω → Prop} {p l C : ℝ}

theorem Chart.logs (D : Chart Q f g u Y Z S T bad p l C)
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hc : 0 ≤ C) (x) (hx : 0 < Q.w x) (hb : ¬bad x) :
    letters Q f g S x + weight p * letters Q u Z T x ≤ p*l+2*C ∧
    letters Q f g S x + letters Q u Y T x ≤ p*l+2*C := by
  obtain ⟨r,hr,hf,hu,hr'⟩ := D.ranks x hx hb
  have hs : letters Q f g S x ≤ r*l+C :=
    (log_le_log (size_pos _) (size_small (one_le_exp_iff.mpr (by positivity)) hf)).trans_eq
      (log_exp _)
  rcases hr.eq_or_lt with hz|hpos
  · have h₁ := letters_cap Q T x (show 0 ≤ full p l C by unfold full; positivity) D.joint
    have h₂ := letters_cap Q T x (by positivity) D.direction
    rw [←hz,zero_mul,zero_add] at hs
    constructor
    · linarith only [hs,(mul_le_mul_of_nonneg_left h₁ (weight_pos hp)).trans
        (weight_full l hp hc)]
    · linarith only [hs,h₂]
  · have hq := add_nonneg (mul_nonneg (sub_nonneg.mpr hr') hl) hc
    have hj : letters Q u Z T x ≤ (p-r)*l+C :=
      (log_le_log (size_pos _) (size_small (one_le_exp_iff.mpr hq) (hu hpos))).trans_eq
        (log_exp _)
    obtain ⟨proj,hproj⟩ := D.project
    constructor
    · linarith only [hs,hj,mul_le_of_le_one_left (letters_nonneg Q u Z T x) (weight_lt hp).le]
    · linarith only [hs,hj,projected_letters Q u Y Z T x proj hproj]

def toll (Q : Law Ω) (S T bad : Ω → Prop) (p l C : ℝ) :=
  p*l+2*C + 2*log 2 + full p l C * omissions Q S T bad

theorem Chart.bounds [Fintype F] [Fintype X]
    (D : Chart Q f g u Y Z S T bad p l C)
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hc : 0 ≤ C) :
    givenH Q f g + weight p * givenH Q u Z ≤ toll Q S T bad p l C ∧
    givenH Q f g + givenH Q u Y ≤ toll Q S T bad p l C := by
  have h₀ : 0 ≤ full p l C := by unfold full; positivity
  have h₁ : 0 ≤ p*l+2*C := by positivity
  refine ⟨weighted_pair Q S T bad h₀ (weight_pos hp) (weight_lt hp).le h₁ D.space D.joint
    (fun x hx hb => (D.logs hp hl hc x hx hb).1),?_⟩
  have hy : branching u Y (full p l C) := by
    intro x
    exact (D.direction x).trans (exp_le_exp.mpr (by unfold full; linarith only [hl]))
  simpa only [one_mul] using weighted_pair Q S T bad h₀ zero_le_one le_rfl h₁ D.space hy
    (fun x hx hb => by rw [one_mul]; exact (D.logs hp hl hc x hx hb).2)

end IrregularPins
