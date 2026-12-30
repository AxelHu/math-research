module

public import PriceSpectrum.Residue

/-! Simultaneous expansion of a root across all sufficiently long monomials. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]
variable {C : Type*} [Fintype C] [DecidableEq C] {r : ℕ}
variable {X Y B : Paint C a} {c d' : C} {i : Fin a}

def Room (p r : ℕ) (C : Type*) (a d n : ℕ) [NeZero a] : Prop :=
  upper p a d < n ∧ (2 ≤ d → ∀ c e : C, c ≠ e → r + p^a ≤ n)

/-- Only lengths in the same residue class matter. A second color is
relevant only if the base has at least two marks. -/
def Long (p r : ℕ) (C : Type*) (a n : ℕ) [NeZero a] : Prop :=
  ∀ d, 0 < d → d ≤ r → d ≡ n [MOD p-1] →
    Room p r C a d n

omit [Fintype C] [DecidableEq C] in
theorem Long.tail {n l : ℕ} (h : Long p r C a n) (hl : n ≤ l)
    (hm : n ≡ l [MOD p-1]) : Long p r C a l := by
  intro d hd hr he
  obtain ⟨h₁,h₂⟩ := h d hd hr (he.trans hm.symm)
  exact ⟨h₁.trans_le hl, fun a c e hc => (h₂ a c e hc).trans hl⟩

theorem open_at (hp : 1 < p) (h : Covers p X B)
    (hh : Room p r C a (len B) (len X))
    (hi : value p (spread B) i ≤ upper p a (len B))
    {U : Marks a} (hu : B c = U + mark i 1) :
    ∃ Y, Moves p r X Y ∧ Above p (Y c) (U + mark (i-1) p) ∧
      ∀ j, j ≠ c → Above p (Y j) (B j) := by
  obtain ⟨T,ht,_⟩ := remove_color hu
  have ht' : len B = len T + 1 := by rw [ht,len_add,len_dye,size_mark]
  rcases (h c).bound i |>.eq_or_lt with he | hg
  · have w : value p (spread B) i < value p (spread X) i := by
      exact lt_of_le_of_lt hi
        (lt_of_lt_of_le hh.1 (value_ge hp.le _ _))
    rw [spread_value,spread_value] at w
    obtain ⟨d,hd⟩ : ∃ d, value p (B d) i < value p (X d) i := by
      by_contra! hn
      exact w.not_ge (sum_le_sum (fun d _ => hn d))
    have hdc : d ≠ c := by rintro rfl; omega
    have hd' : 2 ≤ len B := by
      by_contra! hB
      have hz : len T = 0 := by omega
      have hz' : size (B d) = 0 := by simp [ht,zero_len hz,hdc]
      rw [eq_zero_of_size ((h d).empty hz'),value_zero] at hd
      omega
    exact trade hp h he.symm hd (hh.2 hd' c d hdc.symm) hu
  · exact ⟨X,.refl _,(h c).lift hp hu hg,fun j _ => h j⟩

theorem expand (hp : 1 < p) (hb : 0 < len B) (r : ℕ) :
    ∃ B' : Paint C a, len B' = len B + (p-1) ∧
      ∀ X, Covers p X B → Room p r C a (len B) (len X) →
        ∃ Y, Moves p r X Y ∧ Covers p Y B' := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (value p (spread B)) univ_nonempty
  have he := minimum_occupied hp (M:=spread B) hb (fun j => hi j (mem_univ j))
  rw [spread_at] at he
  obtain ⟨c,hc⟩ : ∃ c, 0 < B c i := by
    by_contra! hn
    exact he.ne' (sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hn j))
  obtain ⟨j,hj⟩ := small_rotation hp.le (spread B)
  obtain ⟨U,hu⟩ := peel hc
  obtain ⟨T,ht,ht'⟩ := remove_color hu
  refine ⟨T + dye c (mark (i-1) p),?_,fun X h hl => ?_⟩
  · rw [ht]
    simp only [len_add,len_dye,size_mark]
    omega
  obtain ⟨Y,hm,hY,hY'⟩ := open_at hp h hl ((hi j (mem_univ _)).trans hj) hu
  refine ⟨Y,hm,fun d => ?_⟩
  by_cases hd : d = c
  · subst d
    simpa [ht'] using hY
  · simpa [ht,hd] using hY' d hd

end PhasePrices.Spectrum
