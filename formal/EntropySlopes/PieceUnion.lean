import EntropySlopes.Pieces

/-!
# A union of small-difference pieces at one level

A maximal disjoint union occupies more than half the designated
mass range. The cover cost and the earlier-visit estimate are both
additive upper bounds with the actual mass of each piece as weight.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
variable {μ : α → ℝ} {f : α → G} {L w : ℝ} {r : ℕ} {S P : Finset α}

/-- The empty set or a disjoint union of pieces for this level. -/
inductive Packed (μ : α → ℝ) (f : α → G) (L w : ℝ) (r : ℕ) : Finset α → Prop where
  | empty : Packed μ f L w r ∅
  | join {S P} (prior : Packed μ f L w r S) (piece : Piece μ f L w r P)
      (disj : Disjoint S P) : Packed μ f L w r (S ∪ P)

theorem mass_disjoint (hd : Disjoint S P) :
    mass μ (S ∪ P) = mass μ S + mass μ P := sum_union hd

theorem Packed.cover (h : Packed μ f L w r S) (hL : 0 ≤ L) :
    ((S.image f).card : ℝ) ≤ 2^(r+r) * (mass μ S * L) := by
  induction h with
  | empty => simp [mass]
  | @join S P _ hp hd ih =>
    have hc : ((P.image f).card : ℝ) ≤ 2^(r+r) * (mass μ P * L) := by
      calc
        _ ≤ ((differences (P.image f)).card : ℝ) := Nat.cast_le.mpr (card_le_differences _)
        _ ≤ 2^r * (w * L) := hp.small
        _ ≤ 2^r * ((mass μ P * 2^r) * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp.weight hL) (by positivity)
        _ = _ := by rw [pow_add]; ring
    rw [image_union, mass_disjoint hd]
    have hu := (Nat.cast_le (α := ℝ)).mpr (card_union_le (S.image f) (P.image f))
    rw [Nat.cast_add] at hu
    linarith only [hu, hc, ih]

theorem Packed.sum_bound (h : Packed μ f L w r S)
    (T : Finset ℕ) (F : ℕ → Finset α) (δ K : ℝ)
    (hp : ∀ P, Piece μ f L w r P →
      δ * ∑ i ∈ T, mass μ (P ∩ F i) ≤ K * mass μ P) :
    δ * ∑ i ∈ T, mass μ (S ∩ F i) ≤ K * mass μ S := by
  induction h with
  | empty => simp [mass]
  | @join S P _ hP hd ih =>
    have hsplit (i : ℕ) : mass μ ((S ∪ P) ∩ F i) =
        mass μ (S ∩ F i) + mass μ (P ∩ F i) := by
      rw [union_inter_distrib_right]
      exact mass_disjoint (hd.mono inter_subset_left inter_subset_left)
    simp_rw [hsplit, sum_add_distrib, mass_disjoint hd, mul_add]
    exact add_le_add ih (hp P hP)

theorem pack_to_half {E : Finset α} (hw : 0 < w)
    (hE : mass μ E ≤ w)
    (hpiece : ∀ S ⊆ E, mass μ S ≤ w/2 → ∃ P ⊆ E \ S, Piece μ f L w r P)
    (hμ : ∀ x, 0 ≤ μ x) :
    ∃ F, w/2 < mass μ F ∧ mass μ F ≤ w ∧ Packed μ f L w r F := by
  classical
  let D := E.powerset.filter (Packed μ f L w r)
  have hd : D.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), Packed.empty⟩⟩
  obtain ⟨F,hF,hmax⟩ := D.exists_max_image (mass μ) hd
  obtain ⟨hsub,hpack⟩ := mem_filter.mp hF
  have hFE := mem_powerset.mp hsub
  refine ⟨F,?_,(mass_mono hμ hFE).trans hE,hpack⟩
  by_contra! hsmall
  obtain ⟨P,hP,hpieceP⟩ := hpiece F hFE hsmall
  have hdis : Disjoint F P :=
    disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hP hx')).2 hx
  have hmem : F ∪ P ∈ D := mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset hFE (hP.trans sdiff_subset)),hpack.join hpieceP hdis⟩
  have hbad := hmax _ hmem
  rw [mass_disjoint hdis] at hbad
  have hle : mass μ P ≤ 0 := by linarith
  exact (not_lt_of_ge (hpieceP.weight.trans
    (mul_nonpos_of_nonpos_of_nonneg hle (by positivity)))) hw

variable [Fintype α]

theorem energy_pack {p : ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hL : 0 < L) (hcap : Cap μ f L) (hp : 0 < p)
    (hbig : p^3 ≤ cellEnergy μ f L univ) :
    ∃ (k : ℕ) (F : Finset α), p * 2^k / 2 < mass μ F ∧
      mass μ F ≤ p * 2^k ∧ Packed μ f L (p*2^k) (loss k) F := by
  obtain ⟨k,E,hm,h⟩ := energy_remainder hμ hL hcap hp hbig
  refine ⟨k,pack_to_half (by positivity) hm ?_ hμ⟩
  intro S hS hw
  exact extract_piece hμ hL hcap (by positivity)
    ((mass_mono hμ sdiff_subset).trans hm) (h S hS hw)

end EntropySlopes
