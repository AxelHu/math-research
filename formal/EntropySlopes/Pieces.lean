import EntropySlopes.Removal

/-!
# Extracting a piece on the original population

This is the weighted graph conclusion with the exact population
normalization. The error exponent is affine in the mass range index.
-/

open Finset

noncomputable section

namespace EntropySlopes

private theorem sum_div {β : Type*} (S : Finset β) (g : β → ℝ) (w : ℝ) :
    (∑ x ∈ S, g x) / w = ∑ x ∈ S, g x / w := by
  simp only [div_eq_mul_inv, sum_mul]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem energy_rescale (U : Finset G) (p : G → ℝ) (w : ℝ) :
    energy U (fun x => p x / w) = energy U p / w^4 := by
  have h (t : G) : conv U (fun x => p x / w) (fun x => p x / w) t =
      conv U p p t / w^2 := by
    unfold conv
    rw [sum_div]
    apply sum_congr rfl
    intro a _
    rw [div_mul_div_comm, sq]
  unfold energy
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  rw [h, div_pow, ← pow_mul]

/-- Both the reciprocal relative mass and the relative difference
cardinality are at most two to this exponent. -/
def loss (k : ℕ) : ℕ := 77*k + 161

theorem loss_card (k : ℕ) :
    2^loss k * (densityLevel k)^11 = (2:ℝ)^18 := by
  rw [loss, show 77*k + 161 = 18 + (7*k+13)*11 by omega,
    pow_add, pow_mul, densityLevel, div_pow, one_pow]
  field_simp

theorem loss_mass (k : ℕ) :
    1 ≤ densityLevel k / 4 * (2:ℝ)^loss k := by
  have hpow : (2:ℝ)^(7*k+13+2) ≤ 2^loss k :=
    pow_le_pow_right₀ (by norm_num) (by unfold loss; omega)
  rw [pow_add _ (7*k+13) 2] at hpow
  rw [densityLevel]
  field_simp
  linarith

theorem differences_mono {U V : Finset G} (h : U ⊆ V) :
    differences U ⊆ differences V :=
  image_mono (fun z : G × G => z.1 - z.2) (product_subset_product h h)

variable {α : Type*} [Fintype α]

/-- A subset of the population satisfying the claimed two size bounds. -/
structure Piece (μ : α → ℝ) (f : α → G) (L w : ℝ) (r : ℕ)
    (P : Finset α) : Prop where
  weight : w ≤ mass μ P * 2^r
  small : ((differences (P.image f)).card : ℝ) ≤ 2^r * (w*L)

theorem extract_piece {μ : α → ℝ} {f : α → G} {L w : ℝ} {k : ℕ} {E : Finset α}
    (hμ : ∀ x, 0 ≤ μ x) (hL : 0 < L) (hcap : Cap μ f L) (hw : 0 < w)
    (hm : mass μ E ≤ w)
    (he : 2 * densityLevel k * w^3 ≤ cellEnergy μ f L E) :
    ∃ P ⊆ E, Piece μ f L w (loss k) P := by
  let p := push μ E f
  let q := fun y => p y / w
  have hp : ∀ y, 0 ≤ p y := push_nonneg hμ E f
  have hq : ∀ y, 0 ≤ q y := fun y => div_nonneg (hp y) hw.le
  have hqU : mass q (labels f) ≤ 1 := by
    change (∑ y ∈ labels f, push μ E f y / w) ≤ 1
    rw [← sum_div, ← mass, mass_push, div_le_iff₀ hw, one_mul]
    exact hm
  have hqL (y : G) : q y * (w*L) ≤ 1 := by
    calc
      _ = p y * L := by dsimp [q]; field_simp
      _ ≤ 1 := hcap.restrict hμ hL.le E y
  have hs : 2 * densityLevel k ≤ energy (labels f) q * (w*L) := by
    rw [show q = fun y => p y/w from rfl, energy_rescale]
    change 2 * densityLevel k * w^3 ≤ energy (labels f) p * L at he
    field_simp
    linarith only [he]
  obtain ⟨D,_,hD,hc⟩ := extract_differences hq hqU (mul_pos hw hL) hqL
    (densityLevel_pos k) hs
  let P := E.filter fun x => f x ∈ D
  have hDP : P.image f ⊆ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  refine ⟨P,filter_subset _ _,?_,?_⟩
  · have hmeas : mass q D = mass μ P / w := by
      rw [show P = E.filter (fun x => f x ∈ D) from rfl, mass_preimage]
      unfold mass q p
      rw [sum_div]
    rw [hmeas, le_div_iff₀ hw] at hD
    have h₁ := mul_le_mul_of_nonneg_right (loss_mass k) hw.le
    have h₂ := mul_le_mul_of_nonneg_right hD (by positivity : (0:ℝ) ≤ 2^loss k)
    linarith only [h₁, h₂]
  · refine (Nat.cast_le.mpr (card_le_card (differences_mono hDP))).trans ?_
    apply le_of_mul_le_mul_right _ (pow_pos (densityLevel_pos k) 11)
    calc
      _ ≤ (2:ℝ)^18 * (w * L) := hc
      _ = _ := by rw [← loss_card k]; ring

end EntropySlopes
