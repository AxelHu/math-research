module
public import PriceTransfer.Hilbert

@[expose] public section

/-!
# The ordered product of Fourier multipliers

A partial product is expanded over the full frequency array, averaging
over the as yet unused coordinates. The insertion theorem shows it
is exactly the successive physical multiplication and Fourier
reweighting procedure. No independence of the level characters
inside the physical group is required.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open Function
open scoped BigOperators

variable {X : Type*} [AddCommGroup X] [Fintype X]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

private lemma resample_mean (i : ι) (f : (∀ j, A j) → ℂ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 a, f (update x i a) := by
  let e : Equiv.Perm ((∀ j, A j) × A i) :=
    ⟨fun p => (update p.1 i p.2, p.1 i), fun p => (update p.1 i p.2, p.1 i),
      fun _ => by simp, fun _ => by simp⟩
  have he := Fintype.expect_equiv e
    (fun p => f p.1) (fun p => f (update p.1 i p.2)) (fun p => by simp [e])
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using he

variable (χ : ∀ i, A i → Dual X) (a : ∀ i, A i → ℂ) (m : ι → Dual X → ℂ)

def freq (s : Finset ι) (u : ∀ i, A i) : Dual X := ∑ i ∈ s, χ i (u i)

def path (s : Finset ι) (u : ∀ i, A i) : ℂ :=
  ∏ i ∈ s, (Fintype.card (A i) : ℂ) * a i (u i) *
    m i (freq χ (s.filter (· ≤ i)) u)

def stage (s : Finset ι) (x : X) : ℂ :=
  𝔼 u, path χ a m s u * freq χ s u x

def factor (i : ι) (x : X) : ℂ := ∑ b, a i b * χ i b x

omit [Fintype X] in
lemma stage_empty (x : X) : stage χ a m ∅ x = 1 := by
  simp [stage, path, freq]

omit [Fintype X] [Fintype ι] [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)] in
private lemma freq_update {s : Finset ι} {i : ι} (hn : i ∉ s) (u : ∀ j, A j) (b : A i) :
    freq χ s (update u i b) = freq χ s u := by
  apply sum_congr rfl
  intro j hj
  rw [update_of_ne (show j ≠ i from fun h => hn (h ▸ hj))]

omit [Fintype X] [Fintype ι] [∀ i, Nonempty (A i)] in
private lemma path_insert {s : Finset ι} {i : ι} (hi : ∀ j ∈ s, j < i)
    (u : ∀ j, A j) (b : A i) :
    path χ a m (insert i s) (update u i b) =
      (Fintype.card (A i) : ℂ) * a i b * m i (χ i b + freq χ s u) * path χ a m s u := by
  have hn : i ∉ s := fun h => (lt_irrefl i) (hi i h)
  unfold path
  rw [prod_insert hn, update_self, filter_true_of_mem (s := insert i s)
    (p := fun j => j ≤ i) (by
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact le_rfl
      exact (hi j h).le)]
  have hf : freq χ (insert i s) (update u i b) = χ i b + freq χ s u := by
    rw [freq, sum_insert hn, update_self]
    exact congrArg (χ i b + ·) (freq_update χ hn _ _)
  rw [hf]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [filter_insert, ite_eq_right (not_le.mpr (hi j hj)), update_of_ne (hi j hj).ne,
    freq_update χ (fun h => hn (mem_filter.mp h).1)]

omit [Fintype X] in
private lemma stage_insert_expand {s : Finset ι} {i : ι} (hi : ∀ j ∈ s, j < i) (x : X) :
    stage χ a m (insert i s) x =
      𝔼 u, ∑ b, m i (χ i b + freq χ s u) *
        (a i b * path χ a m s u) * (χ i b + freq χ s u) x := by
  have hn : i ∉ s := fun h => (lt_irrefl i) (hi i h)
  rw [stage, resample_mean i]
  apply expect_congr rfl
  intro u _
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity), sum_mul]
  apply sum_congr rfl
  intro b _
  have hf : freq χ (insert i s) (update u i b) = χ i b + freq χ s u := by
    rw [freq, sum_insert hn, update_self]
    exact congrArg (χ i b + ·) (freq_update χ hn _ _)
  rw [hf, path_insert χ a m hi]
  ring

lemma multiplier_mean {U : Type*} [Fintype U] (m : Dual X → ℂ)
    (f : U → X → ℂ) (x : X) :
    multiplier m (fun y => 𝔼 u, f u y) x = 𝔼 u, multiplier m (f u) x := by
  have hf (ψ : Dual X) :
      fourier (fun y => 𝔼 u, f u y) ψ = 𝔼 u, fourier (f u) ψ := by
    simp only [fourier, expect_mul]
    exact expect_comm _ _ _
  simp only [multiplier, hf, expect_sum_comm, mul_expect, expect_mul]

theorem stage_insert {s : Finset ι} {i : ι} (hi : ∀ j ∈ s, j < i) :
    stage χ a m (insert i s) =
       multiplier (m i) (fun x => factor χ a i x * stage χ a m s x) := by
  funext x
  rw [stage_insert_expand χ a m hi]
  simp only [stage, mul_expect]
  rw [multiplier_mean]
  apply expect_congr rfl
  intro u _
  have he : (fun y => factor χ a i y * (path χ a m s u * freq χ s u y)) =
      fun y => ∑ b, (a i b * path χ a m s u) * (χ i b + freq χ s u) y := by
    funext y
    rw [factor, sum_mul]
    exact sum_congr rfl fun b _ => by rw [AddChar.add_apply]; ring
  rw [he]
  exact (multiplier_sum (m i) (fun b => χ i b + freq χ s u)
    (fun b => a i b * path χ a m s u) x).symm

omit [Fintype X] in
theorem stage_full (x : X) :
    stage χ a m univ x =
      ∑ u, (∏ i, a i (u i) * m i (freq χ (univ.filter (· ≤ i)) u)) * freq χ univ u x := by
  rw [stage, Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity), sum_mul]
  apply sum_congr rfl
  intro u _
  simp only [path, mul_assoc, prod_mul_distrib, Fintype.card_pi, Nat.cast_prod]
  ring

end
end PhasePrices.Transfer
