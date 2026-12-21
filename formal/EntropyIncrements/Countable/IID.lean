import EntropyIncrements.Countable.Product
import EntropyIncrements.ZeroEntropy

/-!
# Leaving one copy out of an independent identically distributed sum

Separate the omitted label from the remaining tuple using the equivalence
that inserts a coordinate at a prescribed position. Marginalization applies
first to each signal fibre and then to its information charge. Thus repeated
values of the signal and collisions between sums require no separate cases.
-/

noncomputable section

open Finset Real

namespace EntropyIncrements.Gauss

variable {Ω G : Type*} (w : Ω → ℝ)

/-- Entropy of the sum of n independent copies of the labelled signal. -/
def iidEntropy [AddCommMonoid G] (X : Ω → G) (n : ℕ) : ℝ :=
  countableEntropy (weight (fun _ : Fin n => w)) (fun a => ∑ i, X (a i))

/-- Summing over an independent coordinate of total mass one changes no
total. The second case respects the convention for nonsummable real series. -/
private theorem tsum_mass_one {β : Type*} (hs : HasSum w 1) (f : β → ℝ) :
    ∑' z : Ω × β, w z.1 * f z.2 = ∑' b, f b := by
  by_cases h : Summable (fun z : Ω × β => w z.1 * f z.2)
  · rw [h.tsum_prod]
    simp only [tsum_mul_left, tsum_mul_right, hs.tsum_eq, one_mul]
  · have hf : ¬Summable f := fun hc =>
      h (summable_mul_of_summable_norm hs.summable.norm hc.norm)
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable hf]

private theorem iid_marginal (hs : HasSum w 1) {n : ℕ} (j : Fin (n + 1))
    (f : (Fin n → Ω) → ℝ) :
    ∑' a, weight (fun _ : Fin (n + 1) => w) a * f (fun i => a (j.succAbove i)) =
      ∑' b, weight (fun _ : Fin n => w) b * f b := by
  let e := (Fin.insertNthEquiv (fun _ => Ω) j).symm
  rw [← tsum_mass_one w hs (fun b => weight (fun _ : Fin n => w) b * f b),
      ← e.tsum_eq]
  refine tsum_congr fun a => ?_
  change (∏ i, w (a i)) * f _ =
    w (a j) * ((∏ i, w (a (j.succAbove i))) * f (fun i => a (j.succAbove i)))
  rw [Fin.prod_univ_succAbove (fun i => w (a i)) j, mul_assoc]

/-- Any observable of the retained n labels has its n-copy entropy even
when computed on the original label space with all n+1 factors. -/
theorem countableEntropy_iid_marginal (hs : HasSum w 1) {n : ℕ} (j : Fin (n + 1))
    (Y : (Fin n → Ω) → G) :
    countableEntropy (weight (fun _ : Fin (n + 1) => w))
      (fun a => Y (fun i => a (j.succAbove i))) =
      countableEntropy (weight (fun _ : Fin n => w)) Y := by
  classical
  have hmass (a : Fin (n + 1) → Ω) :
      countableAtom (weight (fun _ : Fin (n + 1) => w))
        (fun b => Y (fun i => b (j.succAbove i))) a =
      countableAtom (weight (fun _ : Fin n => w)) Y (fun i => a (j.succAbove i)) := by
    simpa only [countableAtom, mul_ite, mul_one, mul_zero] using
      iid_marginal w hs j (fun b => if Y b = Y (fun i => a (j.succAbove i)) then 1 else 0)
  simp only [countableEntropy, hmass]
  exact iid_marginal w hs j (fun b => -log (countableAtom (weight (fun _ : Fin n => w)) Y b))

/-- Deleting any one summand gives the entropy of the shorter sum, including
the empty sum when the initial tuple has length one. -/
theorem countableEntropy_erase_eq_iidEntropy [AddCommMonoid G] (X : Ω → G)
    (hs : HasSum w 1) {n : ℕ} (j : Fin (n + 1)) :
    countableEntropy (weight (fun _ : Fin (n + 1) => w))
      (fun a => ∑ i ∈ univ.erase j, X (a i)) = iidEntropy w X n := by
  have hsum (a : Fin (n + 1) → Ω) :
      ∑ i ∈ univ.erase j, X (a i) = ∑ i, X (a (j.succAbove i)) := by
    rw [← compl_singleton, ← Fin.image_succAbove_univ,
        sum_image Fin.succAbove_right_injective.injOn]
  simp only [hsum, iidEntropy]
  exact countableEntropy_iid_marginal w hs j (fun b => ∑ i, X (b i))

/-- For a nonempty tuple, hold the tail fixed and vary the first label. -/
theorem iidEntropy_pos [AddCommGroup G] (X : Ω → G) (hw : ∀ x, 0 < w x)
    (hs : HasSum w 1) (he : Summable (fun x => w x * (-log (w x))))
    {n : ℕ} (hn : 0 < n) (hX : ¬ ∀ x y, X x = X y) :
    0 < iidEntropy w X n := by
  obtain ⟨x, hx⟩ := not_forall.mp hX
  obtain ⟨y, hxy⟩ := not_forall.mp hx
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    let a (z : Ω) : Fin (n + 1) → Ω := Fin.cons z (fun _ => x)
    refine countable_positive (weight_pos (fun _ => hw))
      (weight_hasSum (fun _ => hw) (fun _ => hs))
      (weight_entropy_summable (fun _ => hw) (fun _ => hs) (fun _ => he))
      (fun b => ∑ i, X (b i)) (a y) (a x) ?_
    simpa only [Ne, Fin.sum_univ_succ, a, Fin.cons_zero, Fin.cons_succ, add_left_inj] using hxy

theorem iidEntropy_pos_of_pos [AddCommGroup G] (X : Ω → G) (hw : ∀ x, 0 < w x)
    (hs : HasSum w 1) (he : Summable (fun x => w x * (-log (w x))))
    {n : ℕ} (hn : 0 < n) (hpos : 0 < countableEntropy w X) :
    0 < iidEntropy w X n :=
  iidEntropy_pos w X hw hs he hn fun h => hpos.ne' ((countable_zero_iff hw hs he X).mpr h)

end EntropyIncrements.Gauss
