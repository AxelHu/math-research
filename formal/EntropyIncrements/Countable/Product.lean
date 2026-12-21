import EntropyIncrements.Countable.Truncation

/-!
# Countable product labels and finite rectangles

Rectangles are cofinal among finite sets of configurations. Applying the
finite product-of-sums identity on this directed family gives the mass of
the full product and, by changing one factor, its Shannon entropy.
-/

noncomputable section

open Finset Filter Topology

namespace EntropyIncrements.Gauss

variable {I : Type*} [Fintype I] {Ω : I → Type*} {w : ∀ i, Ω i → ℝ}

section TotalMass

/-- The product of finitely many nonnegative summable families has mass
equal to the product of their masses. The index types need no enumeration. -/
private theorem weight_hasSum_of_nonneg {m : I → ℝ} (hw : ∀ i x, 0 ≤ w i x)
    (hsum : ∀ i, HasSum (w i) (m i)) : HasSum (weight w) (∏ i, m i) := by
  classical
  have hw' (a : ∀ i, Ω i) : 0 ≤ weight w a := prod_nonneg fun i _ => hw i (a i)
  let mass := fun t : ∀ i, Finset (Ω i) => ∑ a ∈ Fintype.piFinset t, weight w a
  have hmono : Monotone mass := by
    intro s t hst
    exact sum_le_sum_of_subset_of_nonneg (Fintype.piFinset_subset s t hst) (fun a _ _ => hw' a)
  have hcoord (i : I) :
      Tendsto (fun t : ∀ i, Finset (Ω i) => ∑ x ∈ t i, w i x) atTop (𝓝 (m i)) := by
    have heval : Tendsto (fun t : ∀ i, Finset (Ω i) => t i) atTop atTop := by
      refine tendsto_atTop.mpr fun u => ?_
      filter_upwards [eventually_ge_atTop (Function.update (fun j => (∅ : Finset (Ω j))) i u)]
        with t ht
      simpa only [Function.update_self] using ht i
    have hi : Tendsto (fun u : Finset (Ω i) => ∑ x ∈ u, w i x) atTop (𝓝 (m i)) := hsum i
    exact hi.comp heval
  have htend : Tendsto mass atTop (𝓝 (∏ i, m i)) := by
    simpa only [mass, weight, prod_univ_sum] using
      (tendsto_finset_prod (f := fun i (t : ∀ i, Finset (Ω i)) => ∑ x ∈ t i, w i x)
        (a := m) univ (fun i _ => hcoord i))
  have hbounds := isLUB_of_tendsto_atTop hmono htend
  refine hasSum_of_isLUB_of_nonneg _ hw' ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    let t := fun i => s.image (fun a => a i)
    have hs : s ⊆ Fintype.piFinset t := fun a ha =>
      Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun x => x i) ha
    exact (sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => hw' a)).trans
      (hbounds.1 ⟨t, rfl⟩)
  · intro z hz
    refine hbounds.2 ?_
    rintro _ ⟨t, rfl⟩
    exact hz ⟨Fintype.piFinset t, rfl⟩

theorem weight_hasSum (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, HasSum (w i) 1) :
    HasSum (weight w) 1 := by
  simpa using weight_hasSum_of_nonneg (m := fun _ => 1) (fun i x => (hw i x).le) hsum

/-- The contribution of one coordinate to the entropy of the full labels. -/
private theorem weight_coordinate_hasSum (hw : ∀ i x, 0 < w i x)
    (hsum : ∀ i, HasSum (w i) 1)
    (hent : ∀ i, Summable (fun x => w i x * (-Real.log (w i x)))) (i : I) :
    HasSum (fun a => weight w a * (-Real.log (w i (a i))))
      (∑' x, w i x * (-Real.log (w i x))) := by
  classical
  let v : ∀ j, Ω j → ℝ := fun j x => w j x * if j = i then -Real.log (w j x) else 1
  have hv (j : I) (x : Ω j) : 0 ≤ v j x := by
    have hx := le_hasSum (hsum j) x (fun y _ => (hw j y).le)
    apply mul_nonneg (hw j x).le
    split
    · exact neg_nonneg.mpr (Real.log_nonpos (hw j x).le hx)
    · exact zero_le_one
  have hmass (j : I) : HasSum (v j)
      (if j = i then ∑' x, w j x * (-Real.log (w j x)) else 1) := by
    by_cases h : j = i
    · simpa only [v, if_pos h] using (hent j).hasSum
    · simpa only [v, if_neg h, mul_one] using hsum j
  have h := weight_hasSum_of_nonneg hv hmass
  rw [Fintype.prod_ite_eq'] at h
  refine h.congr_fun fun a => ?_
  simp only [v, weight, prod_mul_distrib, Fintype.prod_ite_eq']

/-- The entropy series of the product law converges to the sum of the
coordinate entropies, before any labels are combined by a signal. -/
theorem weight_entropy_hasSum (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, HasSum (w i) 1)
    (hent : ∀ i, Summable (fun x => w i x * (-Real.log (w i x)))) :
    HasSum (fun a => weight w a * (-Real.log (weight w a)))
      (∑ i, ∑' x, w i x * (-Real.log (w i x))) := by
  have h := hasSum_sum (s := univ)
    (f := fun i a => weight w a * (-Real.log (w i (a i))))
    (a := fun i => ∑' x, w i x * (-Real.log (w i x)))
    (fun i _ => weight_coordinate_hasSum hw hsum hent i)
  refine h.congr_fun fun a => ?_
  rw [← mul_sum, sum_neg_distrib]
  simp only [weight, Real.log_prod (s := univ) (f := fun i => w i (a i))
    (fun i _ => (hw i (a i)).ne')]

theorem weight_entropy_summable (hw : ∀ i x, 0 < w i x) (hsum : ∀ i, HasSum (w i) 1)
    (hent : ∀ i, Summable (fun x => w i x * (-Real.log (w i x)))) :
    Summable (fun a => weight w a * (-Real.log (weight w a))) :=
  (weight_entropy_hasSum hw hsum hent).summable

end TotalMass

section Restriction

variable {α β G : Type*}

/-- Conditional weights on a nonempty finite subset. -/
def cutWeight (p : α → ℝ) (b : Finset α) (x : ↥b) : ℝ :=
  p x.1 / ∑ y ∈ b, p y

theorem cutWeight_pos {p : α → ℝ} (hp : ∀ x, 0 < p x) (b : Finset α) (x : ↥b) :
    0 < cutWeight p b x :=
  div_pos (hp x.1) (sum_pos (fun y _ => hp y) ⟨x.1, x.2⟩)

theorem cutWeight_sum {p : α → ℝ} (hp : ∀ x, 0 < p x) {b : Finset α} (hb : b.Nonempty) :
    ∑ x, cutWeight p b x = 1 := by
  unfold cutWeight
  rw [← sum_div, sum_coe_sort, div_self (sum_pos (fun y _ => hp y) hb).ne']

/-- Reindexing the input labels also reindexes every fibre of the signal. -/
private theorem entropy_reindex [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → ℝ) (Y : β → G) :
    discreteEntropy p Y = discreteEntropy (fun a => p (e a)) (fun a => Y (e a)) := by
  classical
  have hatom (a : α) :
      discreteAtom p Y (e a) = discreteAtom (fun b => p (e b)) (fun b => Y (e b)) a :=
    (e.sum_comp (fun b => if Y b = Y (e a) then p b else 0)).symm
  unfold discreteEntropy
  rw [← e.sum_comp]
  simp only [hatom]

end Restriction

section Boxes

variable [DecidableEq I] {s : ∀ i, ℕ → Finset (Ω i)}

/-- The finite product of the coordinate cuts at a common stage. -/
def box (s : ∀ i, ℕ → Finset (Ω i)) (n : ℕ) : Finset (∀ i, Ω i) :=
  Fintype.piFinset (fun i => s i n)

theorem box_mono (hmono : ∀ i, Monotone (s i)) : Monotone (box s) :=
  fun _ _ h => Fintype.piFinset_subset _ _ (fun i => hmono i h)

theorem box_nonempty (hne : ∀ i n, (s i n).Nonempty) (n : ℕ) : (box s n).Nonempty :=
  Fintype.piFinset_nonempty.mpr (fun i => hne i n)

theorem box_cover (hmono : ∀ i, Monotone (s i)) (hcover : ∀ i x, ∃ n, x ∈ s i n)
    (a : ∀ i, Ω i) : ∃ n, a ∈ box s n := by
  choose k hk using fun i => hcover i (a i)
  refine ⟨univ.sup k, Fintype.mem_piFinset.mpr fun i => ?_⟩
  have hi : k i ≤ univ.sup k := le_sup (mem_univ i)
  exact hmono i hi (hk i)

/-- A point of the product of finite alphabets is exactly a full label
satisfying every coordinate cut. -/
def boxEquiv (s : ∀ i, ℕ → Finset (Ω i)) (n : ℕ) :
    (∀ i, ↥(s i n)) ≃ ↥(box s n) where
  toFun a := ⟨fun i => (a i).1, Fintype.mem_piFinset.mpr (fun i => (a i).2)⟩
  invFun b := fun i => ⟨b.1 i, Fintype.mem_piFinset.mp b.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem box_mass (w : ∀ i, Ω i → ℝ) (s : ∀ i, ℕ → Finset (Ω i)) (n : ℕ) :
    (∑ a ∈ box s n, weight w a) = ∏ i, ∑ x ∈ s i n, w i x :=
  (prod_univ_sum (fun i => s i n) w).symm

theorem box_cutWeight (w : ∀ i, Ω i → ℝ) (s : ∀ i, ℕ → Finset (Ω i)) (n : ℕ)
    (a : ∀ i, ↥(s i n)) :
    weight w (boxEquiv s n a).1 / (∑ b ∈ box s n, weight w b) =
      weight (fun i => cutWeight (w i) (s i n)) a := by
  rw [box_mass]
  unfold weight cutWeight
  rw [prod_div_distrib]
  rfl

variable {G : Type*} [AddCommMonoid G]

/-- Conditioning a product law on a box and then taking the entropy of a
partial sum is the same as conditioning every coordinate first. -/
theorem box_discreteEntropy (w : ∀ i, Ω i → ℝ) (s : ∀ i, ℕ → Finset (Ω i))
    (n : ℕ) (X : ∀ i, Ω i → G) (t : Finset I) :
    discreteEntropy (fun a : ↥(box s n) => weight w a.1 / (∑ b ∈ box s n, weight w b))
      (fun a => ∑ i ∈ t, X i (a.1 i)) =
    discreteEntropy (weight (fun i => cutWeight (w i) (s i n)))
      (fun a => ∑ i ∈ t, X i (a i).1) := by
  rw [entropy_reindex (boxEquiv s n)]
  simp only [box_cutWeight]
  rfl

/-- Each finite problem uses the same cuts for all partial sums. The
conclusion follows from the single-space truncation theorem on full labels. -/
theorem cutWeight_discreteEntropy_tendsto (hw : ∀ i x, 0 < w i x)
    (hsum : ∀ i, HasSum (w i) 1)
    (hent : ∀ i, Summable (fun x => w i x * (-Real.log (w i x))))
    (hmono : ∀ i, Monotone (s i)) (hcover : ∀ i x, ∃ n, x ∈ s i n)
    (X : ∀ i, Ω i → G) (t : Finset I) :
    Tendsto (fun n => discreteEntropy (weight (fun i => cutWeight (w i) (s i n)))
        (fun a => ∑ i ∈ t, X i (a i).1))
      atTop (𝓝 (countableEntropy (weight w) (fun a => ∑ i ∈ t, X i (a i)))) := by
  have h := discreteEntropy_tendsto_countableEntropy (weight w)
    (fun a => ∑ i ∈ t, X i (a i)) (weight_pos hw) (weight_hasSum hw hsum)
    (weight_entropy_summable hw hsum hent) (box s) (box_mono hmono) (box_cover hmono hcover)
  simpa only [box_discreteEntropy] using h

end Boxes

end EntropyIncrements.Gauss
