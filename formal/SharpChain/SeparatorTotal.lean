import SharpChain.SeparatorBlocks

/-! A shifted path functional. Its two exterior vertices have zero
mass, so that splitting at a small entry charges each side half. -/

noncomputable section
namespace SharpChain.Separation

def total (h x : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, step (h i) (h (i+1)) (x i) (x (i+1))

def trail (d : ℕ) (h x : ℕ → ℝ) (i : ℕ) : ℝ :=
  total h x d - total h x i

theorem total_succ (h x : ℕ → ℝ) (i : ℕ) :
    total h x (i+1) = total h x i + step (h i) (h (i+1)) (x i) (x (i+1)) :=
  Finset.sum_range_succ _ _

theorem trail_succ (d : ℕ) (h x : ℕ → ℝ) (i : ℕ) :
    trail d h x i =
      step (h i) (h (i+1)) (x i) (x (i+1)) + trail d h x (i+1) := by
  unfold trail
  rw [total_succ h x i]
  ring

variable {d : ℕ} {h x : ℕ → ℝ}

private theorem shift_left (hd : 1 ≤ d) (f : ℕ → ℝ) (h : f 0 = 0) :
    ∑ i ∈ Finset.range d, f i = ∑ i ∈ Finset.range (d-1), f (i+1) := by
  have he := Finset.sum_range_succ' f (d-1)
  rw [Nat.sub_add_cancel hd, h, add_zero] at he
  exact he

private theorem shift_right (hd : 1 ≤ d) (f : ℕ → ℝ) (h : f d = 0) :
    ∑ i ∈ Finset.range d, f (i+1) = ∑ i ∈ Finset.range (d-1), f (i+1) := by
  have he := Finset.sum_range_succ (fun i => f (i+1)) (d-1)
  simp only [Nat.sub_add_cancel hd, h, add_zero] at he
  exact he

theorem total_eq (hd : 2 ≤ d) (h : ℕ → ℝ) (h0 : x 0 = 0) (he : x d = 0) :
    total h x d = (d:ℝ)/2 - 2*(∑ i ∈ Finset.range (d-1), x (i+1)) +
      ((∑ i ∈ Finset.range (d-1), (1 + h (i+1)^2)*x (i+1)^2) +
      2*∑ i ∈ Finset.range (d-2), g (h (i+1)) (h (i+2))*x (i+1)*x (i+2)) := by
  let f := fun i => (1+h i^2)*x i^2-2*x i
  let l := fun i => g (h i) (h (i+1))*x i*x (i+1)
  have aux (i : ℕ) : step (h i) (h (i+1)) (x i) (x (i+1)) =
      1/2 + 1/2*f i + 1/2*f (i+1) + 2*l i := by
    unfold step c f l
    ring
  have h1 := shift_left (d := d) (by omega) f (by simp [f,h0])
  have h2 := shift_right (d := d) (by omega) f (by simp [f,he])
  have h3 := shift_left (d := d) (by omega) l (by simp [l,h0])
  have h4 := shift_right (d := d-1) (by omega) l
    (by simp [l, Nat.sub_add_cancel (show 1 ≤ d by omega), he])
  rw [show d-1-1 = d-2 by omega] at h4
  have h5 : ∑ i ∈ Finset.range (d-1), f (i+1) =
      (∑ i ∈ Finset.range (d-1), (1 + h (i+1)^2)*x (i+1)^2) -
          2 * (∑ i ∈ Finset.range (d-1), x (i+1)) := by
    simp only [f, Finset.sum_sub_distrib, Finset.mul_sum]
  unfold total
  simp only [aux, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, h1, h2, h3, h4, h5]
  unfold l
  ring

theorem tax_eq (ho : d%2 = 1) :
    (d:ℝ)/2 - Path.sharp d = tax := by
  have he : (d:ℝ) = 2*(↑(d/2) : ℝ) + 1 := by
    exact_mod_cast (show d = 2*(d/2)+1 by omega)
  unfold Path.sharp tax
  rw [ho,Nat.cast_one]
  linarith only [he]

theorem total_ge (hd : 2 ≤ d) (ho : d%2 = 1) (hh : ∀ i, h i ^ 2 ≤ 7/50)
    (hx : ∀ i, 0 ≤ x i) (h0 : x 0 = 0) (he : x d = 0) :
    tax ≤ total h x d := by
  have H := Path.path_score (h := fun i => h (i+1)) (x := fun i => x (i+1))
    (n := d-1) (fun i => hh _) (fun i => hx _)
    (by change x (d-1+1) = 0
        rw [Nat.sub_add_cancel (show 1 ≤ d by omega), he]) 1
  have hc : Path.capacity (d-1) = Path.sharp d := by
    unfold Path.capacity Path.sharp
    rw [Nat.sub_add_cancel (show 1 ≤ d by omega)]
  rw [hc, show d-1-1 = d-2 by omega] at H
  rw [total_eq hd h h0 he, ← tax_eq ho]
  unfold g
  linarith only [H]

/-- The hypotheses retained for local perturbations. -/
structure Near (d : ℕ) (h x : ℕ → ℝ) : Prop where
  span : 2 ≤ d
  odd : d%2 = 1
  pos : ∀ i, 0 ≤ x i
  nonneg : ∀ i, 0 ≤ h i
  cap : ∀ i, h i ^ 2 ≤ 7/50
  left : x 0 = 0
  right : x d = 0
  close : total h x d ≤ tax + 1/1600

end SharpChain.Separation
