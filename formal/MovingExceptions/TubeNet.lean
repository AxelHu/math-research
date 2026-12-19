import MovingExceptions.TubeIncidence

/-! Partial nets for adaptive rows. The number of choices at a node
may depend on every preceding letter. A node only remembers a finite
set of values for the current linear map. -/
noncomputable section
namespace MovingExceptions.Strips
open Module MeasureTheory Metric Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ}
  {B p q r s t : ℝ} {T S : Set E}

def Net (R : Fin n → E →L[ℝ] ℝ) (V : Finset (Fin n → ℝ)) (u : ℝ) (T : Set E) : Prop :=
  ∀ x ∈ T, ∃ y, Rows R y ∈ V ∧ dist x y ≤ u

theorem Separated.lower {R : Fin n → E →L[ℝ] ℝ} (h : Separated R q)
    (hp : p ≤ q) : Separated R p := by
  intro i
  obtain ⟨v,hv,hz,hl⟩ := h i
  exact ⟨v,hv,hz,hp.trans hl⟩

theorem grow {R : Fin n → E →L[ℝ] ℝ} {V : Finset (Fin n → ℝ)}
    (h : Separated R q) (hV : Net R V (n*s) T)
    (hs : 0 < s) (ht : (n:ℝ)*s ≤ t) (hp : 0 < p)
    (hm : B*t+r < (m:ℝ)*(p*s)) (hpiv : Pivot S B p r (Rows R).ker) :
    ∃ (R' : Fin (n+1) → E →L[ℝ] ℝ) (V' : Finset (Fin (n+1) → ℝ)),
      Separated R' (min q p) ∧ V'.card ≤ V.card * m ∧
      Net R' V' ((↑(n+1):ℝ)*s) (T ∩ S) := by
  classical
  obtain ⟨f,c,v,hf,hx,hk,hv,hl⟩ := hpiv
  have hz : ∀ i, R i v = 0 := fun i => congrFun (LinearMap.mem_ker.mp hk) i
  let R' : Fin (n+1) → E →L[ℝ] ℝ := Fin.snoc R f
  have h' : Separated R' (min q p) :=
    (h.lower (min_le_left q p)).snoc hv hz ((min_le_right q p).trans hl)
  let u (a : (Fin n → ℝ) × Fin m) : Fin (n+1) → ℝ :=
    Fin.snoc a.1 (c + bin (B*t+r) (p*s) a.2)
  refine ⟨R',(V ×ˢ univ).image u,h',card_image_le.trans (by simp),?_⟩
  rintro x ⟨hxt,hxs⟩
  obtain ⟨y,hy,hd⟩ := hV x hxt
  obtain ⟨k,hk'⟩ := quantize (mul_pos hp hs) hm (near hf (hx x hxs) (hd.trans ht))
  let a := c + bin (B*t+r) (p*s) k
  let z := y + ((a - f y) / f v) • v
  have hfv := abs_pos.mp (hp.trans_le hl)
  refine ⟨z,mem_image.mpr ⟨(Rows R y,k),mem_product.mpr ⟨hy,mem_univ _⟩,?_⟩,?_⟩
  · ext i
    induction i using Fin.lastCases with
    | cast j => simp [u,R',z,hz]
    | last =>
      simp only [u,Fin.snoc_last,rows_apply,R',z,map_add,map_smul,smul_eq_mul,
        div_mul_cancel₀ _ hfv]
      unfold a
      ring
  · have hdy : dist y z ≤ s := by
      unfold z
      rw [add_comm y,dist_add_self_right,norm_smul,Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (abs_nonneg _) hv).trans
      rw [abs_div,div_le_iff₀ (hp.trans_le hl)]
      apply le_trans _ (mul_le_mul_of_nonneg_left hl hs.le)
      rw [mul_comm s p]
      convert hk' using 2
      unfold a
      ring
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (dist_triangle x y z).trans (add_le_add hd hdy)

theorem charge [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {δ : ℝ} {R : Fin n → E →L[ℝ] ℝ} {V : Finset (Fin n → ℝ)}
    (hμ : Flat μ n t δ) (hp : 0 < p) (h : Separated R p) (hV : Net R V t T) :
    μ.real T ≤ δ * V.card := by
  choose z hz using (h.onto hp)
  let A := fun b => AffineSubspace.mk' (z b) (Rows R).ker
  have hsub : T ⊆ ⋃ b ∈ V, tube (A b) t := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := hV x hx
    have hym : y ∈ A (Rows R y) := by
      unfold A
      rw [AffineSubspace.mem_mk',LinearMap.mem_ker]
      change Rows R (y - z (Rows R y)) = 0
      rw [map_sub,hz,sub_self]
    exact Set.mem_iUnion₂.mpr ⟨_,hy,(infDist_le_dist_of_mem hym).trans hd⟩
  calc
    _ ≤ μ.real (⋃ b ∈ V, tube (A b) t) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ b ∈ V, μ.real (tube (A b) t) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ V, δ := by
      exact sum_le_sum fun b _ => hμ (A b) (AffineSubspace.mk'_nonempty _ _)
        (by unfold A; rw [AffineSubspace.direction_mk',h.dim hp])
    _ = _ := by simp [mul_comm]

end MovingExceptions.Strips
