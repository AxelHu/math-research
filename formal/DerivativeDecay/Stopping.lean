import DerivativeDecay.Damped

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory

variable [MeasurableSpace X] {μ : Measure X} {I : Type*} [Fintype I]

namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} {m b t a η : ℝ}

/-- Stopping cells and admissible children at one frequency.
The mass parameter m can decrease with frequency. The remaining loss
parameters are intended to be independent of frequency. -/
structure Stopping (s : Scale X) (P : Partition μ I)
    (L η m b t : ℝ) : Prop where
  floor : 0 < m
  mass : ∀ i, m ≤ μ.real (P.cell i)
  diam : ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, s.d x y ≤ 1
  part : b ∈ Set.Ioc (0 : ℝ) 1
  size : t ∈ Set.Ioc (0 : ℝ) (1 / 2)
  cost : t ≤ η / 2
  child : ∀ i, ∀ x ∈ P.cell i, ∃ S : Set X,
    MeasurableSet S ∧ S ⊆ P.cell i ∧ b * μ.real (P.cell i) ≤ μ.real S ∧
      (∀ y ∈ S, (4 + 6 * (L + 3)) * s.d x y ≤ η / 2) ∧
      (∀ z ∉ S, ∀ y ∈ S, t ≤ s.d z y)

/-- Input data for one loss test. They involve the branch isometries
and the probability floor, independently of the function being iterated. -/
structure Test (T : Block X J E) (P : Partition μ I) (e a η : ℝ) : Prop where
  error : 0 ≤ a
  loss : η ∈ Set.Icc (0 : ℝ) (1 / 2)
  floor : ∀ y j, 2 * η ≤ T.p y j * a ^ 2
  gap : ∀ i, T.Detects (P.cell i) (4 * a + 4 * (5 * e) * (1 + a))

variable {P : Partition μ I}

omit [Fintype I] in
theorem select_children (R : T.Regular s A L e) (C : Cone s A h F)
    (D : Stopping s P L η m b t) (W : T.Test P e a η) :
    ∃ S : I → Set X, (∀ i, MeasurableSet (S i)) ∧ (∀ i, S i ⊆ P.cell i) ∧
      (∀ i, b * μ.real (P.cell i) ≤ μ.real (S i)) ∧
      (∀ z y, z ∉ ⋃ i, S i → y ∈ ⋃ i, S i → t ≤ s.d z y) ∧
      (∀ y ∈ ⋃ i, S i, ‖T.twist F y‖ ≤ (1 - t) * T.rms h y) := by
  choose x hx hl using fun i =>
    R.local_loss C (D.diam i) W.error W.loss.2
      (fun y _ => W.floor y) (W.gap i)
  choose S hm hs hmass hnear hsep using fun i => D.child i (x i) (hx i)
  refine ⟨S, hm, hs, hmass, ?_, ?_⟩
  · intro z y hzc hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact hsep i z (fun h => hzc (Set.mem_iUnion.mpr ⟨i, h⟩)) y hi
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    have hη : η ∈ Set.Icc (0 : ℝ) 1 := ⟨W.loss.1, by linarith [W.loss.2]⟩
    have hd := D.diam i _ (hx i) y (hs i hi)
    exact (R.nearby_loss C hη (hl i) hd (hnear i y hi)).trans
      (mul_le_mul_of_nonneg_right (by linarith [D.cost]) (T.rms_pos C.pos y).le)

omit [Fintype I] in
theorem selected_loss (R : T.Regular s A L e) (C : Cone s A h F)
    (D : Stopping s P L η m b t) {i : I} {x y : X} {S : Set X}
    (hx : x ∈ P.cell i) (hy : y ∈ P.cell i) (hS : y ∈ S) :
    t / 25 * (T.rms h x ^ 2) ≤
      T.rms h y ^ 2 - damp (T.rms h) S t y ^ 2 := by
  have hd := D.diam i x hx y hy
  have hp := T.rms_pos C.pos y
  have ratio : T.rms h x ≤ 5 * T.rms h y :=
    (R.rms_ratio C x y hd).trans (mul_le_mul_of_nonneg_right
      (by linarith [(R.tiny x y hd).2]) hp.le)
  have sq := pow_le_pow_left₀ (T.rms_pos C.pos x).le ratio 2
  rw [damp, if_pos hS]
  have hcost : 0 ≤ t * (1 - t) * (T.rms h y ^ 2) :=
    mul_nonneg (mul_nonneg D.size.1.le (by linarith [D.size.2])) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left sq D.size.1.le, hcost]

theorem one_step [IsFiniteMeasure μ] (P₀ : T.Stationary μ)
    (R : T.Regular s A L e) (C : Cone s A h F) (hh : Measurable h)
    (D : Stopping s P L η m b t) (W : T.Test P e a η) :
    ∃ g : X → ℝ, Measurable g ∧ Cone s A g (T.twist F) ∧
      (∫ x, g x ^ 2 ∂μ) ≤ (1 - b * (t / 25)) * ∫ x, h x ^ 2 ∂μ := by
  obtain ⟨S, hm, hs, hmass, hsep, hl⟩ := select_children R C D W
  have ht : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨D.size.1.le, D.size.2⟩
  let g := damp (T.rms h) (⋃ i, S i) t
  have hg : Measurable g := measurable_damp (P₀.measurable_rms hh) (MeasurableSet.iUnion hm)
  have G : Cone s A g (T.twist F) := R.cut_cone C _ ht hsep hl
  have hg' := integrable_square (μ := μ) hg (fun x => ⟨(G.pos x).le, G.unit x⟩)
  have hr := integrable_square (μ := μ) (P₀.measurable_rms hh)
    (fun x => ⟨(T.rms_pos C.pos x).le, T.rms_le_one (fun y => ⟨(C.pos y).le, C.unit y⟩) x⟩)
  refine ⟨g, hg, G, ?_⟩
  have hdec : ∀ x, g x ^ 2 ≤ T.rms h x ^ 2 := fun x =>
    pow_le_pow_left₀ (G.pos x).le (damp_bounds ht (T.rms_pos C.pos) x).2 2
  have bound := P.integral_loss S hm hs hr hg' (fun _ => sq_nonneg _) hdec
    (div_nonneg D.size.1.le (by norm_num : (0 : ℝ) ≤ 25)) hmass
    (fun i x hx y hy => selected_loss R C D hx (hs i hy) (Set.mem_iUnion.mpr ⟨i, hy⟩))
  have preserve := P₀.preserve (fun x => h x ^ 2) (hh.pow_const 2)
    (fun x => ⟨sq_nonneg _, pow_le_one₀ (C.pos x).le (C.unit x)⟩)
  simp only [T.rms_sq] at bound
  rw [preserve] at bound
  exact bound

end Block

end
end DerivativeDecay
