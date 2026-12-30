module

public import OrderedFaces.Circuits

@[expose] public section

/-!
# Deficits on circuit supports

One term for each minimal support suffices. All weights, including
zeros, are allowed. The constants depend only on the readout table.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X J D : Type} [Fintype X] [DecidableEq X] [Fintype J]
  (L : J → X → D) (S : Finset (Face X))

def profile (μ : Law X) (q : X → Circle) := ∑ A ∈ S, part L μ q A

theorem profile_nonneg (μ : Law X) (q : X → Circle) :
    0 ≤ profile L S μ q := Finset.sum_nonneg fun _ _ => part_nonneg _ _ _ _

theorem profile_le (μ : Law X) (q : X → Circle) :
    profile L S μ q ≤ S.card * (1-value L μ q) := by
  have h := Finset.sum_le_sum (s := S) (fun A _ => part_le L μ q A)
  simpa [profile, mul_sub] using h

def radius (μ : Law X) (q : X → Circle) := Real.sqrt (2 * profile L S μ q)

theorem radius_sq (μ : Law X) (q : X → Circle) :
    radius L S μ q ^ 2 = 2 * profile L S μ q :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (profile_nonneg _ _ _ _))

private def controlled (A : Finset X) : Submodule ℤ (X → ℤ) where
  carrier := {z | ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Law X) (q : X → Circle) (b : ℝ),
    0 ≤ b → (∀ x ∈ A, b ≤ Real.sqrt (μ.mass x)) →
    b * delta (eval (angle ∘ q) z) ≤ C * radius L S μ q}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro z y ⟨C, hC, hc⟩ ⟨D, hD, hd⟩
    refine ⟨C+D, add_nonneg hC hD, fun μ q b hb ha => ?_⟩
    rw [map_add]
    refine (mul_le_mul_of_nonneg_left (delta_add _ _) hb).trans ?_
    rw [mul_add, add_mul]
    exact add_le_add (hc μ q b hb ha) (hd μ q b hb ha)
  smul_mem' := by
    rintro a z ⟨C, hC, hc⟩
    refine ⟨(a.natAbs : ℝ)*C, by positivity, fun μ q b hb ha => ?_⟩
    rw [map_zsmul]
    refine (mul_le_mul_of_nonneg_left (delta_zsmul _ _) hb).trans ?_
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc μ q b hb ha) (by positivity)

variable [DecidableEq D] [Fintype D] [Nonempty J]

private theorem on_face (A : Finset X) (B : Face X) (hB : B ∈ S) (h : B.val ⊆ A) :
    onSet (relations L) B.val ≤ controlled L S A := by
  intro z hz
  refine ⟨weight z, weight_nonneg _, fun μ q b hb ha => ?_⟩
  obtain ⟨u, hu, he⟩ := energy_min L (flat B) q
  rw [← hu z hz.1]
  apply delta_eval _ _ hb
  intro x hx
  have hm := inside hz hx
  have hs : b^2 ≤ least μ B := by
    refine Finset.le_inf' _ _ (fun y hy => ?_)
    exact (pow_le_pow_left₀ hb (ha y (h hy)) 2).trans_eq (Real.sq_sqrt (μ.nonneg y))
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [mul_pow, radius_sq]
  have h₁ : (flat B).mass x * delta (u x)^2 ≤ energy (flat B) u :=
    Finset.single_le_sum (f := fun y => (flat B).mass y * delta (u y)^2)
      (fun y _ => mul_nonneg ((flat B).nonneg y) (sq_nonneg _)) (Finset.mem_univ x)
  have h₂ := Finset.single_le_sum (f := part L μ q)
    (fun A _ => part_nonneg L μ q A) hB
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ?_
  rw [← share_eq μ B hm, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁ (share_nonneg _ _)).trans ?_
  rw [he, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ (by norm_num)

omit [Fintype D] [Nonempty J] in
def Covers : Prop := ∀ A : Face X, Circuit (relations L) A.val → A ∈ S

private theorem estimates (h : Covers L S) :
    ∃ K : (X → ℤ) → ℝ, (∀ z, 0 ≤ K z) ∧
    ∀ μ : Law X, ∀ q : X → Circle, Tests (relations L) K Finset.univ
      (fun x => Real.sqrt (μ.mass x)) (angle ∘ q) (radius L S μ q) := by
  have H (z : X → ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Law X) (q : X → Circle)
      (A : Finset X), z ∈ onSet (relations L) A → ∀ b, 0 ≤ b →
        (∀ x ∈ A, b ≤ Real.sqrt (μ.mass x)) →
        b * delta (eval (angle ∘ q) z) ≤ C * radius L S μ q := by
    by_cases hz : z ∈ relations L
    · let A := Finset.univ.filter fun x => z x ≠ 0
      have ha : z ∈ onSet (relations L) A :=
        ⟨hz, fun x hx => by simpa [A] using hx⟩
      have hc : onSet (relations L) A ≤ controlled L S A := by
        refine circuit_generation _ _ (saturated L) _ ?_
        intro B hB hb
        let F : Face X := ⟨B, circuit_nonempty hb⟩
        exact on_face L S A F (h F hb) hB
      obtain ⟨C, hC, hd⟩ := hc ha
      refine ⟨C, hC, fun μ q B hB b hb hh => hd μ q b hb ?_⟩
      exact fun x hx => hh x (inside hB (Finset.mem_filter.mp hx).2)
    exact ⟨0, le_rfl, fun _ _ _ hA => (hz hA.1).elim⟩
  choose K hn ht using H
  exact ⟨K, hn, fun μ q A _ _ z hz => ht z μ q A hz⟩

theorem gaps (h : Covers L S) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ (μ : Law X) (q : X → Circle), 1-value L μ q ≤ R * profile L S μ q := by
  obtain ⟨K, hn, ht⟩ := estimates L S h
  obtain ⟨C, _, hc⟩ := greedy (relations L) K hn Finset.univ
  refine ⟨Fintype.card X * C^2, by positivity, fun μ q => ?_⟩
  obtain ⟨u, hu, hd⟩ := hc _ (fun _ => Real.sqrt_nonneg _) _ _
    (Real.sqrt_nonneg _) (ht μ q)
  have he := energy_lower L μ q u (fun z hz => hu.1 z ⟨hz, by simp⟩)
  have hh (x : X) : μ.mass x * delta (u x)^2 ≤ C^2 * (2 * profile L S μ q) := by
    have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (delta_nonneg _)) (hd x) 2
    rwa [mul_pow, Real.sq_sqrt (μ.nonneg _), mul_pow,
      Real.sq_sqrt (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (profile_nonneg L S μ q))] at hs
  have hg := he.trans (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hh x))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hg
  linarith only [hg]

end OrderedPhases.Power.Faces
