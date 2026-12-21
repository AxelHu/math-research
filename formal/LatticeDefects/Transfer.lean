import LatticeDefects.Density

/-!
Charging an observation to actual losses. In a region without marks
the local ground-phase test cannot change across neighboring sites.
This replaces any quantitative assumption on the no-mark case.
-/

noncomputable section

namespace LatticeDefects

open Finset Real

variable {a b c : Site} {n r R : ℕ}

theorem box_add (hab : a ∈ box b r) (hbc : b ∈ box c R) :
    a ∈ box c (r+R) := by
  rw [mem_box] at hab hbc ⊢
  omega

theorem center_mem (c : Site) (r : ℕ) : c ∈ box c r := mem_box.mpr (by omega)

theorem box_symm (h : a ∈ box c r) : c ∈ box a r := by
  rw [mem_box] at h ⊢
  omega

private theorem step_int {x y : ℤ}
    (h : y-((n+1 : ℕ) : ℤ) ≤ x ∧ x ≤ y+((n+1 : ℕ) : ℤ)) :
    ∃ z : ℤ, (y-n ≤ z ∧ z ≤ y+n) ∧ z-1 ≤ x ∧ x ≤ z+1 := by
  by_cases h₁ : x < y-n
  · exact ⟨x+1, by omega⟩
  by_cases h₂ : y+n < x
  · exact ⟨x-1, by omega⟩
  exact ⟨x, by omega⟩

theorem box_step (h : a ∈ box c (n+1)) :
    ∃ b ∈ box c n, a ∈ box b 1 := by
  rw [mem_box] at h
  obtain ⟨x,hx,hx'⟩ := step_int h.1
  obtain ⟨y,hy,hy'⟩ := step_int h.2
  exact ⟨(x,y), mem_box.mpr ⟨hx,hy⟩, mem_box.mpr (by simpa using And.intro hx' hy')⟩

theorem propagate {bad : Site → Prop} (hc : bad c)
    (step : ∀ x ∈ box c n, bad x → ∀ y ∈ box x 1, bad y) :
    ∀ y ∈ box c n, bad y := by
  induction n with
  | zero =>
    intro y hy
    rw [mem_box] at hy
    have heq : y = c := by apply Prod.ext <;> omega
    exact heq.symm ▸ hc
  | succ n ih =>
    have smaller := box_mono c (Nat.le_succ n)
    have inner := ih fun x hx => step x (smaller hx)
    intro y hy
    obtain ⟨x,hx,hyx⟩ := box_step hy
    exact step x (smaller hx) (inner x hx) y hyx

theorem charge {I : Type*} {losses : Finset I} {anchor : I → Site}
    {F : Finset Site} (cover : ∀ t ∈ F, ∃ i ∈ losses, t ∈ box (anchor i) R) :
    F.card ≤ losses.card * (2*R+1)^2 := by
  have sub : F ⊆ losses.biUnion (fun i => box (anchor i) R) :=
    fun t ht => mem_biUnion.mpr (cover t ht)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simp only [card_box, sum_const, smul_eq_mul, le_refl]

variable {p q B P : ℕ} {u σ : ℝ}

/-- The conclusion for marks gives a lower bound on the number of
losses in either case. Both witness assumptions below are qualitative
and have fixed radii. The loss indices may include shape labels. -/
theorem DenseAt.losses {I : Type*} (h : DenseAt p q u B P σ) (hs : 0 ≤ σ) (R : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (z : ArrayLaw), Orbit p q z → Packing z u B P →
      ∀ (c : Site) (n : ℕ), 0 < n → ∀ (bad : Site → Prop), bad c →
      ∀ (losses : Finset I) (anchor : I → Site),
      (∀ x ∈ box c (2*n+R), bad x ∨ u ≤ ‖z x‖ →
        ∃ i ∈ losses, x ∈ box (anchor i) R) →
      (∀ x ∈ box c n, bad x → ∀ y ∈ box x 1, ¬bad y →
        ∃ t ∈ box x R, u ≤ ‖z t‖) →
      d * (n : ℝ)^(2-σ) ≤ (losses.card : ℝ) := by
  obtain ⟨a,ha,dense⟩ := h
  let d := min a 1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d / (((2*R+1)^2 : ℕ) : ℝ), by positivity, ?_⟩
  intro z hz pack c n hn bad hc losses anchor witness boundary
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  suffices ∃ F : Finset Site, d * (n : ℝ)^(2-σ) ≤ F.card ∧
      (∀ x ∈ F, x ∈ box c (2*n+R) ∧ (bad x ∨ u ≤ ‖z x‖)) by
    obtain ⟨F,hsize,inside⟩ := this
    have budget := charge (F := F) (losses := losses) (anchor := anchor) (R := R)
      (fun t ht => witness t (inside t ht).1 (inside t ht).2)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact hsize.trans (by exact_mod_cast budget)
  by_cases near : ∃ t ∈ box c (n+R), u ≤ ‖z t‖
  · obtain ⟨t,ht,mt⟩ := near
    refine ⟨marks z u t n,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (dense z hz pack t mt n hn), ?_⟩
    intro x hx
    obtain ⟨hxt,mx⟩ := mem_filter.mp hx
    exact ⟨box_mono c (by omega : n+(n+R) ≤ 2*n+R) (box_add hxt ht), Or.inr mx⟩
  · have step : ∀ x ∈ box c n, bad x → ∀ y ∈ box x 1, bad y := by
      intro x hx bx y hy
      by_contra good
      obtain ⟨t,ht,mt⟩ := boundary x hx bx y hy good
      exact near ⟨t, box_mono c (by omega : R+n ≤ n+R) (box_add ht hx), mt⟩
    have size : d * (n : ℝ)^(2-σ) ≤ ((box c n).card : ℝ) := by
      rw [card_box]
      calc
        _ ≤ (1 : ℝ) * (n : ℝ)^(2 : ℝ) :=
          mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_le hN
            (by linarith)) (by positivity) zero_le_one
        _ ≤ _ := by
          rw [one_mul, Real.rpow_two]
          exact_mod_cast Nat.pow_le_pow_left (by omega : n ≤ 2*n+1) 2
    exact ⟨box c n,size,fun x hx =>
      ⟨box_mono c (by omega : n ≤ 2*n+R) hx, Or.inl (propagate hc step x hx)⟩⟩

end LatticeDefects
