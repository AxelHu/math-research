import LatticeDefects.Compact

/-!
From a closed forbidden observation to loss anchors in a real window
of the compact model, with constants independent of the configuration.
-/

noncomputable section

namespace LatticeDefects

open Finset Real

variable {Ω : Type*} [TopologicalSpace Ω]
variable {p q B P : ℕ} {u σ : ℝ}

theorem box_translate {a : Site} {r : ℕ} (x : Site) (h : a ∈ box 0 r) :
    x+a ∈ box x r := by
  rw [mem_box] at h ⊢
  simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add] at h ⊢
  omega

theorem box_relative {x y : Site} {r : ℕ} (h : y ∈ box x r) :
    y-x ∈ box 0 r := by
  rw [mem_box] at h ⊢
  simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub]
  omega

namespace Model

variable (D : Model Ω p q)

/-- At most one loss is counted at each anchor, however many local
tests fail there. -/
def anchors (x : Ω) (N : ℕ) : Finset Site := by
  classical
  exact (box 0 N).filter (fun i => D.shift i x ∈ D.loss)

theorem mem_anchors {x : Ω} {N : ℕ} {a : Site} :
    a ∈ D.anchors x N ↔ a ∈ box 0 N ∧ D.shift a x ∈ D.loss := by
  classical
  exact mem_filter

theorem anchors_mono (x : Ω) {n N : ℕ} (h : n ≤ N) :
    D.anchors x n ⊆ D.anchors x N := by
  intro i hi
  obtain ⟨a,b⟩ := D.mem_anchors.mp hi
  exact D.mem_anchors.mpr ⟨box_mono 0 h a,b⟩

variable [CompactSpace Ω]

theorem padded_cost (hp : 2 ≤ p) (hu : 0 < u) (small : (p : ℝ)*u ≤ 1/2)
    (fin : D.neutral.Finite) (zero : D.perfect ⊆ D.neutral)
    {absent : Set Ω} (closed : IsClosed absent) (excl : Disjoint absent D.perfect)
    (pack : ∀ x, Packing (D.profile x) u B P)
    (hs : 0 ≤ σ) (dense : DenseAt p q u B P σ) :
    ∃ (R : ℕ) (d : ℝ), 0 < d ∧ ∀ x ∈ absent, ∀ n : ℕ, 0 < n →
      d * (n : ℝ)^(2-σ) ≤ ((D.anchors x (2*n+2*R)).card : ℝ) := by
  obtain ⟨r,first,neutrality,mark⟩ := D.detection hu fin zero closed excl
  obtain ⟨s,transit⟩ := D.transition hp small neutrality
  let R := max r s
  obtain ⟨d,hd,budget⟩ := dense.losses (I := Site) hs R
  refine ⟨R,d,hd,?_⟩
  intro x hx n hn
  let bad (a : Site) := D.shift a x ∈ D.spotted r
  have hc : bad 0 := by
    unfold bad
    rw [D.shift_zero]
    exact first hx
  refine budget (D.profile x) (D.orbit x) (pack x) 0 n hn bad hc
    (D.anchors x (2*n+2*R)) id ?_ ?_
  · intro a ha h
    have seen : D.shift a x ∈ D.spotted r := h.elim (fun t => t) (mark (D.shift a x))
    obtain ⟨i,hi,loss⟩ := D.spotted_iff.mp seen
    rw [D.shift_add] at loss
    have hnear : a+i ∈ box a R := box_mono a (le_max_left _ _) (box_translate a hi)
    refine ⟨a+i, D.mem_anchors.mpr ⟨?_,loss⟩,box_symm hnear⟩
    exact box_mono 0 (by omega : R+(2*n+R) ≤ 2*n+2*R) (box_add hnear ha)
  · intro a _ ha b hb hb'
    have outside : D.shift (b-a) (D.shift a x) ∉ D.spotted r := by
      rw [D.shift_add, add_sub_cancel]
      exact hb'
    obtain ⟨i,hi,hit⟩ := transit (D.shift a x) ha (b-a) (box_relative hb) outside
    unfold profile at hit
    rw [D.shift_add] at hit
    exact ⟨a+i,box_mono a (le_max_right _ _) (box_translate a hi),hit.le⟩

/-- For every large integer radius, obtain the same exponent with no
additive error or change of radius in the conclusion. -/
theorem cost_of_density (hp : 2 ≤ p) (hu : 0 < u) (small : (p : ℝ)*u ≤ 1/2)
    (fin : D.neutral.Finite) (zero : D.perfect ⊆ D.neutral)
    {absent : Set Ω} (closed : IsClosed absent) (excl : Disjoint absent D.perfect)
    (pack : ∀ x, Packing (D.profile x) u B P)
    (hs : 0 ≤ σ) (hs' : σ < 1) (dense : DenseAt p q u B P σ) :
    ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ x ∈ absent, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ)^(2-σ) ≤ ((D.anchors x N).card : ℝ) := by
  obtain ⟨R,d,hd,bound⟩ := D.padded_cost hp hu small fin zero closed excl pack hs dense
  refine ⟨4*R+4, d / (8 : ℝ)^(2-σ), by positivity, ?_⟩
  intro x hx N hN
  let n := N / 4
  have hn : 0 < n := by unfold n; omega
  have hpad : 2*n+2*R ≤ N := by unfold n; omega
  have height : (N : ℝ) ≤ 8*n := by
    exact_mod_cast (show N ≤ 8*n from by unfold n; omega)
  calc
    _ ≤ d / (8 : ℝ)^(2-σ) * (8*(n : ℝ))^(2-σ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) height
        (by linarith)) (by positivity)
    _ = d * (n : ℝ)^(2-σ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity), ← mul_assoc,
        div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := (bound x hx n hn).trans (Nat.cast_le.mpr
      (card_le_card (D.anchors_mono x hpad)))

theorem cost (hp : 2 ≤ p) (hq : 1 ≤ q) (hu : 0 < u) (small : (p : ℝ)*u ≤ 1/2)
    (fin : D.neutral.Finite) (zero : D.perfect ⊆ D.neutral)
    {absent : Set Ω} (closed : IsClosed absent) (excl : Disjoint absent D.perfect)
    (hB : 0 < B) (gain : B < P) (pack : ∀ x, Packing (D.profile x) u B P)
    (hs : 0 < σ) (hs' : σ < 1) (data : PolygonData p q σ) :
    ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ x ∈ absent, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ)^(2-σ) ≤ ((D.anchors x N).card : ℝ) :=
  D.cost_of_density hp hu small fin zero closed excl pack hs.le hs'
    (near_quadratic_of_polygons hp hq hu small hB gain hs hs' data)

end Model
end LatticeDefects
