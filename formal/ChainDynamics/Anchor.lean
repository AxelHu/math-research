import ChainDynamics.Atoms

/-! Supermodular functions which agree with a cutoff of rank on a fixed
chain, constructed by interpolating two neighboring intersection ranks.
The zero and full-rank functions serve as virtual endpoint anchors. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Dimension

open Finset

variable {X : Type*} [Lattice X] [MeasurableSpace X] [OrderTop X]
    (D : Dimension X)

def rankR (x : X) : ℝ := D.dim x

omit [MeasurableSpace X] [OrderTop X] in
theorem rankR_mono : Monotone D.rankR :=
  fun _ _ h => Nat.cast_le.mpr (D.strict.monotone h)

omit [MeasurableSpace X] [OrderTop X] in
theorem rankR_modular (x y : X) :
    D.rankR (x ⊓ y) + D.rankR (x ⊔ y) = D.rankR x + D.rankR y := by
  unfold rankR
  exact_mod_cast D.modular x y

omit [OrderTop X] in
theorem rankR_measurable (hd : Measurable D.dim) : Measurable D.rankR :=
  (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).measurable.comp hd

structure Anchor (D : Dimension X) (s : Finset X) (j : ℕ) where
  level : ℕ
  val : X → ℝ
  measurable : Measurable val
  super : ∀ x y, val x + val y ≤ val (x ⊓ y) + val (x ⊔ y)
  nonneg : ∀ x, 0 ≤ val x
  lower : ∀ x, D.rankR x + level - D.rankR ⊤ ≤ val x
  rank : ∀ x, val x ≤ D.rankR x
  height : ∀ x, val x ≤ level
  small : ∀ x ∈ s, D.dim x ≤ j → val x = D.rankR x
  large : ∀ x ∈ s, j < D.dim x → val x = level

variable (op : Operations X) (hd : Measurable D.dim) {s : Finset X} {j : ℕ}

def meetAnchor (op : Operations X) (hd : Measurable D.dim) (u : X)
    (hlo : ∀ x ∈ s, D.dim x ≤ j → x ≤ u) (hhi : ∀ x ∈ s, j < D.dim x → u ≤ x) :
    D.Anchor s j where
  level := D.dim u
  val := fun x => D.rankR (x ⊓ u)
  measurable := (D.rankR_measurable hd).comp (op.meet.comp (measurable_id.prodMk measurable_const))
  super := by
    intro x y
    have hm : (x ⊓ u) ⊓ (y ⊓ u) = (x ⊓ y) ⊓ u := by
      apply le_antisymm
      · exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)
      · exact le_inf (inf_le_inf_right _ inf_le_left) (inf_le_inf_right _ inf_le_right)
    have hj : (x ⊓ u) ⊔ (y ⊓ u) ≤ (x ⊔ y) ⊓ u :=
      sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
    rw [← D.rankR_modular, hm]
    exact add_le_add le_rfl (D.rankR_mono hj)
  nonneg := fun _ => Nat.cast_nonneg _
  lower := by
    intro x
    change D.rankR x + D.rankR u - D.rankR ⊤ ≤ D.rankR (x ⊓ u)
    linarith [D.rankR_modular x u, D.rankR_mono (show x ⊔ u ≤ ⊤ from le_top)]
  rank := fun _ => D.rankR_mono inf_le_left
  height := fun _ => D.rankR_mono inf_le_right
  small := fun x hx h => congrArg D.rankR (inf_eq_left.mpr (hlo x hx h))
  large := fun x hx h => congrArg D.rankR (inf_eq_right.mpr (hhi x hx h))

omit [MeasurableSpace X] [OrderTop X] in
theorem chain_rank_le (ho : Ordered (s : Set X)) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (h : D.dim x ≤ D.dim y) : x ≤ y := by
  rcases ho x hx y hy with hxy | hyx
  · exact hxy
  · exact (hyx.eq_of_not_lt fun hlt => (D.strict hlt).not_ge h).ge

include op hd in
theorem left_anchor (ho : Ordered (s : Set X)) (j : ℕ) :
    ∃ A : D.Anchor s j, A.level ≤ j := by
  classical
  let t := s.filter (fun x => D.dim x ≤ j)
  by_cases h : t.Nonempty
  · obtain ⟨u, hu, hm⟩ := exists_max_image t D.dim h
    obtain ⟨hus, hle⟩ := mem_filter.mp hu
    have hlo (x : X) (hx : x ∈ s) (he : D.dim x ≤ j) : x ≤ u :=
      D.chain_rank_le ho hx hus (hm _ (mem_filter.mpr ⟨hx, he⟩))
    have hhi (x : X) (hx : x ∈ s) (he : j < D.dim x) : u ≤ x :=
      D.chain_rank_le ho hus hx (hle.trans he.le)
    exact ⟨D.meetAnchor op hd u hlo hhi, hle⟩
  · let A : D.Anchor s j := {
      level := 0
      val := fun _ => 0
      measurable := measurable_const
      super := fun _ _ => le_rfl
      nonneg := fun _ => le_rfl
      lower := fun x => by
        simpa only [Nat.cast_zero, add_zero, sub_nonpos] using
          D.rankR_mono (show x ≤ ⊤ from le_top)
      rank := fun _ => Nat.cast_nonneg _
      height := fun _ => by simp
      small := fun x hx he => (h ⟨x, mem_filter.mpr ⟨hx, he⟩⟩).elim
      large := fun _ _ _ => by simp }
    exact ⟨A, Nat.zero_le _⟩

include op hd in
theorem right_anchor (ho : Ordered (s : Set X)) (j : ℕ) (hj : j ≤ D.dim ⊤) :
    ∃ A : D.Anchor s j, j ≤ A.level := by
  classical
  let t := s.filter (fun x => j < D.dim x)
  by_cases h : t.Nonempty
  · obtain ⟨u, hu, hm⟩ := exists_min_image t D.dim h
    obtain ⟨hus, hlt⟩ := mem_filter.mp hu
    have hlo (x : X) (hx : x ∈ s) (he : D.dim x ≤ j) : x ≤ u :=
      D.chain_rank_le ho hx hus (he.trans hlt.le)
    have hhi (x : X) (hx : x ∈ s) (he : j < D.dim x) : u ≤ x :=
      D.chain_rank_le ho hus hx (hm _ (mem_filter.mpr ⟨hx, he⟩))
    exact ⟨D.meetAnchor op hd u hlo hhi, hlt.le⟩
  · let A : D.Anchor s j := {
      level := D.dim ⊤
      val := D.rankR
      measurable := D.rankR_measurable hd
      super := fun x y => (D.rankR_modular x y).symm.le
      nonneg := fun _ => Nat.cast_nonneg _
      lower := fun x => by simp [rankR]
      rank := fun _ => le_rfl
      height := fun _ => D.rankR_mono le_top
      small := fun _ _ _ => rfl
      large := fun x hx he => (h ⟨x, mem_filter.mpr ⟨hx, he⟩⟩).elim }
    exact ⟨A, hj⟩

end AnalyticSpectrum.Uncross.Dimension
