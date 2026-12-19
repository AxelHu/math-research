import ChainDynamics.Pivot

/-! A maximum-mass chain exists even on a lattice with no topology.
A chain heavier than a fixed atom has to contain at least one of finitely
many heavy atoms. Fix that atom and recurse on one fewer rank. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : ProbabilityMeasure X)

theorem finite_heavy {a : ℝ} (ha : 0 < a) :
    {x | a ≤ (μ : Measure X).real {x}}.Finite := by
  by_contra hi
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / a)
  obtain ⟨t, ht, he⟩ := Set.Infinite.exists_subset_card_eq hi n
  have hl : (∑ _x ∈ t, a) ≤ ∑ x ∈ t, (μ : Measure X).real {x} :=
    sum_le_sum (fun x hx => ht hx)
  rw [sum_const, nsmul_eq_mul, he, sum_measureReal_singleton] at hl
  have hu : (μ : Measure X).real (t : Set X) ≤ 1 := by
    exact (measureReal_mono (μ := (μ : Measure X)) (Set.subset_univ (t : Set X))).trans_eq (by simp)
  exact ((div_lt_iff₀ ha).mp hn).not_ge (hl.trans hu)

theorem mass_insert [DecidableEq X] {x : X} {t : Finset X} (h : x ∉ t) :
    (μ : Measure X).real ↑(insert x t) = (μ : Measure X).real {x} +
      (μ : Measure X).real ↑t := by
  rw [← sum_measureReal_singleton, Finset.sum_insert h, sum_measureReal_singleton]

namespace Dimension

variable [Lattice X] (D : Dimension X)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rank_card_le {s : Set X} {F : Finset ℕ} (hd : ∀ x ∈ s, D.dim x ∈ F)
    {u : Finset X} (hu : (u : Set X) ⊆ s) (ho : Ordered (u : Set X)) :
    u.card ≤ F.card := by
  have hmap : Set.MapsTo D.dim (u : Set X) (F : Set ℕ) := fun x hx => hd x (hu hx)
  have hinj : Set.InjOn D.dim (u : Set X) :=
    fun x hx y hy he => D.eq_of_comparable (ho x hx y hy) he
  exact Finset.card_le_card_of_injOn D.dim hmap hinj

theorem maximum_chain (n : ℕ) :
    ∀ (F : Finset ℕ), F.card ≤ n → ∀ s : Set X, (∀ x ∈ s, D.dim x ∈ F) →
      ∃ t : Finset X, (t : Set X) ⊆ s ∧ Ordered (t : Set X) ∧
        ∀ u : Finset X, (u : Set X) ⊆ s → Ordered (u : Set X) →
          (μ : Measure X).real (u : Set X) ≤ (μ : Measure X).real (t : Set X) := by
  classical
  induction n with
  | zero =>
    intro F hF s hd
    refine ⟨∅, by simp, by simp [Ordered], ?_⟩
    intro u hu ho
    have h := (D.rank_card_le hd hu ho).trans hF
    have he : u = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [he]
  | succ n ih =>
    intro F hF s hd
    by_cases hpos : ∃ x ∈ s, 0 < (μ : Measure X).real {x}
    · obtain ⟨x, hx, hxp⟩ := hpos
      let a := (μ : Measure X).real {x} / ((n + 1 : ℕ) : ℝ)
      have ha : 0 < a := div_pos hxp (by positivity)
      let H := {y | y ∈ s ∧ a ≤ (μ : Measure X).real {y}}
      have hH : H.Finite := (finite_heavy μ ha).subset fun _ hy => hy.2
      haveI := hH.fintype
      have hxH : x ∈ H :=
        ⟨hx, div_le_self hxp.le (by rw [Nat.cast_add, Nat.cast_one]; simp)⟩
      have hrest (z : H) : ∃ t : Finset X, (t : Set X) ⊆ rest s z.val ∧
          Ordered (t : Set X) ∧ ∀ u : Finset X, (u : Set X) ⊆ rest s z.val →
          Ordered (u : Set X) → (μ : Measure X).real (u : Set X) ≤
          (μ : Measure X).real (t : Set X) := by
        have hz := hd z z.property.1
        have hcard : (F.erase (D.dim z)).card ≤ n := by
          rw [card_erase_of_mem hz]
          omega
        apply ih _ hcard
        intro y hy
        refine mem_erase.mpr ⟨?_, hd y hy.1.1⟩
        intro he
        exact hy.2 (D.eq_of_comparable (rest_comparable hy) he.symm).symm
      let t : H → Finset X := fun z => Classical.choose (hrest z)
      have ht (z : H) : (t z : Set X) ⊆ rest s z.val ∧ Ordered (t z : Set X) ∧
          ∀ u : Finset X, (u : Set X) ⊆ rest s z.val → Ordered (u : Set X) →
          (μ : Measure X).real (u : Set X) ≤ (μ : Measure X).real (t z : Set X) :=
        Classical.choose_spec (hrest z)
      let T : H → Finset X := fun z => insert z.val (t z)
      have hsplit (z : H) : (μ : Measure X).real (T z : Set X) =
          (μ : Measure X).real {z.val} + (μ : Measure X).real (t z : Set X) :=
        mass_insert μ (fun hz => ((ht z).1 hz).2 rfl)
      obtain ⟨z, _, hz⟩ := exists_max_image (univ : Finset H)
        (fun y => (μ : Measure X).real (T y : Set X)) ⟨⟨x, hxH⟩, mem_univ _⟩
      refine ⟨T z, ?_, ordered_insert (ht z).2.1 (ht z).1, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with he | hy
        · exact he.symm ▸ z.property.1
        · exact ((ht z).1 hy).1.1
      intro u hu ho
      by_cases hhit : ∃ y ∈ u, y ∈ H
      · obtain ⟨y, hy, hyH⟩ := hhit
        let w : H := ⟨y, hyH⟩
        have hsub : (↑(u.erase y) : Set X) ⊆ rest s y := by
          intro b hb
          obtain ⟨hne, hbu⟩ := mem_erase.mp hb
          exact ⟨⟨hu hbu, fun hbad => hbad.2 (ho y hy b hbu)⟩, hne⟩
        have horder : Ordered (↑(u.erase y) : Set X) :=
          fun _ hi _ hj => ho _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)
        apply le_trans _ (hz w (mem_univ _))
        change (μ : Measure X).real (u : Set X) ≤ (μ : Measure X).real (T w : Set X)
        rw [hsplit]
        have he := mass_insert μ (notMem_erase y u)
        rw [insert_erase hy] at he
        rw [he]
        exact add_le_add le_rfl ((ht w).2.2 _ hsub horder)
      · have hsmall : ∀ y ∈ u, (μ : Measure X).real {y} ≤ a := by
          intro y hy
          exact le_of_not_ge (fun h => hhit ⟨y, hy, hu hy, h⟩)
        let x' : H := ⟨x, hxH⟩
        have hcard := (D.rank_card_le hd hu ho).trans hF
        calc
          _ = ∑ y ∈ u, (μ : Measure X).real {y} := (sum_measureReal_singleton u).symm
          _ ≤ ∑ _y ∈ u, a := sum_le_sum hsmall
          _ = (u.card : ℝ) * a := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((n + 1 : ℕ) : ℝ) * a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) ha.le
          _ = (μ : Measure X).real {x} := mul_div_cancel₀ _ (by positivity)
          _ ≤ (μ : Measure X).real (T x' : Set X) := by
            rw [hsplit]
            exact le_add_of_nonneg_right ENNReal.toReal_nonneg
          _ ≤ _ := hz x' (mem_univ _)
    · push Not at hpos
      refine ⟨∅, by simp, by simp [Ordered], ?_⟩
      intro u hu _
      rw [← sum_measureReal_singleton, Finset.coe_empty, measureReal_empty]
      exact sum_nonpos (fun y hy => hpos y (hu hy))

end Dimension

end AnalyticSpectrum.Uncross
