import ConicDetection.BoundaryCoordinates

/-!
# Exact incidences at equality

All sites at which two independent solutions match in a cell are
already accounted for by the first permutation. In particular the
second permutation cannot change at even one site.
-/

namespace ConicDetection.Near

open Finset PhaseDetection PhaseDetection.Refinement

variable {I J : Type*} [Fintype I] [Fintype J] {r : ℕ}

theorem profile [DecidableEq I] (g : J → I) (s : I → Finset J)
    (sub : ∀ i t, g t = i → t ∈ s i)
    (small : ∀ i, #(s i) ≤ r)
    (ht : Fintype.card I * (r - 1) + 1 < Fintype.card J)
    (hf : #{i | r ≤ #(s i)} ≤ 2) :
    Fintype.card J = Fintype.card I * (r - 1) + 2 ∧
    (∀ i, s i = univ.filter (fun t => g t = i)) ∧
    #{i | r ≤ #(s i)} = 2 ∧ ∀ i, #(s i) = r ∨ #(s i) = r - 1 := by
  let F := univ.filter fun i => r ≤ #(s i)
  have hl (i : I) (_ : i ∈ univ) : #{t | g t = i} ≤ #(s i) :=
    card_le_card (fun t h => sub i t (mem_filter.mp h).2)
  have hu (i : I) (_ : i ∈ univ) :
      #(s i) ≤ (r - 1) + if i ∈ F then 1 else 0 := by
    have h := small i
    split_ifs with he
    · omega
    · have : ¬ r ≤ #(s i) := fun hm => he (mem_filter.mpr ⟨mem_univ _,hm⟩)
      omega
  have hs := sum_le_sum hl
  rw [count_fibers g] at hs
  have he : (∑ i, ((r - 1) + if i ∈ F then 1 else 0)) =
      Fintype.card I * (r - 1) + #F := by simp [sum_add_distrib]
  have hc := sum_le_sum hu
  rw [he] at hc
  change #F ≤ 2 at hf
  refine ⟨by omega,?_,show #F = 2 by omega,?_⟩
  · have hall := (sum_eq_sum_iff_of_le hl).mp (by rw [count_fibers g]; omega)
    exact fun i => (eq_of_subset_of_card_le
      (fun t h => sub i t (mem_filter.mp h).2) (hall i (mem_univ i)).symm.le).symm
  · have hall := (sum_eq_sum_iff_of_le hu).mp (by rw [he]; omega)
    intro i
    have hi := hall i (mem_univ i)
    have hm := small i
    split_ifs at hi <;> omega

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}
variable {Q : QuadraticForm K V} {z w : Tables I V}

/-- A split plane forces equality in the site count and forces identical
wirings. In every column exactly two cells are full. -/
theorem boundary_wiring [DecidableEq I] (hL : Agreement L r)
    (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + 1 < Fintype.card J)
    (hsep : r < Fintype.card J)
    (hm : z ∈ matchingSpace L π τ) (hd : defectForm I Q z ≠ 0)
    (hw : w ∈ matchingSpace L π τ) (hfree : ∀ (t : K) (v : V), w - t • z ≠ flat v) :
    Fintype.card J = Fintype.card I * (r - 1) + 2 ∧ τ = π ∧
      ∀ j, #(full π r j) = 2 ∧ ∀ i, #{t | π t j = i} = r ∨ #{t | π t j = i} = r - 1 := by
  classical
  have hi : Nonempty I := by
    by_contra! h
    exact hd (by simp [defectForm_apply, defect])
  have part (j : I) : Fintype.card J = Fintype.card I * (r - 1) + 2 ∧
      (∀ t, τ t j = π t j) ∧ #(full π r j) = 2 ∧
      ∀ i, #{t | π t j = i} = r ∨ #{t | π t j = i} = r - 1 := by
    let s (i : I) := hits L (z.1 i) (z.2 j) ∩ hits L (w.1 i) (w.2 j)
    have sub (i : I) (t : J) (he : π t j = i) : t ∈ s i := by
      rw [← he]
      exact mem_inter.mpr ⟨mem_hits.mpr (hm t j).1.symm,mem_hits.mpr (hw t j).1.symm⟩
    have small (i : I) : #(s i) ≤ r := (card_le_card inter_subset_left).trans
      (hL _ _ (sub_ne_zero.mp (gap_nonzero hL hn hm hd i j)))
    have hf : #{i | r ≤ #(s i)} ≤ 2 := by
      by_contra! hf
      have he : (∑ i, Q (z.1 i)) ≠ ∑ i, Q (z.2 i) := by
        rw [defectForm_apply] at hd
        exact sub_ne_zero.mp hd
      have hq (a : Finset K) (ha : ∀ t ∈ a,
          (∑ i, Q (w.1 i + t • z.1 i)) = ∑ i, Q (w.2 i + t • z.2 i)) : #a ≤ 2 := by
        apply quadratic_line (defectForm I Q) w z hd a
        intro t hit
        rw [defectForm_apply]
        exact sub_eq_zero.mpr (ha t hit)
      obtain ⟨t,v,hx,hy⟩ := pencil_cells j s (fun _ => inter_subset_left)
        (fun _ => inter_subset_right) hL hn hf hsep hm he hw hq
      apply hfree (-t) v
      rw [neg_smul, sub_neg_eq_add]
      exact Prod.ext (funext hx) (funext hy)
    obtain ⟨hc,hss,hf',hn'⟩ := profile (fun t => π t j) s sub small ht hf
    refine ⟨hc,?_,?_,?_⟩
    · intro t
      have h : t ∈ s (τ t j) :=
        mem_inter.mpr ⟨mem_hits.mpr (hm t j).2.symm,mem_hits.mpr (hw t j).2.symm⟩
      rw [hss] at h
      exact (mem_filter.mp h).2.symm
    · simp only [hss] at hf'
      exact hf'
    · simp only [hss] at hn'
      exact hn'
  exact ⟨(part hi.some).1,funext fun t => Equiv.ext fun j => (part j).2.1 t,
    fun j => (part j).2.2⟩

end ConicDetection.Near
