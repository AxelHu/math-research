import FiniteHeightGrids.Increase

/-!
Finite assignments have an attained maximum. Cost preservation is
expressed by equality of all upper cuts and holds for every sufficiently
small symmetric perturbation. The two half rows preserve total mass.
-/

noncomputable section
namespace FiniteHeightGrids
open Filter Topology

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
variable {a b : R → I → ℝ} {p q t : ℝ} {w : I → ℝ}

def sameCost {T : Type*} [Fintype T] (q : ℝ) (a : R → I → ℝ) (c : T → I → ℝ) :=
  ∀ C, bounded q C a ↔ bounded q C c

theorem cost_equal [Nonempty I] (hq : 1 < q) (ha : ∀ r i, 0 ≤ a r i)
    (b : R → I → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), sameCost q a (halves a b t) := by
  classical
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun s : R → I => expense q (assign a s)) Finset.univ_nonempty
  have hc : bounded q (expense q (assign a s)) a := fun u => hs u (Finset.mem_univ u)
  filter_upwards [cost_stable hq ha hc b] with t ht
  intro C
  constructor
  · exact fun hh u => (ht u).trans (hh s)
  · intro hh u
    have huv := hh (fun p => u p.1)
    rw [halves_embed] at huv
    exact huv

theorem improving_split [Nonempty I] (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (ha : ∀ r i, 0 ≤ a r i) (hl : ∀ r, ∃ i, 0 < a r i)
    (hb : ∀ r i, b r i ∈ Set.Icc (-1:ℝ) 1)
    (hm : ∃ r i j, 0 < a r i ∧ 0 < a r j ∧ b r i ≠ b r j) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, sameCost q a (halves a b t) ∧
      objective p w a < objective p w (halves a b t) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), sameCost q a (halves a b t) :=
    (cost_equal hq ha b).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,ht',hc⟩ := (hpos.and (hsmall.and he)).exists
  exact ⟨t,⟨ht,ht'⟩,hc,split_gain hp hw ha hl hb hm ht ht'⟩

def effective (μ : R → ℝ) (h : R → I → ℝ) (r : R) (i : I) := μ r * h r i

def halfMass (μ : R → ℝ) (u : R × Bool) := μ u.1 / 2

def newLevels (h b : R → I → ℝ) (t : ℝ) (u : R × Bool) (i : I) :=
  2 * scale t (b u.1 i) u.2 * h u.1 i

omit [Fintype R] [Fintype I] [DecidableEq I] in
theorem halves_factor (μ : R → ℝ) (h b : R → I → ℝ) (t : ℝ) :
    effective (halfMass μ) (newLevels h b t) = halves (effective μ h) b t := by
  ext u i
  simp only [effective,halfMass,newLevels,halves]
  ring

theorem same_mass (μ : R → ℝ) : ∑ u, halfMass μ u = ∑ r, μ r := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ => by rw [Fintype.sum_bool]; simp only [halfMass]; ring

end FiniteHeightGrids
