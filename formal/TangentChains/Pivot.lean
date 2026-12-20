import TangentChains.CoreSize
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A quantitative tail bound on every restriction yields a finite
transversal for all strictly positive optimal extensions of a fixed
finite set. This argument needs no well-foundedness of the system. -/

noncomputable section
namespace TangentChains

open ChainOptima
open scoped Classical

variable {α ι : Type*} {P : Set (Finset α)} {D : Set (α → ℝ)}
    {S : Finset ι} {W : ι → α → ℝ} {w : α → ℝ} {U T : Finset α}

def Cores (P : Set (Finset α)) (D : Set (α → ℝ)) : Set (Finset α) :=
  {T | ∃ w ∈ D, Optimal P w T ∧ ∀ x ∈ T, 0 < w x}

theorem controlled_summable (P : Set (Finset α)) (h : Summable w) :
    Controlled P w :=
  Controlled.of_total (C := ∑' x, |w x|) fun T =>
    h.abs.sum_le_tsum T (fun _ _ => abs_nonneg _)

theorem summable_cover_iff_size [Module.Finite ℝ (Submodule.span ℝ D)]
    (hp : Hereditary P) (hs : ∀ w ∈ D, Summable w) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x) :
    (∃ F, Covers P D F) ↔ ∃ n, SizeBound P D n :=
  cover_iff_size hp (fun w hw => (controlled_summable P (hs w hw)).small) hn

theorem restriction_tail (hr : Represented D S W) (hw : ∀ i, Controlled P (W i))
    (A : Set α) {ε : ℝ} (he : 0 < ε) :
    ∃ H : Finset α, ∀ w ∈ D, ∀ M : ℝ, 0 ≤ M → (∀ x ∈ A, |w x| ≤ M) →
      ∀ T ∈ P, (T : Set α) ⊆ A → Disjoint T H → (∑ x ∈ T, w x) ≤ M * ε := by
  obtain ⟨g,hg,hen⟩ := envelope A S hw
  obtain ⟨H,hH⟩ := hg.tail ε he
  refine ⟨H,?_⟩
  intro w hD M hM hm T ht hs hd
  obtain ⟨a,rfl⟩ := hr w hD
  calc
    _ ≤ ∑ x ∈ T, M * |g x| := Finset.sum_le_sum fun x hx =>
      (le_abs_self _).trans ((hen a M hM hm x (hs hx)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) hM))
    _ ≤ M * ε := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hH T ht hd) hM

theorem pivot (hp : Hereditary P) (hr : Represented D S W)
    (hw : ∀ i, Controlled P (W i)) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x) (U : Finset α) :
    ∃ H : Finset α, ∀ T ∈ Cores P D, U ⊆ T → Disjoint (T \ U) H → T = U := by
  obtain ⟨H,hH⟩ := restriction_tail hr hw (allowed P U) (half_pos one_pos)
  refine ⟨H,?_⟩
  rintro T ⟨w,hd,ht,hpos⟩ hu hdis
  refine Finset.Subset.antisymm ?_ hu
  by_contra h
  let M := ∑ x ∈ T \ U, w x
  have hm : 0 < M := Finset.sum_pos
    (fun x hx => hpos x (Finset.mem_sdiff.mp hx).1) (Finset.sdiff_nonempty.mpr h)
  have hb (x : α) (hx : x ∈ allowed P U) : |w x| ≤ M := by
    rw [abs_of_nonneg (hn w hd x)]
    have ha := ht.2 (insert x U) hx.2
    rw [Finset.sum_insert hx.1,← Finset.sum_sdiff hu] at ha
    exact le_of_add_le_add_right ha
  have ha : (↑(T \ U) : Set α) ⊆ allowed P U := by
    intro x hx
    obtain ⟨hx',hx''⟩ := Finset.mem_sdiff.mp hx
    exact ⟨hx'',hp ht.1 (Finset.insert_subset_iff.mpr ⟨hx',hu⟩)⟩
  have hh := hH w hd M hm.le hb _ (hp ht.1 Finset.sdiff_subset) ha hdis
  exact (mul_lt_of_lt_one_right hm (half_lt_self one_pos)).not_ge hh

end TangentChains
