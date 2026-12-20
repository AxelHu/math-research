import FiniteHeightGrids.Models

/-!
Physical column budgets. A mixed row permits a split of any one of
its participating columns. A common level set needs only two copies
of every row, by choosing opposite signs in an appropriate pair.
-/

noncomputable section
namespace FiniteHeightGrids
open scoped Classical

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
variable {μ : R → ℝ} {h : R → I → ℝ} {A : I → Finset ℝ}
variable {p q : ℝ} {w : I → ℝ} {m : I → ℕ} {j : I}

def advance (p q : ℝ) (w : I → ℝ) (μ : R → ℝ) (h : R → I → ℝ) (m : I → ℕ) (j : I) :=
  ∃ B : I → Finset ℝ, (∀ i, (B i).card ≤ m i + if i = j then 1 else 0) ∧
    improves p q w μ h B

theorem column_split (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (ha : Valid μ h A) (hA : ∀ i, (A i).card ≤ m i)
    (hm : ∃ r i, 0 < h r j ∧ 0 < h r i ∧ i ≠ j) :
    advance p q w μ h m j := by
  letI : Nonempty I := ⟨j⟩
  obtain ⟨r,i,hj,hi,hij⟩ := hm
  let d (k : I) : ℝ := if k = j then 1 else 0
  have hd (k : I) : d k = 0 ∨ d k = 1 ∨ d k = -1 := by unfold d; split <;> simp
  have hn : mask h d (h r j) r j ≠ mask h d (h r j) r i := by simp [mask,d,hij]
  obtain ⟨t,_,hh⟩ := improve_mask hp hq hw ha hd ⟨r,j,i,hj,hi,hn⟩
  refine ⟨alphabet A d (h r j) t,?_,hh⟩
  intro k
  by_cases hk : k = j
  · subst k
    have hh' := replacement_count ((ha.fits r j).resolve_left hj.ne') t
    simpa only [alphabet,d,if_true,one_ne_zero,if_false] using
      (hh'.trans (Nat.add_le_add_right (hA j) 1))
  · simpa [alphabet,d,hk] using hA k

theorem shared_split {B : Finset ℝ} (hp : 1 < p) (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (ha : Valid μ h (fun _ => B))
    (hm : ∃ r j i, 0 < h r j ∧ 0 < h r i ∧ i ≠ j) :
    ∃ B' : Finset ℝ, B'.card ≤ B.card + 1 ∧ improves p q w μ h (fun _ => B') := by
  obtain ⟨r,j,i,hj,hi,hij⟩ := hm
  letI : Nonempty I := ⟨j⟩
  let d (k : I) : ℝ := if k = j then 1 else -1
  have hd (k : I) : d k = 0 ∨ d k = 1 ∨ d k = -1 := by unfold d; split <;> simp
  have hn : mask h d (h r j) r j ≠ mask h d (h r j) r i := by
    by_cases he : h r i = h r j <;> norm_num [mask,d,hij,he]
  obtain ⟨t,_,hh⟩ := improve_mask hp hq hw ha hd ⟨r,j,i,hj,hi,hn⟩
  have he : alphabet (fun _ => B) d (h r j) t = fun _ => replaceLevel B (h r j) t := by
    ext k
    have h₀ : d k ≠ 0 := by unfold d; split <;> norm_num
    simp [alphabet,h₀]
  rw [he] at hh
  exact ⟨_,replacement_count ((ha.fits r j).resolve_left hj.ne') t,hh⟩

end FiniteHeightGrids
