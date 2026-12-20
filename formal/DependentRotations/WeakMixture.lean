import DependentRotations.WeakSource
import DependentRotations.WeakSplit

/-!
# Finite mixtures, changes of draw indices and a single random cut
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset
open scoped Classical

variable {α U V ι : Type*} [Fintype U] [Fintype V] [Fintype ι]
  {p : List α → ℝ} {C : ℝ} {n : ℕ}

theorem ComparableDraw.reindex {q : U → ℝ} {r : V → ℝ} {F : U → List α}
    {G : V → List α} (h : ComparableDraw p C n q F)
    (e : U ≃ V) (hw : ∀ a, r (e a) = q a) (hg : ∀ a, G (e a) = F a) :
    ComparableDraw p C n r G := by
  have hm (x : List α) : wordMass r G x = wordMass q F x := by
    unfold wordMass
    rw [← e.sum_comp]
    simp only [hw, hg]
  refine ⟨h.one_le, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [hw]
    exact h.weights.nonneg _
  · rw [← e.sum_comp]
    simp only [hw, h.weights.total]
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [hg, h.length]
  · intro x hx
    rw [hm]
    exact h.less x hx
  · intro x hx
    rw [hm]
    exact h.more x hx

variable {A : ι → Type*} [∀ i, Fintype (A i)]

theorem wordMass_mixture (r : ι → ℝ) (q : ∀ i, A i → ℝ)
    (F : ∀ i, A i → List α) (x : List α) :
    wordMass (fun a : Sigma A => r a.1 * q a.1 a.2) (fun a => F a.1 a.2) x =
      ∑ i, r i * wordMass (q i) (F i) x := by
  unfold wordMass
  rw [Fintype.sum_sigma]
  simp only [mul_sum, mul_ite, mul_zero]

theorem ComparableDraw.mixture {r : ι → ℝ} (hr : Weights r) (q : ∀ i, A i → ℝ)
    (F : ∀ i, A i → List α) (h : ∀ i, ComparableDraw p C n (q i) (F i))
    (hc : 1 ≤ C) :
    ComparableDraw p C n (fun a : Sigma A => r a.1 * q a.1 a.2) (fun a => F a.1 a.2) := by
  refine ⟨hc, ⟨fun a => mul_nonneg (hr.nonneg _) ((h a.1).weights.nonneg _), ?_⟩,
    fun a => (h a.1).length a.2, ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [← mul_sum, (h _).weights.total, mul_one, hr.total]
  · intro x hx
    rw [wordMass_mixture]
    calc
      _ ≤ ∑ i, r i * (C * p x) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h i).less x hx) (hr.nonneg i)
      _ = _ := by rw [← sum_mul, hr.total, one_mul]
  · intro x hx
    rw [wordMass_mixture, mul_sum]
    calc
      _ = ∑ i, r i * p x := by rw [← sum_mul, hr.total, one_mul]
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro i _
        rw [mul_left_comm C (r i)]
        exact mul_le_mul_of_nonneg_left ((h i).more x hx) (hr.nonneg i)

abbrev BlockWord (α : Type*) (b j : ℕ) := Fin (b * j) → α

def blockWeight (p : List α → ℝ) (b j : ℕ) := marginal p (b * j)

def splitWord (b N : ℕ) (a : Split (BlockWord α b) N) : List α :=
  List.ofFn a.2.1 ++ List.ofFn a.2.2

theorem WordSource.split [Fintype α] (h : WordSource p C) (b : ℕ) {N : ℕ}
    (hN : 0 < N) :
    ComparableDraw p C (b * N) (splitWeight (blockWeight p b) N) (splitWord b N) := by
  have hr : Weights (fun _ : Fin N => (N:ℝ)⁻¹) := by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hN).ne']
  refine ComparableDraw.mixture hr
    (fun i => pairWeight (blockWeight p b (i.val+1)) (blockWeight p b (N - (i.val+1))))
    (fun _ a => List.ofFn a.1 ++ List.ofFn a.2) ?_ h.one_le
  intro i
  have hi := ComparableDraw.append h (h.exact_draw (b*(i.val+1)))
    (h.exact_draw (b*(N - (i.val+1))))
  rw [one_mul, one_mul, ← Nat.mul_add, Nat.add_sub_of_le i.isLt] at hi
  exact hi

end DependentRotations.Mixing
