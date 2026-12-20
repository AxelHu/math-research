import SeparatedIndicators.Loads

/-!
One matching law for every local support requirement. A general
nonempty pattern is bounded from below by its first one or two
loads. This theorem quantifies over all eligible labels and scales.
-/

noncomputable section
namespace SeparatedIndicators.Window
open Finset

def matched {α : Type} (E : ℕ → α → Prop) (V : ℕ → ℝ) (t w : ℝ)
    (i : ℕ) : α → ℝ :=
  load (E (i-1)) (E i) (w*V (i-1)) t w (V i)

theorem certificate (n : ℕ) (V B θ : ℕ → ℝ) {t w : ℝ}
    (hw : 0 ≤ w) (ht : w^2+2*w*t = 1)
    (hz : θ 0 = 0) (hend : θ n = 0)
    (hp : ∀ i ≤ n, 0 ≤ θ i ∧ θ i ≤ 1/6)
    (hv : ∀ i ≤ n, 0 ≤ V i)
    (hb : ∀ i, 1 ≤ i → i ≤ n →
      B i = V i + θ (i-1)*(w*V (i-1)) - t*(θ i*(w*V i)))
    (ha : ∀ i < n, θ i*(V (i+1)-t*V i) = 0)
    (h1 : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ B i-(w+t)*(θ i*(w*V i)))
    (hm : ∀ i j, 1 ≤ i → i+2 ≤ j → j ≤ n → 0 < θ i →
      ∃ Θ : ℝ, θ i ≤ Θ ∧ 1 ≤ B i-Θ*(w*((w+t)*V i)) ∧
        w^2*(B j)^2/2 ≤ 4/5*Θ*V j) :
    ∃ (α : Type) (_ : Fintype α) (π : α → ℝ) (E : ℕ → α → Prop),
      (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧
      (∀ i ≤ n, chance π (E i) = θ i) ∧
      (∀ i < n, ∀ a, E i a → ¬E (i+1) a) ∧
      chance π (E n) = 0 ∧
      (∀ i, 1 ≤ i → i ≤ n → 1 ≤ ∑ a, π a*matched E V t w i a) ∧
      (∀ i, 1 ≤ i → i < n → B i ≤ ∑ a,
        π a*max (matched E V t w i a) (w*matched E V t w (i+1) a)) ∧
      ∀ i j, 1 ≤ i → i+2 ≤ j → j ≤ n → ∀ x s : ℝ, 0 ≤ x → x ≤ w^2 →
        s ≤ B i → s ≤ Real.sqrt (1+x^2*(B j)^2) →
        s ≤ ∑ a, π a*max (matched E V t w i a) (x*matched E V t w j a) := by
  obtain ⟨α,inst,π,E,hπ,hs,hmarg,hsep,hjoint⟩ := path_law n θ hz hp
  have hmean (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ n) :
      B i = V i + chance π (E (i-1))*(w*V (i-1)) - t*(chance π (E i)*(w*V i)) := by
    rw [hmarg _ (by omega),hmarg i hu,hb i hi hu]
  have disj (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ n) :
      ∀ a, E (i-1) a → ¬E i a := by
    simpa only [Nat.sub_add_cancel hi] using hsep (i-1) (by omega)
  refine ⟨α,inst,π,E,hπ,hs,hmarg,hsep,(hmarg n le_rfl).trans hend,?_,?_,?_⟩
  · intro i hi hu
    refine load_single hs (hmean i hi hu) ?_
    rw [hmarg i hu]
    exact h1 i hi hu
  · intro i hi hu
    simp only [matched,Nat.add_sub_cancel]
    refine load_next hπ hs (disj i hi hu.le) (hsep i hu) ht (hmean i hi hu.le) ?_
    rw [hmarg i hu.le]
    exact ha i hu
  · intro i j hi hij hj x s hx hx' hfull hgap
    have hu : i ≤ n := by omega
    by_cases he : 0 < θ i
    · obtain ⟨Θ,hθ,hc,hm'⟩ := hm i j hi hij hj he
      refine load_gap hπ hs (disj i hi hu) ht ?_ (hmean i hi hu) ?_ hc (hv i hu)
        (mul_nonneg hw (hv _ (by omega))) (mul_nonneg hw (hv _ (by omega)))
        hx (hv j hj) ?_ hfull hgap
      · rw [hmarg i hu]
        exact hjoint i j (by omega) hj
      · rw [hmarg i hu]
        exact hθ
      · exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hx' (sq_nonneg (B j))) (by norm_num)).trans hm'
    · have h0 := (le_of_not_gt he).antisymm (hp i hu).1
      have heq : ∑ a, π a * matched E V t w i a = B i := by
        unfold matched load
        rw [singleton_mean hs (hmean i hi hu),hmarg i hu,h0]
        ring
      refine hfull.trans (heq.ge.trans ?_)
      exact sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hπ a))

end SeparatedIndicators.Window
