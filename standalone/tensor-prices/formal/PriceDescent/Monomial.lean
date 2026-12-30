module

public import PriceDescent.Detection

/-! Products of additive maps have the expected additive degree. We use
integral differences, also when the target field has small characteristic. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open Finset

variable {K G I : Type*} [Field K] [AddCommGroup G]

/-- Expand the effect of one translated argument. The term with all
factors left on the table will cancel against the untranslated term. -/
theorem eval_translate_product [DecidableEq I] (l : I → G →+ K) (s : Finset I)
    (a : G) (x : Table ℤ G) :
    eval (fun v => ∏ i ∈ s, l i v) (x * pt ℤ a) =
      ∑ t ∈ s.powerset, eval (fun v => ∏ i ∈ t, l i v) x * ∏ i ∈ s \ t, l i a := by
  induction x using table_ind with
  | point v =>
    simp only [← pt_sum,eval_pt,map_add]
    exact prod_add (fun i => l i v) (fun i => l i a) s
  | add x y hx hy =>
    simp only [add_mul,map_add,hx,hy,sum_add_distrib]
  | smul c x hx =>
    simp only [smul_mul_assoc,map_smul,hx,Finset.smul_sum]

/-- A monomial of n additive factors has degree at most n, also when
several factors are identical. -/
theorem degree_product (l : I → G →+ K) (s : Finset I) {n : ℕ} (hs : s.card ≤ n) :
    DegreeLT (n+1) (fun v => ∏ i ∈ s, l i v) := by
  classical
  induction n generalizing s with
  | zero =>
    have h : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    intro a v
    simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty,mul_one,step,mul_sub,
      ← pt_sum,map_sub,eval_pt,sub_self]
  | succ n ih =>
    intro a v
    let x := pt ℤ a * ∏ i : Fin (n+1), step ℤ (v i.succ)
    have hx : pt ℤ a * (∏ i, step ℤ (v i)) = x * step ℤ (v 0) := by
      rw [Fin.prod_univ_succ,mul_comm (step ℤ (v 0)),← mul_assoc]
    rw [hx,step,mul_sub,mul_one,map_sub,eval_translate_product,sum_eq_single s]
    · simp
    · intro t ht hts
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,hts⟩)
      have hz := ih t (by omega) a (fun i => v i.succ)
      change eval (fun u => ∏ i ∈ t, l i u) x = 0 at hz
      rw [hz,zero_mul]
    · simp

theorem degree_sum {A : Type*} [AddCommGroup A] {n : ℕ}
    (s : Finset I) (f : I → G → A) (h : ∀ i ∈ s, DegreeLT n (f i)) :
    DegreeLT n (fun x => ∑ i ∈ s, f i x) := by
  have he : eval (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, eval (f i) :=
    eval_ext fun x => by simp only [LinearMap.sum_apply,eval_pt]
  intro a v
  rw [he,LinearMap.sum_apply]
  exact sum_eq_zero fun i hi => h i hi a v

theorem degree_character {n : ℕ} (ψ : K →+ UnitAddCircle)
    {f : G → K} (hf : DegreeLT n f) : DegreeLT n (ψ ∘ f) := by
  intro a v
  rw [eval_character,hf a v,map_zero]

end PhasePrices.Polar
