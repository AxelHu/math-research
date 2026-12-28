module
public import CommutingLifts.CumulantsIntervals

/-!
# The six local congruences below a descending word
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Finset MvPolynomial Differences
open scoped Classical

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [CommRing K]
    (A : Stock V L) {E : V → V → Prop} {w : A.Word}
    {f : A.Word → MvPolynomial V K} {i j k : V}

/-- Edges for which both endpoints have already been assigned. -/
def Lower (E : V → V → Prop) (w : A.Word) (f : A.Word → MvPolynomial V K) :=
  ∀ i j, E i j → ∀ v, v < w → A.act v (swap i j) < w →
    X i - X j ∣ f v - f (A.act v (swap i j))

def val (w : A.Word) (f : A.Word → MvPolynomial V K) (σ : Perm V) := f (A.act w σ)

theorem link (hf : A.Lower E w f) (h : E i j) {σ : Perm V}
    (ha : A.act w σ < w) (hb : A.act w (σ * swap i j) < w) :
    X i - X j ∣ A.val w f σ - A.val w f (σ * swap i j) :=
  hf i j h _ ha hb

theorem through (hf : A.Lower E w f) (h : E i j) {σ τ : Perm V}
    (ht : σ * swap i j = τ) (ha : A.act w σ < w) (hb : A.act w τ < w) :
    X i - X j ∣ A.val w f σ - A.val w f τ := by
  subst τ
  exact A.link hf h ha hb

theorem lr (h : i < j) (t : j < k) (hi : A.read w j < A.read w i) :
    A.act w (swap i j * swap j k) < w := by
  apply A.before i
  · intro a ha
    rw [A.read_act,Perm.mul_apply,swap_apply_of_ne_of_ne (ha.trans h).ne
      (ha.trans (h.trans t)).ne,swap_apply_of_ne_of_ne ha.ne (ha.trans h).ne]
  · rwa [A.read_act,Perm.mul_apply,swap_apply_of_ne_of_ne h.ne (h.trans t).ne,
      swap_apply_left]

theorem rl (h : i < j) (t : j < k) (hi : A.read w k < A.read w i) :
    A.act w (swap j k * swap i j) < w := by
  apply A.before i
  · intro a ha
    rw [A.read_act,Perm.mul_apply,swap_apply_of_ne_of_ne ha.ne (ha.trans h).ne,
      swap_apply_of_ne_of_ne (ha.trans h).ne (ha.trans (h.trans t)).ne]
  · rwa [A.read_act,Perm.mul_apply,swap_apply_left,swap_apply_left]

theorem braid (h : i < j) (t : j < k) :
    swap i k * swap i j = swap i j * swap j k ∧
    swap i k * swap j k = swap j k * swap i j ∧
    swap i j * swap i k = swap j k * swap i j ∧
    swap j k * swap i k = swap i j * swap j k := by
  have hr : swap j k * swap i j * swap j k = swap i k := by
    rw [swap_mul_swap_mul_swap h.ne (h.trans t).ne,swap_comm]
  have hl : swap i j * swap j k * swap i j = swap i k := by
    rw [swap_comm i j,swap_comm j k,swap_mul_swap_mul_swap t.ne' (h.trans t).ne']
  have dl : swap i j * swap i j = (1 : Perm V) := swap_swap _ _
  have dr : swap j k * swap j k = (1 : Perm V) := swap_swap _ _
  exact ⟨by rw [← hl,mul_assoc _ (swap i j) (swap i j),dl,mul_one],
    by rw [← hr,mul_assoc _ (swap j k) (swap j k),dr,mul_one],
    by rw [← hl,← mul_assoc,← mul_assoc,dl,one_mul],
    by rw [← hr,← mul_assoc,← mul_assoc,dr,one_mul]⟩

/-- All six congruences below the descending word on three letters.
The edge joining the extreme positions is optional. -/
theorem hexagon (hf : A.Lower E w f) (h : i < j) (t : j < k)
    (h₁ : E i j) (h₂ : E j k) (hi : A.read w j < A.read w i)
    (hj : A.read w k < A.read w j) :
    let F := A.val w f
    let l := swap i j
    let r := swap j k
    let s := swap i k
    (X i - X j ∣ F r - F (r*l)) ∧ (X i - X j ∣ F s - F (l*r)) ∧
    (X j - X k ∣ F l - F (l*r)) ∧ (X j - X k ∣ F s - F (r*l)) ∧
    (E i k → (X i - X k ∣ F l - F (r*l)) ∧ (X i - X k ∣ F r - F (l*r))) := by
  have b := braid h t
  have hl := A.swap_lt h hi
  have hr := A.swap_lt t hj
  have hs := A.swap_lt (h.trans t) (hj.trans hi)
  have hlr := A.lr h t hi
  have hrl := A.rl h t (hj.trans hi)
  exact ⟨A.link hf h₁ hr hrl,A.through hf h₁ b.1 hs hlr,
    A.link hf h₂ hl hlr,A.through hf h₂ b.2.1 hs hrl,
    fun h₃ => ⟨A.through hf h₃ b.2.2.1 hl hrl,A.through hf h₃ b.2.2.2 hr hlr⟩⟩

end Stock

end Cumulants

end
end CommutingLifts
