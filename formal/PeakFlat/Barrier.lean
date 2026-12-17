import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed low-pass approximation and a decaying supersolution.
No positivity of the approximant away from the central region is assumed. -/

namespace PeakFlat

variable {X : Type*} (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))

/-- The best constant in the weighted negative-part estimate improves itself. -/
theorem neg_bound (pos : Monotone T) (h g : X → ℝ) {ε : ℝ}
    (he : 0 ≤ ε) (hh : ∀ x, 0 ≤ h x)
    (lower : ∃ A ≥ 0, ∀ x, -A * h x ≤ g x)
    (defect : ∀ x, |T g x - g x| ≤ ε * h x)
    (tail : ∀ x, 0 ≤ g x ∨ T h x ≤ h x / 4) :
    ∀ x, -(2*ε) * h x ≤ g x := by
  let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x, -a * h x ≤ g x}
  have ne : S.Nonempty := lower
  have lb : BddBelow S := ⟨0, fun _ ha => ha.1⟩
  have improve : ∀ a ∈ S, a / 4 + ε ∈ S := by
    intro a ha
    have ha0 := ha.1
    refine ⟨by linarith, fun x => ?_⟩
    rcases tail x with hg|ht
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hh x)) hg
    have hlo : (-a) • h ≤ g := ha.2
    have h1 := pos hlo x
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at h1
    linarith only [h1, mul_le_mul_of_nonneg_left ht ha0, (abs_le.mp (defect x)).2]
  have hbound : 4*(sInf S-ε) ≤ sInf S := by
    apply le_csInf ne
    intro a ha
    linarith only [csInf_le lb (improve a ha)]
  intro x
  by_cases hx : h x = 0
  · obtain ⟨a,ha⟩ := ne
    simpa only [hx, mul_zero] using ha.2 x
  have hp := lt_of_le_of_ne (hh x) (Ne.symm hx)
  have hmin : -g x / h x ≤ sInf S := by
    refine le_csInf ne fun a ha => (div_le_iff₀ hp).mpr ?_
    linarith only [ha.2 x]
  have hq : -g x / h x ≤ 2*ε := by linarith
  linarith only [(div_le_iff₀ hp).mp hq]

def guard (h g : X → ℝ) (ε : ℝ) := g + (4*ε) • h

/-- Separate the central and tail estimates, paying no fixed loss per iterate. -/
theorem barrier (pos : Monotone T) (h g : X → ℝ) {ε C : ℝ}
    (he : 0 ≤ ε) (hc : 0 ≤ C) (hh : ∀ x, 0 ≤ h x)
    (lower : ∃ A ≥ 0, ∀ x, -A * h x ≤ g x)
    (defect : ∀ x, |T g x - g x| ≤ ε * h x)
    (regions : ∀ x, (0 ≤ g x ∧ h x + 4*T h x ≤ C*g x) ∨ T h x ≤ h x / 4) :
    let G := guard h g ε
    (∀ x, 2*ε*h x ≤ G x) ∧
    (∀ x, T G x ≤ (1+C*ε)*G x) ∧
    (∀ x, T h x ≤ h x/2 + C*G x) := by
  have low := neg_bound T pos h g he hh lower defect
    (fun x => (regions x).imp_left And.left)
  have hg : ∀ x, 2*ε*h x ≤ guard h g ε x := by
    intro x
    simp only [guard, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [low x]
  have hn : ∀ x, 0 ≤ guard h g ε x :=
    fun x => le_trans (mul_nonneg (by linarith) (hh x)) (hg x)
  have up : ∀ x, T (guard h g ε) x ≤ (1+C*ε) * guard h g ε x := by
    intro x
    have ht : T (guard h g ε) x ≤ g x + ε*h x + 4*ε*T h x := by
      simp only [guard, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith only [(abs_le.mp (defect x)).2]
    have hG : guard h g ε x = g x + 4*ε*h x := rfl
    have hm := mul_nonneg he (hh x)
    rcases regions x with h1|h2
    · have hgx : g x ≤ guard h g ε x := by linarith only [hG,hm]
      linarith only [ht,hG,hm,mul_le_mul_of_nonneg_left h1.2 he,
        mul_le_mul_of_nonneg_left hgx (mul_nonneg hc he)]
    · linarith only [ht,hG,hm,mul_le_mul_of_nonneg_left h2 he,
        mul_nonneg (mul_nonneg hc he) (hn x)]
  refine ⟨hg,up, fun x => ?_⟩
  have ht0 : 0 ≤ T h x := by
    have h0 : (0 : X → ℝ) ≤ h := hh
    have hx := pos h0 x
    rwa [map_zero, Pi.zero_apply] at hx
  have hx := hh x
  rcases regions x with h1|h2
  · have hgx : g x ≤ guard h g ε x := by
      change g x ≤ g x + 4*ε*h x
      linarith only [mul_nonneg he hx]
    linarith only [ht0,hx,h1.2,mul_le_mul_of_nonneg_left hgx hc]
  · linarith only [h2,hx,mul_nonneg hc (hn x)]


/-- The prefactor in this iteration does not cost a power of the inverse
defect. The same order argument works for arbitrary state spaces. -/
theorem grow (pos : Monotone T) (h G : X → ℝ) {C L : ℝ}
    (hc : 0 ≤ C) (hl : 1 ≤ L) (hh : ∀ x, 0 ≤ h x) (hg : ∀ x, 0 ≤ G x)
    (hs : ∀ x, T G x ≤ L*G x) (ht : ∀ x, T h x ≤ h x/2+C*G x)
    (n : ℕ) :
    (∀ x, T^[n] G x ≤ L^n*G x) ∧
    (∀ x, T^[n] h x ≤ L^n*(h x+2*C*G x)) := by
  have hL : 0 ≤ L := by linarith
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero,one_mul, le_refl]
    exact ⟨fun _ => trivial, fun x => le_add_of_nonneg_right
      (mul_nonneg (by linarith only [hc] : 0 ≤ 2*C) (hg x))⟩
  | succ n ih =>
    have hL' := pow_nonneg hL n
    constructor
    · intro x
      rw [Function.iterate_succ_apply', pow_succ]
      have hi : T^[n] G ≤ (L^n) • G := ih.1
      have h0 := pos hi x
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at h0
      linarith only [h0,mul_le_mul_of_nonneg_left (hs x) hL']
    · intro x
      let U := T ^ n
      have HU : ∀ f, U f = T^[n] f := fun f => Module.End.pow_apply T n f
      have pU : Monotone U := by
        intro v w hv
        rw [HU,HU]
        exact pos.iterate n hv
      have hi : T h ≤ (1/2 : ℝ) • h + C • G := by
        intro y
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        linarith only [ht y]
      have h0 := pU hi x
      rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, HU, HU, HU] at h0
      rw [Function.iterate_succ_apply, pow_succ]
      have hpos := mul_nonneg hL' (add_nonneg (hh x)
        (mul_nonneg (show 0 ≤ 2*C by linarith) (hg x)))
      linarith only [h0,ih.2 x,mul_le_mul_of_nonneg_left (ih.1 x) hc,
        mul_le_mul_of_nonneg_left hl hpos,mul_nonneg hL' (hh x)]

end PeakFlat
