import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith

/-! Supermodular maximization on a lattice of finite height. No
finiteness of the ground set and no semicontinuity is needed. -/

namespace OrbitFlags

variable {L : Type*} [Lattice L]

def Super (f : L → ℝ) : Prop := ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y)

structure Greatest (f : L → ℝ) (a b z : L) : Prop where
  left : a ≤ z
  right : z ≤ b
  bound : ∀ x, a ≤ x → x ≤ b → f x ≤ f z
  largest : ∀ x, a ≤ x → x ≤ b → f z ≤ f x → x ≤ z

theorem greatest_aux (r : L → ℕ) (hr : StrictMono r)
    (f : L → ℝ) (hf : Super f) (n : ℕ) (a b : L) (hab : a ≤ b)
    (hn : r b < r a + n) : ∃ z, Greatest f a b z := by
  induction n generalizing a b with
  | zero =>
    have := hr.monotone hab
    omega
  | succ n ih =>
    by_cases hb : ∀ x, a ≤ x → x ≤ b → f x ≤ f b
    · exact ⟨b, hab, le_rfl, hb, fun _ _ h _ => h⟩
    by_cases ha : ∀ x, a < x → x ≤ b → f x < f a
    · refine ⟨a, le_rfl, hab, ?_, ?_⟩
      · intro x hx hxb
        rcases hx.eq_or_lt with h|h
        · rw [h]
        · exact (ha x h hxb).le
      · intro x hx hxb hfx
        rcases hx.eq_or_lt with h|h
        · exact h.ge
        · exact ((ha x h hxb).not_ge hfx).elim
    push Not at hb ha
    obtain ⟨y, hay, hyb, hby⟩ := hb
    obtain ⟨w, haw, hwb, hwa⟩ := ha
    obtain ⟨x, hax, hxb, hxa⟩ : ∃ x, a < x ∧ x < b ∧ f a ≤ f x := by
      rcases hwb.eq_or_lt with he|hlt
      · subst w
        have h := hwa.trans_lt hby
        exact ⟨y, lt_of_le_of_ne hay (fun e => h.ne (congrArg f e)),
          lt_of_le_of_ne hyb (fun e => hby.ne (congrArg f e.symm)), h.le⟩
      · exact ⟨w,haw,hlt,hwa⟩
    obtain ⟨z,hz⟩ := ih a x hax.le (by have := hr hxb; omega)
    have haz : a < z := by
      refine lt_of_le_of_ne hz.left fun he => ?_
      have le := hz.largest x hax.le le_rfl (he ▸ hxa)
      exact hax.not_ge (he.symm ▸ le)
    obtain ⟨u,hu⟩ := ih z b (hz.right.trans hxb.le) (by have := hr haz; omega)
    have lift (v : L) (hav : a ≤ v) : f v ≤ f (v ⊔ z) := by
      have h := hz.bound (v ⊓ z) (le_inf hav hz.left) (inf_le_right.trans hz.right)
      linarith [hf v z]
    have hub (v : L) (hvb : v ≤ b) : v ⊔ z ≤ b := sup_le hvb (hz.right.trans hxb.le)
    refine ⟨u, hz.left.trans hu.left, hu.right, ?_, ?_⟩
    · exact fun v hv hvb => (lift v hv).trans (hu.bound _ le_sup_right (hub v hvb))
    · intro v hv hvb huv
      exact le_sup_left.trans (hu.largest _ le_sup_right (hub v hvb) (huv.trans (lift v hv)))

theorem greatest (r : L → ℕ) (hr : StrictMono r)
    (f : L → ℝ) (hf : Super f) {a b : L} (hab : a ≤ b) : ∃ z, Greatest f a b z :=
  greatest_aux r hr f hf (r b + 1) a b hab (by omega)

end OrbitFlags
