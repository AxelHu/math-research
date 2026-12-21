import PhaseDetection.GlueClassify

/-!
# Reversal and the shorter absolute-value bound

When minus one is nonsquare, reversing the two tables of a probe lets a
single additional block supply every coefficient, including nonsquares.
-/

namespace PhaseDetection

open Refinement

variable {F V J I : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {X Y : I → V}

theorem reverse_match {π τ : J → Equiv.Perm I} (hm : Match L π τ X Y) :
    Match L (fun j => (π j).symm) (fun j => (τ j).symm) Y X := by
  intro j i
  constructor
  · simpa using (hm j ((π j).symm i)).1.symm
  · simpa using (hm j ((τ j).symm i)).2.symm

namespace Glue

variable {a : QuadraticForm F V → F}

/-- The input signal appears in the output at known row indices.
Re-anchoring these rows preserves the normalization. -/
def Probe.reverse [Fintype I] (P : Probe L I a) : Probe L I (fun Q => -a Q) where
  first j := (P.first j).symm
  second j := (P.second j).symm
  col := P.col
  lo := (P.first P.col).symm P.lo
  hi := (P.first P.col).symm P.hi
  X := translate (- P.Y ((P.first P.col).symm P.lo)) P.Y
  Y := translate (- P.Y ((P.first P.col).symm P.lo)) P.X
  valid := (reverse_match P.valid).translate_rows _
  zero := neg_add_cancel _
  one := by
    have lo := (P.valid P.col ((P.first P.col).symm P.lo)).1
    have hi := (P.valid P.col ((P.first P.col).symm P.hi)).1
    simp only [Equiv.apply_symm_apply, P.zero, P.one, map_zero] at lo hi
    simp only [translate, map_add, map_neg, lo, hi, neg_zero, zero_add]
  response := by
    intro Q U W hm
    have h : Match L P.first P.second W U := reverse_match hm
    have hd := P.response Q W U h
    have flip : defect Q U W = -defect Q W U := (neg_sub _ _).symm
    rw [flip, hd]
    simp only [signal, (hm P.col P.hi).1, (hm P.col P.lo).1, neg_mul]

theorem Available.neg {n : ℕ} (ha : Available L n a) :
    Available L n (fun Q => -a Q) := by
  obtain ⟨k, hk, ⟨P⟩⟩ := ha
  exact ⟨k, hk, ⟨P.reverse⟩⟩

private theorem signed_square [Fintype F] [DecidableEq F]
    (hm : ¬IsSquare (-1 : F)) (x : F) :
    (∃ s : F, x = s ^ 2) ∨ ∃ s : F, -x = s ^ 2 := by
  by_cases hx : IsSquare x
  · exact Or.inl ((isSquare_iff_exists_sq _).mp hx)
  right
  have hn : x ≠ 0 := by
    rintro rfl
    exact hx IsSquare.zero
  apply (isSquare_iff_exists_sq _).mp
  apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hn)).mp
  rw [← neg_one_mul x, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hm,
    quadraticChar_neg_one_iff_not_isSquare.mpr hx, neg_one_mul, neg_neg]

section

variable {p : ℕ} [Fact p.Prime] {V J : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable {L : J → V →ₗ[ZMod p] ZMod p} {n : ℕ}

theorem Available.mix_linear {a b : QuadraticForm (ZMod p) V → ZMod p}
    (ha : Available L n a) (hb : Available L n b)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hm : ¬IsSquare (-1 : ZMod p)) (u : ZMod p) :
    Available L (2*n + rows p) (fun Q => a Q + b Q*u) := by
  rw [two_mul]
  rcases signed_square hm u with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [hs]
    exact ha.mix hb hinj hodd h s
  have e : (fun Q => a Q + b Q*u) = (fun Q => a Q + -b Q*s^2) := by
    funext Q
    rw [← hs, neg_mul_neg]
  rw [e]
  exact ha.mix hb.neg hinj hodd h s

variable [Fintype V] {ψ : AddChar (ZMod p) ℂ} {Q R : QuadraticForm (ZMod p) V}

/-- For p congruent to three modulo four, one signed square parameter
tests all possible linear combinations of two coefficients. -/
theorem family_of_norm_signed {A : Type*}
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hm : ¬IsSquare (-1 : ZMod p)) (hψ : ψ.IsPrimitive)
    (f : A → QuadraticForm (ZMod p) V → ZMod p) (hf : ∀ i, Available L n (f i))
    (agree : Agree L ψ Q R (2*n + rows p) (‖·‖)) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∀ i, f i R = u * f i Q := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    obtain ⟨k, hk⟩ := hodd
    omega
  apply (Mixing.zero_family_iff (fun i => f i Q) (fun i => f i R)).mp
  intro i j s t
  obtain ⟨k, hk, ⟨P⟩⟩ := (hf i).mix_linear (hf j) hinj hodd h hm (s^2 + t^2)
  have he := (P.norm_moment_iff hF hψ Q R).mp (agree k hk P.first P.second)
  simpa only [mul_add, add_assoc] using he

variable [Fintype J]

theorem norm_iff_signed (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hm : ¬IsSquare (-1 : ZMod p)) (hψ : ψ.IsPrimitive)
    (domain : (Hidden L Q ∧ Hidden L R) ∨ 3 ≤ n) (hn : Complete L n) :
    Agree L ψ Q R (2*n + rows p) (‖·‖) ↔
      ∃ u : ZMod p, u ≠ 0 ∧ Invisible L (R - u • Q) := by
  constructor
  · intro agree
    obtain ⟨u, hu, hs⟩ := family_of_norm_signed hinj hodd h hm hψ
      (fun a : {a // Available L n a} => a.val) (fun a => a.property) agree
    exact ⟨u, hu, invisible_of_scale hinj h domain hn (fun a ha => hs ⟨a, ha⟩)⟩
  · rintro ⟨u, hu, he⟩
    exact agree_norm_of_scale hu he _

theorem even_iff_signed {d : ℕ} (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (hm : ¬IsSquare (-1 : ZMod p)) (hψ : ψ.IsPrimitive)
    (domain : (Hidden L Q ∧ Hidden L R) ∨ 3 ≤ n) (hn : Complete L n)
    (hd : Even d) (hd0 : d ≠ 0) :
    Agree L ψ Q R (2*n + rows p) (· ^ d) ↔
      ∃ u : ZMod p, u ≠ 0 ∧ Invisible L (R - u • Q) := by
  constructor
  · intro agree
    exact (norm_iff_signed hinj hodd h hm hψ domain hn).mp
      (fun k hk π τ => norm_eq_of_pow_eq hd0 (agree k hk π τ))
  · rintro ⟨u, hu, he⟩
    exact agree_even_of_scale hu hd he _

end

end Glue

end PhaseDetection
