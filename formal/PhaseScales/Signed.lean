import PhaseDetection.Reverse
import Mathlib.Tactic.IntervalCases

/-!
# Four signed blocks at a common readout

The coefficients A+B and A-B are implemented as differences of squares.
The binary wiring depends on their integer sizes alone. In particular
the row bound does not use the size of the ambient field.
-/

namespace PhaseScales

open PhaseDetection PhaseDetection.Glue PhaseDetection.Refinement

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {j : J} {m n : ℕ}
variable {a b : QuadraticForm F V → F}

/-- An available probe with its signal prescribed at the named readout. -/
def Anchored (L : J → V →ₗ[F] F) (j : J) (n : ℕ) (a : QuadraticForm F V → F) : Prop :=
  ∃ k ≤ n, ∃ P : Probe L (Fin k) a, P.col = j

theorem Anchored.neg (h : Anchored L j n a) : Anchored L j n (fun Q => -a Q) := by
  obtain ⟨k,hk,P,hP⟩ := h
  exact ⟨k,hk,P.reverse,hP⟩

theorem Anchored.mono (h : Anchored L j n a) (hn : n ≤ m) : Anchored L j m a := by
  obtain ⟨k,hk,P,hP⟩ := h
  exact ⟨k,hk.trans hn,P,hP⟩

private def baseProbe (hinj : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (x : V) (hx : L j x = 1) : Probe L (Fin 2) (fun _ => 0) where
  first _ := Equiv.refl _
  second _ := Equiv.refl _
  col := j
  lo := 0
  hi := 1
  X := ![0,x]
  Y := ![0,x]
  valid _ _ := ⟨rfl,rfl⟩
  zero := rfl
  one := hx
  response := by
    intro Q U W hm
    have hw : W = U := funext fun k => hinj _ _ (fun i => (hm i k).1)
    rw [hw, defect, sub_self, zero_mul]

def wireCost (z : ℤ) := bitCost (Nat.log 2 z.natAbs)

def pairCost (z : ℤ) := wireCost (z + 1) + wireCost (z - 1)

def signedBound (h : ℕ) := 14 + 24 * Nat.log 2 (h + 1)

theorem Anchored.attach (ha : Anchored L j n a) (hb : Anchored L j m b)
    (hinj : ∀ x y, (∀ i, L i x = L i y) → x = y) (hj : AddColumn L j) (z : ℤ) :
    Anchored L j (n + m + wireCost z) (fun Q => a Q + b Q * (z : F)^2) := by
  obtain ⟨k,hk,P,hP⟩ := ha
  obtain ⟨l,hl,B,hB⟩ := hb
  obtain ⟨R,hs,hR⟩ := hj.binary _ z.natAbs (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
  have hsize : R.card ≤ wireCost z := hs
  have link : ∀ g, Respects L R g → g B.col (z.natAbs : F) = z.natAbs * g P.col 1 := by
    rw [hP,hB]
    exact hR
  have he : (z.natAbs : F) ^ 2 = (z : F) ^ 2 := by
    rcases le_total 0 z with h | h
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg, neg_sq]
  obtain ⟨C,_,hc,_⟩ := Glue.join hinj P B (z.natAbs : F) R link
  rw [← he]
  refine ⟨_, ?_, C.reindex (Fintype.equivFin _).symm, hc.trans hP⟩
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
  omega

theorem Anchored.pair (ha : Anchored L j n a) (hb : Anchored L j m b)
    (hinj : ∀ x y, (∀ i, L i x = L i y) → x = y) (hj : AddColumn L j) (z : ℤ) :
    Anchored L j (n + 2 * m + pairCost z) (fun Q => a Q + 4 * b Q * (z : F)) := by
  have h := (ha.attach hb hinj hj (z+1)).attach hb.neg hinj hj (z-1)
  have he :
      (fun Q => a Q + b Q * (↑(z+1 : ℤ) : F)^2 + -b Q * (↑(z-1 : ℤ) : F)^2) =
      (fun Q => a Q + 4 * b Q * (z : F)) := by
    funext Q
    push_cast
    ring
  rw [he] at h
  exact h.mono (by unfold pairCost; omega)

private theorem wireCost_bound {h : ℕ} {z : ℤ} (hz : z.natAbs ≤ 2 * h + 1) :
    wireCost z ≤ 3 * Nat.log 2 (h + 1) + 5 := by
  have hu := Nat.lt_pow_succ_log_self Nat.one_lt_two (h + 1)
  have hh : z.natAbs < 2 ^ ((Nat.log 2 (h + 1)).succ + 1) := by
    rw [pow_succ]
    omega
  have := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) hh
  unfold wireCost bitCost
  split <;> omega

/-- The four blocks use twelve rows and their initial reference pair uses
two. The shared digits in the binary construction absorb the extra bit
potentially needed by a sum or difference of the two coefficients. -/
theorem four_cost (a b : ℤ) :
    2 + 2 * 3 + pairCost (a + b) + 2 * 3 + pairCost (a - b) ≤
      signedBound (max a.natAbs b.natAbs) := by
  let h := max a.natAbs b.natAbs
  by_cases hsmall : h ≤ 2
  · unfold h at hsmall
    have h₁ : -2 ≤ a := by omega
    have h₂ : a ≤ 2 := by omega
    have h₃ : -2 ≤ b := by omega
    have h₄ : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> decide
  have he : 2 ≤ Nat.log 2 (h+1) :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by norm_num; omega)
  have ha : a.natAbs ≤ h := le_max_left _ _
  have hb : b.natAbs ≤ h := le_max_right _ _
  have h₁ := wireCost_bound (h := h) (z := a+b+1) (by omega)
  have h₂ := wireCost_bound (h := h) (z := a+b-1) (by omega)
  have h₃ := wireCost_bound (h := h) (z := a-b+1) (by omega)
  have h₄ := wireCost_bound (h := h) (z := a-b-1) (by omega)
  change _ ≤ signedBound h
  unfold signedBound pairCost
  omega

/-- Two three-row probes at a common anchor suffice for a bounded signed
integer linear combination of their sum and their difference. -/
theorem signed_four (ha : Anchored L j 3 a) (hb : Anchored L j 3 b)
    (hinj : ∀ x y, (∀ i, L i x = L i y) → x = y) (hj : AddColumn L j)
    (x : V) (hx : L j x = 1) (u v : ℤ) :
    Anchored L j (signedBound (max u.natAbs v.natAbs))
      (fun Q => 4 * a Q * ((u : F) + v) + 4 * b Q * ((u : F) - v)) := by
  have h₀ : Anchored L j 2 (fun _ => 0) := ⟨2, le_rfl, baseProbe hinj x hx, rfl⟩
  have h := ((h₀.pair ha hinj hj (u+v)).pair hb hinj hj (u-v)).mono (four_cost u v)
  simpa only [zero_add, Int.cast_add, Int.cast_sub] using h

end PhaseScales
