import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Taking a single residue class. No assumption that the two summands are distinct. -/

noncomputable section
namespace SidonSextics
open Polynomial

def Sidon (f : ℕ → ℤ) : Prop :=
  ∀ i j k l, f i + f j = f k + f l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

def CollisionWitness (f : ℤ → ℤ) (N : ℤ) (B : MvPolynomial (Fin 4) ℤ) : Prop :=
  ∀ x y z w : ℤ, N ≤ x → N ≤ y → N ≤ z → N ≤ w →
    f x + f y = f z + f w →
    ((x = z ∧ y = w) ∨ (x = w ∧ y = z)) ∨
      MvPolynomial.eval ![x,y,z,w] B = 0

def diagonal (B : MvPolynomial (Fin 4) ℤ) : ℤ[X] :=
  MvPolynomial.eval₂ C (fun _ => X) B

theorem diagonal_eval (B : MvPolynomial (Fin 4) ℤ) (a : ℤ) :
    (diagonal B).eval a = MvPolynomial.eval (fun _ => a) B := by
  change evalRingHom a (MvPolynomial.eval₂Hom C (fun _ => X) B) = _
  rw [MvPolynomial.map_eval₂Hom]
  have e : (evalRingHom a).comp (C : ℤ →+* ℤ[X]) = RingHom.id _ := by
    ext
    simp
  rw [e]
  have g : evalRingHom a X = a := eval_X
  simp only [g]
  rfl

theorem one_class {f : ℤ → ℤ} {N a : ℤ} {p : ℕ} {B : MvPolynomial (Fin 4) ℤ}
    (h : CollisionWitness f N B) (ha : N ≤ a) (hp : 0 < p)
    (he : ¬ (p : ℤ) ∣ (diagonal B).eval a) :
    Sidon (fun i => f (a + (p : ℤ) * i)) := by
  let g (i : ℕ) : ℤ := a + (p : ℤ) * i
  have hg (i : ℕ) : N ≤ g i := by
    apply ha.trans
    exact le_add_of_nonneg_right (by positivity)
  have gi : Function.Injective g := by
    intro i j hij
    exact Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (show (p : ℤ) ≠ 0 by positivity)
      (add_left_cancel hij))
  intro i j k l e
  rcases h _ _ _ _ (hg i) (hg j) (hg k) (hg l) e with ((⟨r,s⟩|⟨r,s⟩)|q)
  · exact .inl ⟨gi r,gi s⟩
  · exact .inr ⟨gi r,gi s⟩
  exfalso
  apply he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, diagonal_eval]
  let ι : ℤ →+* ZMod p := Int.castRingHom _
  have eq : ι ∘ (fun _ : Fin 4 => a) = ι ∘ ![g i,g j,g k,g l] := by
    funext x
    fin_cases x <;> simp [g,ι]
  change ι (MvPolynomial.eval (fun _ : Fin 4 => a) B) = 0
  rw [MvPolynomial.eval₂_comp, eq, ← MvPolynomial.eval₂_comp, q, map_zero]

theorem good_progressions {f : ℤ → ℤ} {N : ℤ} {B : MvPolynomial (Fin 4) ℤ}
    (h : CollisionWitness f N B) (hb : diagonal B ≠ 0) :
    ∃ M C : ℕ, ∀ p > M, p.Prime → ∃ E : Finset (ZMod p), E.card ≤ C ∧
      ∀ a : ℤ, N ≤ a → (a : ZMod p) ∉ E → Sidon (fun i => f (a + (p : ℤ) * i)) := by
  let g := diagonal B
  refine ⟨g.leadingCoeff.natAbs, g.natDegree, ?_⟩
  intro p hp hprime
  letI : Fact p.Prime := ⟨hprime⟩
  let ψ : ℤ →+* ZMod p := Int.castRingHom _
  have hg : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  have hred : g.map ψ ≠ 0 := by
    intro bad
    have eq := congrArg (fun h : (ZMod p)[X] => h.coeff g.natDegree) bad
    simp only [coeff_map, coeff_natDegree, coeff_zero] at eq
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd g.leadingCoeff p).mp eq
    have d := Int.natAbs_dvd_natAbs.mpr dv
    rw [Int.natAbs_natCast] at d
    exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hg) d)) hp
  refine ⟨(g.map ψ).roots.toFinset, ?_, ?_⟩
  · exact le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) natDegree_map_le)
  intro a ha hnot
  apply one_class h ha hprime.pos
  intro dv
  apply hnot
  rw [Multiset.mem_toFinset, mem_roots hred]
  change (g.map ψ).eval (ψ a) = 0
  rw [eval_map, eval₂_at_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv

end SidonSextics
