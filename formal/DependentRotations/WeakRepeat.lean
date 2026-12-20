import DependentRotations.WeakMixture

/-!
# Products of random cuts with an independent terminal marginal

The comparison constant is C^(2k) for k random cuts. The proof also
covers a zero-length terminal marginal and k = 0.
-/

noncomputable section
namespace DependentRotations.Mixing

variable {α U V : Type*}

def assemble (F : U → List α) (G : V → List α) :
    (k : ℕ) → (Fin k → U) × V → List α
  | 0, a => G a.2
  | k+1, a => F (a.1 0) ++ assemble F G k ((fun i => a.1 i.succ), a.2)

def noDraws (U V : Type*) : V ≃ (Fin 0 → U) × V where
  toFun v := (Fin.elim0, v)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

def consDraw (U V : Type*) (k : ℕ) :
    (U × (Fin k → U) × V) ≃ (Fin (k+1) → U) × V :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Fin.consEquiv (fun _ : Fin (k+1) => U)).prodCongr (Equiv.refl V))

theorem assemble_cons (F : U → List α) (G : V → List α) {k : ℕ}
    (a : U × (Fin k → U) × V) :
    assemble F G (k+1) (consDraw U V k a) = F a.1 ++ assemble F G k a.2 := by
  change assemble F G (k+1) (Fin.cons a.1 a.2.1, a.2.2) = _
  rw [assemble]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem consDraw_weight (p : U → ℝ) (q : V → ℝ) {k : ℕ}
    (a : U × (Fin k → U) × V) :
    pairWeight (tupleWeight p (k+1)) q (consDraw U V k a) =
      pairWeight p (pairWeight (tupleWeight p k) q) a := by
  change tupleWeight p (k+1) (Fin.consEquiv (fun _ => U) (a.1,a.2.1)) * q a.2.2 = _
  rw [tupleWeight_cons]
  exact mul_assoc _ _ _

variable [Fintype α] [Fintype U] [Fintype V]
  {p : List α → ℝ} {q : U → ℝ} {r : V → ℝ} {F : U → List α} {G : V → List α}
  {m t : ℕ} {C : ℝ}

theorem ComparableDraw.repeat (h : WordSource p C) (hF : ComparableDraw p C m q F)
    (hG : ComparableDraw p 1 t r G) (k : ℕ) :
    ComparableDraw p (C^(2*k)) (m*k+t)
      (pairWeight (tupleWeight q k) r) (assemble F G k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, pow_zero, Nat.mul_zero, Nat.zero_add]
    refine hG.reindex (noDraws U V) ?_ (fun _ => rfl)
    intro a
    simp [pairWeight, tupleWeight, noDraws]
  | succ k ih =>
    have hs := ComparableDraw.append h hF ih
    have he : C * C^(2*k) * C = C^(2*(k+1)) := by
      rw [Nat.mul_add, pow_add]
      ring
    rw [he, show m + (m*k+t) = m*(k+1)+t by ring] at hs
    exact hs.reindex (consDraw U V k) (consDraw_weight q r) (assemble_cons F G)

def mixedWord (b N k t : ℕ) :
    (Fin k → Split (BlockWord α b) N) × (Fin t → α) → List α :=
  assemble (splitWord b N) List.ofFn k

theorem WordSource.mixed (h : WordSource p C) (b k t : ℕ) {N : ℕ}
    (hN : 0 < N) : ComparableDraw p (C^(2*k)) (b*N*k+t)
      (mixedWeight (blockWeight p b) (marginal p t) N k) (mixedWord b N k t) :=
  ComparableDraw.repeat h (h.split b hN) (h.exact_draw t) k

theorem WordSource.fixed_length (h : WordSource p C) (b k m : ℕ)
    (hN : 0 < m / (b*k)) : ComparableDraw p (C^(2*k)) m
      (mixedWeight (blockWeight p b) (marginal p (m % (b*k))) (m / (b*k)) k)
      (mixedWord b (m / (b*k)) k (m % (b*k))) := by
  have hs := h.mixed b k (m % (b*k)) hN
  rw [show b * (m / (b*k)) * k = (b*k) * (m / (b*k)) by ring,
    Nat.div_add_mod] at hs
  exact hs

end DependentRotations.Mixing
