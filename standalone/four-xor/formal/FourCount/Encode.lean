module

public import FourCount.Near

@[expose] public section

open Module

namespace FourCount

noncomputable section

variable {n d s : ℕ}

abbrev Code (D Q : Submodule F (Space n)) (d : ℕ) :=
  (D →ₗ[F] Space n) × (Q →ₗ[F] Space n) ×
    (Space d →ₗ[F] Space n) × (Space n →ₗ[F] Space d)

lemma code_size (D Q : Submodule F (Space n)) (d : ℕ) :
    Nat.card (Code D Q d) =
      2 ^ (finrank F D * n + (finrank F Q * n + (d * n + n * d))) := by
  unfold Code
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod]
  simp only [card_space, Module.finrank_linearMap F F, dim_space, pow_add]

lemma encode (C : Mat n) (D Q : Submodule F (Space n))
    (hspan : (D ⊔ D.map (Matrix.toLin' C)) ⊔ Q = ⊤) :
    Nat.card (Near C d) ≤ Nat.card (Code D Q d) := by
  let T := Matrix.toLin' C
  let L (X : Near C d) := Matrix.toLin' X.val
  have fact (X : Near C d) :
      ∃ A : Space d →ₗ[F] Space n, ∃ B : Space n →ₗ[F] Space d,
        A.comp B = T.comp (L X) - (L X).comp T := by
    have h : finrank F (LinearMap.range (Matrix.toLin' (C * X.val - X.val * C))) ≤ d := by
      rw [dim_matrix_range]
      exact X.property
    rw [map_sub, toLin_mul, toLin_mul] at h
    exact narrow _ h
  choose A B h using fact
  let enc (X : Near C d) : Code D Q d :=
    ((L X).domRestrict D, (L X).domRestrict Q, A X, B X)
  have : Finite (Code D Q d) :=
    Nat.finite_of_card_ne_zero (by rw [code_size]; positivity)
  apply Nat.card_le_card_of_injective enc
  intro X Y hxy
  simp only [enc, Prod.mk.injEq] at hxy
  obtain ⟨h1,h2,ha,hb⟩ := hxy
  apply Subtype.ext
  apply Matrix.toLin'.injective
  apply encode_unique hspan h1 h2
  rw [← h, ← h, ha, hb]

lemma near_size {t : ℕ} (H C : Mat (32 * t)) (hH : IsUnit H)
    (hc : C.transpose * H + H * C = H) :
    Nat.card (Near C t) ≤ 2 ^ (832 * t * t) := by
  obtain ⟨D, hD, eD⟩ := exists_pair H C hH hc (8 * t) (by omega)
  obtain ⟨Q, hQ⟩ := (D ⊔ D.map (Matrix.toLin' C) : Submodule F (Space (32 * t))).exists_isCompl
  have hq := Submodule.finrank_add_eq_of_isCompl hQ
  rw [hD.dimension, eD, dim_space] at hq
  have eq : finrank F Q = 16 * t := by omega
  apply (encode C D Q hQ.sup_eq_top).trans
  rw [code_size, eD, eq]
  exact le_of_eq (congrArg (fun u : ℕ => 2 ^ u) (by ring))

end

end FourCount
