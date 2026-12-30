module

public import FourGame.Main
public import FourAnalysis.Corrected

@[expose] public section

noncomputable section

namespace FourXor

open FourGame FourAnalysis

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {J K : Pairing G}
  {B : Fin 4 → Pairing G} {k : ℕ}

/-- After arbitrary repolarization, each cross pairing still has a large image. -/
def Gap (D : Diagonal G) (J K : Pairing G) (k : ℕ) : Prop :=
  ∀ P Q : Pairing G,
    (∀ x y, alt P x y = J x y) → (∀ x y, alt Q x y = K x y) →
    ∃ L : Pairing G, (∀ x y, P x (D.M y) - Q x y = L x y) ∧
      2 ^ k ≤ Nat.card (Set.range L)

lemma readouts [Finite G] (D : Diagonal G) {i j : Fin 4} (h : i ≠ j) :
    Coordinates (D.questions i) (D.questions j) := D.independent h

lemma lift_u (h : Coordinates D.u D.v) (x : G) :
    h.lift x = (x,x) := by
  apply Prod.ext
  · rw [D.fst_eq, h.first_lift, h.second_lift, map_zero, sub_zero]
  · rw [D.snd_eq, h.first_lift, h.second_lift, add_zero]

lemma lift_v (h : Coordinates D.u D.v) (y : G) :
    h.symm.lift y = (-D.M y,y) := by
  apply Prod.ext
  · rw [D.fst_eq, h.symm.first_lift, h.symm.second_lift, zero_sub]
  · rw [D.snd_eq, h.symm.first_lift, h.symm.second_lift, zero_add]

lemma cross_total (h : Coordinates D.u D.v) (x y : G) :
    (D.table B).total (h.lift x) (h.symm.lift y) =
      -(B 0 x (D.M y)) + B 1 x y := by
  rw [Table.total_four]
  change B 0 _ _ + B 1 _ _ - B 2 (D.u _) (D.u _) - B 3 (D.v _) (D.v _) = _
  rw [h.symm.second_lift, h.second_lift, map_zero, map_zero, sub_zero]
  rw [lift_u h, lift_v h]
  simp

lemma corrected_alt (P : Pairing G) {p : G → ℂ} (hp : Quadratic p) (x y : G) :
    alt (P - polar hp) x y = alt P x y := by
  simp only [alt, AddMonoidHom.sub_apply, polar_symm hp y x]
  abel

theorem large_rank [Fintype G] (h : Coordinates D.u D.v)
    (P : (D.table B).Phases)
    (hb : ∀ i x y, alt (B i) x y = D.forms J K i x y)
    (hg : Gap D J K k) {p t : G → ℂ} (hp : Quadratic p) (ht : Quadratic t) :
    RankAtLeast h (twist (AddMonoidHom.fst G G) (AddMonoidHom.snd G G)
      (phase ∘ P.q) p t) k := by
  obtain ⟨L,hl,hr⟩ := hg (B 0 - polar hp) (B 1 - polar ht)
    (fun x y => (corrected_alt _ hp x y).trans (hb 0 x y))
    (fun x y => (corrected_alt _ ht x y).trans (hb 1 x y))
  have he (f : G →+ UnitAddCircle) : (∀ y, f y = 0) ↔ f = 0 := by
    exact ⟨fun e => AddMonoidHom.ext e, fun h y => h ▸ rfl⟩
  have hq := refinement_quadratic P.law
  apply rank_of_pairing h (quadratic_twist _ _ hq hp ht) L (fun f y => f y) he _ hr
  intro x y
  rw [polar_twist hq hp ht, refinement_polar P.law, cross_total h, ← hl]
  rw [lift_u h, lift_v h]
  change _ + (polar hp x (-D.M y) + polar ht x y) = _
  simp only [map_neg, AddMonoidHom.sub_apply]
  abel

end FourXor
