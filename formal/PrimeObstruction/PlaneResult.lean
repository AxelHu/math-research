import PrimeObstruction.PlaneLift

/-! # Degree p is necessary and sufficient on the prime plane -/

noncomputable section
namespace PrimeObstruction

open Finset Integral
variable {p : ℕ} [Fact p.Prime] {k : ℤ} {w : Signed (Row p)}

lemma plane_mod (hw : ∀ f, score w f = k * planeRelation f) :
    Multiplicity (k : ZMod p) w := by
  intro f
  have h := score_map (Int.castRingHom (ZMod p)) w (fun i => ((f i).val : ℤ))
  rw [hw] at h
  simpa [planeRelation, Function.comp_def] using h.symm

/-- Already the degree-p test over the prime field excludes every
    multiplicity prime to p. -/
theorem prime_dvd_of_through (hp : 2 < p)
    (hw : ∀ f, score w f = k * planeRelation f)
    (ht : ∀ a, Through (ZMod p) p (question a) w) : (p : ℤ) ∣ k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact field_obstruction hp (plane_mod hw) (fun a => (ht a).passes)

theorem prime_dvd_of_erases (hp : 2 < p) {l : List (Row p)}
    (hw : ∀ f, CayleyGame.alternating f l = k * planeRelation f)
    (ht : CayleyGame.Cancels question l) : (p : ℤ) ∣ k := by
  exact prime_dvd_of_through (w := signed true l) hp
    (fun f => (alternating_score l f).trans (hw f))
    (fun a => (erased_through _ (ht a) true p).map (Int.castRingHom (ZMod p)))

theorem plane_cutoff (hp : 2 < p) (c : ℕ) :
    (∃ l : List (Row p), Even l.length ∧
      (∀ f, CayleyGame.alternating f l = planeRelation f) ∧
      ∀ a, Through ℤ c (question a) (signed true l)) ↔ c < p := by
  constructor
  · rintro ⟨l,_,hw,ht⟩
    by_contra! h
    have ht' (a : Point p) : Through ℤ p (question a) (signed true l) :=
      fun L hn hl => ht a L hn (hl.trans h)
    have he := prime_dvd_of_through (k := 1) (w := signed true l) hp
      (fun f => by rw [alternating_score, hw, one_mul])
      (fun a => (ht' a).map (Int.castRingHom (ZMod p)))
    have hd : p ∣ 1 := by exact_mod_cast he
    exact (Fact.out : p.Prime).not_dvd_one hd
  · intro h
    obtain ⟨l,hl,hw,ht⟩ := plane_below (p := p)
    refine ⟨l,hl,hw,fun a L hn hd => ?_⟩
    exact ht a (L.map (basis ℤ)) (by simpa using hn)
      (by rw [List.length_map]; omega)

end PrimeObstruction
