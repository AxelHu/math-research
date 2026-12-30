module

public import PricePolar.Descent

/-! A coefficient map need only be additive to preserve the observation and
mixed-difference maps. This permits all residue levels to be chosen independently. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Apply an additive map to coefficients, leaving the point labels unchanged. -/
def addCoeff (G : Type*) (e : R →+ S) : Table R G →+ Table S G :=
  AddMonoidHom.mk' (AddMonoidAlgebra.map e) (AddMonoidAlgebra.map_add e)

theorem addCoeff_push (e : R →+ S) (L : G →+ H) (x : Table R G) :
    addCoeff H e (push R L x) = push S L (addCoeff G e x) := by
  suffices h : ∀ c : R,
      addCoeff H e (push R L (c • x)) = push S L (addCoeff G e (c • x)) by
    simpa only [one_smul] using h 1
  induction x using table_ind with
  | point v =>
    intro c
    change AddMonoidAlgebra.map e (push R L (c • pt R v)) =
      push S L (AddMonoidAlgebra.map e (c • pt R v))
    simp only [pt,smul_single',push,mapDomainRingHom_apply,mapDomain_single,map_single]
  | add x y hx hy =>
    intro c
    rw [smul_add,map_add,map_add,hx,hy,map_add,map_add]
  | smul c x hx =>
    intro d
    rw [smul_smul,hx]

theorem addCoeff_polar (e : R →+ S) (n : ℕ) (x : Table R (Fin n → G)) :
    addCoeff G e (polar R n x) = polar S n (addCoeff (Fin n → G) e x) := by
  rw [polar_apply,polar_apply,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [neg_one_pow_eq_ite,neg_one_pow_eq_ite]
  split <;> simp only [one_mul, neg_mul, map_neg, addCoeff_push]

theorem addCoeff_cast (e : R →+ S) (he : e 1 = 1) (x : Table ℤ G) :
    addCoeff G e (mapRingHom G (Int.castRingHom R) x) = mapRingHom G (Int.castRingHom S) x := by
  have h : e.comp (Int.castRingHom R).toAddMonoidHom = (Int.castRingHom S).toAddMonoidHom := by
    apply AddMonoidHom.ext_int
    change e (Int.castRingHom R 1) = Int.castRingHom S 1
    rw [map_one,he,map_one]
  change AddMonoidAlgebra.map e (AddMonoidAlgebra.map (Int.castRingHom R).toAddMonoidHom x) =
    AddMonoidAlgebra.map (Int.castRingHom S).toAddMonoidHom x
  rw [map_map,h]

variable {p n : ℕ} [Fact p.Prime]

/-- Choose once the precision needed in a residue lift. This choice is
independent of the target and is therefore also useful for lifts with a remainder. -/
theorem residue_precision [Fintype G] [Fintype H] {ι : Type*} [Fintype ι]
    (L : ι → (Fin n → G) →+ H) (p : ℕ) [Fact p.Prime] (s : ℕ) :
    ∃ k : ℕ, ∀ (x : Table ℤ G) (z : Table (ZMod (p^k)) (Fin n → G)),
      (∀ i, push (ZMod (p^k)) (L i) z = 0) →
      polar (ZMod (p^k)) n z = modTable G (p^k) x →
      ∃ u : Table ℤ (Fin n → G), (∀ i, push ℤ (L i) u = 0) ∧
        ∃ y, x - polar ℤ n u = (p^s : ℕ) • y := by
  obtain ⟨t,ht⟩ := correction (p := p) L s
  refine ⟨s+t,fun x z hz he => ?_⟩
  obtain ⟨w,hw⟩ := mod_surjective (p^(s+t)) z
  unfold modTable at hw he
  have hw0 (i : ι) : modTable H (p^(s+t)) (push ℤ (L i) w) = 0 := by
    unfold modTable
    rw [push_change,hw,hz]
  have hwx : modTable G (p^(s+t)) (x - polar ℤ n w) = 0 := by
    unfold modTable
    rw [map_sub,polar_change,hw,he,sub_self]
  obtain ⟨u,hu⟩ := mod_dvd _ hwx
  obtain ⟨v,hv⟩ := ht w hw0
  refine ⟨_,hv,(p^t : ℕ) • u + polar ℤ n v,?_⟩
  rw [map_sub,map_nsmul,sub_sub_eq_add_sub,add_sub_right_comm,hu,pow_add,mul_smul,smul_add]

/-- First make the joint observations exactly zero over the integers. The
mixed-difference output then agrees with the desired integral table modulo
a prescribed power of the prime. -/
theorem approximate_of_residue [Fintype G] [Fintype H] {ι : Type*} [Fintype ι]
    (L : ι → (Fin n → G) →+ H) (s : ℕ)
    (red : ∀ k : ℕ, ∃ e : R →+ ZMod (p^k), e 1 = 1)
    (x : Table ℤ G) (z : Table R (Fin n → G))
    (hz : ∀ i, push R (L i) z = 0)
    (he : polar R n z = mapRingHom G (Int.castRingHom R) x) :
    ∃ u : Table ℤ (Fin n → G), (∀ i, push ℤ (L i) u = 0) ∧
      ∃ y, x - polar ℤ n u = (p^s : ℕ) • y := by
  obtain ⟨k,hk⟩ := residue_precision L p s
  obtain ⟨e,he1⟩ := red k
  refine hk x (addCoeff _ e z) (fun i => ?_) ?_
  · rw [← addCoeff_push,hz,map_zero]
  · rw [← addCoeff_polar,he,addCoeff_cast e he1]
    rfl

end PhasePrices.Polar
