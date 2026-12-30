module

public import PriceDescent.Approx
public import PriceDescent.Residue
public import PricePolar.Integral

/-! Integral descent of a balanced lift. The observation groups need not be
vector spaces and no scalar-linearity assumption is made on their maps. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p r : ℕ} [hp : Fact p.Prime]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable [Fintype G] [Fintype H] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For a balanced integral table, an additive reduction of the coefficient
ring at each prime power suffices for exact descent. -/
theorem integral_split_of_residue {R : Type*} [CommRing R]
    (L : ι → G →+ H) (hcard : ∃ s : ℕ, Fintype.card G = p^s)
    (red : ∀ k : ℕ, ∃ e : R →+ ZMod (p^k), e 1 = 1)
    {x : Table ℤ G} (hx : ∀ i, push ℤ (L i) x = 0)
    {z : Table R (Fin (r+1) → G)}
    (hz : ∀ i, push R (axes (r+1) (L i)) z = 0)
    (he : polar R (r+1) z = mapRingHom G (Int.castRingHom R) x) :
    ∃ w : Table ℤ (Fin (r+1) → G), (∀ i, push ℤ (axes (r+1) (L i)) w = 0) ∧
      polar ℤ (r+1) w = x := by
  obtain ⟨s,hs⟩ := hcard
  obtain ⟨u,hu,y,hy⟩ := approximate_of_residue
    (fun i => axes (r+1) (L i)) (s*r) red x z hz he
  have hbal (i : ι) : push ℤ (L i) y = 0 := by
    have h0 : (p^(s*r) : ℕ) • push ℤ (L i) y = 0 := by
      rw [← map_nsmul,← hy,map_sub,hx,polar_push,hu,map_zero,sub_zero]
    exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨v,hv,hpolar⟩ := correction_table (d := r) L hbal
  refine ⟨v+u,fun i => ?_,?_⟩
  · rw [map_add,hv,hu,zero_add]
  · rw [map_add,hpolar,hs,← pow_mul,← hy,sub_add_cancel]

variable {K : Type*} [CommRing K] [CharP K p]

/-- A lift over the Witt ring of a characteristic-p field descends exactly
to an integral lift. Even the balancedness of the target follows from the
two identities over the Witt ring. -/
theorem witt_integral_split (L : ι → G →+ H)
    (hcard : ∃ s : ℕ, Fintype.card G = p^s)
    {x : Table ℤ G} {z : Table (WittVector p K) (Fin (r+1) → G)}
    (hz : ∀ i, push (WittVector p K) (axes (r+1) (L i)) z = 0)
    (he : polar (WittVector p K) (r+1) z =
      mapRingHom G (Int.castRingHom (WittVector p K)) x) :
    ∃ w : Table ℤ (Fin (r+1) → G), (∀ i, push ℤ (axes (r+1) (L i)) w = 0) ∧
      polar ℤ (r+1) w = x := by
  refine integral_split_of_residue L hcard (witt_additive_residue K) ?_ hz he
  intro i
  have hinj : Function.Injective (mapRingHom H (Int.castRingHom (WittVector p K))) :=
    AddMonoidAlgebra.map_injective _ (witt_int_injective K)
  apply hinj
  rw [push_change,← he,polar_push,hz,map_zero,map_zero]

/-- Equivalence of solvability of the two lift problems. -/
theorem witt_split_iff (K : Type*) [CommRing K] [CharP K p]
    (L : ι → G →+ H) (hcard : ∃ s : ℕ, Fintype.card G = p^s) (x : Table ℤ G) :
    (∃ z : Table (WittVector p K) (Fin (r+1) → G),
      (∀ i, push (WittVector p K) (axes (r+1) (L i)) z = 0) ∧
      polar (WittVector p K) (r+1) z = mapRingHom G (Int.castRingHom (WittVector p K)) x) ↔
    ∃ w : Table ℤ (Fin (r+1) → G), (∀ i, push ℤ (axes (r+1) (L i)) w = 0) ∧
      polar ℤ (r+1) w = x := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact witt_integral_split L hcard hz he
  · rintro ⟨w,hw,rfl⟩
    refine ⟨mapRingHom _ (Int.castRingHom _) w,fun i => ?_,?_⟩
    · rw [← push_change,hw,map_zero]
    · rw [polar_change]

end PhasePrices.Polar
