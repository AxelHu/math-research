module

public import PricePolar.Approx

/-! Approximation of joint relations by exact integer tables. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]
variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]
variable {n d : ℕ}
variable {p : ℕ} [hp : Fact p.Prime]


def localTable (G : Type*) [AddCommGroup G] (p : ℕ) [Fact p.Prime] :=
  mapRingHom G (Int.castRingHom ℤ_[p])

def redTable (G : Type*) [AddCommGroup G] (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  mapRingHom G (PadicInt.toZModPow (p := p) n)

theorem red_local (x : Table ℤ G) :
    redTable G p n (localTable G p x) = modTable G (p^n) x := by
  induction x using table_ind with
  | point v => simp only [localTable,modTable,redTable,pt,mapRingHom_single,map_one]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul c x hx =>
    simp only [localTable,modTable,redTable,scalar_change,Int.coe_castRingHom,map_intCast] at hx ⊢
    rw [hx]

variable {ι : Type*}

def observe (L : ι → G →+ H) : Table ℤ G →ₗ[ℤ] (ι → Table ℤ H) :=
  AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk' (fun x i => push ℤ (L i) x)
    (by intro x y; ext i; simp)

theorem observe_apply (L : ι → G →+ H) (x : Table ℤ G) (i : ι) :
    observe L x i = push ℤ (L i) x := rfl

omit hp in
theorem correction [Fintype ι] [Fintype H] (L : ι → G →+ H) (s : ℕ) :
    ∃ n : ℕ, ∀ z : Table ℤ G,
      (∀ i, modTable H (p^(s+n)) (push ℤ (L i) z) = 0) →
      ∃ v : Table ℤ G, ∀ i, push ℤ (L i) (z - (p^s : ℕ) • v) = 0 := by
  obtain ⟨n,hn⟩ := remove_error (observe L) p s
  refine ⟨n,fun z hz => ?_⟩
  choose y hy using fun i => mod_dvd _ (hz i)
  obtain ⟨v,hv⟩ := hn z y (by funext i; exact hy i)
  exact ⟨v,fun i => congrFun hv i⟩

theorem approximate_split {ι : Type*} [Fintype ι] [Fintype G] [Fintype H]
    (L : ι → (Fin n → G) →+ H) (s : ℕ)
    (x : Table ℤ G) (z : Table ℤ_[p] (Fin n → G))
    (h : polar ℤ_[p] n z = localTable G p x)
    (hz : ∀ i, push ℤ_[p] (L i) z = 0) :
    ∃ u : Table ℤ (Fin n → G), (∀ i, push ℤ (L i) u = 0) ∧
      ∃ y, x - polar ℤ n u = (p^s : ℕ) • y := by
  obtain ⟨r,hr⟩ := correction (p := p) L s
  obtain ⟨w,hw⟩ := mod_surjective (p^(s+r)) (redTable _ p (s+r) z)
  have hw0 (i : ι) : modTable H (p^(s+r)) (push ℤ (L i) w) = 0 := by
    unfold modTable at hw ⊢
    rw [push_change,hw]
    unfold redTable
    rw [← push_change,hz,map_zero]

  have he : modTable G (p^(s+r)) (x - polar ℤ n w) = 0 := by
    rw [map_sub,← red_local (p := p) (n := s+r),← h]
    unfold modTable at hw ⊢
    unfold redTable at hw ⊢
    rw [polar_change,polar_change,hw,sub_self]
  obtain ⟨t,ht⟩ := mod_dvd _ he
  obtain ⟨v,hv⟩ := hr w hw0
  refine ⟨_,hv,(p^r : ℕ) • t + polar ℤ n v,?_⟩
  rw [map_sub,map_nsmul,sub_sub_eq_add_sub,add_sub_right_comm,ht,pow_add,mul_smul,smul_add]

end PhasePrices.Polar
