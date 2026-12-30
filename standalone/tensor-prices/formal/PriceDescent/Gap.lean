module

public import PriceDescent.Degree

/-! Descent for an integral relation represented by a lift *up to a higher
augmentation power*. Neither the lift nor the remainder need be integral. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {n d : ℕ}

/-- Preserve an augmentation power when reducing coefficients additively.
A product of literal differences is the polarization of a single point. -/
theorem addCoeff_power {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (e : R →+ ZMod N) {x : Table R G} (hx : x ∈ aug R G ^ (n+1)) :
    ∃ y ∈ aug ℤ G ^ (n+1), modTable G N y = addCoeff G e x := by
  suffices h : ∀ c : R, ∃ y ∈ aug ℤ G ^ (n+1),
      modTable G N y = addCoeff G e (c • x) by
    simpa only [one_smul] using h 1
  refine power_ind n (P := fun a => ∀ c : R, ∃ y ∈ aug ℤ G ^ (n+1),
    modTable G N y = addCoeff G e (c • a)) ?_ ?_ ?_ hx
  · intro a b ha hb c
    obtain ⟨u,hu,he⟩ := ha c
    obtain ⟨v,hv,hf⟩ := hb c
    exact ⟨u+v,add_mem hu hv,by rw [smul_add,map_add,map_add,he,hf]⟩
  · intro a b hb c
    rw [smul_smul]
    exact hb _
  · intro v c
    refine ⟨polar ℤ (n+1) (single v ((e c).val : ℤ)),polar_mem _,?_⟩
    unfold modTable
    rw [polar_change,mapRingHom_single,← polar_pt,← polar_scale,addCoeff_polar]
    congr 1
    change single v _ = AddMonoidAlgebra.map e (c • pt R v)
    simp only [pt,smul_single',mul_one,map_single,Int.coe_castRingHom,Int.cast_natCast,
      ZMod.natCast_zmod_val]

variable {ι : Type*} [Fintype ι] [Nonempty ι] [Fintype G] [Fintype H]
variable {p : ℕ} [hp : Fact p.Prime]

/-- Integral descent with an uncontrolled higher-order term. The error at
precision |G|^n already lies in the (n+1)-st augmentation power because
its augmentation vanishes. -/
theorem witt_integral_gap {K : Type*} [CommRing K] [CharP K p]
    (L : ι → G →+ H) (hcard : ∃ s : ℕ, Fintype.card G = p^s)
    {x : Table ℤ G} (hx : ∀ i, push ℤ (L i) x = 0)
    {z : Table (WittVector p K) (Fin d → G)}
    (hz : ∀ i, push (WittVector p K) (axes d (L i)) z = 0)
    (he : mapRingHom G (Int.castRingHom (WittVector p K)) x -
      polar (WittVector p K) d z ∈ aug (WittVector p K) G ^ (n+1)) :
    ∃ u : Table ℤ (Fin d → G), (∀ i, push ℤ (axes d (L i)) u = 0) ∧
      x - polar ℤ d u ∈ aug ℤ G ^ (n+1) := by
  obtain ⟨s,hs⟩ := hcard
  obtain ⟨k,hk⟩ := residue_precision (fun i => axes d (L i)) p (s*n)
  obtain ⟨e,he1⟩ := witt_additive_residue (p := p) K k
  obtain ⟨y,hy,hey⟩ := addCoeff_power e he
  have hmod : polar (ZMod (p^k)) d (addCoeff _ e z) = modTable G (p^k) (x-y) := by
    rw [map_sub,hey,map_sub,addCoeff_cast e he1,addCoeff_polar]
    unfold modTable
    rw [sub_sub_cancel]
  obtain ⟨u,hu,w,hw⟩ := hk (x-y) (addCoeff _ e z)
    (fun i => by rw [← addCoeff_push,hz,map_zero]) hmod
  refine ⟨u,hu,?_⟩
  rw [sub_right_comm] at hw
  have hwaug : w ∈ aug ℤ G := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have ha : x - polar ℤ d u ∈ aug ℤ G := by
      rw [mem_aug, show (0 : G →+ G) = (0 : H →+ G).comp (L i) by ext; simp,
        ← push_push,map_sub,hx,polar_push,hu,map_zero,sub_zero,map_zero]
    have h : x - polar ℤ d u - y ∈ aug ℤ G :=
      sub_mem ha (Ideal.pow_le_self (Nat.succ_ne_zero n) hy)
    rw [hw,mem_aug,map_nsmul] at h
    exact mem_aug.mpr ((smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hp.out.ne_zero))
  have herror : (p^(s*n) : ℕ) • w ∈ aug ℤ G ^ (n+1) := by
    rw [pow_mul,← hs,← mul_weight hwaug,pow_succ']
    exact Ideal.mul_mem_mul hwaug (Ideal.pow_mem_pow weight_aug _)
  rw [sub_eq_iff_eq_add.mp hw]
  exact add_mem herror hy

/-- If every balanced integral table of order n admits a Witt lift modulo
the next power, a local d-th difference rules out minimal degree exactly n.
The given lower-order representative is not part of the lift data. -/
theorem witt_relative_gap {A : Type*} [AddCommGroup A] [IsDivisibleBy A ℕ]
    (K : Type*) [CommRing K] [CharP K p] (L : ι → G →+ H)
    (hcard : ∃ s : ℕ, Fintype.card G = p^s)
    (hs : ∀ x ∈ aug ℤ G ^ n, (∀ i, push ℤ (L i) x = 0) →
      ∃ z : Table (WittVector p K) (Fin d → G),
        (∀ i, push (WittVector p K) (axes d (L i)) z = 0) ∧
        mapRingHom G (Int.castRingHom (WittVector p K)) x -
          polar (WittVector p K) d z ∈ aug (WittVector p K) G ^ (n+1))
    (f : G → A) (hf : Local (fun i => axes d (L i)) (dd d f))
    (hrep : ∃ h : G → A, Local L h ∧ DegreeLT (n+1) (f-h)) :
    ∃ h : G → A, Local L h ∧ DegreeLT n (f-h) := by
  apply (representative_iff L f).mpr
  intro x hx hb
  obtain ⟨z,hz,he⟩ := hs x hx hb
  obtain ⟨u,hu,hrem⟩ := witt_integral_gap L hcard hb hz he
  have hbal (i : ι) : push ℤ (L i) (x - polar ℤ d u) = 0 := by
    rw [map_sub,hb,polar_push,hu,map_zero,sub_zero]
  have h := (representative_iff L f).mp hrep _ hrem hbal
  rwa [map_sub,← eval_dd,observe_kills_local hf u hu,sub_zero] at h

end PhasePrices.Polar
