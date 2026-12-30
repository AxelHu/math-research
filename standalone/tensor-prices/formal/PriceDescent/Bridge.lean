module

public import PriceDescent.Gap
public import PriceDescent.Polarization

/-! Descent from one joint level to the next with an augmentation
constraint on both lifts. Exact balance is retained in every integral
column. Only the final error needs a prime-power correction. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra Finset

variable {G H R : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing R]
variable {ι : Type*} {n j : ℕ}

theorem addCoeff_scalar_int {N : ℕ} [NeZero N] (e : R →+ ZMod N) (c : R)
    (x : Table ℤ G) :
    addCoeff G e (c • mapRingHom G (Int.castRingHom R) x) =
      modTable G N ((e c).val • x) := by
  apply AddMonoidAlgebra.ext
  ext v
  change e ((c • mapRingHom G (Int.castRingHom R) x).coeff v) =
    Int.castRingHom (ZMod N) (((e c).val • x).coeff v)
  rw [coeff_scaled_int,map_zsmul,zsmul_eq_mul,coeff_smul,_root_.smul_apply,nsmul_eq_mul,
    map_mul,map_natCast,Int.coe_castRingHom,ZMod.natCast_zmod_val,mul_comm]

theorem balanced_residue [Fintype G] [Module.IsTorsionFree ℤ R]
    {N : ℕ} [NeZero N] (e : R →+ ZMod N) (L : ι → G →+ H)
    (hn : 0 < n) {x : Table R G} (hx : x ∈ aug R G ^ n)
    (hb : ∀ i, push R (L i) x = 0) :
    ∃ y ∈ aug ℤ G ^ n, (∀ i, push ℤ (L i) y = 0) ∧
      addCoeff G e x = modTable G N y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m,c,w,hw,hbal,rfl⟩ := balanced_power_columns L hx hb
  refine ⟨∑ i, (e (c i)).val • w i,?_,?_,?_⟩
  · exact Ideal.sum_mem _ fun i _ => nsmul_mem (hw i) _
  · intro i
    simp only [map_sum,map_nsmul,hbal,smul_zero,sum_const_zero]
  · simp only [map_sum,addCoeff_scalar_int]

variable [Fintype G] [Nonempty ι]

/-- Multiply in the original alphabet before adjoining j slots. The
power |G|^(j+n−1) suffices, independently of the observation groups. -/
theorem filtered_correction (L : ι → G →+ H) (hn : 0 < n)
    {y : Table ℤ G} (h : ∀ i, push ℤ (L i) y = 0) :
    ∃ z ∈ aug ℤ (Fin (j+1) → G) ^ n, (∀ i, push ℤ (axes (j+1) (L i)) z = 0) ∧
      polar ℤ (j+1) z = (Fintype.card G ^ (j + (n-1))) • y := by
  have hy : y ∈ aug ℤ G := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [mem_aug,show (0 : G →+ G) = (0 : H →+ G).comp (L i) by ext; simp,
      ← push_push,h,map_zero]
  let u := (Fintype.card G ^ (n-1)) • y
  have hu : u ∈ aug ℤ G ^ n := by
    unfold u
    rw [← mul_weight hy]
    have hmem := Ideal.mul_mem_mul hy (Ideal.pow_mem_pow (weight_aug (R := ℤ) (G := G)) (n-1))
    rw [← pow_succ',Nat.sub_add_cancel hn] at hmem
    exact hmem
  refine ⟨joined u (fun _ : Fin j => weight ℤ G),?_,?_,?_⟩
  · rw [joined_eq]
    exact Ideal.mul_mem_right _ _ (push_power _ hu)
  · intro i
    rw [joined_eq,map_mul,push_push,axes_slot,← push_push]
    unfold u
    rw [map_nsmul,h,smul_zero,map_zero,zero_mul]
  · rw [polar_joined (Ideal.pow_le_self hn.ne' hu) (fun _ => weight_aug),
      prod_const,card_univ,Fintype.card_fin,mul_weight (Ideal.pow_le_self hn.ne' hu),
      pow_add,mul_smul]

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
local notation "O" => WittVector p K

/-- Descend the complete split, keeping both the successor order and
the higher-power remainder. Even the remainder is exactly balanced. -/
theorem witt_filtered_bridge (L : ι → G →+ H)
    (hcard : ∃ s : ℕ, Fintype.card G = p^s) (hn : 0 < n)
    {x : Table ℤ G} (hx : ∀ i, push ℤ (L i) x = 0)
    {z : Table O (Fin (j+1) → G)} (hz : z ∈ aug O _ ^ n)
    (hb : ∀ i, push O (axes (j+1) (L i)) z = 0)
    {y : Table O (Fin j → G)} (hy : y ∈ aug O _ ^ (n+1))
    (ht : ∀ i, push O (axes j (L i)) y = 0)
    (he : mapRingHom G (Int.castRingHom O) x = polar O (j+1) z + polar O j y) :
    ∃ u ∈ aug ℤ (Fin (j+1) → G) ^ n, (∀ i, push ℤ (axes (j+1) (L i)) u = 0) ∧
      ∃ v ∈ aug ℤ (Fin j → G) ^ (n+1), (∀ i, push ℤ (axes j (L i)) v = 0) ∧
        x = polar ℤ (j+1) u + polar ℤ j v := by
  let : CharZero O := charZero_of_injective_ringHom (witt_int_injective K)
  obtain ⟨s,hs⟩ := hcard
  let k := s * (j + (n-1))
  obtain ⟨e,he1⟩ := witt_additive_residue (p := p) K k
  obtain ⟨u,hu,hbal,hmu⟩ := balanced_residue e (fun i => axes (j+1) (L i)) hn hz hb
  obtain ⟨v,hv,hbal',hmv⟩ := balanced_residue e (fun i => axes j (L i)) (Nat.succ_pos _) hy ht
  have hmod : modTable G (p^k) (x - (polar ℤ (j+1) u + polar ℤ j v)) = 0 := by
    have h := congrArg (addCoeff G e) he
    rw [addCoeff_cast e he1,map_add,addCoeff_polar,addCoeff_polar,hmu,hmv] at h
    unfold modTable at h ⊢
    rw [map_sub,map_add,polar_change,polar_change,h,sub_self]
  obtain ⟨b,hb'⟩ := mod_dvd _ hmod
  have hzero (i : ι) : push ℤ (L i) b = 0 := by
    have h : (p^k : ℕ) • push ℤ (L i) b = 0 := by
      rw [← map_nsmul,← hb',map_sub,map_add,hx,polar_push,polar_push,hbal,hbal',
        map_zero,map_zero,add_zero,sub_zero]
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨t,ht',htbal,hpt⟩ := filtered_correction (j := j) L hn hzero
  refine ⟨t+u,add_mem ht' hu,fun i => ?_,v,hv,hbal',?_⟩
  · rw [map_add,htbal,hbal,add_zero]
  · rw [map_add,hpt,hs,← pow_mul,add_assoc]
    exact sub_eq_iff_eq_add.mp hb'

/-- Reject a degree drop from n to a strictly smaller degree whenever
the filtered Witt split is available at the indicated joint order. -/
theorem witt_joint_gap [Fintype ι] {A : Type*} [AddCommGroup A] [IsDivisibleBy A ℕ]
    (K : Type*) [Field K] [CharP K p] (L : ι → G →+ H)
    (hcard : ∃ s : ℕ, Fintype.card G = p^s) (hn : 0 < n)
    (hs : ∀ x ∈ aug ℤ (Fin j → G) ^ n, (∀ i, push ℤ (axes j (L i)) x = 0) →
      ∃ z ∈ aug (WittVector p K) (Fin (j+1) → G) ^ n,
        (∀ i, push (WittVector p K) (axes (j+1) (L i)) z = 0) ∧
      ∃ y ∈ aug (WittVector p K) (Fin j → G) ^ (n+1),
        (∀ i, push (WittVector p K) (axes j (L i)) y = 0) ∧
        mapRingHom G (Int.castRingHom (WittVector p K)) (polar ℤ j x) =
          polar (WittVector p K) (j+1) z + polar (WittVector p K) j y)
    (f : G → A)
    (hnext : ∃ g, Local (fun i => axes (j+1) (L i)) g ∧ DegreeLT n (dd (j+1) f-g))
    (hrep : ∃ g, Local (fun i => axes j (L i)) g ∧ DegreeLT (n+1) (dd j f-g)) :
    ∃ g, Local (fun i => axes j (L i)) g ∧ DegreeLT n (dd j f-g) := by
  apply (representative_iff _ _).mpr
  intro x hx hb
  obtain ⟨z,hz,hz',y,hy,hy',he⟩ := hs x hx hb
  have hbal (i : ι) : push ℤ (L i) (polar ℤ j x) = 0 := by
    rw [polar_push,hb,map_zero]
  obtain ⟨u,hu,hu',v,hv,hv',h⟩ := witt_filtered_bridge L hcard hn hbal hz hz' hy hy' he
  rw [eval_dd,h,map_add,← eval_dd,← eval_dd,
    (representative_iff _ _).mp hnext u hu hu',(representative_iff _ _).mp hrep v hv hv',add_zero]

end PhasePrices.Polar
