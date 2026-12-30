module

public import PriceSpike.Witness

/-! The detected top product reduces to a nonzero constant on every
input point. Descent gives an actual integral relation on the joint
letter list, valid for arbitrary circle-valued local corrections. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spike

open PhasePrices.Polar PhasePrices.Witt AddMonoidAlgebra Finset
open scoped Classical

variable {p a d : ℕ} [hp : Fact p.Prime]
variable {K G H I J : Type*} [Field K] [Fintype K] [CharP K p]
  [AddCommGroup G] [AddCommGroup H] [Fintype I] [Fintype G]

local notation "O" => WittVector p K
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

omit hp in
theorem mass_square (ha : Fintype.card K = p^a) : mass K K * mass K K = 0 := by
  have hc : (Fintype.card K : K) = 0 :=
    (CharP.cast_eq_zero_iff _ p _).mpr (by
      rw [ha]
      apply dvd_pow_self
      exact fun he => Fintype.one_lt_card.ne (by rw [ha,he,pow_zero]))
  calc
    _ = ∑ t : K, pt K t * mass K K := by rw [← sum_mul]; rfl
    _ = 0 := by
      simp only [pt_mass,sum_const,card_univ,← Nat.cast_smul_eq_nsmul K,hc,zero_smul]

theorem independent_mass (u : I → K →+ G)
    (hu : Function.Bijective (fun v : I → K => ∑ i, u i (v i))) :
    (∏ i, push K (u i) (mass K K)) = mass K G := by
  simp only [mass,map_sum,push_pt,Fintype.prod_sum (κ := fun _ : I => K),pt_total]
  exact Fintype.sum_equiv (Equiv.ofBijective _ hu) _ _ fun _ => rfl

omit [Fintype K] in
theorem mass_entry (b : G) : (mass K G).coeff b = 1 := by
  simp [mass,pt,Finsupp.single_apply]

theorem witness_socle (ha : Fintype.card K = p^a)
    (u : I → K →+ G) (hu : Function.Bijective (fun v : I → K => ∑ i, u i (v i)))
    (c : I → I) (hc : ∀ i, c (c i) = c i)
    (e : I → Digits p a → Fin d) (he : ∀ k, ∃ i j, e i j = k) :
    ∃ v : K, v ≠ 0 ∧ mapRingHom G ρ (polar O d (witness p u c e)) = v • mass K G := by
  obtain ⟨v,hv,heq⟩ := digitProduct_residue ha
  let x := fun i => v • push K (u i) (mass K K)
  have hx (i) : x i * x i = 0 := by
    simp only [x,smul_mul_assoc,mul_smul_comm,← map_mul,mass_square ha,map_zero,smul_zero]
  refine ⟨v ^ Fintype.card I,pow_ne_zero _ hv,?_⟩
  rw [witness_polar u c e he,map_prod]
  calc
    _ = ∏ i, centered c i x := by
      refine prod_congr rfl fun i _ => ?_
      unfold centered
      split <;> simp only [map_sub,push_change,heq,push_scale,x]
    _ = _ := by
      rw [centered_squares x hx c hc]
      simp only [x,prod_smul,prod_const,card_univ,independent_mass u hu]

variable {R : Type*} [CommRing R]

omit [Fintype K] [Fintype G] in
theorem pairing_spike (e : R →+* K) (b : G) (x : Table R G) :
    pairing e (spike b (1:K)) x = (mapRingHom G e x).coeff b := by
  induction x using table_ind with
  | point v =>
    rw [pairing_pt,pt,mapRingHom_single,map_one,coeff_single,Finsupp.single_apply]
    simp [spike,eq_comm]
  | add x y hx hy =>
    rw [map_add,hx,hy,map_add,coeff_add,add_apply]
  | smul r x hx =>
    rw [pairing_scale,hx,scalar_change,coeff_smul,smul_apply,smul_eq_mul]

variable [Fintype J] [Nonempty J]

omit [Fintype K] in
theorem spike_obstruction (L : J → G →+ H) (z : Table O (Fin d → G))
    (hb : ∀ j, push O (axes d (L j)) z = 0) (b : G)
    (hz : (mapRingHom G ρ (polar O d z)).coeff b ≠ 0)
    (t : UnitAddCircle) (ht : addOrderOf t = p) :
    ¬ Local (fun i => axes d (L i)) (dd d (spike b t)) := by
  let _ : CharZero O := witt_charZero
  have ha : z ∈ aug O (Fin d → G) ^ 1 := by
    obtain ⟨j⟩ := ‹Nonempty J›
    rw [pow_one,mem_aug,show (0 : (Fin d → G) →+ (Fin d → G)) =
      (0 : (Fin d → H) →+ (Fin d → G)).comp (axes d (L j)) from by ext; simp,
      ← push_push,hb,map_zero]
  obtain ⟨w,_,hw,hn⟩ := integral_detection ρ (fun j => axes d (L j))
    (dd d (spike b (1:K))) Nat.zero_lt_one ha hb (by rwa [pairing_dd,pairing_spike])
  intro hl
  have h0 := observe_kills_local hl w hw
  rw [eval_dd,eval_spike] at hn h0
  rw [zsmul_eq_mul,mul_one,Ne,CharP.intCast_eq_zero_iff K p] at hn
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero,ht] at h0
  exact hn h0

theorem centered_obstruction (ha : Fintype.card K = p^a)
    (u : I → K →+ G) (hu : Function.Bijective (fun v : I → K => ∑ i, u i (v i)))
    (c : I → I) (hc : ∀ i, c (c i) = c i)
    (L : J → G →+ H) (v : I → K →+ H) (l : J → I → K)
    (hv : ∀ i, v (c i) = v i)
    (hl : ∀ j i, (L j).comp (u i) = (v i).comp (scale (l j i)))
    (hh : ∀ j, ¬ ∀ i, l j i ≠ 0 ↔ c i = i)
    (hd : Fintype.card I * (a * (p-1)) = d)
    (b : G) (t : UnitAddCircle) (ht : addOrderOf t = p) :
    ¬ Local (fun j => axes d (L j)) (dd d (spike b t)) := by
  have hsize : Fintype.card (I × Digits p a) = Fintype.card (Fin d) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,hd]
  let eqv := Fintype.equivOfCardEq hsize
  let e := fun i j => eqv (i,j)
  have he (k) : ∃ i j, e i j = k := by
    obtain ⟨⟨i,j⟩,h⟩ := eqv.surjective k
    exact ⟨i,j,h⟩
  apply spike_obstruction L (witness p u c e)
    (fun j => witness_balanced ha u c hc e _ v _ hv (hl j) (hh j)) b _ t ht
  obtain ⟨x,hx,heq⟩ := witness_socle ha u hu c hc e he
  rwa [heq,coeff_smul,smul_apply,mass_entry,smul_eq_mul,mul_one]

end PhasePrices.Spike
