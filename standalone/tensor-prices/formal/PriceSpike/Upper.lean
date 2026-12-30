module

public import PriceSpike.Basis

/-! The sharp elementary-abelian bound for the ordinary degree of
functions killed by a fixed power of p. The coefficient group need
not be finite. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spike

open PhasePrices.Polar Finset
open scoped Classical

variable {G A ι : Type*} [AddCommGroup G] [AddCommGroup A]
  {p n k D : ℕ} [hp : Fact p.Prime] [Module (ZMod p) G]

omit hp in
private theorem repetitions [Fintype ι] (u : Fin n → ι)
    (h : Fintype.card ι * (p-1) < n) :
    ∃ i : ι, ∃ S : Finset (Fin n), S.card = p ∧ ∀ j ∈ S, u j = i := by
  have hb : ∃ i : ι, p ≤ (univ.filter fun j => u j = i).card := by
    by_contra! hlt
    have hsum := sum_le_card_nsmul univ
      (fun i => (univ.filter fun j => u j = i).card) (p-1)
      (fun i _ => Nat.le_sub_one_of_lt (hlt i))
    have he : (∑ i, (univ.filter fun j => u j = i).card) = n := by
      simpa using sum_card_fiberwise_eq_card_filter univ univ u
    apply h.not_ge
    simpa [he] using hsum
  obtain ⟨i,hi⟩ := hb
  obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq hi
  exact ⟨i,S,hcard,fun j hj => (mem_filter.mp (hs hj)).2⟩

private theorem subword_mem (v : Fin n → G) (S : Finset (Fin n)) :
    (∏ i ∈ S, step ℤ (v i)) ∈ aug ℤ G ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Ideal.mul_mem_mul (step_mem _) ih

variable [Fintype G]

/-- Once the digit capacity is exceeded, extract p and lose only p−1
differences, because the quotient of a p-fold direction has zero mass. -/
theorem carry_power (b : Module.Basis (Fin D) (ZMod p) G) (hn : D*(p-1) < n) :
    aug ℤ G ^ n ≤ Ideal.span {(p : Table ℤ G)} * aug ℤ G ^ (n-(p-1)) := by
  apply basis_power_le b
  intro u
  obtain ⟨i,S,hs,he⟩ := repetitions u (by rwa [Fintype.card_fin])
  obtain ⟨y,hy,hp'⟩ := step_prime (p := p) (b i)
  have hu : S ⊆ (univ : Finset (Fin n)) := subset_univ _
  have hpS : p ≤ n := by simpa [hs] using card_le_card hu
  have hw : (∏ j ∈ S, step ℤ (b (u j))) = step ℤ (b i) ^ p := by
    rw [prod_congr rfl (show ∀ j ∈ S, step ℤ (b (u j)) = step ℤ (b i)
      from fun j hj => by rw [he j hj]),prod_const,hs]
  rw [← prod_sdiff hu,hw,hp',nsmul_eq_mul,mul_left_comm]
  apply Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
  have h : n-(p-1) = (univ \ S).card+1 := by
    rw [card_sdiff_of_subset hu,card_univ,Fintype.card_fin,hs]
    have := hp.out.pos
    omega
  rw [h,pow_succ]
  exact Ideal.mul_mem_mul (subword_mem (fun j => b (u j)) _) hy

/-- Nilpotence modulo p^k, with an explicit index depending only on
dimension, characteristic and torsion level. -/
theorem elementary_power (b : Module.Basis (Fin D) (ZMod p) G) (hk : 0 < k) :
    aug ℤ G ^ ((D+k-1)*(p-1)+1) ≤ Ideal.span {(↑(p^k : ℕ) : Table ℤ G)} := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k with
  | zero =>
    simp only [Nat.succ_eq_add_one,zero_add,add_tsub_cancel_right,pow_one]
    exact (carry_power b (Nat.lt_succ_self _)).trans Ideal.mul_le_left
  | succ k ih =>
    have he : (D+k.succ.succ-1)*(p-1)+1 = (D+k.succ-1)*(p-1)+1+(p-1) := by
      rw [show D+k.succ.succ-1 = D+k.succ-1+1 by omega,add_mul,one_mul]
      omega
    rw [he]
    have h : D*(p-1) < (D+k.succ-1)*(p-1)+1+(p-1) := by
      have := Nat.mul_le_mul_right (p-1) (show D ≤ D+k.succ-1 by omega)
      omega
    refine (carry_power b h).trans ?_
    rw [Nat.add_sub_cancel,pow_succ' p k.succ,Nat.cast_mul,← Ideal.span_singleton_mul_span_singleton]
    exact mul_le_mul_right ih _

theorem degree_of_torsion_basis (b : Module.Basis (Fin D) (ZMod p) G) (hk : 0 < k)
    (f : G → A) (hf : p^k • f = 0) :
    DegreeLT ((D+k-1)*(p-1)+1) f := by
  apply (degree_iff _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp (elementary_power b hk hx)
  rw [← nsmul_eq_mul,map_nsmul,← LinearMap.smul_apply,← eval_nsmul_phase,hf]
  have hzero : eval (0 : G → A) = 0 := eval_ext fun _ => rfl
  rw [hzero,LinearMap.zero_apply]

theorem degree_of_torsion (hcard : Fintype.card G = p^D) (hk : 0 < k)
    (f : G → A) (hf : p^k • f = 0) :
    DegreeLT ((D+k-1)*(p-1)+1) f := by
  have hd := Module.card_eq_pow_finrank (K := ZMod p) (V := G)
  rw [ZMod.card,hcard] at hd
  obtain rfl := (Nat.pow_right_inj hp.out.one_lt).mp hd
  exact degree_of_torsion_basis (Module.finBasis (ZMod p) G) hk f hf

end PhasePrices.Spike
