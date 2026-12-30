module

public import PriceDescent.Products
public import PriceDescent.Monomial
public import PriceDescent.Uniform

/-! Alternating certificates for a path of scalar monomials. One coefficient
array per readout describes both sparse letters and matching edge letters. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra Finset

variable {K : Type*} [Field K] {B I : Type*} [Fintype B] [Fintype I]

/-- The scalar readout with the indicated coefficient vector. -/
def formOf {S : Type*} [Fintype S] (c : S → K) : (S → K) →+ K :=
  AddMonoidHom.mk' (fun v => ∑ i, c i * v i)
    (fun _ _ => by simp only [Pi.add_apply,mul_add,sum_add_distrib])

omit [Fintype B] [Fintype I] in
theorem formOf_single {S : Type*} [Fintype S] [DecidableEq S]
    (c : S → K) (i : S) :
    (formOf c).comp (AddMonoidHom.single (fun _ => K) i) = Witt.scale (c i) := by
  ext z
  change ∑ j, c j * (Pi.single i z : S → K) j = c i * z
  simp [Pi.single_apply]

/-- A block monomial with the specified Frobenius positions. -/
def blockValue (p : ℕ) (w : B → I → ℕ) (b : B) (x : B × I → K) : K :=
  ∏ i, x (b,i) ^ (p ^ w b i)

variable [DecidableEq B] [DecidableEq I]

def blockAxis (b : B) (i : I) : K →+ (B × I → K) :=
  AddMonoidHom.single (fun _ => K) (b,i)

omit [Fintype B] in
theorem blockAxis_total (b b' : B) (i : I) (v : I → K) :
    (∑ j, blockAxis b j (v j)) (b',i) = if b' = b then v i else 0 := by
  rw [Finset.sum_apply,sum_eq_single i]
  · change (Pi.single (b,i) (v i) : B × I → K) (b',i) = _
    simp [Pi.single_apply]
  · intro j _ h
    change (Pi.single (b,j) (v j) : B × I → K) (b',i) = 0
    simp [h.symm]
  · simp

variable {p : ℕ} [hp : Fact p.Prime] [Fintype K]

local notation "O" => WittVector p K
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

omit [Fintype B] in
theorem blockValue_pairing [Nonempty I] (w : B → I → ℕ) (b b' : B)
    (hw : ∀ i, p ^ w b i < Fintype.card K) :
    pairing ρ (blockValue p w b') (blockTable p (blockAxis b) (w b)) =
      if b' = b then (-1 : K) ^ Fintype.card I else 0 := by
  split
  · subst b'
    apply blockTable_detect _ _ _ hw
    intro v
    simp only [blockValue,blockAxis_total,ite_true]
  · rename_i h
    apply blockTable_vanish
    intro v
    obtain ⟨i⟩ := ‹Nonempty I›
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [blockAxis_total,ite_eq_right h,zero_pow (pow_pos hp.out.pos _).ne']

variable {a : ℕ}

/-- The readout is zero on every block monomial, or has matching values
on two consecutive blocks and zero values elsewhere. -/
def PathRow (p : ℕ) (w : Fin a → I → ℕ) (c : Fin a × I → K) : Prop :=
  (∀ b, blockValue p w b c = 0) ∨
    ∃ b t : Fin a, b.val + 1 = t.val ∧ blockValue p w b c = blockValue p w t c ∧
      ∀ k, k ≠ b → k ≠ t → blockValue p w k c = 0

def pathTable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (w : Fin a → I → ℕ) : Table (WittVector p K) (Fin a × I → K) :=
  ∑ b : Fin a, (-1 : WittVector p K) ^ b.val • blockTable p (blockAxis b) (w b)

theorem pathTable_mem (w : Fin a → I → ℕ) :
    pathTable p K w ∈ aug O (Fin a × I → K) ^ Fintype.card I := by
  unfold pathTable
  refine Ideal.sum_mem _ fun b _ => ?_
  rw [smul_unit]
  exact Ideal.mul_mem_left _ _ (blockTable_mem _ _)

theorem pathTable_detect [Nonempty I] (w : Fin a → I → ℕ) (b : Fin a)
    (hw : ∀ t i, p ^ w t i < Fintype.card K) :
    pairing ρ (blockValue p w b) (pathTable p K w) ≠ 0 := by
  rw [pathTable,map_sum,sum_eq_single b]
  · rw [pairing_scale,blockValue_pairing _ _ _ (hw b),ite_eq_left rfl,map_pow,map_neg,map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · intro j _ hj
    rw [pairing_scale,blockValue_pairing _ _ _ (hw j),ite_eq_right (Ne.symm hj),mul_zero]
  · simp

variable [CharP K p]

theorem pathTable_balanced (ha : Fintype.card K = p^a) (w : Fin a → I → ℕ)
    (he : ∀ b t, Witt.ExponentsEq K (∑ i, p ^ w b i) (∑ i, p ^ w t i))
    (c : Fin a × I → K) (hc : PathRow p w c) :
    push O (formOf c) (pathTable p K w) = 0 := by
  have hb (b : Fin a) :
      push O (formOf c) (blockTable p (blockAxis b) (w b)) =
        WittVector.teichmuller p (blockValue p w b c) • ∏ i, Witt.theta p K (p ^ w b i) :=
    blockTable_push _ _ _ (fun i => c (b,i)) (fun i => formOf_single c (b,i))
  rw [pathTable,map_sum]
  rcases hc with h | ⟨b,t,hnext,hpair,hmiss⟩
  · exact sum_eq_zero fun j _ => by
      rw [push_scale,hb,h,WittVector.teichmuller_zero,zero_smul,smul_zero]
  have hbt : b ≠ t := fun h => by rw [h] at hnext; omega
  rw [← sum_subset (subset_univ ({b,t} : Finset (Fin a))) (fun j _ hj => ?_)]
  · rw [sum_pair hbt,push_scale,push_scale,hb,hb,hpair,
      Witt.atoms_eq ha (w b) (w t) rfl (he b t),← hnext,pow_succ,
      mul_neg_one,neg_smul,add_neg_cancel]
  · simp only [mem_insert,mem_singleton,not_or] at hj
    rw [push_scale,hb,hmiss j hj.1 hj.2,WittVector.teichmuller_zero,zero_smul,smul_zero]

omit [Fintype K] [DecidableEq I] [CharP K p] in
theorem blockValue_miss (w : Fin a → I → ℕ) (b : Fin a) (c : Fin a × I → K)
    (h : ∃ i, c (b,i) = 0) : blockValue p w b c = 0 := by
  obtain ⟨i,hi⟩ := h
  apply prod_eq_zero (mem_univ i)
  rw [hi,zero_pow (pow_pos hp.out.pos _).ne']

omit [Fintype K] [DecidableEq I] [CharP K p] in
theorem PathRow.sparse (w : Fin a → I → ℕ) (c : Fin a × I → K)
    (hm : ∀ b, ∃ i, c (b,i) = 0) : PathRow p w c :=
  Or.inl fun b => blockValue_miss w b c (hm b)

omit [Fintype K] [DecidableEq I] [CharP K p] in
theorem PathRow.edge (w : Fin a → I → ℕ) (c : Fin a × I → K)
    (b t : Fin a) (hn : b.val + 1 = t.val)
    (he : blockValue p w b c = blockValue p w t c)
    (hm : ∀ s, s ≠ b → s ≠ t → ∃ i, c (s,i) = 0) : PathRow p w c :=
  Or.inr ⟨b,t,hn,he,fun s hb ht => blockValue_miss w s c (hm s hb ht)⟩

omit [CharP K p] [DecidableEq I] in
theorem exponents_of_mod [Nonempty I] (u v : I → ℕ)
    (h : (∑ i, p ^ u i) ≡ (∑ i, p ^ v i) [MOD Fintype.card K - 1]) :
    Witt.ExponentsEq K (∑ i, p ^ u i) (∑ i, p ^ v i) := by
  intro z
  by_cases hz : z = 0
  · have pos (t : I → ℕ) : 0 < ∑ i, p ^ t i :=
      sum_pos (fun _ _ => pow_pos hp.out.pos _) univ_nonempty
    rw [hz,zero_pow (pos u).ne',zero_pow (pos v).ne']
  · exact pow_eq_pow_of_modEq h (FiniteField.pow_card_sub_one_eq_one z hz)

omit [Fintype K] [DecidableEq I] in
theorem blockValue_degree (w : Fin a → I → ℕ) (b : Fin a) :
    DegreeLT (Fintype.card I + 1) (blockValue (K := K) p w b) :=
  degree_product (fun i => (iterateFrobenius K p (w b i)).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom (fun _ => K) (b,i))) univ (le_of_eq card_univ)

/-- Exact representative degree on every block. The family may contain
any combination of sparse and matched rows, with repetitions allowed. -/
theorem path_degree [Nonempty I] {J : Type*} [Fintype J]
    (ha : Fintype.card K = p^a) (w : Fin a → I → ℕ) (hw : ∀ t i, w t i < a)
    (he : ∀ b t, (∑ i, p ^ w b i) ≡ (∑ i, p ^ w t i) [MOD Fintype.card K - 1])
    (c : J → Fin a × I → K) (hc : ∀ j, PathRow p w (c j)) (b : Fin a) :
    ∃ ψ : K →+ UnitAddCircle, (∀ v, p • ψ v = 0) ∧
      DegreeLT (Fintype.card I + 1) (ψ ∘ blockValue p w b) ∧
      ¬ ∃ g, Local (fun j => formOf (c j)) g ∧
        DegreeLT (Fintype.card I) ((ψ ∘ blockValue p w b)-g) := by
  have hdeg (t : Fin a) (i : I) : p ^ w t i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hw t i)
  obtain ⟨ψ,hpψ,hψ⟩ := witt_no_lower_degree (fun j => formOf (c j)) (blockValue p w b)
    Fintype.card_pos (pathTable_mem w)
    (fun j => pathTable_balanced ha w (fun x y => exponents_of_mod _ _ (he x y)) (c j) (hc j))
    (pathTable_detect w b hdeg)
  exact ⟨ψ,hpψ,degree_character ψ (blockValue_degree _ _),hψ⟩

omit [DecidableEq I] in
/-- Prescribe the same multiplier on every block by changing one
coordinate per block. Their Frobenius positions may all be different. -/
theorem path_multiplier [Nonempty I] (w : Fin a → I → ℕ) (z : K) :
    ∃ v : Fin a × I → K, ∀ b, blockValue p w b v = z := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  choose t ht using fun b : Fin a =>
    Finite.surjective_of_injective (iterateFrobenius K p (w b i)).injective z
  refine ⟨fun r => if r.2 = i then t r.1 else 1,fun b => ?_⟩
  rw [blockValue,prod_eq_single i]
  · rw [ite_eq_left rfl]
    exact ht b
  · intro j _ hj
    rw [ite_eq_right hj,one_pow]
  · simp

omit [Fintype K] [DecidableEq I] [CharP K p] [Fact p.Prime] in
theorem blockValue_mul (w : Fin a → I → ℕ) (b : Fin a) (u v : Fin a × I → K) :
    blockValue p w b (u*v) = blockValue p w b u * blockValue p w b v := by
  simp only [blockValue,Pi.mul_apply,mul_pow,prod_mul_distrib]

omit [Fintype K] [DecidableEq I] [CharP K p] [Fact p.Prime] in
theorem PathRow.mul {w : Fin a → I → ℕ} {c v : Fin a × I → K} {z : K}
    (hc : PathRow p w c) (hv : ∀ b, blockValue p w b v = z) : PathRow p w (c*v) := by
  rcases hc with h | ⟨b,t,hn,he,hm⟩
  · exact Or.inl fun b => by rw [blockValue_mul,h,zero_mul]
  refine Or.inr ⟨b,t,hn,?_,fun j hb ht => ?_⟩
  · rw [blockValue_mul,blockValue_mul,he,hv,hv]
  · rw [blockValue_mul,hm j hb ht,zero_mul]

omit [Fintype K] in
theorem formOf_mul {S : Type*} [Fintype S] (c v : S → K) :
    (formOf c).comp (AddMonoidHom.mulLeft v) = formOf (c*v) := by
  ext x
  change ∑ i, c i * (v i * x i) = ∑ i, (c i * v i) * x i
  simp only [mul_assoc]

/-- The same conclusion for *every* nontrivial additive character. -/
theorem path_degree_all [Nonempty I] {J : Type*} [Fintype J]
    (ha : Fintype.card K = p^a) (w : Fin a → I → ℕ) (hw : ∀ t i, w t i < a)
    (he : ∀ b t, (∑ i, p ^ w b i) ≡ (∑ i, p ^ w t i) [MOD Fintype.card K - 1])
    (c : J → Fin a × I → K) (hc : ∀ j, PathRow p w (c j)) (b : Fin a)
    (ψ : K →+ UnitAddCircle) (hψ : ψ ≠ 0) :
    DegreeLT (Fintype.card I + 1) (ψ ∘ blockValue p w b) ∧
      ¬ ∃ g, Local (fun j => formOf (c j)) g ∧
        DegreeLT (Fintype.card I) ((ψ ∘ blockValue p w b)-g) := by
  have hdeg (t : Fin a) (i : I) : p ^ w t i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hw t i)
  refine ⟨degree_character ψ (blockValue_degree _ _),?_⟩
  refine witt_no_lower_degree_of_homogeneous _ _ Fintype.card_pos (pathTable_mem w) ?_
    (pathTable_detect w b hdeg) ψ hψ
  intro z
  obtain ⟨v,hv⟩ := path_multiplier (p := p) w z
  refine ⟨AddMonoidHom.mulLeft v,fun x => ?_,fun j => ?_⟩
  · change blockValue p w b (v*x) = z * blockValue p w b x
    rw [blockValue_mul,hv]
  · rw [formOf_mul]
    exact pathTable_balanced ha w (fun x y => exponents_of_mod _ _ (he x y)) _ ((hc j).mul hv)

end PhasePrices.Polar
