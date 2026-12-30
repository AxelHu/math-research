module

public import PriceWitt.Matching

/-! Every slot-character slice of the full row monoid is local.
The row scalar may vanish. This distinguishes exponents 0 and q−1,
including for the field of two elements. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar.Full

open PhasePrices.Witt PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p a : ℕ} [hp : Fact p.Prime]

def coord (K : Type*) [Field K] (i : I) : (I → K) →* K :=
  Pi.evalMonoidHom (fun _ => K) i

def weight (K : Type*) [Field K] (p : ℕ) (w : I → ℕ) : (I → K) →* K where
  toFun c := ∏ i, c i ^ p ^ w i
  map_one' := by simp
  map_mul' _ _ := by simp [mul_pow,prod_mul_distrib]

omit hp in
theorem small_exponents {n m : ℕ} (hn : n < Fintype.card K) (hm : m < Fintype.card K)
    (h : ExponentsEq K n m) : n = m := by
  by_cases hn0 : n = 0
  · exact hn0.trans (h.zero.mp hn0).symm
  have hm0 := mt h.zero.mpr hn0
  have he := h.modEq.sub (show 1 ≤ n from by omega) (show 1 ≤ m from by omega)
    (Nat.ModEq.refl 1)
  have := he.eq_of_lt_of_lt (by omega) (by omega)
  omega

variable {e : DigitArray K I J} {k : J → ℕ} {w : I → ℕ}

omit hp in
theorem force_row (he : e.Admissible (coord K) (weight K p w) k) (i : I) :
    ExponentsEq K (e.row i) (p ^ w i) := by
  intro z
  have h := he.1 (fun t => if t = i then z else 1)
  change (∏ t, (if t = i then z else 1) ^ e.row t) =
    ∏ t, (if t = i then z else 1) ^ p ^ w t at h
  simpa [ite_pow] using h

def spike (hw : ∀ i, p ^ w i < Fintype.card K) (u : I → J) : DigitArray K I J :=
  fun t => if u t.1 = t.2 then ⟨p ^ w t.1,hw t.1⟩ else 0

omit hp in
theorem spike_selected (hw : ∀ i, p ^ w i < Fintype.card K) (u : I → J) :
    (spike hw u).Admissible (coord K) (weight K p w) k ↔ Fits K p w k u := by
  rw [DigitArray.Admissible,and_iff_right_of_imp]
  · simp [DigitArray.column,spike,apply_ite Fin.val,Fits]
  intro _ z
  simp [DigitArray.row,spike,apply_ite Fin.val,weight,coord]

theorem spike_length (hw : ∀ i, p ^ w i < Fintype.card K)
    (ha : ∀ i, w i < a) (u : I → J) :
    (spike hw u).length p a = Fintype.card I := by
  rw [DigitArray.length,Fintype.sum_prod_type]
  simp [spike,apply_ite Fin.val,apply_ite (digitWeight p a),digit_atom (ha _)]

omit hp in
theorem spike_value (hw : ∀ i, p ^ w i < Fintype.card K)
    (u : I → J) (x : J → I → K) :
    (spike hw u).value x = term p w u x := by
  rw [DigitArray.value,Fintype.prod_prod_type]
  simp [spike,apply_ite Fin.val,pow_ite,term]

omit [Fintype I] [Fintype J] in
theorem spike_injective (hw : ∀ i, p ^ w i < Fintype.card K) :
    Function.Injective (spike (J := J) hw) := by
  intro u v h
  funext i
  by_contra hne
  have he := congrArg (fun e => (e (i,u i) : Fin (Fintype.card K)).val) h
  simp [spike,Ne.symm hne,hp.out.ne_zero] at he

/-- At the minimum, every row pays for exactly one nonzero digit. -/
theorem spike_of_short (ha : Fintype.card K = p^a)
    (hw : ∀ i, p ^ w i < Fintype.card K)
    (he : e.Admissible (coord K) (weight K p w) k)
    (hl : e.length p a ≤ Fintype.card I) :
    ∃ u : I → J, e = spike hw u ∧ Fits K p w k u := by
  let d := fun i j => digitWeight p a (e (i,j)).val
  have hz (i : I) (j : J) : d i j = 0 ↔ (e (i,j)).val = 0 :=
    digit_zero_iff (by rw [← ha]; exact (e _).isLt)
  have hn (i : I) (_ : i ∈ univ) : 1 ≤ ∑ j, d i j := by
    by_contra! h
    have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      (show ∑ j, d i j = 0 from by omega)
    have hr : e.row i = 0 := sum_eq_zero fun j hj => (hz i j).mp (ht j hj)
    exact (pow_pos hp.out.pos _).ne' ((force_row he i).zero.mp hr)
  have hd : ∑ _ : I, 1 = ∑ i, ∑ j, d i j := by
    refine le_antisymm (sum_le_sum hn) ?_
    rw [DigitArray.length,Fintype.sum_prod_type] at hl
    simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using hl
  have hc (i : I) : ∑ j, d i j = 1 :=
    ((sum_eq_sum_iff_of_le hn).mp hd i (mem_univ i)).symm
  choose u hu hpos using fun i => exists_ne_zero_of_sum_ne_zero ((hc i).symm ▸ one_ne_zero :
    ∑ j, d i j ≠ 0)
  have hz' (i : I) (j : J) (h : j ≠ u i) : (e (i,j)).val = 0 := by
    have hsum := hc i
    rw [← sum_erase_add _ _ (hu i)] at hsum
    have hpos' := hpos i
    have h0 : ∑ t ∈ univ.erase (u i), d i t = 0 := by omega
    exact (hz i j).mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      h0 j (mem_erase.mpr ⟨h,mem_univ _⟩))
  have hrow (i : I) : e.row i = (e (i,u i)).val :=
    sum_eq_single (u i) (fun j _ hj => hz' i j hj) (by simp)
  have eq : e = spike hw u := by
    funext ⟨i,j⟩
    apply Fin.ext
    by_cases h : j = u i
    · subst j
      have hj := force_row he i
      rw [hrow] at hj
      simpa [spike] using small_exponents (e (i,u i)).isLt (hw i) hj
    · simp [spike,Ne.symm h,hz' i j h]
  exact ⟨u,eq,(spike_selected hw u).mp (eq ▸ he)⟩

/-- Every assignment class for the full readout list is local. -/
theorem slice_local [CharP K p] {A : Type*} [AddCommGroup A] [IsDivisibleBy A ℕ]
    (ha : Fintype.card K = p^a) (hw : ∀ i, w i < a)
    (k : J → ℕ) (φ : K →+ A) :
    Local (joint (coord K)) (fun x => φ (slice p w k x)) := by
  have hq (i : I) : p ^ w i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hw i)
  have eq (x : J → I → K) :
      slice p w k x = ∑ e ∈ DigitArray.shortest (coord K) (weight K p w) k
        p a (Fintype.card I), e.value x := by
    unfold slice
    refine sum_bij (fun u _ => spike hq u) ?_ ?_ ?_ ?_
    · intro u hu
      exact (DigitArray.mem_shortest _ _ _ _ _ _ _).mpr
        ⟨(spike_selected hq _).mpr (mem_filter.mp hu).2,spike_length hq hw u⟩
    · exact fun _ _ _ _ he => spike_injective hq he
    · intro e he
      obtain ⟨he,hn⟩ := (DigitArray.mem_shortest _ _ _ _ _ _ _).mp he
      obtain ⟨u,hu,h⟩ := spike_of_short ha hq he hn.le
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,hu.symm⟩
    · exact fun u _ => (spike_value hq u x).symm
  simp_rw [eq]
  refine DigitArray.digit_local_atoms _ _ ha (DigitArray.reads_joint _) ?_ ?_ φ
  · intro e he
    by_contra! h
    obtain ⟨u,hu,_⟩ := spike_of_short ha hq he h.le
    rw [hu,spike_length hq hw u] at h
    exact lt_irrefl _ h
  intro e he hn v
  obtain ⟨u,hu,_⟩ := spike_of_short ha hq he hn.le
  rw [hu,spike]
  split
  · exact Or.inr ⟨_,rfl⟩
  exact Or.inl rfl

end PhasePrices.Polar.Full
