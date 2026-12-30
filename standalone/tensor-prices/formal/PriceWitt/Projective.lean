module

public import PriceWitt.Path

/-! Projective representatives and a concrete scalar path attaining the degree gap. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : ℕ}

variable {X : Type*}

/-- At most one representative on each projective line, and none at zero. -/
def Reduced (S : Finset (X → K)) : Prop :=
  (∀ x ∈ S, x ≠ 0) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z : K, x = z • y → x = y

/-- Prescribe every direction on every coordinate pair, including singletons.
This is a convenient sufficient condition for the spanning, connectedness
and coefficient-field requirements in the scalar example. -/
def AllPairs (S : Finset (X → K)) : Prop :=
  ∀ (u v : X) (x : X → K), x ≠ 0 → (∀ t, t ≠ u → t ≠ v → x t = 0) →
    ∃ y ∈ S, ∃ z : K, x = z • y

omit [Fintype K] hp [CharP K p] in
theorem representatives (T : Finset (X → K)) (ht : ∀ x ∈ T, x ≠ 0) :
    ∃ S ⊆ T, Reduced S ∧ ∀ x ∈ T, ∃ y ∈ S, ∃ z : K, x = z • y := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp [Reduced]⟩
  | insert x T _ ih =>
    obtain ⟨S,hs,hr,hc⟩ := ih (fun y hy => ht y (mem_insert_of_mem hy))
    by_cases hx : ∃ y ∈ S, ∃ z : K, x = z • y
    · refine ⟨S,hs.trans (subset_insert _ _),hr,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      exact hc y hy
    have hs' : insert x S ⊆ insert x T := insert_subset_insert _ hs
    refine ⟨insert x S,hs',⟨fun y hy => ht y (hs' hy),?_⟩,?_⟩
    · intro y hym w hwm z he
      rcases mem_insert.mp hym with rfl | hy <;> rcases mem_insert.mp hwm with rfl | hw
      · rfl
      · exact (hx ⟨_,hw,z,he⟩).elim
      · have hz : z ≠ 0 := by
          intro h
          exact hr.1 _ hy (by rw [he,h,zero_smul])
        exact (hx ⟨_,hy,z⁻¹,by rw [he,inv_smul_smul₀ hz]⟩).elim
      exact hr.2 _ hy _ hw _ he
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨_, mem_insert_self _ _, 1, (one_smul K _).symm⟩
    obtain ⟨w,hw,z,hz⟩ := hc y hy
    exact ⟨_,mem_insert_of_mem hw,z,hz⟩

omit [Fintype K] [CharP K p] in
theorem sparse_pairs (hi : 2 < Fintype.card I)
    (r : Fin a → I → ℕ) (u v : Fin a × I) (x : Fin a × I → K)
    (hx : ∀ t, t ≠ u → t ≠ v → x t = 0) : PathRow p r x := by
  apply PathRow.sparse
  have he : ∃ i : I, i ∉ ({u.2,v.2} : Finset I) := by
    by_contra! h
    have hc := card_le_card (show (univ : Finset I) ⊆ {u.2,v.2} from fun i _ => h i)
    have hl := hc.trans (card_insert_le u.2 {v.2})
    rw [card_univ,card_singleton] at hl
    omega
  obtain ⟨i,hi⟩ := he
  simp only [mem_insert,mem_singleton,not_or] at hi
  exact fun b => ⟨i, hx _ (fun h => hi.1 (congrArg Prod.snd h))
    (fun h => hi.2 (congrArg Prod.snd h))⟩

omit [CharP K p] in
theorem path_alphabet (hi : 2 < Fintype.card I) (r : Fin a → I → ℕ) :
    ∃ S : Finset (Fin a × I → K), Reduced S ∧ AllPairs S ∧
      Covers p r (fun j : S => j.val) ∧ ∀ y ∈ S, PathRow p r y := by
  let T := univ.filter (fun x : Fin a × I → K => x ≠ 0 ∧ PathRow p r x)
  obtain ⟨S,hs,hr,hc⟩ := representatives T (fun x hx => (mem_filter.mp hx).2.1)
  refine ⟨S,hr,?_,?_,fun y hy => (mem_filter.mp (hs hy)).2.2⟩
  · intro u v x hx hx'
    exact hc x (mem_filter.mpr ⟨mem_univ _,hx,sparse_pairs hi r u v x hx'⟩)
  intro b t h v
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hz : pad b t v.val ≠ 0 := by
    intro h0
    let i := Classical.arbitrary I
    have hh := congrFun h0 (b,i)
    exact v.property.1 (true,i) (by simpa [pad] using hh)
  obtain ⟨y,hy,z,he⟩ := hc _ (mem_filter.mpr ⟨mem_univ _,hz,pad_row h v⟩)
  exact ⟨⟨y,hy⟩,z,he⟩

open PhasePrices.Spectrum

/-- A concrete nonproportional list, with every singleton and every pair
available up to rescaling. The pointwise values of the phase are p-torsion. -/
theorem scalar_projective [NeZero a] {d n : ℕ} (ha : Fintype.card K = p^a)
    (hd : 2 ≤ d) (hl : d < n) (hm : n ≡ d [MOD p-1]) (hu : n ≤ upper p a d) :
    ∃ (S : Finset (Fin a × Fin n → K)) (f : (Fin a × Fin n → K) → UnitAddCircle),
      Reduced S ∧ AllPairs S ∧ (∀ x, p • f x = 0) ∧
      Gap (fun j : S => formOf j.val) f d n := by
  have ha2 : 2 ≤ a := by
    have ha0 := NeZero.pos a
    by_contra! h
    have ha' : a = 1 := by omega
    subst a
    simp [upper, weighed, evenMarks, rise] at hu
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨r,hr,he,hb⟩ := path_arrays hp.out.one_lt (by omega : 0 < d) hl.le hm hu
  obtain ⟨S,hS,hP,hc,hj⟩ := path_alphabet (K := K) (p := p)
    (by rw [Fintype.card_fin]; omega) r
  obtain ⟨φ,hφ⟩ := separating_character (p := p) (1 : K) one_ne_zero
  have hn : φ ≠ 0 := by
    intro h0
    rw [h0, AddMonoidHom.zero_apply] at hφ
    exact one_ne_zero (ZMod.toAddCircle_eq_zero.mp hφ.symm)
  refine ⟨S,φ ∘ blockValue p r 0,hS,hP,?_,?_⟩
  · intro x
    rw [Function.comp_apply, ← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul,
      map_zero]
  simpa only [Fintype.card_fin] using gap_of_arrays ha ha2 r hr he hb _
    hc (fun j => hj j.val j.property) 0 φ hn

end PhasePrices.Witt.Path
