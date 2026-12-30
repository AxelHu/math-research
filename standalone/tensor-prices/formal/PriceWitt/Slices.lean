module

public import PriceWitt.Difference

/-! Decomposition of products of additive factors into positive slot characters. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : ℕ}

/-- A choice of positive representatives, including the positive trivial character. -/
def slots (v : J → Fin (Fintype.card K - 1)) (j : J) : ℕ := (v j).val + 1

omit hp [CharP K p] in
theorem representative {m : ℕ} (hm : 0 < m) :
    ∃! w : Fin (Fintype.card K-1), ExponentsEq K m (w.val+1) := by
  let q := Fintype.card K-1
  have hq : 0 < q := Nat.sub_pos_of_lt Fintype.one_lt_card
  let w : Fin q := ⟨(m-1)%q, Nat.mod_lt _ hq⟩
  have hw : m ≡ w.val+1 [MOD q] := by
    have he : m-1 ≡ w.val [MOD q] := by simp [Nat.ModEq, w]
    simpa [Nat.sub_add_cancel hm] using he.add_right 1
  refine ⟨w, ExponentsEq.of_pos hm (Nat.succ_pos _) hw, ?_⟩
  intro t ht
  have htw : t.val+1 ≡ w.val+1 [MOD q] := ht.modEq.symm.trans hw
  exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) htw).eq_of_lt_of_lt t.isLt w.isLt)

omit [Fintype K] [CharP K p] [Fintype J] in
private theorem slot_positive {r : I → ℕ} {u : I → J} (hu : Function.Surjective u) (j : J) :
    0 < ∑ i, if u i = j then p ^ r i else 0 := by
  obtain ⟨i,hi⟩ := hu j
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by
    rw [ite_eq_left hi]; exact pow_pos hp.out.pos _⟩

omit [CharP K p] [Fintype J] in
theorem fits_unique (r : I → ℕ) {u : I → J} (hu : Function.Surjective u) :
    ∃! v : J → Fin (Fintype.card K-1), Fits K p r (slots v) u := by
  choose v hv huniq using fun j =>
    (representative (K := K) (slot_positive (p := p) (r := r) hu j))
  exact ⟨v,hv,fun w hw => funext fun j => huniq j _ (hw j)⟩

omit [CharP K p] hp [Fintype J] in
theorem fits_surjective {r : I → ℕ} {u : I → J} (v : J → Fin (Fintype.card K-1))
    (hv : Fits K p r (slots v) u) : Function.Surjective u := by
  intro j
  by_contra! h
  have hz : slots v j = 0 := (hv j).zero.mp (by simp [h])
  exact Nat.succ_ne_zero _ hz

omit [CharP K p] in
theorem grouped [DecidableEq J] (r : I → ℕ) (z : J → I → K) :
    (∑ u : I → J with Function.Surjective u, term p r u z) =
      ∑ v : J → Fin (Fintype.card K-1), slice p r (slots v) z := by
  simp only [slice, sum_filter]
  rw [sum_comm (s := (univ : Finset (J → Fin (Fintype.card K-1))))]
  apply sum_congr rfl
  intro u _
  by_cases hu : Function.Surjective u
  · obtain ⟨v,hv,huniq⟩ := fits_unique (K := K) (p := p) r hu
    rw [ite_eq_left hu, sum_eq_single v ?_ (by simp), ite_eq_left hv]
    intro w _ hw
    exact ite_eq_right fun h => hw (huniq w h)
  rw [ite_eq_right hu]
  exact (sum_eq_zero fun v _ => ite_eq_right fun h => hu (fits_surjective v h)).symm

/-- Slot decomposition for a single block of the path. -/
theorem block_difference {B : Type*} (r : B → I → ℕ) (b : B) {d : ℕ}
    (x : Fin d → B × I → K) :
    dd d (blockValue p r b) x =
      ∑ v : Fin d → Fin (Fintype.card K-1), slice p (r b) (slots v) (fun j i => x j (b,i)) := by
  rw [← grouped (p := p) (K := K) (r b) (fun (j : Fin d) i => x j (b,i))]
  convert! difference_product (fun i => (iterateFrobenius K p (r b i)).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom (fun _ => K) (b,i))) x using 1
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end PhasePrices.Witt.Path
