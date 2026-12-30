module

public import PriceRecordArity.Original

/-! One station per readout and a grouped register of complete words.
Undoing the register gate rules out every Cartesian output outside
the target code. A one-erasure condition therefore freezes every
occupied input column of each readout gate. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.RecordUnitary PhasePrices.RecordArity Finset

variable {J A B C D : Type*} [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {r : A → J → C} {s : B → J → D} {f : A → UnitAddCircle} {g : B → UnitAddCircle}
  {U : Gate A B} {M : J → Gate C D}

/-- A nonvanishing determinant term completes the forced entries to
a full permutation even when some input letters never occur. -/
theorem matching (U : Gate A B) : ∃ e : A ≃ B, ∀ x, U.M (e x) x ≠ 0 := by
  let a : A ≃ B := Fintype.equivOfCardEq U.card_eq
  let T : Matrix A A ℂ := U.M.submatrix a id
  have h : U.Mᴴ.submatrix id a * T = 1 := by
    unfold T
    rw [Matrix.submatrix_mul_equiv,U.col]
    rfl
  have ht : T.det ≠ 0 := by
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul,Matrix.det_one] at hd
    exact right_ne_zero_of_mul (hd ▸ one_ne_zero)
  rw [Matrix.det_apply'] at ht
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero ht
  exact ⟨v.trans a,fun x => prod_ne_zero_iff.mp (right_ne_zero_of_mul hv) x (mem_univ _)⟩

def source (r : A → J → C) (f : A → UnitAddCircle) (M : J → Gate C D)
    (p : J → D) (x : A) : ℂ :=
  wave (f x) * ∏ j, (M j).M (p j) (r x j)

def target (s : B → J → D) (g : B → UnitAddCircle) (p : J → D) (z : B) : ℂ :=
  if s z = p then wave (g z) else 0

def Grouped (r : A → J → C) (s : B → J → D)
    (f : A → UnitAddCircle) (g : B → UnitAddCircle)
    (U : Gate A B) (M : J → Gate C D) : Prop :=
  ∀ p, U.M.mulVec (source r f M p) = target s g p

omit [DecidableEq J] in
theorem Grouped.undo (h : Grouped r s f g U M) (p : J → D) :
    source r f M p = U.Mᴴ.mulVec (target s g p) := by
  rw [← h p,Matrix.mulVec_mulVec,U.col,Matrix.one_mulVec]

omit [DecidableEq J] in
theorem Grouped.in_code (h : Grouped r s f g U M)
    (x : A) (p : J → D) (hp : ∀ j, (M j).M (p j) (r x j) ≠ 0) : ∃ z, s z = p := by
  by_contra! hn
  have hz : target s g p = 0 := funext fun z => ite_eq_right (hn z)
  have hne : source r f M p x ≠ 0 :=
    mul_ne_zero (wave_ne_zero _) (prod_ne_zero_iff.mpr fun j _ => hp j)
  rw [h.undo,hz,Matrix.mulVec_zero] at hne
  exact hne rfl

theorem Grouped.frozen (h : Grouped r s f g U M)
    (hs : Erasure s) (x : A) (j : J) (a b : D)
    (ha : (M j).M a (r x j) ≠ 0) (hb : (M j).M b (r x j) ≠ 0) : a = b := by
  obtain ⟨p,hp⟩ := (tensor M).support.forward (r x)
  have pick (d : D) (hd : (M j).M d (r x j) ≠ 0) :
      ∃ z, s z = Function.update p j d := by
    apply h.in_code x
    intro i
    by_cases hi : i = j
    · subst i
      rwa [Function.update_self]
    rw [Function.update_of_ne hi]
    exact (tensor_ne ..).mp hp i
  obtain ⟨y,hy⟩ := pick a ha
  obtain ⟨z,hz⟩ := pick b hb
  have he : y = z := hs j y z fun i hi => by
    rw [hy,hz,Function.update_of_ne hi,Function.update_of_ne hi]
  have he' := congrFun (hy.symm.trans (he ▸ hz)) j
  simpa only [Function.update_self] using he'

/-- Only used letters need be monomial. This distinction matters when
the ambient alphabet is larger than the image of a readout. -/
def Occupied (r : A → J → C) (M : J → Gate C D) (e : J → C ≃ D) : Prop :=
  ∀ (j : J) (x : A) (d : D), (M j).M d (r x j) ≠ 0 ↔ e j (r x j) = d

theorem Grouped.occupied (h : Grouped r s f g U M) (hs : Erasure s) :
    ∃ e : J → C ≃ D, Occupied r M e := by
  choose e he using fun j => matching (M j)
  refine ⟨e,fun j x d => ⟨fun hd => h.frozen hs x j _ d (he j _) hd,?_⟩⟩
  rintro rfl
  exact he j _

omit [Fintype J] [DecidableEq J] [Fintype A] in
theorem Occupied.follows {e : J → C ≃ D} (he : Occupied r M e)
    (ho : ∀ j c, ∃ x, r x j = c) : ∀ j, Follows (M j) (e j) := by
  intro j c d
  obtain ⟨x,rfl⟩ := ho j c
  exact he j x d

end PhasePrices.RecordSingle
