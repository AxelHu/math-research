module

public import PriceRecordArity.Tensor

/-! A single grouped word register with two copies of each readout.
Inverting the word gate kills all off-diagonal letter outputs. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]

variable {r : A → J → C} {s : B → J → D}
    {f : A → UnitAddCircle} {g : B → UnitAddCircle}
    {U : Gate A B} {M N : J → Gate C D} {e : J → C ≃ D}

def source (r : A → J → C) (f : A → UnitAddCircle) (M N : J → Gate C D)
    (p q : J → D) (x : A) : ℂ :=
  wave (f x) * ∏ j, (M j).M (p j) (r x j) * (N j).M (q j) (r x j)

def target (s : B → J → D) (g : B → UnitAddCircle) (p q : J → D) (z : B) : ℂ :=
  if s z = p ∧ s z = q then wave (g z) else 0

def Grouped (r : A → J → C) (s : B → J → D)
    (f : A → UnitAddCircle) (g : B → UnitAddCircle)
    (U : Gate A B) (M N : J → Gate C D) : Prop :=
  ∀ p q, U.M.mulVec (source r f M N p q) = target s g p q

theorem Grouped.diagonal (h : Grouped r s f g U M N) (x : A) (p q : J → D)
    (hp : ∀ j, (M j).M (p j) (r x j) ≠ 0) (hq : ∀ j, (N j).M (q j) (r x j) ≠ 0) :
    p = q := by
  by_contra hne
  have ht : target s g p q = 0 := by
    funext z
    exact ite_eq_right (fun he => hne (he.1.symm.trans he.2))
  have he := congrArg U.Mᴴ.mulVec (h p q)
  rw [Matrix.mulVec_mulVec,U.col,Matrix.one_mulVec,ht,Matrix.mulVec_zero] at he
  have hn : source r f M N p q x ≠ 0 := mul_ne_zero (wave_ne_zero _)
    (prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hp j) (hq j))
  exact hn (congrFun he x)

theorem Grouped.paired (h : Grouped r s f g U M N) (ho : ∀ j c, ∃ x, r x j = c) :
    ∃ e : J → C ≃ D, Paired M N e := by
  have hd (j : J) (a : C) (b c : D) (hb : (M j).M b a ≠ 0) (hc : (N j).M c a ≠ 0) :
      b = c := by
    obtain ⟨x,rfl⟩ := ho j a
    obtain ⟨p,hp,ht⟩ := select_entry M (r x) j hb
    obtain ⟨q,hq,hs⟩ := select_entry N (r x) j hc
    exact hp.symm.trans ((congrFun (h.diagonal x p q ht hs) j).trans hq)
  choose e he using fun j => common_permutation (M j) (N j) (hd j)
  exact ⟨e,he⟩

theorem Grouped.pointwise (h : Grouped r s f g U M N) (he : Paired M N e)
    (hr : Function.Injective r) {x : A} {z : B} (hx : U.M z x ≠ 0) :
    s z = (fun j => e j (r x j)) ∧
    U.M z x * source r f M N (fun j => e j (r x j)) (fun j => e j (r x j)) x = wave (g z) := by
  let p := fun j => e j (r x j)
  have ht := congrFun (h p p) z
  rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem x (mem_univ _)] at ht
  · have hn : source r f M N p p x ≠ 0 := mul_ne_zero (wave_ne_zero _)
      (prod_ne_zero_iff.mpr fun j _ =>
        mul_ne_zero (((he j).1 _ _).mpr rfl) (((he j).2 _ _).mpr rfl))
    simp only [target,and_self] at ht
    split at ht
    · exact ⟨by assumption,ht⟩
    · exact (mul_ne_zero hx hn ht).elim
  · intro y _ hy
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hr.ne hy)
    have hz : (M j).M (p j) (r y j) = 0 :=
      not_ne_iff.mp (fun hne => hj ((e j).injective (((he j).1 _ _).mp hne)))
    rw [source,prod_eq_zero (mem_univ j),mul_zero,mul_zero]
    rw [hz,zero_mul]

theorem Grouped.deterministic (h : Grouped r s f g U M N) (he : Paired M N e)
    (hr : Function.Injective r) (hs : Function.Injective s)
    (x : A) (z w : B) (hz : U.M z x ≠ 0) (hw : U.M w x ≠ 0) : z = w :=
  hs ((h.pointwise he hr hz).1.trans (h.pointwise he hr hw).1.symm)

end PhasePrices.RecordArity
