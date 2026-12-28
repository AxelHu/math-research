module
public import CommutingLifts.ModularDefectIndegrees

/-!
# Isolating the excess earlier neighbours and the symmetric part of a comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants Equiv

namespace Board

variable {n m : ℕ} {W : Board (Fin n)} {a b j : Fin n} {U : Finset (Fin n)}
    {L : Type*} [LinearOrder L]


/-- The first two slots have the same later incidences except for their common
edge. Earlier incidences at a differ by one at the points of U. -/
structure Twins (W : Board (Fin n)) (a b j : Fin n) (U : Finset (Fin n)) : Prop
    extends W.Triangle a b j where
  lower : ∀ x y, y ≤ x → W x y = 0
  before : ∀ x ∈ U, x < a
  incoming : ∀ x, x ≠ a → x ≠ b → W x a = W x b + if x ∈ U then 1 else 0
  outgoing : ∀ y, y ≠ a → y ≠ b → W a y = W b y

/-- The function agrees with the inversion statistic when lower weights are zero. -/
def score (W : Board (Fin n)) (w : Fin n → L) :=
  ∑ e : Fin n × Fin n, if w e.2 < w e.1 then W e.1 e.2 else 0

def identify (a b x : Fin n) := if x = a then b else x

def twinPart (W : Board (Fin n)) (a b : Fin n) : Board (Fin n) :=
  fun x y => W (identify a b x) (identify a b y)

def above (U : Finset (Fin n)) (w : Fin n → L) (c : L) :=
  ∑ x ∈ U, if c < w x then 1 else 0

theorem Twins.split (h : Twins W a b j U) (x y : Fin n) :
    W x y = W.twinPart a b x y +
      (if x = a ∧ y = b then 1 else 0) + (if y = a ∧ x ∈ U then 1 else 0) := by
  have hab := h.left
  have haa := h.lower a a le_rfl
  have hbb := h.lower b b le_rfl
  have hba := h.lower b a hab.le
  have na : a ∉ U := fun e => lt_irrefl _ (h.before _ e)
  have nb : b ∉ U := fun e => hab.not_ge (h.before _ e).le
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y; simp [twinPart,identify,haa,hbb,hab.ne,na]
    by_cases hz : y = b
    · subst y; simp [twinPart,identify,h.base,hbb,hab.ne',na]
    simp [twinPart,identify,hy,hz,h.outgoing y hy hz]
  by_cases hy : y = a
  · subst y
    by_cases hb : x = b
    · subst x; simp [twinPart,identify,hba,hbb,nb,hab.ne']
    simp [twinPart,identify,hx,h.incoming x hx hb]
  simp [twinPart,identify,hx,hy]

theorem Twins.score_eq (h : Twins W a b j U) (w : Fin n → L) :
    W.inversions w = W.score w := by
  apply sum_congr rfl
  intro e _
  by_cases hp : e.1 < e.2
  · simp [hp]
  simp [hp,h.lower e.1 e.2 (le_of_not_gt hp)]

theorem twin_score (W : Board (Fin n)) (a b : Fin n) (w : Fin n → L) :
    (W.twinPart a b).score (w ∘ swap a b) = (W.twinPart a b).score w := by
  have iden (x : Fin n) : identify a b (swap a b x) = identify a b x := by
    rw [swap_apply_def]
    unfold identify
    split_ifs <;> grind
  apply Fintype.sum_equiv (Equiv.prodCongr (swap a b) (swap a b))
  intro e
  simp only [Function.comp_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,twinPart,iden]

theorem above_swap (h : Twins W a b j U) (w : Fin n → L) (c : L) :
    above U (w ∘ swap a b) c = above U w c := by
  apply sum_congr rfl
  intro x hx
  have hx := h.before x hx
  have := h.left
  rw [Function.comp_apply,swap_apply_of_ne_of_ne hx.ne (by omega)]

end Board

end ModularDefect

end
end CommutingLifts
