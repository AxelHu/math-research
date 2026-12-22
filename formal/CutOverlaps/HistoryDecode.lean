import CutOverlaps.HistoryDrive
import CutOverlaps.HistoryFixed

/-! The interval library writes a product from the outside. The
comparison library writes lists in order of action, from the inside.
Codes are chosen in Type 0, independently of the alphabet universe. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {A : Type*} {U : Type} {k m r ℓ : ℕ}

def letters (x : Path A) (b d : ℕ) := (List.ofFn (block b d x)).reverse

@[simp] theorem letters_length (x : Path A) (b d : ℕ) :
    (letters x b d).length = d := by simp [letters]

def codec (a : A) (e : Word A ℓ ≃ U) : Coding A U ℓ where
  decode u := (List.ofFn (e.symm u)).reverse
  encode w := e (fun j => w.reverse[j.val]?.getD a)
  length _ := by simp
  recover w hw := by
    simp only [Equiv.symm_apply_apply]
    have hh : (List.ofFn (fun j : Fin ℓ => w.reverse[j.val]?.getD a)) = w.reverse := by
      apply List.ext_getElem
      · simp [hw]
      intro j hj hk
      simp [List.getElem?_eq_getElem hk]
    rw [hh, List.reverse_reverse]

def assignment (S : Finset (Fin m)) (e : Word A ℓ ≃ U) :
    (↥S → Word A ℓ) ≃ Rows U S.card where
  toFun w i := e (w (index S i))
  invFun v j := e.symm (v ((index S).symm j))
  left_inv w := by funext j; simp
  right_inv w := by funext i; simp

theorem decoded (S : Finset (Fin m)) (a : A) (e : Word A ℓ ≃ U)
    {x : Path A} {w : ↥S → Word A ℓ}
    (hx : ∀ j : ↥S, physical ℓ r x j.val r = w j) (i : Fin S.card) :
    (codec a e).decode (assignment S e w i) =
      letters x (offset ℓ r (index S i).val) ℓ := by
  simp only [assignment,codec,Equiv.coe_fn_mk,Equiv.symm_apply_apply,← hx]
  rfl

def prescribed (t : Timing k ℓ m) (x y : Path A) : Prescribed A t where
  left i := letters x (t.previous i) (t.duration (2*i))
  right i := letters y (t.previous i) (t.duration (2*i))
  left_length _ _ := letters_length _ _ _
  right_length _ _ := letters_length _ _ _

variable {n s l : ℕ} {x y x' y' z : Path A}
  {S : Finset (Fin m)} {w : Alternatives A n l}

theorem fixed_interval (hm : 0 < m) (hℓ : 0 < ℓ) (hr : 0 < r)
    (hs : n ≤ s) (length : m*rawLength ℓ r = spanLength n s (l+2))
    (f : Fixed ℓ r S x z) (f' : Fixed ℓ r S x' z)
    (p : alternatives n s 0 l y = w) (q : alternatives n s 0 l y' = w)
    (g : ∀ j < l+1, block (j*s+n) (s-n) x = block (j*s+n) (s-n) y)
    (h : ∀ j < l+1, block (j*s+n) (s-n) x' = block (j*s+n) (s-n) y')
    (i : ℕ) (hi : i ≤ S.card) :
    let t := timing S hm hℓ hr
    (prescribed t x' y').left i = (prescribed t x y).left i ∧
    (prescribed t x' y').right i = (prescribed t x y).right i := by
  let t := timing S hm hℓ hr
  have common : ∀ b : ℕ, t.previous i ≤ b → b < t.previous i+t.duration (2*i) →
      x' b = x b ∧ y' b = y b := by
    intro b hlo hlt
    have hi' := t.before hi
    rw [Timing.even_duration,Nat.add_sub_of_le hi'.le] at hlt
    have hb : b < m*rawLength ℓ r :=
      hlt.trans_le ((t.start_mono hi le_rfl).trans_eq t.finish)
    have off (a : ↥S) : b < offset ℓ r a.val ∨ offset ℓ r a.val+ℓ ≤ b := by
      have dis := gap_avoids S hm hℓ hr hi a
      change offset ℓ r a.val + ℓ ≤ t.previous i ∨ t.start i ≤ offset ℓ r a.val at dis
      omega
    have same := (anchored hℓ f' hb off).trans (anchored hℓ f hb off).symm
    exact ⟨same,paired hs (length ▸ hb) q p h g same⟩
  have e := spelling fun b lo lt => (common b lo lt).1
  have e' := spelling fun b lo lt => (common b lo lt).2
  change letters x' (t.previous i) _ = letters x _ _ ∧ letters y' (t.previous i) _ = letters y _ _
  unfold letters
  rw [e,e']
  exact ⟨rfl,rfl⟩

end CutOverlaps.History
