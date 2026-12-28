module
public import CommutingLifts.ModularDefectEvaluation
public import Mathlib.Logic.Equiv.Fintype

/-!
# Transporting four marked positions and straightening the square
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


variable {p q r s : Fin n}

theorem place_four {x y z t : Fin n} (hp : p < q) (hq : q < r) (hr : r < s)
    (hx : x < y) (hy : y < z) (hz : z < t) :
    ∃ g : Perm (Fin n), g p = x ∧ g q = y ∧ g r = z ∧ g s = t := by
  let v (u v w x : Fin n) (i : Fin 4) :=
    if i.val = 0 then u else if i.val = 1 then v else if i.val = 2 then w else x
  have inj {i l k d} (h : i < l) (g : l < k) (e : k < d) :
      Function.Injective (v i l k d) := by
    intro α β he
    unfold v at he
    split_ifs at he <;> omega
  obtain ⟨g,e⟩ := Perm.exists_extending_pair _ _ (inj hp hq hr) (inj hx hy hz)
  exact ⟨g,e 0,e 1,e 2,e 3⟩

theorem same_square (lam : Fin m → ℕ) {x y z t : Fin n} (hp : p < q) (hq : q < r)
    (hr : r < s) (hx : x < y) (hy : y < z) (hz : z < t) :
    readScore n lam (witness q r s p) = readScore n lam (witness y z t x) := by
  obtain ⟨g,e,f,u,v⟩ := place_four hp hq hr hx hy hz
  rw [← read_permute lam (witness q r s p) g]
  congr 1
  funext w
  simp only [witness,Function.comp_apply,e,f,u,v]

def twoPairs (p q r s : Fin n) (w : Fin n → Fin m) : ℤ :=
  if w q < w p ∧ w s < w r then 1 else 0

def triple (q r s : Fin n) (w : Fin n → Fin m) : ℤ :=
  if w r < w q ∧ w s < w r then 1 else 0

def low (p q r s : Fin n) (w : Fin n → Fin m) : ℤ :=
  if w r < w q ∧ w s < w r ∧ w p < w q then 1 else 0

def high (p q r s : Fin n) (w : Fin n → Fin m) : ℤ :=
  if w r < w q ∧ w s < w r ∧ w q ≤ w p then 1 else 0

theorem split_triple (p q r s : Fin n) :
    (triple q r s : (Fin n → Fin m) → ℤ) = low p q r s + high p q r s := by
  funext w
  simp only [triple,low,high,Pi.add_apply]
  split_ifs <;> omega

theorem straighten (hp : p < q) (hq : q < r) (hr : r < s) :
    (twoPairs p q r s : (Fin n → Fin m) → ℤ) =
      witness q r s p + (fun w => low p q r s (w ∘ swap p q)) +
      (fun w => high p q r s (w ∘ (swap p q * swap p r : Perm _))) := by
  funext w
  have pr := hp.trans hq
  have ps := pr.trans hr
  have qs := hq.trans hr
  simp only [twoPairs,witness,low,high,Pi.add_apply,Function.comp_apply,
    Perm.mul_apply,swap_apply_of_ne_of_ne ps.ne' qs.ne',
    swap_apply_of_ne_of_ne ps.ne' hr.ne',swap_apply_of_ne_of_ne pr.ne' hq.ne',
    swap_apply_of_ne_of_ne hp.ne' hq.ne,swap_apply_left,swap_apply_right]
  split_ifs <;> omega

theorem square_difference (lam : Fin m → ℕ) (hp : p < q) (hq : q < r) (hr : r < s) :
    readScore n lam (witness q r s p) =
      readScore n lam (twoPairs p q r s) - readScore n lam (triple q r s) := by
  rw [straighten hp hq hr,split_triple p q r s,map_add,map_add,
    read_permute,read_permute,map_add]
  ring

end Board

end ModularDefect

end
end CommutingLifts
