module

public import OrderedPhases.Layers
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Exact integer correction on a larger alphabet map

For a curve on a finite interval in any group, the triangular
binomial expansion is exact in a specified order. After reading
the word separately in each binomial factor, recombination recovers
the original word modulo the derived subgroup. On a balanced column
all these factors cancel exactly over the integers.
-/

namespace OrderedPhases.Newton

variable {G X : Type*} [Group G]

def evaluate (ds : List (ℕ × G)) (s : ℕ) : G :=
  (ds.map fun a => a.2 ^ s.choose a.1).prod

def coeffs (f : ℕ → G) : ℕ → List (ℕ × G)
  | 0 => []
  | n+1 =>
    let ds := coeffs f n
    ds ++ [(n,(evaluate ds n)⁻¹ * f n)]

theorem expansion (f : ℕ → G) (n : ℕ) (s : ℕ) (h : s < n) :
    evaluate (coeffs f n) s = f s := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [coeffs]
    simp only [evaluate,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one]
    by_cases he : s = n
    · subst s
      rw [Nat.choose_self,pow_one]
      exact mul_inv_cancel_left _ _
    have hs : s < n := by omega
    rw [Nat.choose_eq_zero_of_lt hs,pow_zero,mul_one]
    exact ih hs

theorem read_product {C : Type*} [CommGroup C] (ds : List (X → C)) (w : Word X) :
    readWord ds.prod w = (ds.map fun f => readWord f w).prod := by
  induction ds with
  | nil =>
    simp [readWord]
  | cons d ds ih =>
    rw [List.map_cons,List.prod_cons,List.prod_cons,← ih]
    clear ih
    induction w with
    | nil => simp [readWord]
    | cons a w hw =>
      simp only [readWord,List.map_cons,List.prod_cons] at hw ⊢
      rw [hw,Pi.mul_apply,Pi.mul_apply,mul_inv]
      ac_rfl

/-- Collect all binomial factors in their original order. -/
def collect (ds : List (X → G)) (w : Word X) := (ds.map fun f => readWord f w).prod

theorem discrepancy (ds : List (X → G)) (w : Word X) :
    readWord ds.prod w * (collect ds w)⁻¹ ∈ commutator G := by
  let π := Group.Abelianization.of (G := G)
  let images := ds.map (fun f x => π (f x))
  have he : (fun x => π (ds.prod x)) = images.prod := by
    funext x
    simp only [Pi.list_prod_apply,map_list_prod,images,List.map_map,Function.comp_def]
  rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  change π _ = π _
  rw [map_readWord,he,read_product]
  simp only [images,collect,map_list_prod,List.map_map,Function.comp_def,map_readWord]

variable {p : ℕ}

def atom (a : ℕ × G) (s : ZMod p) : G := a.2 ^ s.val.choose a.1

def terms (f : ZMod p → G) : List (ℕ × G) := coeffs (fun n => f n) p

theorem atom_prod [NeZero p] (f : ZMod p → G) (L : X → ZMod p) :
    ((terms f).map (fun a x => atom a (L x))).prod = fun x => f (L x) := by
  funext x
  rw [Pi.list_prod_apply]
  simp only [terms,atom,List.map_map,Function.comp_def]
  have he := expansion (fun n => f n) p _ (ZMod.val_lt (L x))
  simpa only [ZMod.natCast_zmod_val,evaluate] using he

theorem atom_read (a : ℕ × G) (L : X → ZMod p) (w : Word X) :
    readWord (fun x => atom a (L x)) w =
      a.2 ^ signed (fun x => ((L x).val.choose a.1 : ℤ)) w := by
  induction w with
  | nil => simp [readWord,signed]
  | cons b w ih =>
    simp only [readWord,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    simp [atom,signed,zpow_add,zpow_sub]

theorem atom_exact (a : ℕ × G) {w : Word X} {L : X → ZMod p}
    (h : ∀ f : ZMod p → ℤ, signed (fun x => f (L x)) w = 0) :
    readWord (fun x => atom a (L x)) w = 1 := by
  rw [atom_read,h (fun s => (s.val.choose a.1 : ℤ)),zpow_zero]

end OrderedPhases.Newton
