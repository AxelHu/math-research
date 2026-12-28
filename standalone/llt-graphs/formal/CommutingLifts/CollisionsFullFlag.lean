module
public import CommutingLifts.CollisionsLocalFlag

/-!
# All tensor contractions at once imply the pair comparison in the original regular space
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


variable {s t : ℕ} (D : g.Setting s) (E : h.Setting t)
    (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag) (x : T → K)


open Bridge Filtered
variable (e : V ≃ W) (he : ∀ i, h.tag (e i) = g.tag i) {M : Motion V W K}
    (ht : Tagged g h M) (hM : Carries (M.mat e) (ground D x) (ground E x))

include hc hd hg hh he ht hM in
theorem carry_pair_words [CharZero K] (hx : Function.Injective x) (d : Edge T)
    (hm : Simple E d) (hp : Later D E d) (n : ℕ) :
    Carries (M.onWords V) (flag D (Stock.all V V) K d n) (flag E (Stock.all W V) K d n) := by
  have hMv := promote hc hd hM V
  let p := pair d
  let π := onePair D.c d
  have hs := support_pair D hc d
  have hu := generic_point D hx π
  rw [flag_at D _ hc hg d hu]
  change Carries (M.onWords V) (atMost D π x V n) _
  rw [blocks p D π hc hg (preserved p D π hs) hu,Carries.from_low]
  rintro ⟨i,j⟩ hij
  have hf : (Split.mat (restrict p D) π (x ∘ Subtype.val) V).col i ∈ two D x d V n := by
    apply low_mono _ _ _ (low_col _ _ i)
    exact le_trans (Nat.le_add_right _ (weight (restrict (Outside p) D) π j)) hij
  have hk : (Split.mat (restrict (Outside p) D) π (x ∘ Subtype.val) V).col j ∈
      fixedSpace (restrict (Outside p) D) (x ∘ Subtype.val) V :=
    levels_bot _ _ (inj _ D hc) _ π (weight (restrict (Outside p) D) π j) (low_col _ _ j)
  rw [together_col,flag_iff E hd hh hx]
  exact ⟨hMv (times_fixed p D hc hg (levels_bot _ _ (inj _ D hc) _ π n hf) hk),
    pair_section D E hc hd hg hh x hx e he ht d hm hp n hMv hf hk⟩

include hc hd hg hh he ht hM in
/-- One and the same regular map works on every level of every qualifying pair. -/
theorem carry_pair [CharZero K] (hx : Function.Injective x) (d : Edge T)
    (hm : Simple E d) (hp : Later D E d) (n : ℕ) :
    Carries (M.mat e) (flag D (standard V) K d n) (flag E (standard W) K d n) :=
  reduce hc hd Function.injective_id
    (carry_pair_words D E hc hd hg hh x e he ht hM hx d hm hp n) e

end Motion

end Collisions

end
end CommutingLifts
