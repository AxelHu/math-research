module
public import CommutingLifts.CumulantsHexagon

/-!
# Local extension along squares, triangles and braid hexagons
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Finset MvPolynomial Differences
open scoped Classical

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [CommRing K]
    (A : Stock V L) {E : V → V → Prop} {w : A.Word}
    {f : A.Word → MvPolynomial V K} {i j k : V}

def α (K : Type*) [CommRing K] (e : V × V) : MvPolynomial V K := X e.1 - X e.2

def ρ (a b : V) : MvPolynomial V K →ₐ[K] MvPolynomial V K := merge b a

theorem collapse {a b : V} {r : MvPolynomial V K} :
    X a - X b ∣ r ↔ ρ a b r = 0 := by
  rw [ρ,← criterion,← neg_sub,neg_dvd]

theorem along {a b : V} {P r s : MvPolynomial V K}
    (hd : X i - X j ∣ r - s) (h : P ∣ ρ a b (X i - X j)) (hs : P ∣ ρ a b s) :
    P ∣ ρ a b r := by
  have ha := h.trans (map_dvd (ρ a b) hd)
  rw [map_sub] at ha
  simpa only [sub_add_cancel] using dvd_add ha hs

theorem against {a b : V} {P r s : MvPolynomial V K}
    (hd : X i - X j ∣ r - s) (h : P ∣ ρ a b (X i - X j)) (hr : P ∣ ρ a b r) :
    P ∣ ρ a b s := by
  have ha := h.trans (map_dvd (ρ a b) hd)
  rw [map_sub] at ha
  simpa only [sub_sub_cancel] using dvd_sub hr ha

theorem wraps (h : i < j) (t : j < k) :
    ρ j k (X i - X k : MvPolynomial V K) = ρ j k (X i - X j) := by
  simp [ρ,(h.trans t).ne,t.ne]

theorem multiple (a b : V) (P : MvPolynomial V K) :
    P ∣ ρ a b (X a - X b) := by rw [collapse.mp dvd_rfl]; exact dvd_zero _

/-- Two inversions with a common start. No comparison is required
between the other letters. -/
theorem common_start (hE : Interval E) (hf : A.Lower E w f) (h : i < j) (t : j < k)
    (hl : E i j) (hs : E i k) (hi : A.read w j < A.read w i)
    (hk : A.read w k < A.read w i)
    (hv : X i - X j ∣ A.val w f (swap i j)) :
    ρ i k (X i - X j) ∣ ρ i k (A.val w f (swap i k)) := by
  have hr := (hE.close h t hs (.inl hl)).2
  have z := A.lr h t hi
  have l := A.link hf hr (A.swap_lt h hi) z
  have s := A.through hf hl (braid h t).1 (A.swap_lt (h.trans t) hk) z
  apply along s dvd_rfl
  apply against l _ (map_dvd (ρ i k) hv)
  simp [ρ,(h.trans t).ne,t.ne]
  rw [← neg_sub,neg_dvd]

/-- Two inversions with a common end. The old edge is the longer one. -/
theorem common_end (hE : Interval E) (hf : A.Lower E w f) (h : i < j) (t : j < k)
    (hr : E j k) (hs : E i k) (hi : A.read w k < A.read w i)
    (hj : A.read w k < A.read w j)
    (hv : X i - X k ∣ A.val w f (swap i k)) :
    ρ j k (X i - X k) ∣ ρ j k (A.val w f (swap j k)) := by
  have hl := (hE.close h t hs (.inr hr)).1
  have z := A.rl h t hi
  have r := A.link hf hl (A.swap_lt t hj) z
  have s := A.through hf hr (braid h t).2.1 (A.swap_lt (h.trans t) hi) z
  apply along r (by rw [wraps h t])
  exact against s (multiple _ _ _) (map_dvd (ρ j k) hv)

/-- For adjacent descending edges the long edge need not belong to E. -/
theorem consecutive (hf : A.Lower E w f) (h : i < j) (t : j < k)
    (hl : E i j) (hr : E j k) (hi : A.read w j < A.read w i)
    (hj : A.read w k < A.read w j)
    (hv : X i - X j ∣ A.val w f (swap i j)) :
    ρ j k (X i - X j) ∣ ρ j k (A.val w f (swap j k)) := by
  obtain ⟨a,b,c,d,_⟩ := A.hexagon hf h t hl hr hi hj
  exact along a dvd_rfl (against d (multiple _ _ _) (along b dvd_rfl
    (against c (multiple _ _ _) (map_dvd (ρ j k) hv))))

/-- A commuting square handles disjoint edges, including interleaving. -/
theorem apart {a b c d : V} (hf : A.Lower E w f) (h : a < b) (t : c < d)
    (he : E a b) (hp : E c d) (hi : A.read w b < A.read w a)
    (hj : A.read w d < A.read w c) (hn : [a,b,c,d].Nodup)
    (hv : X c - X d ∣ A.val w f (swap c d)) :
    ρ a b (X c - X d) ∣ ρ a b (A.val w f (swap a b)) := by
  have hc := (Perm.disjoint_swap_swap hn).commute.eq
  simp at hn
  have ha := A.swap_lt h hi
  have hb := A.swap_lt t hj
  have hl : A.act w (swap a b * swap c d) < w := by
    rw [A.act_mul]
    apply lt_trans _ ha
    apply A.swap_lt t
    rw [read_act,read_act,swap_apply_of_ne_of_ne (by grind) (by grind),
      swap_apply_of_ne_of_ne (by grind) (by grind)]
    exact hj
  exact along (A.link hf hp ha hl) dvd_rfl
    (against (A.through hf he hc.symm hb hl) (multiple _ _ _) (map_dvd (ρ a b) hv))

end Stock

end Cumulants

end
end CommutingLifts
