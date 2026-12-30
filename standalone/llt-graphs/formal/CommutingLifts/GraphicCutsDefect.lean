module
public import CommutingLifts.GraphicCutsHeights
public import Mathlib.Algebra.Order.Ring.Int

/-!
# A strictly missing exponent for every dilation from the second on
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

variable {V : Type*} {d : Bounds V}

def enlarge (d : Bounds V) (m : ℕ) : Bounds V := fun i j => m * d i j

theorem Tight.enlarge (h : Tight d) (m : ℕ) : Tight (enlarge d m) := by
  constructor
  · intro i
    simp [GraphicCuts.enlarge, h.diag]
  · intro i v j
    unfold GraphicCuts.enlarge
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.tri i v j) (Int.natCast_nonneg m)

theorem large_gap {i v j : V} (he : slack d i v j < slack d j v i) (m : ℕ) (hm : 2 ≤ m) :
    slack (enlarge d m) i v j + 1 < slack (enlarge d m) j v i := by
  have hw (a b : V) : slack (enlarge d m) a v b = m * slack d a v b := by
    simp only [slack, enlarge, mul_sub, mul_add]
  rw [hw, hw]
  have h : slack d i v j + 1 ≤ slack d j v i := by omega
  have hg := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg m)
  rw [mul_add, mul_one] at hg
  omega

def trim (d : Bounds (Option V)) : Bounds V := fun i j => d (some i) (some j)

theorem Tight.trim {d : Bounds (Option V)} (hd : Tight d) : Tight (trim d) :=
  ⟨fun i => hd.diag (some i), fun i v j => hd.tri (some i) (some v) (some j)⟩

theorem zero_fold {d : Bounds (Option V)} (hd : Tight d) : fold d 0 = trim d := by
  funext i j
  simp only [fold, trim, Int.natCast_zero, sub_zero, min_eq_left (hd.tri _ _ _)]

theorem zero_project {d : Bounds (Option V)} (hd : Tight d) :
    project (width d) 0 = width (trim d) := by
  funext i j
  apply le_antisymm
  · exact min_le_left _ _
  · have := (width_fold hd (show legal (width d) 0 from fun _ => Nat.zero_le _) i j).1
    rwa [zero_fold hd] at this

def Gap : (n : ℕ) → Bounds (Labels (n+2)) → Prop
  | 0, d => slack d (some none) none (some (some ())) + 1 <
      slack d (some (some ())) none (some none)
  | n+1, d => Gap n (trim d)

def Skew : (n : ℕ) → Bounds (Labels (n+2)) → Prop
  | 0, d => slack d (some none) none (some (some ())) <
      slack d (some (some ())) none (some none)
  | n+1, d => Skew n (trim d)

theorem scaled (n : ℕ) (d : Bounds (Labels (n+2))) (hg : Skew n d) (m : ℕ) (hm : 2 ≤ m) :
    Gap n (enlarge d m) := by
  induction n with
  | zero => exact large_gap (d := d) (i := some none) (v := none) (j := some (some ())) hg m hm
  | succ n ih => exact ih (trim d) hg

/-- Place the ordered witness triangle last, with none as the middle vertex. -/
theorem obstruction (n : ℕ) (d : Bounds (Labels (n+2))) (h : Tight d) (hg : Gap n d) :
    ∃ u, Accepted (n+2) (width d) u ∧ ¬ Directed (n+2) d u := by
  induction n with
  | zero =>
    let i : Labels 1 := none
    let j : Labels 1 := some ()
    let k := (slack d (some i) none (some j)).toNat + 1
    have hl := h.range (some i) none (some j)
    have ht := h.range (some j) none (some i)
    change slack d (some i) none (some j) + 1 < slack d (some j) none (some i) at hg
    have l : slack d (some i) none (some j) < k := by unfold k; omega
    have r : (k : ℤ) < slack d (some j) none (some i) := by unfold k; omega
    have g : legal (width d) k := by
      rintro (_|⟨⟩)
      · change k ≤ width d none (some i)
        omega
      · change k ≤ width d none (some j)
        omega
    have diff := (width_fold h g i j).2.mpr (Or.inl ⟨l,r⟩)
    let v := project (width d) k i j
    refine ⟨(k,v,()), ⟨g, (show legal (project (width d) k) v from ?_), True.intro⟩, ?_⟩
    · rintro ⟨⟩
      exact le_rfl
    · intro hh
      exact (Nat.not_le_of_gt diff) (hh.2.1 ())
  | succ n ih =>
    obtain ⟨u,gu,hu⟩ := ih (trim d) h.trim hg
    refine ⟨(0,u), ⟨fun _ => Nat.zero_le _, ?_⟩, ?_⟩
    · change Accepted (n+2) (project (width d) 0) u
      rwa [zero_project h]
    · intro hh
      apply hu
      have hc : Directed (n+2) (fold d 0) u := hh.2
      rwa [zero_fold h] at hc

/-- The missing exponent really comes from a normal tree, and cannot be
obtained by compressing any lattice point in the dilation. -/
theorem missing (n : ℕ) (d : Bounds (Labels (n+2))) (h : Tight d) (hs : Skew n d)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ B, Canonical (n+2) (width (enlarge d m)) B ∧
      ∀ x, Points (n+2) (enlarge d m) x →
        ¬ Reads (n+2) B (encode (n+2) (enlarge d m) x) := by
  have hd := h.enlarge m
  obtain ⟨u,hu,bad⟩ := obstruction n _ hd (scaled n d hs m hm)
  have hw : Sym (width (enlarge d m)) := fun i j => by simp [width, add_comm]
  obtain ⟨B,b,r⟩ := exists_normal _ _ _ hw hu
  refine ⟨B, ⟨b, Reads.base_zero _ B _ r⟩, ?_⟩
  intro x hx hr
  have hc := (encode_valid _ _ hd x hx).1
  rw [reads_once _ _ _ _ hr r] at hc
  exact bad hc

end GraphicCuts

end
end CommutingLifts
