module
public import CommutingLifts.CommutingLeavesRoot

/-!
# The entire homogeneous component, without restrictions on bracketing
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

def mixedSpan (n : ℕ) : Submodule ℤ Hub :=
  Submodule.span ℤ {y | ∃ i j, i+j=n ∧ y = ⁅raised X A i, raised X B j⁆}

theorem raised_mem (i j : ℕ) : ⁅raised X A i, raised X B j⁆ ∈ mixedSpan (i+j) :=
  Submodule.subset_span ⟨i,j,rfl,rfl⟩

def raiseX : Hub →ₗ[ℤ] Hub :=
  (AddMonoidHom.mk' (fun y : Hub => ⁅X,y⁆) (lie_add X)).toIntLinearMap

theorem next_span (n : ℕ) : mixedSpan n ≤ (mixedSpan (n+1)).comap raiseX := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,j,rfl,rfl⟩
  change ⁅X,⁅raised X A i, raised X B j⁆⁆ ∈ mixedSpan _
  rw [leibniz_lie]
  apply Submodule.add_mem
  · rw [show i+j+1 = i+1+j by omega]
    exact raised_mem (i+1) j
  · rw [Nat.add_assoc]
    exact raised_mem i (j+1)

namespace Word

def two (w : Word) := w.val ∈ mixedSpan (w.count .centre)

theorem two_step {u v : Word} (hu : u.val = 0 ∨ u.val = X ∧ u.count .centre = 1)
    (hv : v.two) : (fork u v).two := by
  unfold two
  rw [val, count]
  rcases hu with h|⟨h,e⟩
  · rw [h, zero_lie]
    exact Submodule.zero_mem _
  rw [h,e,Nat.add_comm]
  exact next_span _ hv

theorem two_leaf {u v : Word} (hu : u.oneLetter A) (hv : v.oneLetter B) :
    (fork u v).two := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  unfold two
  rw [val, count, hk, hl, zsmul_lie, lie_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (raised_mem _ _))

theorem two_flip {u v : Word} (h : (fork u v).two) : (fork v u).two := by
  unfold two
  rw [val, count, Nat.add_comm, ← lie_skew]
  exact Submodule.neg_mem _ h

theorem mixed (w : Word) (r : w.count .red = 1)
    (b : w.count .blue = 1) (c : w.count .tip = 0) : w.two := by
  induction w with
  | leaf i => cases i <;> simp [count] at r b
  | fork u v hu hv =>
    simp only [count, Nat.add_eq_zero_iff] at r b c
    by_cases hr : u.count .red = 0 <;> by_cases hb : u.count .blue = 0
    · exact two_step (u.centre_only hr hb c.1) (hv (by omega) (by omega) c.2)
    · exact two_flip (two_leaf (v.red_only (by omega) (by omega) c.2)
        (u.blue_only hr (by omega) c.1))
    · exact two_leaf (u.red_only (by omega) hb c.1) (v.blue_only (by omega) (by omega) c.2)
    · exact two_flip (two_step (v.centre_only (by omega) (by omega) c.2)
        (hu (by omega) (by omega) c.1))

def iterated (i : Node) : ℕ → Word
  | 0 => leaf i
  | n+1 => fork (leaf .centre) (iterated i n)

theorem val_iterated (i : Node) (n : ℕ) :
    (iterated i n).val = raised X (letter Commuting i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterated, val, ih, raised]; rfl

theorem count_iterated (i j : Node) (n : ℕ) :
    (iterated i n).count j =
      (if Node.centre=j then n else 0) + (if i=j then 1 else 0) := by
  induction n with
  | zero => simp [iterated, count]
  | succ n ih => rw [iterated, count, count, ih]; split_ifs <;> omega

end Word

open Word

def component (n : ℕ) : Submodule ℤ (Killing Hub) :=
  Submodule.span ℤ {t | ∃ u v : Word,
    u.count .centre + v.count .centre = n ∧ u.count .red + v.count .red = 1 ∧
    u.count .blue + v.count .blue = 1 ∧ u.count .tip + v.count .tip = 1 ∧
    t = pair u.val v.val}

def rowSpan (n : ℕ) : Submodule ℤ Rows :=
  Submodule.span ℤ {t | ∃ i j, i+j = n ∧ t = generator i j}

theorem rooted_mem (n : ℕ) : mixedSpan n ≤ ((rowSpan n).map inclusion).comap (rightFixed C) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,j,rfl,rfl⟩
  exact ⟨generator i j, Submodule.subset_span ⟨i,j,rfl,rfl⟩, inclusion_generator _ _⟩

lemma one_sided (u v : Word) (r : u.count .red + v.count .red = 1)
    (b : u.count .blue + v.count .blue = 1)
    (c : v.count .tip = 1) (z : u.count .tip = 0) :
    pair u.val v.val ∈ (rowSpan (u.count .centre + v.count .centre)).map inclusion := by
  obtain ⟨w,hw,he⟩ := reroot c u
  have rel := fun i => hw i
  specialize hw .centre
  simp only [count] at hw rel
  have hc : w.count .centre = u.count .centre + v.count .centre := by simpa using hw
  have r' : w.count .red = 1 := by simpa [r] using rel .red
  have b' : w.count .blue = 1 := by simpa [b] using rel .blue
  have c' : w.count .tip = 0 := by simpa [c,z] using rel .tip
  rw [he, ← hc]
  exact rooted_mem _ (w.mixed r' b' c')

theorem full_component (n : ℕ) : component n = (rowSpan n).map inclusion := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,v,rfl,r,b,c,rfl⟩
    by_cases h : v.count .tip = 1
    · exact one_sided u v r b h (by omega)
    rw [symmetric, Nat.add_comm]
    exact one_sided v u (by omega) (by omega) (by omega) (by omega)
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,j,rfl,rfl⟩
    change inclusion (generator i j) ∈ component _
    rw [inclusion_generator]
    refine Submodule.subset_span ⟨(iterated .red i).fork (iterated .blue j), leaf .tip,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [count, count_iterated, Word.val, val_iterated, symbol, A, B, C]

end CommutingLeaves

end
end CommutingLifts
