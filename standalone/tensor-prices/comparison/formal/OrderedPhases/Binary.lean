module

public import OrderedPhases.Circle
public import OrderedPhases.Obstruction

@[expose] public section

/-!
# Binary alphabets

For two letters, any ordering alternating the signs works as soon as
the counts balance. After dividing by the reference letter every
factor is a power of a fixed group element.
-/

namespace OrderedPhases

variable {X D G J : Type*} [DecidableEq D] [Group G]

def bit (s : D) (z : D) : ℤ := if z = s then 0 else 1

theorem binary_word (u : D → G) (s t : D) (h : ∀ d, d = s ∨ d = t)
    (f : X → D) (w : Word X) :
    readWord (fun x => u (f x)) w = (u t * (u s)⁻¹) ^ signed (fun x => bit s (f x)) w := by
  let b := u t * (u s)⁻¹
  have hp (z : D) : u z * (u s)⁻¹ = b ^ bit s z := by
    by_cases he : z = s
    · subst z
      simp [bit]
    have hz := (h z).resolve_left he
    subst z
    simp [b,bit,he]
  rw [← normalize _ (u s)]
  conv_lhs => simp only [hp]
  induction w with
  | nil => simp [readWord,signed]
  | cons a w ih =>
    change b ^ bit s (f a.1) * (b ^ bit s (f a.2))⁻¹ *
      readWord (fun x => b ^ bit s (f x)) w =
      b ^ ((bit s (f a.1) - bit s (f a.2)) + signed (fun x => bit s (f x)) w)
    rw [ih,zpow_add,zpow_sub]

variable [Fintype X] [DecidableEq X] [Fintype D] (L : J → X → D)

theorem binary_cancel (s t : D) (h : ∀ d, d = s ∨ d = t)
    {w : Word X} (hz : count w ∈ relations L) : Cancels L w := by
  change eval (incidence L) (count w) = 0 at hz
  intro j
  have hh : eval (bit s) (eval (incidence L) (count w) j) =
      signed (fun x => bit s (L j x)) w := by
    rw [← eval_count]
    simp only [eval_apply (incidence L),Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul,
      incidence,eval_single,eval_apply (fun x => bit s (L j x))]
  rw [hz,Pi.zero_apply,map_zero] at hh
  rw [binary_word FreeGroup.of s t h (L j),← hh,zpow_zero]

variable [Nonempty J] [Nonempty X]

theorem binary_lift_bound (s t : D) (h : ∀ d, d = s ∨ d = t)
    {z : X → ℤ} (hz : z ∈ relations L) :
    ∃ w : Word X, Cancels L w ∧ count w = z ∧ w.length = ∑ x, (z x).natAbs := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨w,hw,hl⟩ := reference_word x₀ z (total_zero hz)
  exact ⟨w,binary_cancel L s t h (hw.symm ▸ hz),hw,hl⟩

theorem binary_lifts (s t : D) (h : ∀ d, d = s ∨ d = t) : Lifts L := by
  intro z hz
  obtain ⟨w,hw,hc,_⟩ := binary_lift_bound L s t h hz
  exact ⟨w,hw,hc⟩

theorem binary_finite_criterion [Fintype J] (s t : D) (h : ∀ d, d = s ∨ d = t) :
    ∀ q : X → Circle, Factors L q ↔ Tests L q (depth L) :=
  depth_criterion L (binary_lifts L s t h)

end OrderedPhases
