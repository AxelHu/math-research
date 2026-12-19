import OrbitImages.Flags.Maximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Integer rank on a modular lattice, and the lattice of fixed points
of any family of order and rank preserving maps. -/

noncomputable section

namespace OrbitFlags

variable {L : Type*} [Lattice L] {ι : Type*}

structure Rank (L : Type*) [Lattice L] where
  val : L → ℕ
  strict : StrictMono val
  modular : ∀ x y, val (x ⊓ y) + val (x ⊔ y) = val x + val y

namespace Rank

variable (r : Rank L)

def dim (x : L) : ℝ := r.val x

theorem mono : Monotone r.dim := by
  intro x y h
  unfold dim
  exact_mod_cast r.strict.monotone h

theorem increase : StrictMono r.dim := by
  intro x y h
  unfold dim
  exact_mod_cast r.strict h

theorem nonneg (x : L) : 0 ≤ r.dim x := Nat.cast_nonneg _

theorem eq_of_le {x y : L} (h : x ≤ y) (he : r.val y ≤ r.val x) : x = y := by
  exact h.eq_or_lt.resolve_right fun gt => (r.strict gt).not_ge he

theorem sum (x y : L) :
    r.dim (x ⊓ y) + r.dim (x ⊔ y) = r.dim x + r.dim y := by
  unfold dim
  exact_mod_cast r.modular x y

theorem tilt {f : L → ℝ} (hf : Super f) (t : ℝ) :
    Super (fun x => f x - t * r.dim x) := by
  intro x y
  have he := congrArg (fun a => t * a) (r.sum x y)
  dsimp only at he
  linarith [hf x y]

theorem meet_super (v : L) : Super (fun x => r.dim (v ⊓ x)) := by
  intro x y
  have hi : (v ⊓ x) ⊓ (v ⊓ y) = v ⊓ (x ⊓ y) := by
    rw [inf_inf_inf_comm, inf_idem]
  have hs : (v ⊓ x) ⊔ (v ⊓ y) ≤ v ⊓ (x ⊔ y) :=
    sup_le (inf_le_inf_left v le_sup_left) (inf_le_inf_left v le_sup_right)
  rw [← r.sum, hi]
  exact add_le_add le_rfl (r.mono hs)

end Rank

structure Sym (r : Rank L) (ι : Type*) where
  act : ι → L → L
  mono : ∀ i, Monotone (act i)
  preserve : ∀ i x, r.val (act i x) = r.val x

namespace Sym

variable {r : Rank L} (s : Sym r ι)

def Fixed (x : L) : Prop := ∀ i, s.act i x = x

theorem bot [OrderBot L] : s.Fixed ⊥ := fun i =>
  (r.eq_of_le bot_le (s.preserve i ⊥).le).symm

theorem top [OrderTop L] : s.Fixed ⊤ := fun i =>
  r.eq_of_le le_top (s.preserve i ⊤).ge

theorem meet {x y : L} (hx : s.Fixed x) (hy : s.Fixed y) : s.Fixed (x ⊓ y) := by
  intro i
  apply r.eq_of_le _ (s.preserve i _).ge
  exact le_inf ((s.mono i inf_le_left).trans_eq (hx i))
    ((s.mono i inf_le_right).trans_eq (hy i))

theorem join {x y : L} (hx : s.Fixed x) (hy : s.Fixed y) : s.Fixed (x ⊔ y) := by
  intro i
  symm
  apply r.eq_of_le _ (s.preserve i _).le
  exact sup_le ((hx i).symm.trans_le (s.mono i le_sup_left))
    ((hy i).symm.trans_le (s.mono i le_sup_right))

theorem fixed_max {a b z : L} (ha : s.Fixed a) (hb : s.Fixed b)
    {f : L → ℝ} (hf : ∀ i x, f (s.act i x) = f x) {t : ℝ}
    (hz : Greatest (fun x => f x - t * r.dim x) a b z) : s.Fixed z := by
  intro i
  refine r.eq_of_le (hz.largest _ ?_ ?_ ?_) (s.preserve i _).ge
  · exact (ha i).symm.trans_le (s.mono i hz.left)
  · exact (s.mono i hz.right).trans_eq (hb i)
  · simp only [hf, Rank.dim, s.preserve, le_refl]

end Sym
end OrbitFlags
