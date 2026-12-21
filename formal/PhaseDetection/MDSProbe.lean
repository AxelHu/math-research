import PhaseDetection.MDSParam
import PhaseDetection.GlueProbe

/-!
# A rank-one probe at a prescribed anchor

Add a transposition only in the second permutation at the anchor.
It forces equality of the two scalar parameters of the three-row test.
The resulting coefficient is exactly the polar difference, with no
unspecified normalization constant.
-/

namespace PhaseDetection.MDS.Frame

open Refinement Glue
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J}

/-- The second permutation only changes the anchor. -/
noncomputable def lock (P R : Frame L d j) (i : J) : Equiv.Perm (Fin 3) :=
  if i = j then Equiv.swap 1 2 else P.perm R i

theorem locked_match (P R : Frame L d j) (s : F) :
    Match L (P.perm R) (P.lock R) (P.input R s s) (R.input P s s) := by
  intro i k
  have old := (P.matched R s s i k).1
  refine ⟨old, ?_⟩
  by_cases he : i = j
  · subst i
    fin_cases k <;> simp [lock, input, P.ua, P.ub, R.ua, R.ub, Equiv.swap_apply_def]
  · simpa only [lock, if_neg he] using old

variable [Fintype J]

theorem locked_response (P R : Frame L d j) (h : Full L d)
    (Q : QuadraticForm F V) (X Y : Fin 3 → V) (hm : Match L (P.perm R) (P.lock R) X Y) :
    defect Q X Y = P.delta R Q * (signal L j 2 0 X)^2 := by
  have old : Match L (P.perm R) (P.perm R) X Y :=
    fun i k => ⟨(hm i k).1, (hm i k).1⟩
  have h1 : L j (Y 1) = L j (X 2) := by
    simpa only [lock, if_pos rfl, Equiv.swap_apply_left] using (hm j 1).2
  have h2 : L j (Y 2) = L j (X 2) := by
    rw [(hm j 2).1, P.perm_anchor]
  let z := decode L j X Y
  have hs : z.2.1 = signal L j 2 0 X := by
    change L j (X 0 - Y 2) = _
    rw [map_sub, h2, signal]
  have ht : z.2.2 = signal L j 2 0 X := by
    change L j (X 0 - Y 1) = _
    rw [map_sub, h1, signal]
  have eq := P.parametrization_defect R h Q z
  obtain ⟨hx, hy⟩ := P.reconstruct R h old
  change defect Q (translate z.1 (P.input R z.2.1 z.2.2))
    (translate z.1 (R.input P z.2.1 z.2.2)) = _ at eq
  rw [hx, hy, hs, ht, ← sq] at eq
  exact eq

/-- A normalized block at the anchor j, ready for mixing with other
three-row blocks using the very same column. -/
noncomputable def probe (P R : Frame L d j) (h : Full L d) :
    Probe L (Fin 3) (P.delta R) where
  first := P.perm R
  second := P.lock R
  col := j
  lo := 2
  hi := 0
  X := translate (-R.b) (P.input R 1 1)
  Y := translate (-R.b) (R.input P 1 1)
  valid := (P.locked_match R 1).translate_rows _
  zero := by simp [translate, input]
  one := by simp [translate, input, P.ua, P.ub, R.ub]
  response := P.locked_response R h

end PhaseDetection.MDS.Frame
