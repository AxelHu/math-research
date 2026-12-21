import PhaseDetection.GlueParallel

/-!
# Synchronizing the two observed parameters

Use a normalized witness in the left block, a scaled witness in the
right block and one identity row per sample. The second permutation
enforces all equalities of that specific input table. Its solution
space can still have invisible degrees of freedom. The displayed
difference at the left block remains a surjective parameter.
-/

namespace PhaseDetection.Glue

open Refinement

variable {F V I H J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {a b : QuadraticForm F V → F}
variable [Fintype I] [Fintype H]

/-- Input rows of the three blocks, with the auxiliary rows last. -/
def appendRows (X : I → V) (Y : H → V) (R : Finset V) : (I ⊕ H ⊕ R) → V :=
  Sum.elim X (Sum.elim Y Subtype.val)

/-- Every table preserving the equalities of the glued input has the
specified relation between the two readout parameters. -/
theorem synchronized (P : Probe L I a) (B : Probe L H b)
    (r : F) (R : Finset V) (link : ∀ g, Respects L R g → g B.col r = r * g P.col 1)
    (U : I ⊕ H ⊕ R → V)
    (he : ∀ j i k, L j (appendRows P.X (r • B.X) R i) = L j (appendRows P.X (r • B.X) R k) →
      L j (U i) = L j (U k)) :
    signal L B.col B.lo B.hi ((U ∘ Sum.inr) ∘ Sum.inl) =
      r * signal L P.col P.lo P.hi (U ∘ Sum.inl) := by
  let X := appendRows P.X (r • B.X) R
  let lo : I ⊕ H ⊕ R := .inl P.lo
  obtain ⟨g, hz, hg⟩ := column_map X U he lo P.zero
  have respect : Respects L R g :=
    samples_respected X U (fun v => .inr (.inr v)) (fun _ => rfl) lo hz hg
  have left : g P.col 1 = signal L P.col P.lo P.hi (U ∘ Sum.inl) := by
    rw [← P.one]
    exact hg P.col (.inl P.hi)
  have high : g B.col r = L B.col (U (.inr (.inl B.hi))) - L B.col (U lo) := by
    have h := hg B.col (.inr (.inl B.hi))
    simpa only [X, appendRows, Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, map_smul,
      smul_eq_mul, B.one, mul_one] using h
  have low : L B.col (U (.inr (.inl B.lo))) = L B.col (U lo) := by
    apply he
    simp [appendRows, lo, B.zero, P.zero]
  change L B.col (U (.inr (.inl B.hi))) - L B.col (U (.inr (.inl B.lo))) = _
  rw [low, ← high, link g respect, left]

/-- The normalized left parameter survives the join, so this construction
can itself be used as either block of a further join. -/
theorem join (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (P : Probe L I a) (B : Probe L H b) (r : F) (R : Finset V)
    (link : ∀ g, Respects L R g → g B.col r = r * g P.col 1) :
    ∃ C : Probe L (I ⊕ H ⊕ R) (fun Q => a Q + b Q * r^2),
      C.first = parallel P.first (parallel B.first (fun _ => Equiv.refl _)) ∧
      C.col = P.col ∧ C.lo = .inl P.lo ∧ C.hi = .inl P.hi ∧
      ∀ U W, Match L C.first C.second U W →
        Match L P.first P.second (U ∘ Sum.inl) (W ∘ Sum.inl) ∧
        Match L B.first B.second ((U ∘ Sum.inr) ∘ Sum.inl) ((W ∘ Sum.inr) ∘ Sum.inl) ∧
        (∀ v : R, U (.inr (.inr v)) = W (.inr (.inr v))) ∧
        signal L B.col B.lo B.hi ((U ∘ Sum.inr) ∘ Sum.inl) =
          r * signal L P.col P.lo P.hi (U ∘ Sum.inl) := by
  let e : J → Equiv.Perm R := fun _ => Equiv.refl _
  let π := parallel P.first (parallel B.first e)
  let τ := parallel P.second (parallel B.second e)
  let X := appendRows P.X (r • B.X) R
  let Y := appendRows P.Y (r • B.Y) R
  have aux : Match L e e Subtype.val Subtype.val := fun _ _ => ⟨rfl,rfl⟩
  have h : Match L π τ X Y :=
    parallel_match P.valid (parallel_match (B.valid.scale_rows r) aux)
  obtain ⟨ρ, eqs⟩ := refine_columns h
  have relations (U W : I ⊕ H ⊕ R → V) (hm : Match L π ρ U W) :
      Match L P.first P.second (U ∘ Sum.inl) (W ∘ Sum.inl) ∧
      Match L B.first B.second ((U ∘ Sum.inr) ∘ Sum.inl) ((W ∘ Sum.inr) ∘ Sum.inl) ∧
      (∀ v : R, U (.inr (.inr v)) = W (.inr (.inr v))) ∧
      signal L B.col B.lo B.hi ((U ∘ Sum.inr) ∘ Sum.inl) =
        r * signal L P.col P.lo P.hi (U ∘ Sum.inl) := by
    obtain ⟨old, he⟩ := (eqs U W).mp hm
    have extras := restrict_right (restrict_right old)
    refine ⟨restrict_left old, restrict_left (restrict_right old), ?_,
      synchronized P B r R link U he⟩
    exact fun v => hinj _ _ (fun j => (extras j v).1.symm)
  have resp (Q : QuadraticForm F V) (U W : I ⊕ H ⊕ R → V) (hm : Match L π ρ U W) :
      defect Q U W =
        (a Q + b Q * r^2) * signal L P.col (.inl P.lo) (.inl P.hi) U ^ 2 := by
    obtain ⟨hp, hb, he, hs⟩ := relations U W hm
    have same : (U ∘ Sum.inr) ∘ Sum.inr = (W ∘ Sum.inr) ∘ Sum.inr := funext he
    rw [parallel_defect, parallel_defect Q (U ∘ Sum.inr), P.response Q _ _ hp,
      B.response Q _ _ hb, same, show ∀ T : R → V, defect Q T T = 0 by
        intro T; exact sub_self _, add_zero, hs, mul_pow, add_mul, mul_assoc (b Q)]
    rfl
  have good : Match L π ρ X Y := (eqs X Y).mpr ⟨h, fun _ _ _ eq => eq⟩
  let C : Probe L (I ⊕ H ⊕ R) (fun Q => a Q + b Q * r^2) :=
    { first := π, second := ρ, col := P.col, lo := .inl P.lo, hi := .inl P.hi
      X := X, Y := Y, valid := good, zero := P.zero, one := P.one, response := resp }
  exact ⟨C, rfl, rfl, rfl, rfl, relations⟩

end PhaseDetection.Glue
