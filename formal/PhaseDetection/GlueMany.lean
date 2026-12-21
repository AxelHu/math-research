import PhaseDetection.GlueAssembly
import PhaseDetection.Mixing

/-!
# Independent blocks and arbitrary finite sums

Keeping the nested sum type exposes the unchanged first permutations
of all three independent blocks. A separate order estimate realizes a
general linear combination with a distinguished coefficient of weight one.
-/

namespace PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime] {V J I H D : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable {L : J → V →ₗ[ZMod p] ZMod p}
variable {a b c : QuadraticForm (ZMod p) V → ZMod p}

/-- The three tests need not come from the same coefficient or the same
index set. All three first permutations survive verbatim. -/
theorem mix_three_probes [Fintype I] [Fintype H] [Fintype D]
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (P : Probe L I a) (B : Probe L H b)
    (C : Probe L D c) (s t : ZMod p) :
    ∃ (R T : Finset V) (W : Probe L ((I ⊕ H ⊕ R) ⊕ D ⊕ T)
        (fun Q => a Q + b Q * s^2 + c Q * t^2)),
      R.card + T.card ≤ 2 * rows p ∧
      W.first = parallel
        (parallel P.first (parallel B.first (fun _ => Equiv.refl _)))
        (parallel C.first (fun _ => Equiv.refl _)) ∧
      W.col = P.col ∧ W.lo = .inl (.inl P.lo) ∧ W.hi = .inl (.inl P.hi) := by
  obtain ⟨R, M, hr, fm, cm, lm, hm⟩ := mix_probes hinj hodd h P B s
  obtain ⟨T, W, ht, fw, cw, lw, hw⟩ := mix_probes hinj hodd h M C t
  exact ⟨R, T, W, by omega, by rw [fw, fm], cw.trans cm, by rw [lw, lm], by rw [hw, hm]⟩

/-- Two copies of the second probe implement any coefficient, with no
square-class restriction on the weight. -/
theorem Available.add_weight {n m : ℕ} (ha : Available L n a) (hb : Available L m b)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (u : ZMod p) :
    Available L (n + 2*m + 2*rows p) (fun Q => a Q + u * b Q) := by
  obtain ⟨s, t, hst⟩ := Mixing.sum_two_squares u
  have eq : (fun Q => a Q + u * b Q) = (fun Q => a Q + b Q * s^2 + b Q * t^2) := by
    funext Q
    rw [← hst]
    ring
  rw [eq]
  exact ha.mix_three hb hinj hodd h s t

/-- A normalized linear combination can be implemented by a single
probe at a cost linear in the number of additional coefficients. -/
theorem Available.linear_combination {A : Type*} {n m : ℕ}
    (ha : Available L n a)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hodd : Odd p) (h : Wiring L) (S : Finset A)
    (f : A → QuadraticForm (ZMod p) V → ZMod p)
    (hf : ∀ i ∈ S, Available L m (f i)) (u : A → ZMod p) :
    Available L (n + S.card * (2*m + 2*rows p))
      (fun Q => a Q + ∑ i ∈ S, u i * f i Q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ha
  | insert i S hi ih =>
    have old := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have step := old.add_weight (hf i (Finset.mem_insert_self i S)) hinj hodd h (u i)
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul,
      show n + (S.card * (2*m + 2*rows p) + (2*m + 2*rows p)) =
        n + S.card * (2*m + 2*rows p) + 2*m + 2*rows p by omega]
    have eq : (fun Q => a Q + ∑ j ∈ insert i S, u j * f j Q) =
        (fun Q => a Q + (∑ j ∈ S, u j * f j Q) + u i * f i Q) := by
      funext Q
      rw [Finset.sum_insert hi]
      abel
    rw [eq]
    exact step

end PhaseDetection.Glue
