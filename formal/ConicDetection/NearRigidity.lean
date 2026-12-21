import ConicDetection.Pencil

/-!
# Rigidity beyond the maximum-length case

Two independent length bounds are sufficient. They are strict and
both arise from the geometry of the matching space before refinement.
-/

namespace ConicDetection

open Finset PhaseDetection PhaseDetection.Refinement

variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup E] [Module K E]

/-- A nonzero leading coefficient gives at most two roots, including
in characteristic two. -/
theorem quadratic_line (q : QuadraticForm K E) (u x : E) (hx : q x ≠ 0)
    (s : Finset K) (hs : ∀ t ∈ s, q (u + t • x) = 0) : #s ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #s by omega)
  have he : 1 < #(s.erase a) := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp he
  obtain ⟨hba,hb'⟩ := mem_erase.mp hb
  obtain ⟨hca,hc'⟩ := mem_erase.mp hc
  obtain ⟨B,add⟩ := q.exists_companion
  have eval (t : K) : q (u + t • x) = q u + t ^ 2 * q x + t * B u x := by
    simp only [add, q.map_smul, map_smul, smul_eq_mul, sq]
  have heq : (a-b) * (a-c) * (b-c) * q x = 0 := by
    calc
      _ = (b-c)*q (u + a • x) + (c-a)*q (u + b • x) + (a-b)*q (u + c • x) := by
        rw [eval, eval, eval]
        ring
      _ = 0 := by rw [hs _ ha, hs _ hb', hs _ hc']; simp
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hba.symm)
    (sub_ne_zero.mpr hca.symm)) (sub_ne_zero.mpr hbc)) hx heq

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq K]
variable {L : J → V →ₗ[K] K} {π τ : J → Equiv.Perm I}
variable {X Y U W : I → V} {Q : QuadraticForm K V} {r : ℕ}

/-- The two tables in any solution are obtained from the original pair
by one scalar and a common translation. -/
theorem near_rigidity (hL : Agreement L r)
    (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + 2 < Fintype.card J)
    (hsep : r < Fintype.card J) (hm : Match L π τ X Y)
    (hd : defect Q X Y ≠ 0) (hw : Match L π τ U W) :
    ∃ (t : K) (v : V), (∀ i, U i + t • X i = v) ∧ ∀ i, W i + t • Y i = v := by
  apply Near.pencil hL hn ht hsep hm (f := Q) (sub_ne_zero.mp hd) hw
  intro s hs
  apply quadratic_line (defectForm I Q) (U,W) (X,Y) _ s
  · intro t h
    rw [defectForm_apply]
    exact sub_eq_zero.mpr (hs t h)
  · rw [defectForm_apply]
    exact hd

/-- The isomorphism concerns the original two permutations. -/
theorem near_parametrization (hL : Agreement L r)
    (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + 2 < Fintype.card J)
    (hsep : 2 * r < Fintype.card J)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (c : K) (e : (V × K) ≃ₗ[K] matchingSpace L π τ), c ≠ 0 ∧
      (∀ wt, defect Q (e wt).val.1 (e wt).val.2 = c * wt.2 ^ 2) ∧
      ∀ w i, (e (w,0)).val.1 i = w ∧ (e (w,0)).val.2 i = w := by
  obtain ⟨ρ, c, e, hc, hsub, hq, hw⟩ := rank_one_linear L Q π τ
    (hL.separates (by omega)) (hL.hidden hsep Q) hdet
  let S := matchingSpace L π ρ
  let z := e (0,1)
  have hd : defect Q z.val.1 z.val.2 ≠ 0 := by simpa [z, hq] using hc
  have he : matchingSpace L π τ = S := by
    apply le_antisymm
    · intro y hy
      obtain ⟨t,v,hu,hv⟩ := near_rigidity hL hn ht (by omega)
        (hsub _ _ z.property) hd (show Match L π τ y.1 y.2 from hy)
      have key : y + t • z.val = (e (v,0)).val := by
        apply Prod.ext
        · exact funext fun i => (hu i).trans (hw v i).1.symm
        · exact funext fun i => (hv i).trans (hw v i).2.symm
      have hsum : y + t • z.val ∈ S := key.symm ▸ (e (v,0)).property
      simpa using S.sub_mem hsum (S.smul_mem t z.property)
    · exact fun y hy => hsub y.1 y.2 hy
  rw [he]
  exact ⟨c,e,hc,hq,hw⟩

variable [Fintype K] [Fintype V]

theorem near_moment (hL : Agreement L r)
    (hn : (Fintype.card I - 1) * r < Fintype.card J)
    (ht : Fintype.card I * (r - 1) + 2 < Fintype.card J)
    (hsep : 2 * r < Fintype.card J) {ψ : AddChar K ℂ}
    (hneq : moment L Q π τ ψ 1 ≠ moment L Q π τ ψ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ a, moment L Q π τ ψ a =
      Fintype.card V * quadraticSum ψ (a * c) / (Fintype.card V : ℂ) ^ Fintype.card I := by
  obtain ⟨c, e, hc, eq, _⟩ := near_parametrization hL hn ht hsep (witness_of_moment_ne hneq)
  exact ⟨c, hc, moment_of_parametrization e.toEquiv eq ψ⟩

end ConicDetection
