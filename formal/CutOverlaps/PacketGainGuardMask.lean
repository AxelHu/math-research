import CutOverlaps.PacketGainGuardFamily

/-! An arbitrary finite product space with named coordinates.
The same product is exposed in the two opposite orders. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    (e : I ≃ (J → U)) (v : U)

def mask (s : Set J) (x : I) := e.symm (fun j => if j ∈ s then e x j else v)

omit [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] in
theorem mask_eq (s : Set J) {x y : I} :
    mask e v s x = mask e v s y ↔ ∀ j ∈ s, e x j = e y j := by
  simp only [mask,Equiv.apply_eq_iff_eq, funext_iff]
  exact ⟨fun h j hj => by simpa only [if_pos hj] using h j,
    fun h j => by split <;> simp_all⟩

def change (j : J) (u z : U) : Equiv.Perm I :=
  (e.trans (Equiv.piCongrRight fun i => if i = j then Equiv.swap u z else Equiv.refl U)).trans
    e.symm

omit [Fintype U] in
lemma equal_bins {s : Set J} {j : J} (out : j ∉ s) (u z : U) (x : I) :
    joint flat (fun i => e i j) (mask e v s) u x =
    joint flat (fun i => e i j) (mask e v s) z x := by
  simp only [joint,aggregate_apply,Prod.mk.injEq]
  apply Fintype.sum_equiv (change e j u z)
  intro i
  have eq : mask e v s (change e j u z i) = mask e v s i := by
    apply (mask_eq e v _).mpr
    intro k hk
    have ne : k ≠ j := fun h => out (h ▸ hk)
    simp [change,ne]
  have hit : e (change e j u z i) j = z ↔ e i j = u := by
    have sw : Equiv.swap u z (e i j) = z ↔ e i j = u := by
      rw [← (Equiv.swap u z).injective.eq_iff (a := e i j) (b := u),Equiv.swap_apply_left]
    simpa [change] using sw
  simp only [eq,hit,flat]

theorem independent [Nonempty U] {s : Set J} {j : J} (out : j ∉ s) (u : U) (x : I) :
    joint flat (fun i => e i j) (mask e v s) u x = flat u * aggregate (mask e v s) flat x := by
  have hp : (0:ℝ) < Fintype.card U := by positivity
  rw [← joint_marginal flat (fun i => e i j) (mask e v s)]
  unfold marginal
  have eq := fun z => equal_bins e v out z u x
  simp_rw [eq]
  rw [sum_const,card_univ,nsmul_eq_mul,flat, inv_mul_cancel_left₀ hp.ne']

end DistinctPressure.PacketGain.Guarding
