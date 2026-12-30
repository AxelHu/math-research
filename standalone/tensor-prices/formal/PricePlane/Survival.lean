module

public import PricePlane.Power

/-!
# Split trees stay away from zero

For a chosen old coefficient one can find a diagonal entry at which
only the desired branch contributes. Thus each legal summand is nonzero
whenever the parent is nonzero. The argument works even when an exterior
register introduced at an earlier node is present.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Fintype Matrix

section Wedge
variable {J : Type*} [LinearOrder J] [Fintype J] {i : J} {k : ℕ}

theorem occupied {s : Layer J k} (hs : i ∈ s.val) (z : ℂ) :
    raiseOp k i (column s z) = 0 := by
  ext t
  change (∑ u : Layer J k, up k i t u * (column s z) u) = 0
  apply Finset.sum_eq_zero
  intro u _
  by_cases he : u = s
  · subst u
    simp [up,create,hs]
  · simp [column,Ne.symm he]

theorem vacant {s : Layer J (k+1)} (hs : i ∉ s.val) (v : Wedge J k) :
    raiseOp k i v s = 0 := by
  change (∑ u : Layer J k, up k i s u * v u) = 0
  apply Finset.sum_eq_zero
  intro u _
  have h : s.val ≠ insert i u.val := by
    intro he
    exact hs (he.symm ▸ Finset.mem_insert_self _ _)
  simp [up,create,h]

end Wedge

namespace Geometry
variable {I A : Type*} [DecidableEq I] (G : Geometry I) (n : ℕ)

theorem part_diagonal (i : I) (k : ℕ) (X : G.Signal n A) (a : A) (x : G.Index n)
    (s : G.Aux n i k) (b : Bool) (h : x i ∈ s.val ↔ b = true) :
    G.part n i k b X (a,s,s) x = X a x / ↑(√(card (G.Aux n i k) : ℝ)) := by
  have he := congrFun (congrFun (G.reassemble n i k X) (a,s,s)) x
  simp only [Pi.add_apply,tag,column,WithLp.ofLp_toLp] at he
  cases b
  · have hv : x i ∉ s.val := fun e => Bool.false_ne_true (h.mp e)
    have hz : G.part n i k true X (a,s,s) x = 0 := vacant hv _
    rwa [hz,add_zero] at he
  · have hv := h.mpr rfl
    have hz : G.part n i k false X (a,s,s) x = 0 := by
      have ha (j) : emit (k+1) (column s (X a (Function.update x i j))) (x i) = 0 :=
        occupied hv _
      simp only [part,Bool.false_eq_true,ite_false,upperRoute,collect,ha,map_zero,
        Finset.sum_const_zero,PiLp.zero_apply]
    rwa [hz,zero_add] at he

omit [DecidableEq I] in
theorem witness {i : I} {k : ℕ} (hk : k+2 ≤ G.d i^n) (x : G.Index n) (b : Bool) :
    ∃ s : G.Aux n i k, x i ∈ s.val ↔ b = true := by
  cases b
  · have h : k+1 ≤ (Finset.univ.erase (x i)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      unfold Letter
      rw [card_fin]
      omega
    obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq h
    exact ⟨⟨s,he⟩,iff_of_false (fun hh => Finset.notMem_erase _ _ (hs hh))
      Bool.false_ne_true⟩
  · obtain ⟨s,hs,_,he⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ {x i}) (by simp : ({x i} : Finset _).card ≤ k+1)
      (by simp [Letter]; omega)
    exact ⟨⟨s,he⟩,iff_of_true (hs (Finset.mem_singleton_self _)) rfl⟩

theorem part_ne {i : I} {k : ℕ} (hk : k+2 ≤ G.d i^n) (b : Bool)
    {X : G.Signal n A} (hx : X ≠ 0) : G.part n i k b X ≠ 0 := by
  intro h
  apply hx
  funext a x
  obtain ⟨s,hs⟩ := G.witness n hk x b
  have he := G.part_diagonal n i k X a x s b hs
  rw [h,Pi.zero_apply,Pi.zero_apply] at he
  have hp : (0 : ℝ) < card (G.Aux n i k) := by exact_mod_cast G.aux_pos n hk
  exact (div_eq_zero_iff.mp he.symm).resolve_right
    (Complex.ofReal_ne_zero.mpr (by positivity))

omit [DecidableEq I] in
theorem power_ne {X : G.Single A} (hx : X ≠ 0) : G.tensorPower n X ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hx
  obtain ⟨x,hx'⟩ := Function.ne_iff.mp ha
  have he : X a x ≠ 0 := hx'
  intro h
  have hz := congrFun (congrFun h (fun _ => a)) (fun i => (G.string n i).symm (fun _ => x i))
  exact (pow_ne_zero n he) (by simpa [tensorPower] using hz)

end Geometry
end PhasePrices.Plane
