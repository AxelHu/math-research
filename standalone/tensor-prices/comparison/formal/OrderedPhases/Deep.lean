module

public import OrderedPhases.Cyclic

@[expose] public section

/-!
# Coordinate separation in a cyclic extension

With each new isolating set we descend one step in the lower central
series. The first inclusion uses the ambient normalizer of the row
subgroup. The second simultaneously keeps track of the intersection
with the derived subgroup of the kernel. The normalizer is allowed to
be larger than the translation group used to witness its projections.
-/

namespace OrderedPhases

open scoped commutatorElement

variable {J G : Type*} [Group G] {N : Subgroup G} {a : G}
  {H : Subgroup (J → G)} {j : J}

theorem normalized_bracket (U : Subgroup G) : ⁅Subgroup.normalizer (U : Set G),U⁆ ≤ U := by
  apply Subgroup.commutator_le.mpr
  intro g hg x hx
  rw [commutatorElement_def]
  exact U.mul_mem ((Subgroup.mem_normalizer_iff.mp hg x).mp hx) (U.inv_mem hx)

theorem normalized_derived (U : Subgroup G) :
    ⁅Subgroup.normalizer (U : Set G),⁅U,U⁆⁆ ≤ ⁅U,U⁆ := by
  apply Subgroup.commutator_le.mpr
  intro g hg x hx
  let f := (MulAut.conj g).toMonoidHom
  have h : U.map f ≤ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hg y).mp hy
  have hh : ⁅U,U⁆.map f ≤ ⁅U,U⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono h h
  rw [commutatorElement_def]
  exact ⁅U,U⁆.mul_mem (hh ⟨x,hx,rfl⟩) (⁅U,U⁆.inv_mem hx)

def Full (N : Subgroup G) (H : Subgroup (J → G)) (j : J) (S : Set J) : Prop :=
  N ≤ port H j S ∧ port (Subgroup.normalizer (H : Set (J → G))) j S = ⊤

def Access (N B : Subgroup G) (H : Subgroup (J → G)) (j : J) (S : Set J) : Prop :=
  B ≤ port H j S ∧ B ⊓ ⁅N,N⁆ ≤ port ⁅H,H⁆ j S

theorem Full.base {S : Set J} (h : Full N H j S) : Access N N H j S := by
  have hb := port_bracket H H j S S
  rw [Set.union_self] at hb
  exact ⟨h.1,inf_le_right.trans ((Subgroup.commutator_mono h.1 h.1).trans hb)⟩

theorem port_derived_le (hn : ∀ g ∈ H, g j ∈ N) (S : Set J) :
    port ⁅H,H⁆ j S ≤ ⁅N,N⁆ := by
  let f := Pi.evalMonoidHom (fun _ : J => G) j
  have hh : H.map f ≤ N := by
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  have h : ⁅H,H⁆.map f ≤ ⁅N,N⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono hh hh
  rintro _ ⟨x,hx,rfl,_⟩
  exact h ⟨x,hx,rfl⟩

theorem Full.next {B : Subgroup G} [B.Normal] {S T : Set J} (h : Full N H j S)
    (hc : CyclicData N a) (hn : ∀ g ∈ H, g j ∈ N)
    (ht : Access N B H j T) : Access N ⁅(⊤ : Subgroup G),B⁆ H j (S ∪ T) := by
  let K := Subgroup.normalizer (H : Set (J → G))
  have hk : port K j S = ⊤ := h.2
  have hb (R : Set J) : ⁅(⊤ : Subgroup G),port ⁅H,H⁆ j R⁆ ≤ port ⁅H,H⁆ j (S ∪ R) := by
    have hb := port_bracket K ⁅H,H⁆ j S R
    rw [hk] at hb
    exact hb.trans (port_mono (normalized_derived H) _ _)
  have : (port ⁅H,H⁆ j (S ∪ T)).Normal := by
    apply Subgroup.commutator_top_left_le_iff.mp
    simpa only [← Set.union_assoc,Set.union_self] using hb (S ∪ T)
  have hBN : B ≤ N := by
    intro x hx
    obtain ⟨y,hy,rfl,_⟩ := ht.1 hx
    exact hn y hy
  refine ⟨?_,hc.step hBN (port_derived_le hn _) ?_ ?_⟩
  · have he := port_bracket K H j S T
    rw [hk] at he
    exact (Subgroup.commutator_mono le_rfl ht.1).trans
      (he.trans (port_mono (normalized_bracket H) _ _))
  · exact (Subgroup.commutator_mono h.1 ht.1).trans (port_bracket H H j S T)
  exact (Subgroup.commutator_mono le_rfl ht.2).trans (hb T)

/-- For r+2 sets this separates the (r+2)-nd lower central term.
Mathlib numbers the full group as term zero. -/
theorem deep_access [N.Normal] (hc : CyclicData N a) (hn : ∀ g ∈ H, g j ∈ N)
    (S T : Set J) (sets : List (Set J)) (hs : Full N H j S) (ht : Full N H j T)
    (hu : ∀ U ∈ sets, Full N H j U) :
    Access N (lowerCentralSeries G (sets.length+1)) H j (unionOf (S :: T :: sets)) := by
  induction sets generalizing S T with
  | nil =>
    rw [List.length_nil,Nat.zero_add,hc.first,unionOf_cons]
    simpa only [unionOf_cons,show unionOf ([] : List (Set J)) = ∅ by ext; simp [unionOf],
      Set.union_empty] using hs.next hc hn ht.base
  | cons U sets ih =>
    have he := ih T U ht (hu U (by simp)) (fun V hv => hu V (by simp [hv]))
    rw [List.length_cons,central_step,unionOf_cons]
    exact hs.next hc hn he

end OrderedPhases
