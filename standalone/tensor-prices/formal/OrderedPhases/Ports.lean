module

public import OrderedPhases.Reference
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.Group.Submonoid.Finite

@[expose] public section

/-!
# Coordinate separation by commutators

A port consists of the values attainable at one coordinate while
prescribed other coordinates are trivial. Covers combine by taking
commutators, which replaces two sets of killed coordinates by their union.
Mathlib indexes the lower central series starting at zero.
-/

namespace OrderedPhases

open scoped commutatorElement

variable {J G : Type*} [Group G]

/-- We always use the lower central series of the whole group. -/
abbrev lowerCentralSeries (H : Type*) [Group H] : ℕ → Subgroup H :=
  (⊤ : Subgroup H).lowerCentralSeries

theorem lowerCentralSeries_antitone : Antitone (lowerCentralSeries G) :=
  (⊤ : Subgroup G).lowerCentralSeries_antitone

theorem lowerCentralSeries.map {H : Type*} [Group H] (f : G →* H) (n : ℕ) :
    (lowerCentralSeries G n).map f ≤ lowerCentralSeries H n := by
  unfold lowerCentralSeries
  rw [Subgroup.map_lowerCentralSeries]
  exact Subgroup.lowerCentralSeries_mono _ le_top

def port (H : Subgroup (J → G)) (j : J) (S : Set J) : Subgroup G where
  carrier := {x | ∃ h ∈ H, h j = x ∧ ∀ k ∈ S, h k = 1}
  one_mem' := ⟨1,H.one_mem,rfl,fun _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,rfl,hu'⟩ ⟨v,hv,rfl,hv'⟩
    exact ⟨u*v,H.mul_mem hu hv,rfl,fun k hk => by rw [Pi.mul_apply,hu' k hk,hv' k hk,mul_one]⟩
  inv_mem' := by
    rintro _ ⟨u,hu,rfl,hu'⟩
    exact ⟨u⁻¹,H.inv_mem hu,rfl,fun k hk => by rw [Pi.inv_apply,hu' k hk,inv_one]⟩

theorem port_mono {H K : Subgroup (J → G)} (h : H ≤ K) (j : J) (S : Set J) :
    port H j S ≤ port K j S := by
  rintro x ⟨u,hu,hx,hz⟩
  exact ⟨u,h hu,hx,hz⟩

theorem port_bracket (H K : Subgroup (J → G)) (j : J) (S T : Set J) :
    ⁅port H j S,port K j T⁆ ≤ port ⁅H,K⁆ j (S ∪ T) := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨u,hu,rfl,hu'⟩ _ ⟨v,hv,rfl,hv'⟩
  refine ⟨⁅u,v⁆,Subgroup.commutator_mem_commutator hu hv,rfl,fun k hk => ?_⟩
  change ⁅u k,v k⁆ = 1
  rcases hk with hs | ht
  · rw [hu' k hs,commutatorElement_one_left]
  rw [hv' k ht,commutatorElement_one_right]

theorem port_single [DecidableEq J] {H : Subgroup (J → G)} {j : J} {S : Set J}
    (hs : ∀ k, k ≠ j → k ∈ S) {g : G} (hg : g ∈ port H j S) :
    (Pi.mulSingle j g : J → G) ∈ H := by
  obtain ⟨u,hu,rfl,hz⟩ := hg
  have he : (Pi.mulSingle j (u j) : J → G) = u := by
    funext k
    by_cases h : k = j
    · subst k
      simp
    rw [Pi.mulSingle_eq_of_ne h,hz k (hs k h)]
  rwa [he]

/-- A list is used so that its length counts actual bracket positions. -/
def unionOf (sets : List (Set J)) : Set J := {k | ∃ S ∈ sets, k ∈ S}

theorem unionOf_cons (s : Set J) (sets : List (Set J)) :
    unionOf (s :: sets) = s ∪ unionOf sets := by
  ext k
  simp [unionOf]

theorem central_step (n : ℕ) :
    lowerCentralSeries G (n+1) = ⁅(⊤ : Subgroup G),lowerCentralSeries G n⁆ :=
  Subgroup.commutator_comm _ _

theorem port_deep (H : Subgroup (J → G)) (j : J) (s : Set J) (sets : List (Set J))
    (hs : port H j s = ⊤) (ht : ∀ t ∈ sets, port H j t = ⊤) :
    lowerCentralSeries G sets.length ≤ port H j (unionOf (s :: sets)) := by
  induction sets generalizing s with
  | nil => simpa [unionOf] using (le_of_eq hs.symm)
  | cons t ts ih =>
    have h := ih t (ht t (by simp)) (fun u hu => ht u (by simp [hu]))
    rw [List.length_cons,central_step,unionOf_cons]
    have hb := port_bracket H H j s (unionOf (t :: ts))
    rw [hs] at hb
    exact (Subgroup.commutator_mono le_rfl h).trans
      (hb.trans (port_mono H.commutator_le_self _ _))

theorem port_derived (H : Subgroup (J → G)) (j : J) (s t : Set J) (sets : List (Set J))
    (hs : port H j s = ⊤) (ht : port H j t = ⊤)
    (hu : ∀ u ∈ sets, port H j u = ⊤) :
    lowerCentralSeries G (sets.length + 1) ≤ port ⁅H,H⁆ j (unionOf (s :: t :: sets)) := by
  have h := port_deep H j t sets ht hu
  rw [central_step,unionOf_cons]
  have hb := port_bracket H H j s (unionOf (t :: sets))
  rw [hs] at hb
  exact (Subgroup.commutator_mono le_rfl h).trans hb

end OrderedPhases
