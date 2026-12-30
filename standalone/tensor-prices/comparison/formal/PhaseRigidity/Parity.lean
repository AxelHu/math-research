module

public import PhaseRigidity.Graph

@[expose] public section

/-!
# The scalar obstruction and the two parity classes

Each connected component meets at most two components of the two-step
network. In a bipartite component we assign the multiplier to one side.
The two sides agree precisely when an odd closed walk is present.
-/

namespace PhaseRigidity.Graph

variable {V A : Type*} [CommGroup A] (G : Graph V A)

private def sides (x : V) : Set V :=
  {z | z = G.pairs.root x ∨ ∃ y a, G.edge x y a ∧ z = G.pairs.root y}

private noncomputable def select (s : Set V) (h : s.Nonempty) := h.choose

private noncomputable def pivot (x : V) : V :=
  select (G.sides x) ⟨_,Or.inl rfl⟩

variable {G} {x y : V} {a : A}

private theorem sides_edge (h : G.edge x y a) :
    G.sides x = {G.pairs.root x,G.pairs.root y} := by
  ext z
  change _ ↔ z = G.pairs.root x ∨ z = G.pairs.root y
  constructor
  · rintro (he | ⟨v,b,hb,rfl⟩)
    · exact Or.inl he
    exact Or.inr (Network.step (two_step (G.symm hb) h)).reach.root_eq
  · rintro (he | he)
    · exact Or.inl he
    exact Or.inr ⟨y,a,h,he⟩

private theorem pivot_edge (h : G.edge x y a) :
    G.pivot x = G.pivot y ∧ (G.pivot x = G.pairs.root x ∨ G.pivot x = G.pairs.root y) := by
  have hs : G.sides x = G.sides y := by
    rw [sides_edge h,sides_edge (G.symm h),Set.pair_comm]
  have hm : G.pivot x ∈ G.sides x :=
    (show (G.sides x).Nonempty from ⟨_,Or.inl rfl⟩).choose_spec
  rw [sides_edge h] at hm
  exact ⟨by unfold pivot; congr 1,hm⟩

private theorem square_of_same {b ρ : V → A} (h : G.Normal b ρ) (ho : G.OddSquare)
    (he : G.edge x y a) (hr : G.pairs.root x = G.pairs.root y) : IsSquare (ρ x) := by
  obtain ⟨n,r,hw⟩ := Network.reach_iff_root_eq.mpr hr
  have hs := ho hw (G.symm he)
  rw [h.odd_value hw (G.symm he)] at hs
  have hh : IsSquare (b x * b x) := ⟨b x,rfl⟩
  simpa only [mul_div_cancel_left] using hs.div hh

open scoped Classical

private noncomputable def extra (G : Graph V A) (ρ : V → A) (x : V) : A :=
  if h : IsSquare (ρ x) then h.choose
  else if G.pivot x = G.pairs.root x then 1 else ρ x

private theorem extra_edge {b ρ : V → A} (h : G.Normal b ρ) (ho : G.OddSquare)
    (he : G.edge x y a) : G.extra ρ x * G.extra ρ y = ρ x := by
  unfold extra
  rw [← (h he).2]
  by_cases hs : IsSquare (ρ x)
  · rw [dite_eq_left hs,dite_eq_left hs]
    exact hs.choose_spec.symm
  rw [dite_eq_right hs,dite_eq_right hs]
  have hn : G.pairs.root x ≠ G.pairs.root y := fun e => hs (square_of_same h ho he e)
  obtain ⟨hp,hl | hr⟩ := pivot_edge he
  · rw [← hp,hl,ite_eq_left rfl,ite_eq_right hn,one_mul]
  · rw [← hp,hr,ite_eq_left rfl,ite_eq_right hn.symm,mul_one]

theorem scalar_iff : (∃ s, G.Scalar s) ↔ G.Balanced ∧ G.OddSquare := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨h.potential.consistent,h.oddSquare⟩
  rintro ⟨hb,ho⟩
  obtain ⟨b,ρ,h⟩ := balanced_iff_normal.mp hb
  refine ⟨fun x => b x * G.extra ρ x,fun x y a he => ?_⟩
  change a = (b x * G.extra ρ x) * (b y * G.extra ρ y)
  rw [(h he).1,← extra_edge h ho he]
  ac_rfl

/-- When the even constraints hold, a failing odd walk can also be
chosen with a short even prefix. -/
theorem Balanced.oddSquare_iff_short [Fintype V] (h : G.Balanced) :
    G.OddSquare ↔ ∀ x y n r a, n < Fintype.card V →
      G.pairs.Walk x y n r → G.edge y x a → IsSquare (a/r) := by
  refine ⟨fun ho _ _ _ _ _ _ hw he => ho hw he, ?_⟩
  intro hs x y n r a hw he
  obtain ⟨m,hm,s,hv⟩ := hw.reach.short
  rw [h.odd_unique hw he hv he]
  exact hs x y m s a hm hv he

/-- Normalized edge weights are constant on each connected component. -/
theorem Normal.constant {b ρ : V → A} (h : G.Normal b ρ)
    (hc : Relation.EqvGen (fun i j => ∃ a, G.edge i j a) x y) : ρ x = ρ y := by
  induction hc with
  | rel _ _ he =>
    obtain ⟨_,he⟩ := he
    exact (h he).2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj

end PhaseRigidity.Graph
