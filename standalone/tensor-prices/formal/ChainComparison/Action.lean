module
public import ChainComparison.Criterion

/-!
# All the simultaneous top actions over different rings
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]

/-- The action computed in the residue field. Projection onto the
coordinate complement of U occurs inside the final correction. -/
def act (P : Step I k) (Q : Step J k) (f g h : Mat k I J) (r : Row I k) : Row J k :=
  read Q (f r.1) (g r.1 + f r.2.1) (h r.1 + g r.2.1 + f (P.L r.2.1 + r.2.2))

variable {D : RingData R k} {P : Step I k} {Q : Step J k}
  {f g h : Mat k I J} {F G H : Mat R I J} {A : Mat R I J}

lemma Preserves.radical (ha : Preserves D P Q A) {x : I → R}
    (hx : x ∈ Triple.radical D P) : A x ∈ Triple.radical D Q := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨A y, ha _ hy,(map_smul A D.π y).symm⟩

theorem actual_action (hf : Digit D f F) (hg : Digit D g G) (hh : Digit D h H)
    (hm : Compatible P Q f g h) {x : I → R} {r : Row I k} (hx : Rep D P x r) :
    Rep D Q (assemble D F G H x) (act P Q f g h r) := by
  have hp := sufficient hf hg hh hm
  obtain ⟨a,ha,b,hb,c,ha',hb',hc',hr⟩ := hx.valid.choose D
  have hcan : Rep D Q (assemble D F G H (pack D a b c)) (act P Q f g h r) := by
    refine ⟨hp _ hr.1,F a,hf.zeros hm.one _ ha,G a + F b,
      (coord R Q.V).add_mem (hg.zeros hm.cross _ ha) (hf.zeros hm.two _ hb),
      H a + G b + F c,(pack_of_pack _ _ _ _ _ _ _).symm,?_⟩
    simp only [act,bar_add,hf.res,hg.res,hh.res,ha',hb',hc']
  obtain ⟨s,hs⟩ := rep_exists (hp x hx.1)
  have he := hp.radical ((hx.eq_iff hr).mp rfl)
  rw [map_sub] at he
  rw [← (hs.eq_iff hcan).mpr he]
  exact hs

section
variable {α : Type*} (D : RingData R k) (P : α → Step I k) (Q : α → Step J k)
  (T : α → Row I k → Row J k)

/-- Only the restrictions of T to valid rows are examined. One and
the same ambient linear map must induce them at every test. -/
def Realized : Prop :=
  ∃ A : Mat R I J, ∀ i, Preserves D (P i) (Q i) A ∧
    ∀ x r, Rep D (P i) x r → Rep D (Q i) (A x) (T i r)

/-- A criterion involving only the common residue field. -/
def Allowed : Prop :=
  ∃ f g h : Mat k I J, ∀ i, Compatible (P i) (Q i) f g h ∧
    ∀ r, Valid (P i) r → act (P i) (Q i) f g h r = T i r

theorem action_iff [Fintype I] : Realized D P Q T ↔ Allowed P Q T := by
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨f,g,h,F,G,H,hf,hg,hh,rfl⟩ := three_digits D A
    refine ⟨f,g,h,fun i => ?_⟩
    have hm := necessary hf hg hh (hA i).1
    refine ⟨hm,?_⟩
    intro r hr
    obtain ⟨a,_,b,_,c,_,_,_,hx⟩ := hr.choose D
    exact (actual_action hf hg hh hm hx).unique ((hA i).2 _ _ hx)
  · rintro ⟨f,g,h,H⟩
    obtain ⟨F,hf⟩ := digit_exists D f
    obtain ⟨G,hg⟩ := digit_exists D g
    obtain ⟨L,hh⟩ := digit_exists D h
    refine ⟨assemble D F G L,fun i => ⟨sufficient hf hg hh (H i).1,?_⟩⟩
    intro x r hx
    rw [← (H i).2 _ hx.valid]
    exact actual_action hf hg hh (H i).1 hx

/-- Equality of all spaces of actions, including simultaneous constraints.
The coefficient rings need not admit a map in either direction. -/
theorem change_ring [Fintype I] {S : Type*} [CommRing S] (D' : RingData S k) :
    Realized D P Q T ↔ Realized D' P Q T := by
  rw [action_iff,action_iff]

end

end Triple

end
end PhasePrices.ChainComparison
