module
public import ChainComparison.Representatives
public import ChainComparison.Digit

/-!
# The exact criterion for preservation of a step in length three
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]

/-- The six residue-field conditions on the three matrices. -/
structure Compatible (P : Step I k) (Q : Step J k) (f g h : Mat k I J) : Prop where
  one : Sends f P.U Q.U
  two : Sends f P.V Q.V
  three : ∀ x ∈ P.W, f x ∈ Q.W
  cross : Sends g P.U Q.V
  first : ∀ x ∈ coord k P.U, h x - Q.L (g x) ∈ Q.W
  second : ∀ x ∈ coord k P.V, g x + f (P.L x) - Q.L (f x) ∈ Q.W

def Preserves (D : RingData R k) (P : Step I k) (Q : Step J k) (A : Mat R I J) : Prop :=
  ∀ x ∈ test D P, A x ∈ test D Q

variable {D : RingData R k} {P : Step I k} {Q : Step J k}
  {f g h : Mat k I J} {F G H : Mat R I J} {A : Mat R I J}

theorem necessary (hf : Digit D f F) (hg : Digit D g G) (hh : Digit D h H)
    (hm : Preserves D P Q (assemble D F G H)) : Compatible P Q f g h := by
  have ht (a) (ha : a ∈ coord R P.U) : pack D (F a) (G a) (H a) ∈ test D Q :=
    hm _ (pure_first D ha)
  have hu : Sends f P.U Q.U := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := bar_lift D hu
    rw [← hf.res]
    exact first_residue (ht _ ha)
  have h1 : Sends g P.U Q.V := by
    intro u hu'
    obtain ⟨a,ha,rfl⟩ := bar_lift D hu'
    rw [← hg.res]
    exact second_residue (hf.zeros hu _ ha) (ht _ ha)
  have hv (b) (hb : b ∈ coord R P.V) :
      ∃ c, bar D c = P.L (bar D b) ∧ pack D 0 (F b) (G b + F c) ∈ test D Q := by
    obtain ⟨c,hc,hc'⟩ := middle_lift (P := P) D hb
    have ht' := hm _ hc'
    rw [pack_of_pack,map_zero,map_zero,map_zero,zero_add,zero_add] at ht'
    exact ⟨c,hc,ht'⟩
  have hw : Sends f P.V Q.V := by
    intro v hv'
    obtain ⟨b,hb,rfl⟩ := bar_lift D hv'
    obtain ⟨c,_,hc⟩ := hv b hb
    rw [← hf.res]
    exact second_residue (coord R Q.U).zero_mem hc
  refine ⟨hu,hw,?_,h1,?_,?_⟩
  · intro w hw'
    obtain ⟨c,rfl⟩ := bar_surj D w
    have hz := hm _ (pure_last.mpr hw')
    rw [map_smul,pure_last,assemble_apply,bar_pack,hf.res] at hz
    exact hz
  · intro u hu'
    obtain ⟨a,ha,rfl⟩ := bar_lift D hu'
    have hz := (test_iff (hf.zeros hu a ha) (hg.zeros h1 a ha)).mp (ht _ ha)
    rwa [hg.res,hh.res] at hz
  · intro v hv'
    obtain ⟨b,hb,rfl⟩ := bar_lift D hv'
    obtain ⟨c,hc,hmem⟩ := hv _ hb
    have hz := (test_iff (coord R Q.U).zero_mem (hf.zeros hw _ hb)).mp hmem
    rwa [bar_add,hg.res,hf.res,hf.res,hc] at hz

theorem sufficient (hf : Digit D f F) (hg : Digit D g G) (hh : Digit D h H)
    (hm : Compatible P Q f g h) : Preserves D P Q (assemble D F G H) := by
  rintro _ ⟨a,ha,b,hb,c,hc,rfl⟩
  rw [pack_of_pack]
  apply in_test (hf.zeros hm.one a ha)
    ((coord R Q.V).add_mem (hg.zeros hm.cross _ ha) (hf.zeros hm.two _ hb))
  rw [bar_add,bar_add,hh.res,hg.res,hf.res,bar_add,hg.res,hf.res,map_add]
  have h1 := hm.first _ (bar_mem D ha)
  have h2 := hm.second _ (bar_mem D hb)
  have h3 := hm.three _ hc
  rw [map_sub] at h3
  convert Q.W.add_mem (Q.W.add_mem h1 h2) h3 using 1
  abel

theorem preserves_iff (hf : Digit D f F) (hg : Digit D g G) (hh : Digit D h H) :
    Preserves D P Q (assemble D F G H) ↔ Compatible P Q f g h :=
  ⟨necessary hf hg hh,sufficient hf hg hh⟩

end Triple

end
end PhasePrices.ChainComparison
