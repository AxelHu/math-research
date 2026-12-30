module
public import ChainComparison.Coordinates

/-!
# Normal form and the three successive residues
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]

/-- A single step of three flags in coordinates adapted to the first two. -/
structure Step (I k : Type*) [Field k] where
  U : Set I
  V : Set I
  W : Submodule k (I → k)
  L : (I → k) →ₗ[k] (I → k)
  uv : U ⊆ V
  vw : coord k V ≤ W
  lu : ∀ x ∈ coord k U, L x ∈ W

variable (D : RingData R k) (P : Step I k)

def test : Submodule R (I → R) where
  carrier := {x | ∃ a ∈ coord R P.U, ∃ b ∈ coord R P.V,
    ∃ c, bar D c - P.L (bar D b) ∈ P.W ∧ pack D a b c = x}
  zero_mem' := ⟨0,(coord _ _).zero_mem,0,(coord _ _).zero_mem,0,by simp,by simp [pack]⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,c,hc,rfl⟩ ⟨x,hx,y,hy,z,hz,rfl⟩
    refine ⟨_,(coord _ _).add_mem ha hx,_,(coord _ _).add_mem hb hy,c+z,?_,
      pack_add D _ _ _ _ _ _⟩
    rw [bar_add,bar_add,map_add,add_sub_add_comm]
    exact P.W.add_mem hc hz
  smul_mem' := by
    rintro r _ ⟨a,ha,b,hb,c,hc,rfl⟩
    refine ⟨_,(coord _ _).smul_mem r ha,_,(coord _ _).smul_mem r hb,r • c,?_,
      pack_smul D _ _ _ _⟩
    rw [bar_smul,bar_smul,map_smul,← smul_sub]
    exact P.W.smul_mem _ hc

variable {D P} {a b c x : I → R}

lemma in_test (ha : a ∈ coord R P.U) (hb : b ∈ coord R P.V)
    (hc : bar D c - P.L (bar D b) ∈ P.W) : pack D a b c ∈ test D P :=
  ⟨a,ha,b,hb,c,hc,rfl⟩

lemma first_residue (h : pack D a b c ∈ test D P) : bar D a ∈ coord k P.U := by
  obtain ⟨x,hx,y,_,z,_,he⟩ := h
  have he' := congrArg (bar D) he
  rw [bar_pack,bar_pack] at he'
  exact he' ▸ bar_mem D hx

lemma second_difference {x y z : I → R}
    (ha : a ∈ coord R P.U) (hx : x ∈ coord R P.U)
    (he : pack D x y z = pack D a b c) :
    bar D b - bar D y ∈ coord k P.U := by
  intro i hi
  have ht := congrFun he i
  rw [pack_apply,pack_apply,hx i hi,ha i hi,zero_add,zero_add] at ht
  exact sub_eq_zero.mpr (pi_eq_leading D ht.symm)

lemma second_residue (ha : a ∈ coord R P.U) (h : pack D a b c ∈ test D P) :
    bar D b ∈ coord k P.V := by
  obtain ⟨x,hx,y,hy,z,_,he⟩ := h
  have hu := coord_mono P.uv (second_difference ha hx he)
  simpa only [sub_add_cancel] using (coord k P.V).add_mem hu (bar_mem D hy)

lemma test_iff (ha : a ∈ coord R P.U) (hb : b ∈ coord R P.V) :
    pack D a b c ∈ test D P ↔ bar D c - P.L (bar D b) ∈ P.W := by
  refine ⟨?_,in_test ha hb⟩
  rintro ⟨x,hx,y,hy,z,hz,he⟩
  have he' : bar D c - bar D z ∈ coord k P.V := by
    intro i hi
    have ht := congrFun he i
    have hu : i ∉ P.U := fun h => hi (P.uv h)
    simp only [pack_apply,hx i hu,ha i hu,hy i hi,hb i hi,mul_zero,zero_add] at ht
    exact sub_eq_zero.mpr ((soc_eq D).mp ht.symm)
  have hL := P.lu _ (second_difference ha hx he)
  rw [map_sub] at hL
  have hd := P.W.sub_mem (P.W.add_mem (P.vw he') hz) hL
  rwa [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hd

lemma pure_first (D : RingData R k) (ha : a ∈ coord R P.U) : a ∈ test D P := by
  refine ⟨a,ha,0,(coord R P.V).zero_mem,0,by simp,?_⟩
  simp [pack]

lemma pure_last {c : I → R} :
    D.π ^ 2 • c ∈ test D P ↔ bar D c ∈ P.W := by
  simpa [pack] using
    (test_iff (D := D) (P := P) (c := c) (coord R P.U).zero_mem (coord R P.V).zero_mem)

lemma middle_lift (D : RingData R k) (hb : b ∈ coord R P.V) :
    ∃ c, bar D c = P.L (bar D b) ∧ pack D 0 b c ∈ test D P := by
  obtain ⟨c,hc⟩ := bar_surj D (P.L (bar D b))
  exact ⟨c,hc,in_test (coord R P.U).zero_mem hb (by rw [hc,sub_self];exact P.W.zero_mem)⟩

/-- The submodule removed when reading the top. -/
def radical (D : RingData R k) (P : Step I k) : Submodule R (I → R) :=
  (test D P).map (D.π • LinearMap.id)

lemma radical_iff :
    x ∈ radical D P ↔ ∃ a ∈ coord R P.U, ∃ b ∈ coord R P.V, D.π • a + D.π ^ 2 • b = x := by
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,w,_,rfl⟩,rfl⟩
    exact ⟨u,hu,v,hv,(pi_pack D u v w).symm⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    obtain ⟨w,hw,_⟩ := middle_lift (P := P) D hv
    exact ⟨_,in_test hu hv (by rw [hw,sub_self];exact P.W.zero_mem),pi_pack D u v w⟩

end Triple

end
end PhasePrices.ChainComparison
