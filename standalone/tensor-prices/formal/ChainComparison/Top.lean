module
public import ChainComparison.Normal

/-!
# Canonical coordinates on each top
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]

variable {D : RingData R k} {P : Step I k} {a b c x y z : I → R}

lemma soc_mem_of_coord (D : RingData R k) {x : I → R}
    (h : bar D x ∈ coord k P.V) : D.π ^ 2 • x ∈ radical D P := by
  obtain ⟨t,ht,he⟩ := bar_lift D h
  exact radical_iff.mpr ⟨0,(coord _ _).zero_mem,t,ht,
    by rw [smul_zero,zero_add]; exact (soc_smul D).mpr he⟩

lemma middle_mem_of_coord (hb : b ∈ coord R P.V) (h : bar D b ∈ coord k P.U) :
    D.π • b ∈ radical D P := by
  obtain ⟨t,ht,he⟩ := bar_lift D h
  have h' := (coord R P.V).sub_mem hb (coord_mono P.uv ht)
  obtain ⟨y,hy,hy'⟩ := coord_div D h' (by rw [bar_sub,he,sub_self])
  refine radical_iff.mpr ⟨t,ht,y,hy,?_⟩
  rw [sq,mul_smul,← smul_add,← hy',add_sub_cancel]

/-- Changing representatives within a single generator family costs one
power. No carries from another family may be silently discarded. -/
theorem pack_radical (ha : a ∈ coord R P.U) (hb : b ∈ coord R P.V) :
    pack D a b c ∈ radical D P ↔
      bar D a = 0 ∧ bar D b ∈ coord k P.U ∧ bar D c ∈ coord k P.V := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,he⟩ := radical_iff.mp h
    have ht := congrArg (bar D) he
    simp only [bar_pack,bar_add,bar_smul,red_pi,map_pow,zero_pow (by decide : 2 ≠ 0),
      zero_smul,add_zero] at ht
    refine ⟨ht.symm,?_,?_⟩
    · intro i hi
      have hi' := congrFun he i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx i hi,pack_apply,ha i hi,
        zero_add] at hi'
      have h0 := pi_eq_leading D hi'.symm
      exact h0.trans (map_zero _)
    · intro i hi
      have hu : i ∉ P.U := fun h => hi (P.uv h)
      have hi' := congrFun he i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx i hu,hy i hi,pack_apply,ha i hu,
        hb i hi,mul_zero,zero_add] at hi'
      exact (D.soc _).mp hi'.symm
  · rintro ⟨h₀,h₁,h₂⟩
    obtain ⟨t,ht,he⟩ := coord_div D ha h₀
    have hu : a ∈ radical D P := by
      exact radical_iff.mpr ⟨t,ht,0,(coord _ _).zero_mem,by rw [smul_zero,add_zero,← he]⟩
    exact (radical D P).add_mem ((radical D P).add_mem hu (middle_mem_of_coord hb h₁))
      (soc_mem_of_coord D h₂)

/-- Use zero extension from a coordinate complement to write the two
quotients. The third component represents a class in W/V. -/
abbrev Row (I k : Type*) := (I → k) × (I → k) × (I → k)

def read (P : Step I k) (u v w : I → k) : Row I k :=
  (u,erase P.U v,erase P.V (w - P.L (erase P.U v)))

lemma read_eq (P : Step I k) (u v w t y z : I → k) :
    read P u v w = read P t y z ↔ u = t ∧ v-y ∈ coord k P.U ∧ w-z ∈ coord k P.V := by
  simp only [read,Prod.mk.injEq,← erase_ker,map_sub]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    rw [h₂,sub_left_inj] at h₃
    exact ⟨h₁,sub_eq_zero.mpr h₂,sub_eq_zero.mpr h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    rw [sub_eq_zero] at h₂ h₃
    rw [h₁,h₂,h₃]
    exact ⟨rfl,rfl,rfl⟩

theorem pack_equiv (D : RingData R k) (ha : a ∈ coord R P.U) (hb : b ∈ coord R P.V)
    (hx : x ∈ coord R P.U) (hy : y ∈ coord R P.V) :
    pack D a b c - pack D x y z ∈ radical D P ↔
      read P (bar D a) (bar D b) (bar D c) = read P (bar D x) (bar D y) (bar D z) := by
  rw [← pack_sub,pack_radical ((coord R P.U).sub_mem ha hx)
    ((coord R P.V).sub_mem hb hy),bar_sub,bar_sub,bar_sub,sub_eq_zero,read_eq]

end Triple

end
end PhasePrices.ChainComparison
