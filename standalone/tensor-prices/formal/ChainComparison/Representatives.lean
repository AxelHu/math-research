module
public import ChainComparison.Top

/-!
# Representatives, completeness and linearity on the actual top
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]

/-- A zero-extended representative of U, V/U and W/V. -/
structure Valid (P : Step I k) (r : Row I k) : Prop where
  one : r.1 ∈ coord k P.U
  two : r.2.1 ∈ coord k P.V
  two' : erase P.U r.2.1 = r.2.1
  three : r.2.2 ∈ P.W
  three' : erase P.V r.2.2 = r.2.2

/-- The actual graph of coordinates on a top, allowing all representatives. -/
def Rep (D : RingData R k) (P : Step I k) (x : I → R) (r : Row I k) : Prop :=
  x ∈ test D P ∧ ∃ a ∈ coord R P.U, ∃ b ∈ coord R P.V,
    ∃ c, pack D a b c = x ∧ read P (bar D a) (bar D b) (bar D c) = r

variable {P : Step I k} {D : RingData R k} {x y : I → R} {r s : Row I k}

lemma valid_read {u v w : I → k} (hu : u ∈ coord k P.U)
    (hv : v ∈ coord k P.V) (hw : w - P.L v ∈ P.W) : Valid P (read P u v w) := by
  have hL := P.lu _ (sub_erase P.U v)
  rw [map_sub] at hL
  have he := P.W.add_mem hw hL
  rw [sub_add_sub_cancel] at he
  refine ⟨hu,erase_mem hv,erase_idem _ _,?_,erase_idem _ _⟩
  have h := P.W.sub_mem he (P.vw (sub_erase P.V (w-P.L (erase P.U v))))
  rw [sub_sub_cancel] at h
  exact h

lemma Rep.valid (h : Rep D P x r) : Valid P r := by
  obtain ⟨hx,a,ha,b,hb,c,rfl,rfl⟩ := h
  exact valid_read (bar_mem D ha) (bar_mem D hb) ((test_iff ha hb).mp hx)

lemma rep_exists (hx : x ∈ test D P) : ∃ r, Rep D P x r := by
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := hx
  exact ⟨_,in_test ha hb hc,a,ha,b,hb,c,rfl,rfl⟩

lemma Rep.eq_iff (h : Rep D P x r) (h' : Rep D P y s) :
    r = s ↔ x-y ∈ radical D P := by
  obtain ⟨_,a,ha,b,hb,c,rfl,rfl⟩ := h
  obtain ⟨_,u,hu,v,hv,w,rfl,rfl⟩ := h'
  exact (pack_equiv D ha hb hu hv).symm

lemma Rep.unique (h : Rep D P x r) (h' : Rep D P x s) : r = s :=
  (h.eq_iff h').mpr (by rw [sub_self];exact (radical _ _).zero_mem)

/-- Representatives can be chosen with exactly the prescribed three
residues, although an arbitrary element of the fiber need not have them. -/
theorem Valid.choose (D : RingData R k) (h : Valid P r) :
    ∃ a ∈ coord R P.U, ∃ b ∈ coord R P.V, ∃ c : I → R,
      bar D a = r.1 ∧ bar D b = r.2.1 ∧ bar D c = P.L r.2.1 + r.2.2 ∧
        Rep D P (pack D a b c) r := by
  obtain ⟨a,ha,he⟩ := bar_lift D h.one
  obtain ⟨b,hb,hf⟩ := bar_lift D h.two
  obtain ⟨c,hg⟩ := bar_surj D (P.L r.2.1 + r.2.2)
  refine ⟨a,ha,b,hb,c,he,hf,hg,in_test ha hb ?_,a,ha,b,hb,c,rfl,?_⟩
  · rw [hf,hg,add_sub_cancel_left]
    exact h.three
  · rw [he,hf,hg,read,h.two',add_sub_cancel_left,h.three']

lemma Rep.add (h : Rep D P x r) (g : Rep D P y s) : Rep D P (x+y) (r+s) := by
  obtain ⟨hx,a,ha,b,hb,c,rfl,rfl⟩ := h
  obtain ⟨hy,u,hu,v,hv,w,rfl,rfl⟩ := g
  refine ⟨(test D P).add_mem hx hy,_,(coord R P.U).add_mem ha hu,_,
    (coord R P.V).add_mem hb hv,c+w,pack_add D _ _ _ _ _ _,?_⟩
  simp only [read,bar_add,map_add,add_sub_add_comm]
  rfl

lemma Rep.smul (h : Rep D P x r) (a : R) : Rep D P (a • x) (D.red a • r) := by
  obtain ⟨hx,u,hu,v,hv,w,rfl,rfl⟩ := h
  refine ⟨(test D P).smul_mem a hx,_,(coord R P.U).smul_mem a hu,_,
    (coord R P.V).smul_mem a hv,a • w,pack_smul D _ _ _ _,?_⟩
  simp only [read,bar_smul,map_smul,← smul_sub]
  rfl

end Triple

end
end PhasePrices.ChainComparison
