module
public import ChainComparison.Preparation

/-!
# Reconstructing an entire submodule from its three residues
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]


variable {D : RingData R k} {Y : Submodule R (I → R)} {U V : Set I}
  {Z : Mat R I I} {L : Mat k I I}

lemma Prepared.uv (h : Prepared D Y U V) : U ⊆ V := by
  classical
  intro i hi
  have he : Pi.single i (1 : k) ∈ coord k U :=
    fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _
  have hle : coord k U ≤ coord k V := h.first ▸ h.second ▸ layer_succ D 0 Y
  by_contra hh
  simpa using hle he i hh

def Prepared.step (h : Prepared D Y U V) (hz : ∀ b, bar D (Z b) = L (bar D b))
    (hm : ∀ b ∈ coord R V, D.π • b + D.π ^ 2 • Z b ∈ Y) : Step I k where
  U := U
  V := V
  W := layer D 2 Y
  L := L
  uv := h.uv
  vw := by rw [← h.second];exact layer_succ D 1 Y
  lu := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := bar_lift D hx
    rw [← hz, layer_last]
    have hh := hm a (coord_mono h.uv ha)
    simpa only [add_sub_cancel_left] using Y.sub_mem hh (Y.smul_mem D.π (h.lifted ha))

theorem Prepared.decompose (h : Prepared D Y U V) (hz : ∀ b, bar D (Z b) = L (bar D b))
    (hm : ∀ b ∈ coord R V, D.π • b + D.π ^ 2 • Z b ∈ Y) :
    Y = test D (h.step hz hm) := by
  apply le_antisymm
  · intro x hx
    have hx' : bar D x ∈ coord k U := by
      rw [← h.first]; exact ⟨x,by simpa using hx,rfl⟩
    obtain ⟨a,ha,he⟩ := bar_lift D hx'
    obtain ⟨y,hy⟩ := (bar_ker D).mp (show bar D (x-a) = 0 by rw [bar_sub,he,sub_self])
    have hy' : D.π • y ∈ Y := hy ▸ Y.sub_mem hx (h.lifted ha)
    have hb' : bar D y ∈ coord k V := by
      rw [← h.second]; exact ⟨y,by simpa using hy',rfl⟩
    obtain ⟨b,hb,he'⟩ := bar_lift D hb'
    obtain ⟨c,hc⟩ := (bar_ker D).mp (show bar D (y-b) = 0 by rw [bar_sub,he',sub_self])
    have hyc : D.π • y = D.π • b + D.π ^ 2 • c := by
      rw [sq,mul_smul,← hc,smul_sub,add_sub_cancel]
    refine ⟨a,ha,b,hb,c,?_,?_⟩
    · change bar D c - L (bar D b) ∈ layer D 2 Y
      rw [← hz,← bar_sub,layer_last,smul_sub]
      rw [hyc] at hy'
      simpa only [add_sub_add_left_eq_sub] using Y.sub_mem hy' (hm b hb)
    · rw [pack,add_assoc,← hyc,← hy,add_sub_cancel]
  · rintro _ ⟨a,ha,b,hb,c,hc,rfl⟩
    change bar D c - L (bar D b) ∈ layer D 2 Y at hc
    rw [← hz,← bar_sub,layer_last,smul_sub] at hc
    rw [pack,add_assoc]
    apply Y.add_mem (h.lifted ha)
    simpa only [add_assoc,add_sub_cancel] using Y.add_mem (hm b hb) hc

end Triple

end
end PhasePrices.ChainComparison
