module

public import OrderedPhases.Ports
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Cyclic extensions and the derived intersection

The two requirements on a cyclic extension are a choice of nonnegative
powers representing the quotient and the absence of nonzero fixed
vectors on the abelianization of the kernel. After killing the mixed
brackets, every element of the next layer has a single bracket as a
representative. This avoids any choice of commutator normal form.
-/

namespace OrderedPhases

open scoped commutatorElement

variable {G : Type*} [Group G] (N : Subgroup G) (a : G)

structure CyclicData : Prop where
  decompose : ∀ g : G, ∃ t : ℕ, ∃ y ∈ N, g = y * a ^ t
  fixed : ∀ x ∈ N, ⁅a,x⁆ ∈ ⁅N,N⁆ → x ∈ ⁅N,N⁆

variable {N a} (h : CyclicData N a) {B Z : Subgroup G}

/-- A group whose quotient by a central subgroup is cyclic is abelian. -/
theorem CyclicData.first [N.Normal] (h : CyclicData N a) :
    lowerCentralSeries G 1 = ⁅(⊤ : Subgroup G),N⁆ := by
  rw [central_step]
  refine le_antisymm ?_ (Subgroup.commutator_mono le_rfl le_top)
  let Z := ⁅(⊤ : Subgroup G),N⁆
  let π := QuotientGroup.mk' Z
  have central (x : G) (y : G) (hy : y ∈ N) : Commute (π x) (π y) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hy)
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  obtain ⟨m,u,hu,rfl⟩ := h.decompose x
  obtain ⟨n,v,hv,rfl⟩ := h.decompose y
  apply (QuotientGroup.eq_one_iff (N := Z) _).mp
  change π _ = 1
  rw [map_commutatorElement,map_mul,map_mul,map_pow,map_pow]
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  exact ((central v u hu).symm.mul_right ((central a u hu).symm.pow_right n)).mul_left
    (((central a v hv).pow_left m).mul_right ((Commute.refl (π a)).pow_pow m n))

private theorem bracket_product (g y x : G) :
    ⁅g*y,x⁆ = ⁅g,y*x*y⁻¹⁆ * ⁅y,x⁆ := by
  simp only [commutatorElement_def]
  group

private theorem bracket_hom [B.Normal] [Z.Normal] (hBN : B ≤ N) (hm : ⁅N,B⁆ ≤ Z) (a : G) :
    ∃ f : B →* G ⧸ Z, ∀ x : B, f x = QuotientGroup.mk' Z ⁅a,(x : G)⁆ := by
  let π := QuotientGroup.mk' Z
  refine ⟨{ toFun := fun x => π ⁅a,(x : G)⁆
            map_one' := by simp
            map_mul' := ?_ },fun _ => rfl⟩
  intro x y
  have hb : ⁅a,(y : G)⁆ ∈ B :=
    Subgroup.commutator_le_right (⊤ : Subgroup G) B
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) y.property)
  have hc : ⁅π (x : G),π ⁅a,(y : G)⁆⁆ = 1 := by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (hm (Subgroup.commutator_mem_commutator (hBN x.property) hb))
  have he (u v : G) : ⁅a,u*v⁆ = ⁅a,u⁆ * ⁅u,⁅a,v⁆⁆ * ⁅a,v⁆ := by
    simp only [commutatorElement_def]
    group
  rw [Subgroup.coe_mul,he,map_mul,map_mul,map_commutatorElement π (x : G),hc,mul_one]

/-- The inductive step for the derived part. The subgroup Z will be
the port of the derived subgroup after one further isolating set. -/
theorem CyclicData.step [B.Normal] [Z.Normal] (h : CyclicData N a)
    (hBN : B ≤ N) (hZ : Z ≤ ⁅N,N⁆) (hm : ⁅N,B⁆ ≤ Z)
    (hl : ⁅(⊤ : Subgroup G),B ⊓ ⁅N,N⁆⁆ ≤ Z) :
    ⁅(⊤ : Subgroup G),B⁆ ⊓ ⁅N,N⁆ ≤ Z := by
  let π := QuotientGroup.mk' Z
  obtain ⟨f,hf⟩ := bracket_hom hBN hm a
  have hp (x : G) (hx : x ∈ B) (t : ℕ) : π ⁅a^t,x⁆ ∈ f.range := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ',bracket_product,map_mul]
      exact f.range.mul_mem ⟨⟨_,(inferInstance : B.Normal).conj_mem _ hx _⟩,hf _⟩ ih
  have hr : ⁅(⊤ : Subgroup G),B⁆ ≤ f.range.comap π := by
    apply Subgroup.commutator_le.mpr
    intro g _ x hx
    obtain ⟨t,y,hy,rfl⟩ := h.decompose g
    rw [Subgroup.mem_comap,bracket_product,map_mul]
    have hz : π ⁅y,a^t*x*(a^t)⁻¹⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
      (hm (Subgroup.commutator_mem_commutator hy ((inferInstance : B.Normal).conj_mem _ hx _)))
    rw [hz,one_mul]
    exact hp x hx t
  rintro z ⟨hb,hn⟩
  obtain ⟨x,hx⟩ := hr hb
  rw [hf] at hx
  have he : ⁅a,(x : G)⁆⁻¹ * z ∈ Z := QuotientGroup.eq.mp hx
  have hc := ⁅N,N⁆.inv_mem_iff.mp ((⁅N,N⁆.mul_mem_cancel_right hn).mp (hZ he))
  have hz := hl (Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
    (show (x : G) ∈ B ⊓ ⁅N,N⁆ from ⟨x.property,h.fixed _ (hBN x.property) hc⟩))
  exact (Z.mul_mem_cancel_left (Z.inv_mem hz)).mp he

end OrderedPhases
