module

public import PriceAttain.Universal

/-! Linear, graph and coefficient-field witnesses for the readout list. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

variable {S : Finset (X → K)}

theorem row_single [DecidableEq X] (v : X → K) (i : X) :
    row v (Pi.single i 1) = v i := by
  change (∑ j, v j * (Pi.single i 1 : X → K) j) = v i
  simp [Pi.single_apply]

theorem Frame.nonzero (h : Frame S) (j : S) : row j.val ≠ 0 := by
  intro he
  apply h.1.1 _ j.property
  funext i
  rw [← row_single j.val i,he]
  rfl

theorem Frame.distinct (h : Frame S) (i j : S) (z : K)
    (he : row i.val = z • row j.val) : i = j := by
  apply Subtype.ext
  apply h.1.2 _ i.property _ j.property z
  funext x
  rw [← row_single i.val x,he,LinearMap.smul_apply,row_single]
  rfl

theorem Frame.basis_readout (h : Frame S) (i : X) :
    ∃ (j : S) (z : K), (LinearMap.proj i : (X → K) →ₗ[K] K) = z • row j.val := by
  obtain ⟨o,ho⟩ := h.2
  obtain ⟨v,hv,z,hz⟩ := ho.single i (fun t => if t = i then 1 else 0)
    (fun _ ht => by simp [ht])
  refine ⟨⟨v,hv⟩,z,?_⟩
  apply LinearMap.ext
  intro x
  change x i = z * formOf v x
  rw [← read_scale,← hz]
  change x i = ∑ j, (if j = i then 1 else 0) * x j
  simp

theorem Frame.span (h : Frame S) :
    Submodule.span K (Set.range (fun i : S => row i.val)) = ⊤ := by
  let P := Submodule.span K (Set.range (fun i : S => row i.val))
  have hin (i : X) : (LinearMap.proj i : (X → K) →ₗ[K] K) ∈ P := by
    obtain ⟨j,z,hj⟩ := h.basis_readout i
    rw [hj]
    exact P.smul_mem z (Submodule.subset_span ⟨j,rfl⟩)
  apply Submodule.eq_top_iff'.mpr
  intro l
  have he : l = ∑ i : X, l (Pi.single i 1) • (LinearMap.proj i : (X → K) →ₗ[K] K) := by
    apply LinearMap.ext
    intro x
    have hx : (∑ i, x i • (Pi.single i 1 : X → K)) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← hx, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, LinearMap.smul_apply, LinearMap.proj_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [he]
  exact P.sum_mem (fun i _ => P.smul_mem _ (hin i))

/-- The rows left after the singleton representatives have been chosen as basis. -/
def Mixed (v : X → K) : Prop := ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0

/-- The support bipartite graph has no nonconstant coloring which is
constant on each edge. The right vertices are the nonbasis rows. -/
def Connected (S : Finset (X → K)) : Prop :=
  ∀ (x : X → Bool) (y : S → Bool),
    (∀ j : S, Mixed j.val → ∀ i, j.val i ≠ 0 → x i = y j) →
      ∃ b, (∀ i, x i = b) ∧ ∀ j : S, Mixed j.val → y j = b

/-- All nonbasis entries generate the whole field after any independent
row and column rescaling. In particular, this applies to tree normalization. -/
def FullField (S : Finset (X → K)) : Prop :=
  ∀ (u : S → K) (v : X → K), (∀ j, u j ≠ 0) → (∀ i, v i ≠ 0) →
    ∀ F : Subfield K, (∀ j : S, Mixed j.val → ∀ i, u j * j.val i * v i ∈ F) → F = ⊤

omit [Fintype X] in
theorem Star.ratio {o i : X} (h : Star S o) (hi : i ≠ o)
    (u : S → K) (v : X → K) (hu : ∀ j, u j ≠ 0) (hv : ∀ t, v t ≠ 0) (z : K) (hz : z ≠ 0) :
    ∃ j : S, j.val o ≠ 0 ∧ j.val i ≠ 0 ∧
      (u j * j.val i * v i) / (u j * j.val o * v o) = z := by
  let w := fun b : X => if b = o then v i else if b = i then z * v o else 0
  have hw : w ≠ 0 := fun he => hv i (by simpa [w] using congrFun he o)
  obtain ⟨c,hc,t,ht⟩ := h i w hw (fun _ hb hb' => by simp [w,hb,hb'])
  have ho : t * c o = v i := by simpa [w] using congrFun ht.symm o
  have he : t * c i = z * v o := by simpa [w,hi] using congrFun ht.symm i
  have hto : t * c o ≠ 0 := by rw [ho]; exact hv _
  have hti : t * c i ≠ 0 := by rw [he]; exact mul_ne_zero hz (hv _)
  obtain ⟨ht',hco⟩ := mul_ne_zero_iff.mp hto
  have hci := (mul_ne_zero_iff.mp hti).2
  let j : S := ⟨c,hc⟩
  refine ⟨j,hco,hci,?_⟩
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (hu j) hco) (hv o))).mpr
  apply mul_left_cancel₀ ht'
  change t * (u j * c i * v i) = t * (z * (u j * c o * v o))
  calc
    _ = u j * (t * c i) * v i := by ring
    _ = z * (u j * (t * c o) * v o) := by rw [he,ho]; ring
    _ = _ := by ring

omit [Fintype X] in
theorem Frame.connected (h : Frame S) : Connected S := by
  obtain ⟨o,ho⟩ := h.2
  intro x y he
  have hx (i : X) : x i = x o := by
    by_cases hi : i = o
    · exact congrArg x hi
    obtain ⟨j,hjo,hji,_⟩ := ho.ratio hi (fun _ => 1) (fun _ => 1)
      (fun _ => one_ne_zero) (fun _ => one_ne_zero) 1 one_ne_zero
    have hm : Mixed j.val := ⟨i,o,hi,hji,hjo⟩
    exact (he j hm i hji).trans (he j hm o hjo).symm
  refine ⟨x o,hx,fun j hj => ?_⟩
  have hh := he j hj
  obtain ⟨i,_,_,hi,_⟩ := hj
  exact (hh i hi).symm.trans (hx i)

theorem Frame.fullField (h : Frame S) (hd : 2 ≤ Fintype.card X) : FullField S := by
  obtain ⟨o,ho⟩ := h.2
  obtain ⟨i,hi⟩ := Fintype.exists_ne_of_one_lt_card hd o
  intro u v hu hv F hF
  apply top_unique
  intro z _
  by_cases hz : z = 0
  · rw [hz]
    exact F.zero_mem
  obtain ⟨j,hjo,hji,hz'⟩ := ho.ratio hi u v hu hv z hz
  have hm : Mixed j.val := ⟨i,o,hi,hji,hjo⟩
  rw [← hz']
  exact F.div_mem (hF j hm i) (hF j hm o)

omit [Fintype X] in
theorem Frame.basis_iff (h : Frame S) (j : S) :
    ¬ Mixed j.val ↔ ∃ i, j.val i ≠ 0 ∧ ∀ t, t ≠ i → j.val t = 0 := by
  constructor
  · intro hn
    have he : ∃ i, j.val i ≠ 0 := by
      by_contra! he
      exact h.1.1 _ j.property (funext he)
    obtain ⟨i,hi⟩ := he
    exact ⟨i,hi,fun t ht => by by_contra hz; exact hn ⟨t,i,ht,hz,hi⟩⟩
  rintro ⟨i,_,ho⟩ ⟨x,y,hxy,hx,hy⟩
  have hxi : x = i := by by_contra hh; exact hx (ho x hh)
  exact hy (ho y (hxi ▸ hxy.symm))

/-- Each normalized singleton corresponds to exactly one basis letter. -/
theorem Frame.unique_singleton (h : Frame S) (i : X) :
    ∃! j : S, ∃ z : K, (LinearMap.proj i : (X → K) →ₗ[K] K) = z • row j.val := by
  obtain ⟨j,z,hz⟩ := h.basis_readout i
  refine ⟨j,⟨z,hz⟩,?_⟩
  rintro k ⟨w,hw⟩
  have hw0 : w ≠ 0 := by
    intro hw0
    have hg := DFunLike.congr_fun hw (fun _ => (1 : K))
    simp [hw0] at hg
  apply h.distinct k j (w⁻¹*z)
  rw [← smul_smul,← hz,hw,inv_smul_smul₀ hw0]

end PhasePrices.Attain
