import CutOverlaps.RelativeBall

/-! Propagate the relative bound through a connected carrier.
Bounds are simultaneous over every controlled function. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Amplitude

variable {𝕜 : Type*} [RCLike 𝕜] {I J : Set 𝕜} {x y z : 𝕜} {a b d : ℝ}

def Ratio (J : Set 𝕜) (x y : 𝕜) (a : ℝ) :=
  ∀ F : 𝕜 → 𝕜, Controlled J F → ‖F y‖ ≤ a * ‖F x‖ ∧ ‖F x‖ ≤ a * ‖F y‖

theorem Ratio.mono (h : Ratio J x y a) (le : a ≤ b) : Ratio J x y b :=
  fun F hf => ⟨(h F hf).1.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)),
    (h F hf).2.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

theorem Ratio.symm (h : Ratio J x y a) : Ratio J y x a := fun F hf => (h F hf).symm

theorem Ratio.trans (h : Ratio J x y a) (k : Ratio J y z b)
    (p : 0 ≤ a) (q : 0 ≤ b) : Ratio J x z (a*b) := by
  intro F hf
  obtain ⟨l,r⟩ := h F hf
  obtain ⟨u,v⟩ := k F hf
  exact ⟨u.trans ((mul_le_mul_of_nonneg_left l q).trans_eq (by ring)),
    r.trans ((mul_le_mul_of_nonneg_left v p).trans_eq (by ring))⟩

def reachable (J : Set 𝕜) (x : 𝕜) := {y | ∃ a : ℝ, 1 ≤ a ∧ Ratio J x y a}

theorem extend_ratio (hx : y ∈ reachable J x) (h : Ratio J y z 2) : z ∈ reachable J x := by
  obtain ⟨a,p,q⟩ := hx
  exact ⟨a*2,by linarith only [p],q.trans h (zero_le_one.trans p) (by norm_num)⟩

theorem propagation (conn : IsPreconnected I) (hx : x ∈ I)
    (near : ∀ y ∈ I, ∀ᶠ z in 𝓝 y, Ratio J y z 2) : I ⊆ reachable J x := by
  let R := reachable J x
  have live : x ∈ R := ⟨1,le_rfl,fun _ _ => by simp⟩
  have open_in (y) (hy : y ∈ I) (yes : y ∈ R) : y ∈ interior R :=
    mem_interior_iff_mem_nhds.mpr ((near _ hy).mono fun _ h => extend_ratio yes h)
  have cover : I ⊆ interior R ∪ interior Rᶜ := by
    intro y hy
    by_cases yes : y ∈ R
    · exact Or.inl (open_in y hy yes)
    refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [near y hy] with z h
    exact fun hz => yes (extend_ratio hz h.symm)
  have separate : Disjoint (interior R) (interior Rᶜ) :=
    (disjoint_compl_right (a := R)).mono interior_subset interior_subset
  exact (conn.subset_left_of_subset_union isOpen_interior isOpen_interior separate cover
    ⟨x,hx,open_in _ hx live⟩).trans interior_subset

theorem uniform (compact : IsCompact I) (conn : IsPreconnected I) (hx : x ∈ I)
    (near : ∀ y ∈ I, ∀ᶠ z in 𝓝 y, Ratio J y z 2) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ y ∈ I, Ratio J x y a := by
  have hit := propagation conn hx near
  apply compact.induction_on (p := fun S => ∃ a : ℝ, 1 ≤ a ∧ ∀ y ∈ S, Ratio J x y a)
  · exact ⟨1,le_rfl,by simp⟩
  · rintro _ _ sub ⟨a,h,k⟩
    exact ⟨a,h,fun _ hy => k _ (sub hy)⟩
  · rintro _ _ ⟨a,p,h⟩ ⟨b,q,k⟩
    refine ⟨max a b,p.trans (le_max_left _ _),?_⟩
    rintro z (hz | hz)
    · exact (h _ hz).mono (le_max_left _ _)
    exact (k _ hz).mono (le_max_right _ _)
  intro y hy
  obtain ⟨a,p,h⟩ := hit hy
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (near y hy),a*2,by linarith only [p],
    fun _ hz => h.trans hz (zero_le_one.trans p) (by norm_num)⟩

end CutOverlaps.Amplitude
