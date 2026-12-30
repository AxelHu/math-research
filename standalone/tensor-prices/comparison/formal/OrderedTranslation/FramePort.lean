module

public import OrderedTranslation.Isolation

@[expose] public section

/-!
# The exact group of values supported on one direction

The upper bound on the port comes from differences of order
1 + m(p-1), with m transverse coordinates. The reverse inclusion uses
exactly this many isolating sets and the original cyclic descent.
Both conclusions hold before projection to a layer.
-/

namespace OrderedPhases.Translation

variable {X I : Type*} [AddGroup X] {p : ℕ} [Fact p.Prime]
  {x₀ : X} {x : I → X} {a : Dual X p} {v : I → Dual X p}

def excluded (p : ℕ) (x₀ : X) (x : I → X) : Set (Dual X p) :=
  {ℓ | ℓ x₀ = 0 ∨ ∃ i, ℓ (x i) ≠ 0}

private theorem full_hyperplane (y : X) (hy : a y = 1) :
    Full (N (ZMod p)) (universal X p) a {ℓ | ℓ y = 0} := by
  apply full_of_isolates (id : Dual X p → Dual X p)
  intro s
  refine ⟨s.val • y,?_,fun k hk => ?_⟩
  · change a _ = s
    rw [map_nsmul,nsmul_eq_mul,hy,mul_one,ZMod.natCast_zmod_val]
  change k y = 0 at hk
  change k _ = 0
  rw [map_nsmul,hk,smul_zero]

private theorem access_cover (s : Set (Dual X p)) (ts : List (Set (Dual X p)))
    (hs : Full (N (ZMod p)) (universal X p) a s)
    (ht : ∀ t ∈ ts, Full (N (ZMod p)) (universal X p) a t) :
    Access (N (ZMod p)) (lowerCentralSeries _ ts.length ⊓ N (ZMod p))
      (universal X p) a (unionOf (s::ts)) := by
  cases ts with
  | nil =>
    have he : unionOf ([s]) = s := by ext; simp [unionOf]
    rw [he,List.length_nil,
      show lowerCentralSeries (Ambient (ZMod p)) 0 = ⊤ from rfl,top_inf_eq]
    exact hs.base
  | cons t ts =>
    have h := deep_access (cyclic p)
      (fun y hy => at_kernel (id : Dual X p → Dual X p) y hy a)
      s t ts hs (ht t List.mem_cons_self) (fun u hu => ht u (List.mem_cons_of_mem _ hu))
    exact ⟨inf_le_left.trans h.1,(inf_le_inf_right _ inf_le_left).trans h.2⟩

variable [Fintype I]

theorem frame_access (fr : Frame x₀ x a v) :
    Access (N (ZMod p))
      (lowerCentralSeries _ (Fintype.card I * (p-1)) ⊓ N (ZMod p))
      (universal X p) a (excluded p x₀ x) := by
  classical
  let S : Set (Dual X p) := {ℓ | ℓ x₀ = 0}
  let y (b : I × (ZMod p)ˣ) := x₀ + (b.2 : ZMod p).val • x b.1
  let K (b : I × (ZMod p)ˣ) : Set (Dual X p) := {ℓ | ℓ (y b) = 0}
  let ts := Finset.univ.toList.map K
  have hts : ts.length = Fintype.card I * (p-1) := by
    simp only [ts,List.length_map,Finset.length_toList,Finset.card_univ,
      Fintype.card_prod,ZMod.card_units]
  have ht : ∀ t ∈ ts, Full (N (ZMod p)) (universal X p) a t := by
    intro t h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact full_hyperplane (y b) (by simp [y,fr.origin,fr.kernel])
  have cover := access_cover S ts (full_hyperplane _ fr.origin) ht
  rw [hts] at cover
  have he : excluded p x₀ x ⊆ unionOf (S::ts) := by
    intro ℓ h
    rw [unionOf_cons]
    by_cases h₀ : ℓ x₀ = 0
    · exact Or.inl h₀
    obtain ⟨i,hi⟩ := Or.resolve_left h h₀
    let t := Units.mk0 (-ℓ x₀ / ℓ (x i)) (div_ne_zero (neg_ne_zero.mpr h₀) hi)
    refine Or.inr ⟨K (i,t),List.mem_map.mpr ⟨(i,t),by simp,rfl⟩,?_⟩
    change ℓ (x₀ + (t : ZMod p).val • x i) = 0
    rw [map_add,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
    change ℓ x₀ + (-ℓ x₀ / ℓ (x i)) * ℓ (x i) = 0
    rw [div_mul_cancel₀ _ hi,add_neg_cancel]
  have shrink (H : Subgroup (Functions X p)) :
      port H a (unionOf (S::ts)) ≤ port H a (excluded p x₀ x) := by
    rintro _ ⟨C,hC,rfl,hc⟩
    exact ⟨C,hC,rfl,fun ℓ h => hc ℓ (he h)⟩
  exact ⟨cover.1.trans (shrink _),cover.2.trans (shrink _)⟩

theorem frame_port (fr : Frame x₀ x a v) :
    port (universal X p) a (excluded p x₀ x) =
      lowerCentralSeries _ (Fintype.card I * (p-1)) ⊓ N (ZMod p) := by
  apply le_antisymm _ (frame_access fr).1
  rintro _ ⟨C,hC,rfl,hc⟩
  refine ⟨?_,at_kernel id C hC a⟩
  cases he : Fintype.card I * (p-1) with
  | zero => exact Subgroup.mem_top _
  | succ r =>
    change C a ∈ lowerCentralSeries _ (r+1)
    rw [← trunc_one]
    by_contra hn
    have h := isolation_bound fr hn
      (fun ℓ h => by rw [hc ℓ h,map_one]) (bound_weight r (band_weight (universal_le hC)))
    omega

theorem frame_derived_port (fr : Frame x₀ x a v) :
    port ⁅universal X p,universal X p⁆ a (excluded p x₀ x) =
      lowerCentralSeries _ (Fintype.card I * (p-1)) ⊓ ⁅N (ZMod p),N (ZMod p)⁆ := by
  apply le_antisymm
  · apply le_inf
    · exact (port_mono (universal X p).commutator_le_self _ _).trans
        ((frame_port fr).le.trans inf_le_left)
    exact port_derived_le (fun y hy => at_kernel id y hy a) _
  intro g hg
  exact (frame_access fr).2 ⟨⟨hg.1,Subgroup.commutator_le_left _ _ hg.2⟩,hg.2⟩

end OrderedPhases.Translation
