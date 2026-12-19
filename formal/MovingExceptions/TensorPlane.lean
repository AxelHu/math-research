import MovingExceptions.TensorBasis
import MovingExceptions.Planes
import MovingExceptions.Products
import MovingExceptions.TensorCount

/-! A rank-q analytic subspace of a rectangular system admits an
injective restriction to products of q univariate factors. -/
namespace MovingExceptions
open Module Submodule

variable {σ : Type*} [Fintype σ] {N : σ → ℕ}

theorem tensor_analytic (g : ∀ i, Fin (N i) → ℝ → ℝ)
    (ha : ∀ i j, AnalyticOnNhd ℝ (g i j) Set.univ)
    (f) (hf : f ∈ tensorSpace g) : AnalyticOnNhd ℝ f Set.univ := by
  classical
  induction hf using span_induction with
  | mem p hp =>
    obtain ⟨d,rfl⟩ := hp
    suffices h : ∀ s : Finset σ, AnalyticOnNhd ℝ (fun x : σ → ℝ =>
        ∏ i ∈ s, g i (d i) (x i)) Set.univ from h _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (analyticOnNhd_const (𝕜 := ℝ)
        (s := Set.univ (α := σ → ℝ)) (v := (1:ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      apply AnalyticOnNhd.mul _ ih
      intro x _
      let l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i
      have h : AnalyticAt ℝ (g i (d i)) (l x) := ha i (d i) _ trivial
      exact h.comp (l.analyticAt x)
  | zero => exact analyticOnNhd_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx => exact analyticOnNhd_const.mul hx

variable [DecidableEq σ] {q : ℕ}

noncomputable def restricted (a : σ → ℝ) (c : Fin q ↪ σ) :
    ((σ → ℝ) → ℝ) →ₗ[ℝ] ((Fin q → ℝ) → ℝ) where
  toFun h t := h (a + axis c t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensor_restricted (g : ∀ i, Fin (N i) → ℝ → ℝ)
    (a : σ → ℝ) (c : Fin q ↪ σ) :
    (tensorSpace g).map (restricted a c) ≤
      tensorSpace (N := N ∘ c) (fun i j t => g (c i) j (a (c i) + t)) := by
  rw [map_le_iff_le_comap, tensorSpace]
  apply span_le.mpr
  rintro _ ⟨d,rfl⟩
  rw [SetLike.mem_coe,mem_comap]
  let I := Finset.univ.image c
  let C := ∏ j ∈ Finset.univ \ I, g j (d j) (a j)
  let e (i : Fin q) := d (c i)
  let p : ∀ i, Fin ((N ∘ c) i) → ℝ → ℝ := fun i j t => g (c i) j (a (c i) + t)
  have he : restricted a c (tensorTerm g d) = C • tensorTerm p e := by
    funext t
    change ∏ j, g j (d j) ((a + axis c t) j) = C * ∏ i, p i (e i) (t i)
    rw [← Finset.prod_sdiff (Finset.subset_univ I)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      have hn : j ∉ Set.range c := by simpa [I] using (Finset.mem_sdiff.mp hj).2
      simp [axis_fixed c t hn]
    · unfold I
      rw [Finset.prod_image c.injective.injOn]
      simp [p,e,axis_selected]
  rw [he]
  exact smul_mem _ C (subset_span (Set.mem_range_self _))

theorem tensor_plane_bound (g : ∀ i, Fin (N i) → ℝ → ℝ)
    (ha : ∀ i j, AnalyticOnNhd ℝ (g i j) Set.univ)
    (V : Submodule ℝ ((σ → ℝ) → ℝ)) [FiniteDimensional ℝ V] (hv : V ≤ tensorSpace g) :
    ∃ (q : ℕ) (a : σ → ℝ) (c : Fin q ↪ σ),
      q = finrank ℝ (gradientSpace (V : Set _) a) ∧ finrank ℝ V ≤ ∏ i, N (c i) := by
  obtain ⟨q,a,c,hq,hc⟩ := faithful_plane (V : Set _) (fun f hf => tensor_analytic g ha f (hv hf))
  refine ⟨q,a,c,hq,?_⟩
  have hinj := finite_injection (restricted a c) V
    (fun f hf hz => hc f hf (fun t => congrFun hz t))
  let p : ∀ i, Fin ((N ∘ c) i) → ℝ → ℝ := fun i j t => g (c i) j (a (c i) + t)
  have hle : V.map (restricted a c) ≤ tensorSpace p :=
    (Submodule.map_mono hv).trans (tensor_restricted g a c)
  haveI : FiniteDimensional ℝ (tensorSpace p) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range (tensorTerm p))
  rw [← hinj]
  apply (finrank_mono hle).trans
  have hh : finrank ℝ (tensorSpace p) ≤ Fintype.card (∀ i, Fin (N (c i))) :=
    finrank_range_le_card (R := ℝ) (tensorTerm p)
  simpa [Fintype.card_pi] using hh

end MovingExceptions
