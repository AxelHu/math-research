import MovingExceptions.PinNormals

/-! Actual observations at moving anchors. The smooth dependence of each
anchor on the selected parameters makes no contribution to the derivative
in the corresponding omitted pin. A separate choice of anchors is allowed
at each point, for each omitted observation. -/
noncomputable section
namespace MovingExceptions.Pins
open Module Set Filter Topology MeasureTheory
open scoped ENNReal
variable {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {A : Type*}

def anchorMap (D : X →L[ℝ] Y) : X × E →L[ℝ] Y × E :=
  (D.comp (ContinuousLinearMap.fst ℝ X E)).prod (ContinuousLinearMap.snd ℝ X E)

theorem moving_anchor {f : Y × E → ℝ} {z : X → Y} {D : X →L[ℝ] Y}
    {L : Y × E →L[ℝ] ℝ} {x : X × E}
    (hz : HasStrictFDerivAt z D x.1) (hf : HasStrictFDerivAt f L (z x.1,x.2)) :
    HasStrictFDerivAt (fun y : X × E => f (z y.1,y.2)) (L.comp (anchorMap D)) x :=
  hf.comp x ((hz.comp x (ContinuousLinearMap.fst ℝ X E).hasStrictFDerivAt).prodMk
    (ContinuousLinearMap.snd ℝ X E).hasStrictFDerivAt)

theorem moving_vertical (D : X →L[ℝ] Y) (L : Y × E →L[ℝ] ℝ) :
    vertical (L.comp (anchorMap D)) = vertical L := by
  ext t
  change L (D 0,t) = L (0,t)
  rw [map_zero]

/-- Each anchor equality may hold in its own neighbourhood. -/
def AnchorData (f : Y × E → ℝ) (n : ℕ) (A : Type*) (x : X × E)
    (l : Filter (X × E)) : Prop :=
  ∃ (z : A → X → Y) (a : A) (D : A → X →L[ℝ] Y) (L : A → Y × E →L[ℝ] ℝ),
    (∀ b, HasStrictFDerivAt (z b) (D b) x.1) ∧
    (∀ b, HasStrictFDerivAt f (L b) (z b x.1,x.2)) ∧
    n ≤ finrank ℝ (Submodule.span ℝ (Set.range (fun b => vertical (L b) - vertical (L a)))) ∧
    ∀ b, ∀ᶠ y in l, f (z b y.1,y.2) = f (z a y.1,y.2)

theorem anchor_block [FiniteDimensional ℝ E] {x : X × E} {l : Filter (X × E)}
    {f : Y × E → ℝ} (h : AnchorData f n A x l) :
    ∃ (g : X × E → Fin n → ℝ) (M : X × E →L[ℝ] (Fin n → ℝ)),
      HasStrictFDerivAt g M x ∧ Function.Surjective (vertical M) ∧ ∀ᶠ y in l, g y = 0 := by
  obtain ⟨z,a,D,L,hz,hf,hd,he⟩ := h
  obtain ⟨t,ht⟩ := select_anchors (fun b => vertical (L b)) a hd
  let G := fun (b : A) (y : X × E) => f (z b y.1,y.2)
  let H := fun b => (L b).comp (anchorMap (E := E) (D b))
  have hg (b : A) : HasStrictFDerivAt (G b) (H b) x := moving_anchor (hz b) (hf b)
  refine ⟨fun y j => G (t j) y - G a y,
    ContinuousLinearMap.pi (fun j => H (t j) - H a),
    hasStrictFDerivAt_pi.mpr (fun j => (hg (t j)).sub (hg a)),?_,?_⟩
  · have eq : vertical (ContinuousLinearMap.pi (fun j => H (t j) - H a)) =
        ContinuousLinearMap.pi (fun j => vertical (L (t j)) - vertical (L a)) := by
      ext u j
      change vertical (H (t j)) u - vertical (H a) u =
        vertical (L (t j)) u - vertical (L a) u
      unfold H
      rw [moving_vertical,moving_vertical]
    rw [eq]
    exact ht
  · have hj := eventually_all.mpr (fun j => he (t j))
    exact hj.mono fun y hy => funext fun j => sub_eq_zero.mpr (hy j)

theorem dimH_anchors [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]
    {I : Type*} [Fintype I] (S : Set (X × (I → E)))
    (f : I → Y × E → ℝ) (A : Type*) (n : ℕ)
    (h : ∀ x ∈ S, ∀ i, AnchorData (f i) n A (x.1,x.2 i)
      (Filter.map (selectPin i) (𝓝[S] x))) :
    dimH S ≤ ↑(finrank ℝ (X × (I → E)) - Fintype.card I * n) := by
  have hd : finrank ℝ (Fin n → ℝ) = n := by simp
  nth_rw 1 [← hd]
  apply dimH_blocks
  intro x hx
  choose g M hg hs he using fun i => anchor_block (h x hx i)
  have he' : ∀ᶠ y in 𝓝[S] x, ∀ i, g i (y.1,y.2 i) = 0 :=
    eventually_all.mpr fun i => he i
  have h0 := he'.self_of_nhdsWithin hx
  exact ⟨g,M,hg,hs,he'.mono (fun _ hy i => (hy i).trans (h0 i).symm)⟩

end MovingExceptions.Pins
