import CutOverlaps.AngularSequence

/-! Derive all geometric requirements of the conditional rate
argument. For each exponent the linear cost D is chosen last. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Angles Avoid TestGeometry Amplitude

variable {𝕜 A K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J Z T : Set 𝕜} {r : RegularSystem g I J}
    [CompactSpace I] [CompactSpace J] {x : I}
    {s : Presentation r.inner K} {f : Angles.Readout 𝕜 K} {p : Process A}
    {W R D₀ a : ℕ} {d₁ θ L₀ : ℝ}

theorem AngularInput.law (supply : AngularInput p s f)
    (d : Distortion.Data g Z) (hx : (x:𝕜) ∈ Z)
    (moves : ¬ ∃ z ∈ Z, ∀ a, g a z = z)
    (compact : IsCompact T) (conn : IsPreconnected T) (sub : Z ⊆ T) (inside : T ⊆ I)
    (pos : 0 < a) (e : Exponents d₁ (Fintype.card K)) (B₀ : ℕ → ℕ) :
    Nonempty (DyadicLaw ℕ p s f x θ a R D₀ L₀ e W B₀) := by
  obtain ⟨y,hy,apart⟩ := two_sites d hx moves
  obtain ⟨C,constants,controlled⟩ := prices r d compact conn sub inside hx
  obtain ⟨t,ht,thin,slope,U,large,big,width⟩ :=
    layer_price (A := A) (Fintype.card K) e W
  obtain ⟨seq⟩ := supply.sequence e big R
  obtain ⟨b₁,price⟩ := exists_nat_gt (finalCost C)
  let B := max b₁ (B₀ seq.T)
  have cost : finalCost C ≤ B := price.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  obtain ⟨D,enough,growth,budgets⟩ := choice d hx D₀ R seq.T B U
  refine ⟨⟨seq.cuts,seq.k,seq.events,seq.κ,seq.measurable,seq.positive,seq.mass,
    D,enough,seq.T,B,le_max_right _ _,?_⟩⟩
  have first := (enlarging growth).eventually
    (mesh_eventually (a := 2) (dist_pos.mpr apart))
  have second := (enlarging big).eventually
    (mesh_eventually (a := 4*C) zero_lt_one)
  filter_upwards [seq.samples,first,second,eventually_gt_atTop 0] with N samples small tiny hn
  intro b len _
  obtain ⟨l,short,q,tight⟩ := samples
  have pay := budgets N b l len short
  refine ⟨⟨N,R*N,l,U*N,le_rfl,pay.len,Nat.mul_le_mul_right _ large,
    Nat.mul_pos big hn,short,pay.room,q,?_⟩⟩
  intro P _ acc M w loc
  exact chart pos (sub.trans inside) hx hy apart pay.cost small constants controlled
    pay.early pay.depth tiny ht.le thin slope (width N) cost tight acc w loc

end CutOverlaps.Geometric
