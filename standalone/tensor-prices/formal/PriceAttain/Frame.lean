module

public import PriceAttain.Alphabet

/-! Projective readout lists containing every line on a coordinate star. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

/-- Membership up to rescaling, allowing the zero vector. -/
def Available (S : Finset (X → K)) (v : X → K) : Prop :=
  ∃ u ∈ S, ∃ z : K, v = z • u

/-- Every direction supported on the center and one other coordinate occurs.
This includes all basis vectors. -/
def Star (S : Finset (X → K)) (o : X) : Prop :=
  ∀ (i : X) (v : X → K), v ≠ 0 → (∀ j, j ≠ o → j ≠ i → v j = 0) → Available S v

def Frame (S : Finset (X → K)) : Prop := Reduced S ∧ ∃ o, Star S o

variable {S : Finset (X → K)} {o : X}

omit [Fintype X] in
theorem Star.nonempty (h : Star S o) : S.Nonempty := by
  let v := fun i => if i = o then (1 : K) else 0
  obtain ⟨u,hu,_⟩ := h o v (fun he => (one_ne_zero : (1:K) ≠ 0) (by simpa [v] using congrFun he o))
    (fun j hj _ => by simp [v,hj])
  exact ⟨u,hu⟩

omit [Fintype X] in
theorem available_zero (h : S.Nonempty) : Available S 0 := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,hv,0,(zero_smul K v).symm⟩

omit [Fintype X] in
theorem Star.available (h : Star S o) (i : X) (v : X → K)
    (hv : ∀ j, j ≠ o → j ≠ i → v j = 0) : Available S v := by
  by_cases hz : v = 0
  · rw [hz]
    exact available_zero h.nonempty
  exact h i v hz hv

omit [Fintype X] in
theorem Star.single (h : Star S o) (i : X) (v : X → K)
    (hv : ∀ j, j ≠ i → v j = 0) : Available S v :=
  h.available i v (fun j _ => hv j)

omit [Fintype X] in
theorem available_of_mem {v : X → K} (hv : v ∈ S) : Available S v :=
  ⟨v,hv,1,(one_smul K v).symm⟩

theorem read_scale (x : X → K) (z : K) (v : X → K) :
    formOf (z • v) x = z * formOf v x := by
  change (∑ i, z * v i * x i) = z * ∑ i, v i * x i
  simp only [mul_sum,mul_assoc]

theorem reduce_rows [Fintype K] (P : (X → K) → Prop) :
    ∃ S : Finset (X → K), Reduced S ∧ (∀ v ∈ S, P v) ∧
      ∀ v : X → K, v ≠ 0 → P v → Available S v := by
  obtain ⟨S,hs,hr,hc⟩ := representatives (univ.filter fun v => v ≠ 0 ∧ P v)
    (fun _ h => (mem_filter.mp h).2.1)
  exact ⟨S,hr,fun _ h => (mem_filter.mp (hs h)).2.2,
    fun v hv hp => hc v (mem_filter.mpr ⟨mem_univ _,hv,hp⟩)⟩

/-- The right block can contribute one coordinate. The left block is
allowed to contribute any already available direction. -/
def Compatible (S : Finset (X → K)) (v : X ⊕ Fin r → K) : Prop :=
  Available S (v ∘ Sum.inl) ∧ ∃ i : Fin r, ∀ j, j ≠ i → v (Sum.inr j) = 0

def leftOnly (r : ℕ) (v : X → K) : X ⊕ Fin r → K :=
  Sum.elim v 0

theorem enlarge [Fintype K] [NeZero r] (h : Star S o) :
    ∃ T : Finset (X ⊕ Fin r → K), Frame T ∧
      (∀ v ∈ T, Compatible S v) ∧ ∀ u ∈ S, Available T (leftOnly r u) := by
  obtain ⟨T,ht,hp,hc⟩ := reduce_rows (fun v : X ⊕ Fin r → K => Compatible S v)
  have hstar : Star T (Sum.inl o) := by
    intro i v hv hvi
    apply hc v hv
    cases i with
    | inl i =>
      exact ⟨h.available i _ (fun j h₁ h₂ => hvi _ (by simp [h₁]) (by simp [h₂])),
        0, fun j _ => hvi _ (by simp) (by simp)⟩
    | inr i =>
      exact ⟨h.single o _ (fun j hj => hvi _ (by simp [hj]) (by simp)),
        i, fun j hj => hvi _ (by simp) (by simp [hj])⟩
  refine ⟨T,⟨ht,_,hstar⟩,hp,fun u hu => ?_⟩
  by_cases hz : leftOnly r u = 0
  · rw [hz]
    exact available_zero hstar.nonempty
  exact hc _ hz ⟨available_of_mem hu,0,fun _ _ => rfl⟩

end PhasePrices.Attain
