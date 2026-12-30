module

public import PriceAttain.Displays

/-! Combine finitely many witnesses into one projective scalar readout system. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

variable {Y : Type*} [Fintype Y]

variable {S : Finset (X → K)} {T : Finset (Y → K)}

/-- A retraction of the input spaces whose readouts pull back in each direction. -/
structure Retains (T : Finset (Y → K)) (S : Finset (X → K)) where
  get : (Y → K) →+ (X → K)
  put : (X → K) →+ (Y → K)
  section_eq : ∀ x, get (put x) = x
  reads_get : Reads (fun i : T => formOf i.val) get (fun j : S => formOf j.val)
  reads_put : Reads (fun j : S => formOf j.val) put (fun i : T => formOf i.val)

theorem Retains.displays (h : Retains T S) (hf : Displays S p m r n) :
    Displays T p m r n :=
  hf.pull (axes m h.get) (axes m h.put) (h.reads_get.axes m) (h.reads_put.axes m)
    fun x => funext fun j => h.section_eq (x j)

private theorem keep {e : X → Y} (put : (X → K) →+ (Y → K))
    (hs : ∀ x, put x ∘ e = x)
    (hg : ∀ u x, formOf (put u) x = formOf u (x ∘ e))
    (hp : ∀ v x, formOf v (put x) = formOf (v ∘ e) x)
    (h₁ : ∀ u ∈ S, Available T (put u))
    (h₂ : ∀ v ∈ T, Available S (v ∘ e)) :
    ∃ R : Retains T S, (∀ y, R.get y = y ∘ e) ∧ R.put = put := by
  refine ⟨⟨AddMonoidHom.mk' (fun x => x ∘ e) (fun _ _ => rfl),put,hs,?_,?_⟩,fun _ => rfl,rfl⟩
  · intro j
    obtain ⟨v,hv,z,hz⟩ := h₁ j j.property
    refine ⟨⟨v,hv⟩,fun y => z*y,fun x => ?_⟩
    change formOf j.val (x ∘ e) = z * formOf v x
    rw [← hg,hz,read_scale]
  intro j
  obtain ⟨u,hu,z,hz⟩ := h₂ j j.property
  exact ⟨⟨u,hu⟩,fun y => z*y,fun x => by rw [hp,hz,read_scale]⟩

def projectLeft (Y : Type*) : (X → K) →+ (X ⊕ Y → K) :=
  AddMonoidHom.mk' (fun x => Sum.elim x 0) (by
    intro x y
    funext i
    cases i <;> simp)

def projectRight (X : Type*) : (Y → K) →+ (X ⊕ Y → K) :=
  AddMonoidHom.mk' (fun y => Sum.elim 0 y) (by
    intro x y
    funext i
    cases i <;> simp)

private theorem left_pair {U : Finset (X ⊕ Y → K)}
    (h₁ : ∀ x ∈ S, Available U (projectLeft Y x))
    (h₂ : ∀ v ∈ U, Available S (v ∘ Sum.inl)) :
    ∃ R : Retains U S, (∀ y, R.get y = y ∘ Sum.inl) ∧ R.put = projectLeft Y := by
  refine keep (e := Sum.inl) (projectLeft Y) (fun _ => rfl) ?_ ?_ h₁ h₂
  · intro u x
    change (∑ i, (Sum.elim u 0) i * x i) = ∑ j, u j * x (.inl j)
    rw [Fintype.sum_sum_type]
    simp
  intro v x
  change (∑ i, v i * (Sum.elim x 0) i) = ∑ j, v (.inl j) * x j
  rw [Fintype.sum_sum_type]
  simp

private theorem right_pair {U : Finset (X ⊕ Y → K)}
    (h₁ : ∀ y ∈ T, Available U (projectRight X y))
    (h₂ : ∀ v ∈ U, Available T (v ∘ Sum.inr)) :
    ∃ R : Retains U T, (∀ y, R.get y = y ∘ Sum.inr) ∧ R.put = projectRight X := by
  refine keep (e := Sum.inr) (projectRight X) (fun _ => rfl) ?_ ?_ h₁ h₂
  · intro u x
    change (∑ i, (Sum.elim (0 : X → K) u) i * x i) = ∑ j, u j * x (.inr j)
    rw [Fintype.sum_sum_type]
    simp
  intro v x
  change (∑ i, v i * (Sum.elim (0 : X → K) x) i) = ∑ j, v (.inr j) * x j
  rw [Fintype.sum_sum_type]
  simp

theorem retains_left {U : Finset (X ⊕ Y → K)}
    (h₁ : ∀ x ∈ S, Available U (projectLeft Y x))
    (h₂ : ∀ v ∈ U, Available S (v ∘ Sum.inl)) :
    Nonempty (Retains U S) :=
  ⟨(left_pair h₁ h₂).choose⟩

theorem retains_right {U : Finset (X ⊕ Y → K)}
    (h₁ : ∀ y ∈ T, Available U (projectRight X y))
    (h₂ : ∀ v ∈ U, Available T (v ∘ Sum.inr)) :
    Nonempty (Retains U T) :=
  ⟨(right_pair h₁ h₂).choose⟩

/-- Reduce the projective list of rows compatible with both blocks. Its
star centered in the first block meets every coordinate in the second. -/
theorem independent_merge [Fintype K] (hs : Frame S) (ht : Frame T) :
    ∃ U : Finset (X ⊕ Y → K), Frame U ∧
      ∃ (A : Retains U S) (B : Retains U T), (∀ y, A.get (B.put y) = 0) ∧
        (∀ x, B.get (A.put x) = 0) := by
  obtain ⟨_,o,ho⟩ := hs
  obtain ⟨_,w,hw⟩ := ht
  let P := fun v : X ⊕ Y → K => Available S (v ∘ Sum.inl) ∧ Available T (v ∘ Sum.inr)
  obtain ⟨U,hU,hp,hc⟩ := reduce_rows P
  have hstar : Star U (Sum.inl o) := by
    intro i v hv hi
    apply hc v hv
    cases i with
    | inl i =>
      exact ⟨ho.available i _ (fun j h₁ h₂ => hi _ (by simp [h₁]) (by simp [h₂])),
        hw.single w _ (fun _ _ => hi _ (by simp) (by simp))⟩
    | inr i =>
      exact ⟨ho.single o _ (fun j hj => hi _ (by simp [hj]) (by simp)),
        hw.single i _ (fun j hj => hi _ (by simp) (by simp [hj]))⟩
  have hav (v : X ⊕ Y → K) (hv : P v) : Available U v := by
    by_cases hz : v = 0
    · rw [hz]
      exact available_zero hstar.nonempty
    exact hc v hz hv
  obtain ⟨A,hA,hA'⟩ := left_pair (S := S) (U := U)
    (fun u hu => hav _ ⟨available_of_mem hu, available_zero hw.nonempty⟩)
    (fun v hv => (hp v hv).1)
  obtain ⟨B,hB,hB'⟩ := right_pair (T := T) (U := U)
    (fun v hv => hav _ ⟨available_zero ho.nonempty, available_of_mem hv⟩)
    (fun v hv => (hp v hv).2)
  refine ⟨U,⟨hU,_,hstar⟩,A,B,fun y => ?_,fun x => ?_⟩
  · rw [hA,hB']
    rfl
  rw [hB,hA']
  rfl

theorem merge [Fintype K] (hs : Frame S) (ht : Frame T) :
    ∃ U : Finset (X ⊕ Y → K), Frame U ∧ Nonempty (Retains U S) ∧ Nonempty (Retains U T) := by
  obtain ⟨U,hu,A,B,_⟩ := independent_merge hs ht
  exact ⟨U,hu,⟨A⟩,⟨B⟩⟩

end PhasePrices.Attain
