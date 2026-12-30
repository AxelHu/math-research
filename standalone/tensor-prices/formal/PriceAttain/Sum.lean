module

public import PriceAttain.Frame

/-! An independent product block fixes the joint order exactly. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

def restrictLeft (r : ℕ) : (X ⊕ Fin r → K) →+ (X → K) :=
  AddMonoidHom.mk' (fun x => x ∘ Sum.inl) (fun _ _ => rfl)

def extendLeft (r : ℕ) : (X → K) →+ (X ⊕ Fin r → K) :=
  AddMonoidHom.mk' (leftOnly r) (by
    intro x y
    funext i
    cases i <;> simp [leftOnly])

theorem form_left (v : X → K) (x : X ⊕ Fin r → K) :
    formOf (leftOnly r v) x = formOf v (restrictLeft r x) := by
  change (∑ i, leftOnly r v i * x i) = ∑ i, v i * x (.inl i)
  rw [Fintype.sum_sum_type]
  simp [leftOnly]

theorem form_extend (v : X ⊕ Fin r → K) (x : X → K) :
    formOf v (extendLeft r x) = formOf (v ∘ Sum.inl) x := by
  change (∑ i, v i * leftOnly r x i) = ∑ i, v (.inl i) * x i
  rw [Fintype.sum_sum_type]
  simp [leftOnly]

variable {S : Finset (X → K)} {T : Finset (X ⊕ Fin r → K)}

theorem read_left (h : ∀ u ∈ S, Available T (leftOnly r u)) :
    Reads (readings m T) (axes m (restrictLeft r)) (readings m S) := by
  apply Reads.axes (L := fun j : T => formOf j.val) (L' := fun j : S => formOf j.val)
  intro j
  obtain ⟨v,hv,z,hz⟩ := h j j.property
  exact ⟨⟨v,hv⟩,fun y => z*y,fun x => by rw [← form_left,hz,read_scale]⟩

theorem read_extend (h : ∀ v ∈ T, Compatible S v) :
    Reads (readings m S) (axes m (extendLeft r)) (readings m T) := by
  apply Reads.axes (L := fun j : S => formOf j.val) (L' := fun j : T => formOf j.val)
  intro j
  obtain ⟨u,hu,z,hz⟩ := (h j j.property).1
  exact ⟨⟨u,hu⟩,fun y => z*y,fun x => by rw [form_extend,hz,read_scale]⟩

variable [NeZero m]

def rightCoord (i : Fin r) : (Fin m → X ⊕ Fin r → K) →+ K :=
  (Pi.evalAddMonoidHom (fun _ => K) (Sum.inr i)).comp (first m _)

def rightAxis (j : Fin r) (_s : Fin m) : X ⊕ Fin r → K :=
  Sum.elim 0 (fun t => if t = j then 1 else 0)

omit [Fintype X] in
theorem right_coord_axis (i j : Fin r) :
    rightCoord (X := X) i (rightAxis (K := K) (m := m) j) = if i = j then 1 else 0 := rfl

omit [NeZero m] in
theorem miss_axis (hr : 2 ≤ r) (h : ∀ v ∈ T, Compatible S v)
    (j : T) : ∃ i, readings m T j (rightAxis i) = 0 := by
  obtain ⟨i,hi⟩ := (h j j.property).2
  obtain ⟨t,ht⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  refine ⟨t, ?_⟩
  funext s
  change (∑ u, j.val u * rightAxis t s u) = 0
  rw [Fintype.sum_sum_type]
  simp [rightAxis, hi t ht]

def Realized (K : Type*) [Field K] (p m r n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (T : Finset (X → K))
    (f : (Fin m → X → K) → UnitAddCircle),
    2 ≤ Fintype.card X ∧ Frame T ∧ (∀ x, p • f x = 0) ∧ Exact (readings m T) f r n

variable [Fintype K] [hp : Fact p.Prime] [CharP K p]

/-- The mixed readouts restrict to an available direction on the seed block
and at most one coordinate on the product block. This works already with
two product coordinates, keeping both bounds after deleting duplicates. -/
theorem attain (hr : 2 ≤ r) (hn : r ≤ n) (h : Prepared K p m r n) :
    Realized K p m r n := by
  obtain ⟨Y,hY,hY',S,g,hs,ht,hg⟩ := h
  have : NeZero r := ⟨by omega⟩
  let o := Classical.arbitrary Y
  have hstar : Star S o := fun i => hs o i
  obtain ⟨T,hT,hc,hu⟩ := enlarge (r := r) hstar
  obtain ⟨ψ,hψ⟩ := phase_character (K := K) (p := p)
  let U := axes m (restrictLeft (X := Y) (K := K) r)
  let V := axes m (extendLeft (X := Y) (K := K) r)
  let l := fun i : Fin r => rightCoord (X := Y) (K := K) (m := m) i
  refine ⟨Y ⊕ Fin r,inferInstance,T,g ∘ U + productPhase l ψ,?_,hT,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]
    omega
  · intro x
    rw [Pi.add_apply,Function.comp_apply,smul_add,ht,zero_add]
    exact p_torsion ψ _
  refine assemble hn U V (read_left hu) (read_extend hc) (fun _ => rfl) hg l rightAxis
    (fun _ _ => rfl) (miss_axis hr hc) (fun _ => rfl) (fun _ _ => rfl) ψ hψ

/-- Every order at least two occurs with both degrees equal. The dummy
block supplies the central coordinate of the projective star. -/
theorem equal_orders (hr : 2 ≤ r) : Realized K p m r r :=
  attain hr le_rfl prepared_dummy

end PhasePrices.Attain
