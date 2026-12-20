import EvenCotangentTop.Number

/-! Reduce the three evaluations of the residual affine form to the
forced transport ratio.  The field is arbitrary. No initial or intermediate
value is assumed nonzero. -/

namespace EvenCotangentTop.Paths

variable {K : Type*} [Field K]

def fixedNodes (m : Move) : List Vertex :=
  vertices.filter fun j => j != m.source && j != m.target && j != m.drop && j != m.other

def zeros (x : Vertex → Vertex → K) (m : Move) (z : K) : K :=
  ((fixedNodes m).map fun j => (z - x m.source j)^2).prod

def NoTriple (x : Vertex → Vertex → K) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → x i j ≠ x i k

/-- The restrictions to one moving input have four fixed double zeros
and a common remaining polynomial of degree at most one. Products use
the same affine frames before and after the exchange. -/
structure AffineValues (x : Vertex → Vertex → K) (value : State → K) : Prop where
  distinct : NoTriple x
  interpolate : ∀ G m, forced G m = true → ∃ A B : K,
    value G = (A*x m.source m.target+B) * zeros x m (x m.source m.target) ∧
    value (step G m) = (A*x m.source m.drop+B) * zeros x m (x m.source m.drop) ∧
    value (replace G m m.other) = (A*x m.source m.other+B) * zeros x m (x m.source m.other)

structure LinearValues (x : Vertex → Vertex → K) (value : State → K) : Prop
    extends AffineValues x value where
  reject : ∀ G, admissible G = false → value G = 0

private theorem fixed_ne {m : Move} {j : Vertex} (hj : j ∈ fixedNodes m) :
    m.source ≠ j ∧ m.target ≠ j ∧ m.other ≠ j := by
  simp only [fixedNodes, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hj
  exact ⟨hj.2.1.1.1.symm, hj.2.1.1.2.symm, hj.2.2.symm⟩

private theorem info {m : Move} {G : State} (h : forced G m = true) :
    m.source ≠ m.target ∧ m.source ≠ m.other ∧ m.target ≠ m.other ∧
    admissible (replace G m m.other) = false := by
  simp only [forced, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hg, _⟩, hst⟩, hnt⟩, _⟩, _⟩, ho⟩, hr⟩, _⟩
  have loop := List.all_eq_true.mp hg m.source (covered _)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at loop
  refine ⟨hst, ?_, ?_, hr⟩
  · intro he
    rw [← he, loop.1.1] at ho
    contradiction
  intro he
  rw [← he, hnt] at ho
  contradiction

private theorem cancel_list (xs : List Vertex) (f : Vertex → K) (a b : K)
    (hn : ∀ k ∈ xs, a ≠ f k) :
    (xs.map fun j => ((b-f j)/(a-f j))^2).prod * (xs.map fun j => (a-f j)^2).prod =
    (xs.map fun j => (b-f j)^2).prod := by
  induction xs with
  | nil => simp
  | cons j tail ih =>
    have hj := sub_ne_zero.mpr (hn j (by simp))
    have step : ((b-f j)/(a-f j))^2*(a-f j)^2 = (b-f j)^2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hj)]
    simp only [List.map_cons, List.prod_cons]
    rw [mul_mul_mul_comm, step, ih (fun k hk => hn k (List.mem_cons_of_mem _ hk))]

theorem LinearValues.transport {x : Vertex → Vertex → K} {value : State → K}
    (L : LinearValues x value) : Transport x value := by
  intro G m hm
  obtain ⟨ht,ho,hto,hr⟩ := info hm
  obtain ⟨A,B,htarget,hdrop,hother⟩ := L.interpolate G m hm
  have hz : zeros x m (x m.source m.other) ≠ 0 := by
    apply List.prod_ne_zero
    intro h
    obtain ⟨j,hj,hzero⟩ := List.mem_map.mp h
    exact pow_ne_zero 2 (sub_ne_zero.mpr
      (L.distinct _ _ _ ho (fixed_ne hj).1 (fixed_ne hj).2.2)) hzero
  rw [L.reject _ hr] at hother
  have hB := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hother.symm).resolve_right hz)
  have lin (z : K) : A*z+B = A*(z - x m.source m.other) := by rw [hB, mul_sub, sub_eq_add_neg]
  let a := x m.source m.target
  let b := x m.source m.drop
  let c := x m.source m.other
  let r := ((fixedNodes m).map fun j => ((b-x m.source j) / (a-x m.source j))^2).prod
  have prod : r * zeros x m a = zeros x m b := by
    apply cancel_list
    exact fun j hj => L.distinct _ _ _ ht (fixed_ne hj).1 (fixed_ne hj).2.1
  have lead : (b-c)/(a-c)*(a-c) = b-c :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (L.distinct _ _ _ ht ho hto))
  rw [hdrop, htarget, lin, lin]
  change A*(b-c) * zeros x m b = (b-c)/(a-c) * r * (A*(a-c) * zeros x m a)
  calc
    _ = A * ((b-c)/(a-c)*(a-c)) * (r * zeros x m a) := by rw [lead, prod]
    _ = _ := by ring

theorem LinearValues.vanish {x : Vertex → Vertex → K} {value : State → K}
    (L : LinearValues x value) (hne : weight x pathA ≠ weight x pathB) :
    value initial = 0 :=
  obstruction L.transport hne

end EvenCotangentTop.Paths
