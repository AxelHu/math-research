import DependentRotations.WeakDensity

/-!
# Common block length for products of elementary word ratios

An empty pair is omitted. A nonempty pair supplies its own padding letter,
so no nonemptiness hypothesis on the alphabet is required.
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K α : Type*} [Group K] [DecidableEq α] {v : α → K} {H : Subgroup K}

abbrev LetterPair (α : Type*) (b : ℕ) := (Fin b → α) × (Fin b → α)

def fixedPair {b : ℕ} (p : LetterPair α b) : List α × List α :=
  (List.ofFn p.1,List.ofFn p.2)

def FixedProduct (H : Subgroup K) (v : α → K) (b m : ℕ) (x : K) : Prop :=
  ∃ l : List (LetterPair α b), l.length ≤ m ∧
    (∀ p ∈ l, validRatio H v (fixedPair p)) ∧
    ratioProd (fun w => wordValue v (List.ofFn w)) l = x

theorem fixed_one (H : Subgroup K) (v : α → K) (b : ℕ) : FixedProduct H v b 0 1 :=
  ⟨[],le_rfl,by simp,rfl⟩

theorem FixedProduct.mul {b m n : ℕ} {x y : K}
    (hx : FixedProduct H v b m x) (hy : FixedProduct H v b n y) :
    FixedProduct H v b (m+n) (x*y) := by
  obtain ⟨u,hu,hv,rfl⟩ := hx
  obtain ⟨w,hw,hz,rfl⟩ := hy
  refine ⟨u ++ w, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hu hw
  · intro p hp
    exact (List.mem_append.mp hp).elim (hv p) (hz p)
  · rw [ratioProd, List.map_append, List.prod_append]
    rfl

omit [DecidableEq α] in
theorem tabulate {b : ℕ} {w : List α} (hw : w.length = b) :
    ∃ u : Fin b → α, List.ofFn u = w := by
  subst b
  exact ⟨w.get,List.ofFn_get _⟩

theorem fixed_single {u w : List α} (h : validRatio H v (u,w))
    (a : α) (b : ℕ) (hb : u.length ≤ b) :
    FixedProduct H v b 1 (rawRatio v (u,w)) := by
  let t := List.replicate (b-u.length) a
  have hu : (t ++ u).length = b := by
    rw [List.length_append, List.length_replicate]
    omega
  have hw : (t ++ w).length = b := by
    rw [List.length_append, ← (show u.length = w.length from h.1)]
    simpa only [List.length_append] using hu
  obtain ⟨u',hu'⟩ := tabulate hu
  obtain ⟨w',hw'⟩ := tabulate hw
  have he : rawRatio v (t ++ u,t ++ w) = rawRatio v (u,w) := by
    simp only [rawRatio, wordValue_append]
    group
  refine ⟨[(u',w')], le_rfl, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst p
    simp only [fixedPair,hu',hw']
    refine ⟨hu.trans hw.symm, ?_, he.symm ▸ h.2.2⟩
    funext i
    have h' : (u.count i : ℤ) = (w.count i : ℤ) := congrFun h.2.1 i
    simp only [counts,List.count_append,Nat.cast_add,h']
  · simpa only [ratioProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hu', hw'] using he

theorem fixed_eventually {x : K} (hx : x ∈ Submonoid.closure (basicRatios H v)) :
    ∃ m n : ℕ, ∀ b ≥ n, FixedProduct H v b m x := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨u,w⟩,hu,rfl⟩ := hx
    cases u with
    | nil =>
      have hw : w = [] := List.length_eq_zero_iff.mp (Eq.symm hu.1)
      subst w
      have he : rawRatio v ([],[]) = 1 := by simp [rawRatio,wordValue]
      rw [he]
      exact ⟨0,0,fun b _ => fixed_one H v b⟩
    | cons a u =>
      exact ⟨1,_,fixed_single hu a⟩
  | one => exact ⟨0,0,fun b _ => fixed_one H v b⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m,n,h⟩ := hx
    obtain ⟨r,s,g⟩ := hy
    exact ⟨m+r,max n s,fun b hb => (h b (le_trans (le_max_left _ _) hb)).mul
      (g b (le_trans (le_max_right _ _) hb))⟩

end DependentRotations.Mixing
