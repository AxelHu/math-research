import CutOverlaps.RowTelescope

/-! Conditional reading from the last physical tag. The only data
available for the inverse similarity are the preceding spellings and the
current multiplier. The price of dependence is taken from the real law. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Cells
variable (θ : K → Fin 3) (j : Fin m)

theorem last_distance (x y : Samples q) (h : y ∈ (a.prefixInfo s c q j).atPoint x)
    (eq : a.lastTag s c q θ j y = a.lastTag s c q θ j x) :
    (2:ℝ)^Natural.depth (a.marker s c q j x) *
      dist ((a.view s c).value q j x) ((a.view s c).value q j y) ≤ Natural.width K := by
  let r := a.productAt s c q j.val x
  let u := a.marker s c q j x
  let f := (a.view s c).value q j
  have ey : a.location s c q j y = r.act (f y) := by
    rw [location,prefix_field h]
    rfl
  have t : a.tickAt s c q (j.val+1) x = (r*u).level := by
    rw [tickAt,product_succ]
    rfl
  rw [lastTag,lastTag,tag,tag,ey,(prefix_clock h).2,t] at eq
  have b : (2:ℝ)^(r*u).level * dist (r.act (f x)) (r.act (f y)) ≤ extent K :=
    (Reference.grid θ).small _ _ _ eq.symm
  have bf := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.floor_le_ceil (bits (r*u).ratio)))
      (dist_nonneg (x := r.act (f x)) (y := r.act (f y)))).trans b
  change (2:ℝ)^Natural.depth (r*u)*dist (r.act (f x)) (r.act (f y)) ≤ extent K at bf
  rw [r.metric] at bf
  change (2:ℝ)^Natural.depth u * dist (f x) (f y) ≤ _
  refine (mul_le_mul_of_nonneg_right (Natural.after_scale r u) dist_nonneg).trans
    (le_trans ?_ (Nat.le_ceil _))
  linarith only [bf]

variable (P : Measure (Samples q)) [IsProbabilityMeasure P]

theorem last_recovery :
    entropy P Set.univ (label (a.natural s c q j)) (a.prefixInfo s c q j) ≤
      Natural.fee K (Natural.width K) + a.lastPrice s c q θ j P := by
  let E := a.prefixInfo s c q j
  let M := label (a.natural s c q j)
  let L := label (a.lastTag s c q θ j)
  apply (Shared.signal P M E L).trans
  apply add_le_add _ le_rfl
  refine Natural.bounded_read P (fun x => Natural.depth (a.marker s c q j x))
    ((a.view s c).value q j) (Natural.width K) (fun _ _ => Iff.rfl) ?_ ?_
  · exact fun _ _ h => congrArg Natural.depth h.1.2
  exact fun x y h => a.last_distance s c q θ j x y h.1 h.2

def rowReading := entropy P Set.univ (label (a.natural s c q j)) (label (a.marker s c q j))

theorem last_credit :
    a.rowReading s c q j P + entropy P Set.univ (Shared.index q j) (past q j.val) ≤
      entropy P Set.univ (Shared.index q j) (blank _) +
        (Natural.fee K (Natural.width K) + a.lastPrice s c q θ j P) := by
  let U := label (a.marker s c q j)
  let M := label (a.natural s c q j)
  let B := past q j.val
  let X := Shared.index q j
  have r : X.refines (U.pair M) := by
    intro x y hy
    have e : y j = x j := hy
    have v : Rectangle.value q j y = Rectangle.value q j x := by
      unfold Rectangle.value
      rw [e]
    exact ⟨congrArg (a.mark s j) v,congrArg (Natural.reading s c (a.len j)) v⟩
  have known : B.refines (blank _) := by
    intro x
    rw [blank_at]
    exact Set.subset_univ _
  have b := Natural.debit_part P r (B.snd U)
  have l := a.last_recovery s c q θ j P
  change entropy P Set.univ M (B.pair U) ≤ _ at l
  change entropy P Set.univ M U + entropy P Set.univ X B ≤
    entropy P Set.univ X (blank _) + _
  linarith only [b,l,Shared.signal P X B U,entropy_mono P MeasurableSet.univ U known]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A} (hp : p.Positive)

theorem charged_word :
    a.rowReading s c (a.laws hp) j (a.joint hp) = Natural.conditioned s c p (a.len j) := by
  let i : ℤ := a.pos j.val
  refine Eq.trans ?_ (pull_entropy (shift_preserving p i)
    (Natural.word s c (a.len j)) (productLabel s (a.len j)))
  apply conditional_read (a.source hp)
  · intro x y
    rw [natural,natural,a.value,a.value,Natural.depends s c _ (a.part_eq y j),
      Natural.depends s c _ (a.part_eq x j)]
    exact (Natural.word_at s c (a.len j) (shift i x) (shift i y)).symm
  intro x y
  rw [marker,marker,a.marked,a.marked]
  exact (product_eq s (a.len j) (shift i x) (shift i y)).symm

end CutOverlaps.Dictionary.Layout
