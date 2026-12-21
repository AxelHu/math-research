import CutOverlaps.TerminalTotal

/-! Instantiate the endpoint experiment on the literal layout.
The conditional natural charge is read on the original stationary path. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

variable (θ : K → Fin 3) (D : ℕ)

theorem starting_gap (norm : normalized s c) (t : ℕ) (x : Samples q) :
    (2:ℝ)^t*dist (a.target s c q t x) (a.totalAt s c q m x) ≤ 1 := by
  by_cases h : t < (a.frames s c).stop ((a.frames s c).marks q x)
  · have i : (a.frames s c).interior q 0 t x :=
      ⟨h,fun _ => le_or_gt _ _⟩
    exact a.interior_tail s c q x norm i
  have e : a.through s c q t x = firstRows m m := by
    ext i
    simp only [through,firstRows,mem_filter,mem_univ,true_and,Fin.isLt,iff_true]
    exact (a.tick_mono s c q x i.isLt.le).trans (not_lt.mp h)
  have eq : a.target s c q t x = a.totalAt s c q m x := by
    rw [target,e]
    rfl
  rw [eq,dist_self,mul_zero]
  exact zero_le_one

def endWindow (norm : normalized s c) : Window (Narrow.copies q) K D where
  history := (a.frames s c).history q θ
  live := (a.frames s c).history_live q θ
  nest _ _ h := (a.frames s c).earlier q θ h
  valid := (a.frames s c).interior q D
  known t x _ hy := (a.frames s c).interior_known q D t x θ hy
  part := a.target s c q
  drift := (a.frames s c).movement q θ
  paid t u _ x := by
    apply (a.frames s c).subtotal q θ _ u x (a.through s c q t x)
    intro y hy
    have e : a.through s c q t y = a.through s c q t x := by
      unfold through tickAt productAt
      rw [(a.frames s c).same q θ hy]
    rw [target,e]
    rfl
  point := a.totalAt s c q m
  mark := a.productAt s c q m
  tagged _ _ _ hy := by rw [productAt,productAt,(a.frames s c).same q θ hy]
  start := a.starting_gap s c q norm
  stop _ x h := a.interior_tail s c q x norm h
  clock t x h := by
    have hi : t+D < ⌈bits (a.productAt s c q m x).ratio⌉₊ := h.1
    exact Nat.le_of_lt_succ (hi.trans_le (Nat.ceil_le_floor_add_one _))

open Cells

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A} (hp : p.Positive)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem conditional_read {F I J : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] {P : Measure F} [IsProbabilityMeasure P] {r : Path A → F}
    (mp : MeasurePreserving r p.law P) (f : F → I) (g : F → J)
    (X Y : Cells (Path A)) (ex : ∀ x y, f (r y) = f (r x) ↔ y ∈ X.atPoint x)
    (ey : ∀ x y, g (r y) = g (r x) ↔ y ∈ Y.atPoint x) :
    entropy P Set.univ (label f) (label g) = entropy p.law Set.univ X Y := by
  rw [entropy,entropy,setIntegral_univ,setIntegral_univ,←Kernel.transfer mp
    (score P Set.univ (label f) (label g))]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have e (Z : Cells F) (V : Cells (Path A))
      (hz : r ⁻¹' Z.atPoint (r x) = V.atPoint x) :
      pointCost P Set.univ Z (r x) = pointCost p.law Set.univ V x := by
    simp only [pointCost,Set.univ_inter,measureReal_def]
    rw [←mp.map_eq,Measure.map_apply mp.measurable (Z.meas _),hz]
  exact congrArg₂ (· - ·)
    (e ((label g).pair (label f)) (Y.pair X)
      (Set.ext fun y => and_congr (ey x y) (ex x y)))
    (e (label g) Y (Set.ext fun y => ey x y))

theorem final_charge (norm : normalized s c) :
    (a.endWindow s c (a.laws hp) θ D norm).finalCost (a.joint hp) =
      Natural.conditioned s c p N := by
  let Z := a.endWindow s c (a.laws hp) θ D norm
  have z (x : Path A) : Z.mark (a.read hp x) = multiply s N x := by
    change before ((a.frames s c).marks _ _) m = _
    rw [a.formed s c hp _ le_rfl,a.last]
  have e (x : Path A) : Z.point (a.read hp x) = Affine.point (RatioMark.linear s) c N x := by
    change a.totalAt s c _ m _ = _
    rw [a.total_read s c hp _ le_rfl,a.last]
  refine conditional_read (a.source hp) Z.words Z.mark _ _ ?_ ?_
  · intro x y
    rw [Natural.word_at,Window.words,Window.words,z,z,e,e]
    rfl
  intro x y
  rw [product_eq,z,z]

theorem end_ledger (norm : normalized s c) (T : ℕ) (pos : 0 < D) :
    Ledger.total (a.joint hp) T (fun t x =>
      if (a.frames s c).interior (a.laws hp) D t x then a.outlay s c (a.laws hp) θ D t x else 0)
      ≤ D*Natural.conditioned s c p N + T*Window.fixed K +
        10*Tariff.dim K*(2*extent K*Frames.separate (a.laws hp)) +
        2*Window.risk D T K (Frames.excess (a.laws hp) (a.joint hp)) := by
  have h := (a.endWindow s c (a.laws hp) θ D norm).end_total (a.joint hp)
    ((a.frames s c).shifted_motion _ θ (a.marginal hp) T) pos (Predict.support _ _)
  rw [a.final_charge,Predict.excess _ _ (a.marginal hp)] at h
  exact h

end CutOverlaps.Dictionary.Layout
