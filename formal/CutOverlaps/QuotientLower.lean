import CutOverlaps.QuotientLine

/-! Uniform lower tail of every line quotient. Heavy centres
have a cheap transverse reading. Adding one scalar reading costs
only one bit per scale. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

open Cells Finset

def witness (u : Axis K) (k : ℕ) (x : Path A) :=
  {z | dist (sight r norm u.val z) (sight r norm u.val x) < diameter K * period k}

theorem witness_meas (u : Axis K) (k : ℕ) (x : Path A) :
    MeasurableSet (witness r norm u k x) :=
  measurableSet_lt ((visible r norm u.val).dist measurable_const) measurable_const

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem close_witness (u : Axis K) {k : ℕ} {x y : Path A}
    (meet : (witness r norm u k x ∩ witness r norm u k y).Nonempty) :
    dist (sight r norm u.val y) (sight r norm u.val x) ≤ 2*diameter K*period k := by
  obtain ⟨z,hx,hy⟩ := meet
  unfold witness at hx hy
  rw [Set.mem_setOf_eq] at hx hy
  refine (dist_triangle _ (sight r norm u.val z) _).trans ?_
  rw [dist_comm _ (sight r norm u.val z)]
  linarith only [hx,hy]

theorem lateral_cost (u : Axis K) {k : ℕ} {t M : ℝ} (pm : 0 < M) (big : 2*diameter K ≤ M)
    {G : Set (Path A)} (mg : MeasurableSet G) (inside : G ⊆ heavy p r norm u k t) :
    cost p.law G ((lateral r norm u).cells k M univ) ≤
      p.law.real G * (t*k) + Fintype.card (K → Fin 7) / Real.log 2 := by
  refine heavy_cost p.law mg _ ((lateral r norm u).tag k M)
    (witness r norm u k) (t*k) (witness_meas _ _ _ _)
    (fun _ hx => le_of_lt (inside hx)) ?_
  intro x y col meet
  apply (lateral r norm u).packed pm col
  intro i _
  have h := PiLp.dist_apply_le (sight r norm u.val y) (sight r norm u.val x) i
  rw [Real.dist_eq] at h
  exact h.trans ((close_witness r norm u meet).trans
    (mul_le_mul_of_nonneg_right big (period_pos _).le))

theorem uniform_lower {D : ℝ} (exactDim : Ball.Exact (Natural.image r norm p) D) :
    lower p r norm (D-1) := by
  intro t less ε pe
  obtain ⟨b,lo,hi⟩ := exists_between (show t+1 < D by linarith only [less])
  let M := max 1 (2*diameter K)
  have one : 1 ≤ M := le_max_left _ _
  have mp := zero_lt_one.trans_le one
  let C := (extent K+1)*M
  have pc : 0 < C := mul_pos (add_pos_of_nonneg_of_pos (extent_nn _) zero_lt_one) mp
  let fee := (Fintype.card (K → Fin 7):ℝ) / Real.log 2 + 3 / Real.log 2
  have good := exact_diffuse p.law (Natural.code r norm) (Natural.measurable r norm)
    exactDim hi C pc (ε/2) (half_pos pe)
  filter_upwards [good,small_bound (sub_pos.mpr lo) (half_pos pe) fee] with k hk cheap u
  obtain ⟨A₀,ma,out,thinSet⟩ := hk
  let S := heavy p r norm u k t
  let G := S ∩ A₀
  have mg : MeasurableSet G := (measurable_heavy p r norm u k t).inter ma
  have h : thin p.law (Natural.code r norm) G k C b :=
    fun _ inc => thinSet _ (inc.trans Set.inter_subset_right)
  have low := thin_cost p.law _ mg h _ (recover_line r norm u mp)
  have upper := (cost_joint p.law mg _ _).trans (add_le_add
    (lateral_cost p r norm u mp (le_max_right _ _) mg
      (show G ⊆ heavy p r norm u k t from Set.inter_subset_left))
    (scalar_cost p.law mg (axial r norm u) k mp (fun x =>
      (axial_bound r norm u x).trans one)))
  have g : p.law.real G ≤ ε/2 := by
    apply cheap
    unfold fee
    linarith only [low.trans upper]
  have inc : S ⊆ G ∪ A₀ᶜ := fun x hx => by
    by_cases a : x ∈ A₀
    · exact Or.inl ⟨hx,a⟩
    exact Or.inr a
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    ((add_le_add g out).trans_eq (add_halves ε)))

end CutOverlaps.Dictionary.Past.Quotient
