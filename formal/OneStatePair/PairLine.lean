import OneStatePair.PairLaw

/-!
# A quotient of dimension at most one

At the full family of directions every allowed word with the prescribed
endpoints gives the same report. In codimension one this leaves two
possible values for the finite search, even before passage to the limit.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s t : ℕ}

/-- The full direction of the conditional affine hull at each active state. -/
def entire (p : Law A) (S : Similarities A E) : Candidate p S :=
  Similarities.intersection (S:=S) (V:=⊤) p fun a =>
    (Submodule.orderIsoMapComap (S.f a).linear).map_top

theorem entire_active (hs : s ∈ p.active) :
    (entire p S).val s = (p.room S.Y s).direction := by
  rw [entire,Similarities.intersection_active _ hs,top_inf_eq]

theorem le_entire (V : Candidate p S) : V ≤ entire p S := by
  intro i
  by_cases hi : i ∈ p.active
  · rw [entire_active hi]
    exact V.property.inside i hi
  rw [V.property.outside i hi]
  exact bot_le

theorem row_entire (p : Law A) (S : Similarities A E) (s t m : ℕ) :
    row (S.scheme (entire p S)) s t m = 0 := by
  by_cases null : p.μ (edge p s t m) = 0
  · simp only [row,weighted,measureReal_def,null,ENNReal.toReal_zero,zero_mul]
  let d := S.scheme (entire p S)
  let X := d.representative m
  let ν := ProbabilityTheory.cond p.μ (edge p s t m)
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure null
  have ac : ν ≪ p.μ := ProbabilityTheory.cond_absolutelyContinuous
  have inside : ∀ᵐ x ∂ν, x ∈ edge p s t m :=
    ProbabilityTheory.ae_cond_of_forall_mem (edge_m p s t m) (fun _ h => h)
  have unit : ∀ᵐ x ∂ν, Report.mass ν X (X x) = 1 := by
    filter_upwards [inside,ac.ae_le (p.segment m)] with x hx rx
    rw [Report.mass,←probReal_univ (μ:=ν)]
    apply measureReal_congr
    filter_upwards [inside,ac.ae_le (p.segment m)] with y hy ry
    apply propext
    refine iff_of_true ?_ (mem_univ y)
    have eq : ends p m y = ends p m x :=
      Prod.ext (hy.1.trans hx.1.symm) (hy.2.trans hx.2.symm)
    change d.representative m y = d.representative m x
    rw [d.representative_eq m eq]
    rw [hx.1.trans hy.1.symm,hx.2.trans hy.2.symm] at rx
    apply d.same_iff.mpr
    intro z hz
    change _ ∈ (entire p S).val _
    rw [entire_active (p.route_left ry)]
    exact AffineSubspace.vsub_mem_direction ((d.image ry).mpr hz) ((d.image rx).mpr hz)
  have zero : Report.H ν X = 0 := by
    unfold Report.H
    apply integral_eq_zero_of_ae
    filter_upwards [unit] with x hx
    simp [Report.info,hx,CutOverlaps.bits]
  exact (congrArg (p.μ.real (edge p s t m) * ·) zero).trans (mul_zero _)

theorem entire_price (T : Candidate p S) (s t n L : ℕ) (b : ℝ) :
    priced s t T (entire p S) n L b = (height s (entire p S) : ℝ) - height s T := by
  simp [priced,mean,row_entire]

omit [Fintype A] [MeasurableSingletonClass A] [BorelSpace E] in
theorem rank_bound (V : Candidate p S) (s : ℕ) : height s V ≤ finrank ℝ E :=
  Submodule.finrank_le _

theorem alternatives (hs : s ∈ p.active)
    (short : height s (entire p S) ≤ height s T + 1)
    (tv : T ≤ V) : V = T ∨ V = entire p S := by
  rcases tv.eq_or_lt with eq|a
  · exact Or.inl eq.symm
  rcases (le_entire V).eq_or_lt with eq|b
  · exact Or.inr eq
  have ha := height_strict hs a
  have hb := height_strict hs b
  omega

variable [Nonempty A]

/-- No search is needed when the quotient starts with at most one
direction left. This includes the case of a singleton affine hull. -/
theorem short_first (hs : s ∈ p.active)
    (short : height s (entire p S) ≤ height s T + 1)
    (t n L : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    firstPrice s t T n L b = min 1 (priced s t T T n L b) := by
  obtain ⟨X,x,eq,low⟩ := scan_priced hs t T n L hb
  have a := low (entire p S) (le_entire T)
  rw [entire_price] at a
  have br : (height s (entire p S) : ℝ) ≤ height s T + 1 := by exact_mod_cast short
  rw [←eq]
  refine le_antisymm (le_min (by linarith) (low T le_rfl)) ?_
  rcases (menu_selected x).eq_or_lt with e|h
  · rw [←e]
    exact min_le_right _ _
  have lower : (height s T : ℝ) + 1 ≤ height s X := by exact_mod_cast height_strict hs h
  have e := (alternatives hs short h.le).resolve_left h.ne'
  rw [e] at lower ⊢
  rw [entire_price]
  exact (min_le_left _ _).trans (by linarith)

theorem short_second (hs : s ∈ p.active)
    (short : height s (entire p S) ≤ height s T + 1)
    (two : T ≠ entire p S) (t n L : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    secondPrice s t T n L b = max 1 (priced s t T T n L b) := by
  have a := height_strict hs (lt_of_le_of_ne (le_entire T) two)
  have h : height s (entire p S) = height s T + 1 := by omega
  have eq : priced s t T (entire p S) n L b = 1 := by
    rw [entire_price,h,Nat.cast_add,Nat.cast_one,add_comm,add_sub_cancel_right]
  have yes : (Ici T).Nontrivial := ⟨_,le_refl T,_,le_entire T,two⟩
  obtain ⟨V,v,W,w,ne,val⟩ := (scan_priced_second hs yes t n L hb).2.1
  rw [←val]
  dsimp only
  rcases alternatives hs short v with a|a <;> rcases alternatives hs short w with b|b
  · exact (ne (a.trans b.symm)).elim
  · rw [a,b,eq,max_comm]
  · rw [a,b,eq]
  · exact (ne (a.trans b.symm)).elim

omit [Nonempty A] in
theorem line_bound {G : Similarities A ℝ} (T : Candidate p G) (s : ℕ) :
    height s (entire p G) ≤ height s T + 1 := by
  have h := rank_bound (entire p G) s
  rw [finrank_self] at h
  omega

theorem short_single (hs : s ∈ p.active)
    (short : height s (entire p S) ≤ height s T + 1)
    (t : ℕ) {m : ℕ} (hm : 0 < m) :
    (Rows.single p s t).first s t T m =
      min 1 (Rows.read (S.scheme T) s t m * factor p S) := by
  rw [Schedule.first,short_first hs short _ _ _ ((Rows.single p s t).nonneg m)]
  change min 1 ((Rows.single p s t).price s t T T m) = _
  rw [Rows.one_price s t T T hm,sub_self,zero_add]

/-- The same formula holds for the limiting dimension. -/
theorem short_value (hs : s ∈ p.active)
    (short : height s (entire p S) ≤ height s T + 1)
    {D : ℝ} (least : IsLeast (S.scores T s) D) :
    D = min 1 ((S.scheme T).rate * factor p S) := by
  haveI := Rows.often hs hs
  apply tendsto_nhds_unique (Schedule.first_limit (Rows.consistent hs hs T) hs least)
  apply (tendsto_const_nhds.min ((Rows.entropy (S.scheme T) hs hs).mul_const (factor p S))).congr'
  filter_upwards [(Rows.large p s s).eventually (eventually_gt_atTop (0:ℕ))] with m hm
  exact (short_single hs short s hm).symm

end CutOverlaps.History.Junction.Witness.Windows
end
