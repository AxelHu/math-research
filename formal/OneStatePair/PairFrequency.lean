import OneStatePair.PairEstimates
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Independent paths and aligned counts on one path
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A]

def both (i : ℤ) := Prod.map (shift (A:=A) i) (shift (A:=A) i)

def mark (p : Law A) (s t : ℕ) (z : Path A × Path A) : ℝ :=
  if p.state z.1 = s ∧ p.state z.2 = t then 1 else 0

def times (p : Law A) (s t : ℕ) (r : ℤ) (L : ℕ) (z : Path A × Path A) : ℝ :=
  (∑ i ∈ Finset.range L, mark p s t (both (i*r) z)) / (L:ℝ)

def tagged (p : Law A) (K : ℕ → ℕ → ℝ) (z : Path A × Path A) :=
  K (p.state z.1) (p.state z.2)

def rowFreq (p : Law A) (s t n L : ℕ) (x : Path A) :=
  times p s t 1 L (x, shift n x)

theorem mark_meas (p : Law A) (s t : ℕ) : Measurable (mark p s t) := by
  exact Measurable.ite ((p.cell_m s).preimage measurable_fst |>.inter
    ((p.cell_m t).preimage measurable_snd)) measurable_const measurable_const

theorem both_meas (i : ℤ) : Measurable (both (A:=A) i) :=
  (measurable_shift _).prodMap (measurable_shift _)

theorem times_meas (p : Law A) (s t : ℕ) (r : ℤ) (L : ℕ) : Measurable (times p s t r L) := by
  unfold times
  exact (Finset.measurable_fun_sum _ (fun i _ => (mark_meas p s t).comp (both_meas _))).div_const _

theorem tagged_meas (p : Law A) (K : ℕ → ℕ → ℝ) : Measurable (tagged p K) :=
  (measurable_of_countable (Function.uncurry K)).comp (p.state_m.prodMap p.state_m)

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

/-!
# A common limit for the two directions of the double shift

On the product law the two Koopman operators are inverse isometries,
so their fixed subspaces agree. Both limits are thus the orthogonal
projection of the simultaneous state indicator onto one subspace.
Ergodicity of the product is not required.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] (p : Law A) (s t : ℕ)

private theorem project_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V W : Submodule ℝ E} [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (eq : V = W) (x : E) : V.starProjection x = W.starProjection x := by
  subst W
  rfl

private theorem common_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U V : E →L[ℝ] E) (u : ‖U‖ ≤ 1) (v : ‖V‖ ≤ 1)
    (uv : ∀ x, U (V x) = x) (vu : ∀ x, V (U x) = x) (x : E) :
    ∃ y : E, U y = y ∧
      Tendsto (fun n => birkhoffAverage ℝ U _root_.id n x) atTop (𝓝 y) ∧
      Tendsto (fun n => birkhoffAverage ℝ V _root_.id n x) atTop (𝓝 y) := by
  have eq : LinearMap.eqLocus V 1 = LinearMap.eqLocus U 1 := by
    ext z
    change V z = z ↔ U z = z
    constructor
    · intro h
      exact (congrArg U h).symm.trans (uv z)
    intro h
    exact (congrArg V h).symm.trans (vu z)
  refine ⟨_,((LinearMap.eqLocus U 1).orthogonalProjection x).property,
    U.tendsto_birkhoffAverage_orthogonalProjection u x,?_⟩
  rw [Submodule.coe_orthogonalProjection_apply,← project_eq eq]
  exact V.tendsto_birkhoffAverage_orthogonalProjection v x

private theorem preserve (r : ℤ) :
    MeasurePreserving (both r) (p.μ.prod p.μ) (p.μ.prod p.μ) := by
  have h : MeasurePreserving (shift r) p.μ p.μ := by
    rcases le_total 0 r with a|a
    · simpa only [Int.toNat_of_nonneg a] using p.moves r.toNat
    simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr a),neg_neg] using p.moves_back (-r).toNat
  exact h.prod h

private abbrev Hilbert := Lp ℝ 2 (p.μ.prod p.μ)

private def move (r : ℤ) : Hilbert p →L[ℝ] Hilbert p :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (preserve p r)).toContinuousLinearMap

private theorem contract (r : ℤ) : ‖move p r‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

private theorem cancel (r : ℤ) (x : Hilbert p) : move p r (move p (-r) x) = x := by
  have e : both (A := A) (-r) ∘ both r = id := by
    simp [both,Prod.map_comp_map,← shift_add]
  have h := Lp.compMeasurePreserving_comp_apply x (preserve p (-r)) (preserve p r)
  simpa only [e,Lp.compMeasurePreserving_id_apply] using h.symm

private theorem mark_L2 : MemLp (mark p s t) 2 (p.μ.prod p.μ) := by
  apply MemLp.of_bound (mark_meas p s t).aestronglyMeasurable 1
  refine ae_of_all _ fun z => ?_
  unfold mark
  split <;> simp

private theorem shifted (r : ℤ) (n : ℕ) {x : Hilbert p}
    (hx : (fun z => x z) =ᵐ[p.μ.prod p.μ] mark p s t) :
    ∀ᵐ z ∂p.μ.prod p.μ, ((move p r)^[n] x) z = mark p s t (both (n*r) z) := by
  have h := (preserve p r).iterate n
  have eq : (both (A := A) r)^[n] = both (n*r) := by
    rw [both,Prod.map_iterate,shift_iterate,both]
  change ∀ᵐ z ∂p.μ.prod p.μ,
    ((Lp.compMeasurePreserving _ (preserve p r))^[n] x) z = _
  rw [Lp.compMeasurePreserving_iterate,← eq]
  exact (Lp.coeFn_compMeasurePreserving x h).trans (h.quasiMeasurePreserving.ae_eq hx)

private theorem sum_along (r : ℤ) (L : ℕ) {x : Hilbert p}
    (hx : (fun z => x z) =ᵐ[p.μ.prod p.μ] mark p s t) :
    ∀ᵐ z ∂p.μ.prod p.μ, (birkhoffSum (move p r) id L x) z =
      ∑ i ∈ Finset.range L, mark p s t (both (i*r) z) := by
  induction L with
  | zero =>
    simp only [birkhoffSum_zero,Finset.range_zero,Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 (p.μ.prod p.μ)
  | succ L ih =>
    rw [birkhoffSum_succ]
    filter_upwards [ih,shifted p s t r L hx,
      Lp.coeFn_add (birkhoffSum (move p r) id L x) ((move p r)^[L] x)] with z prev term add
    rw [Finset.sum_range_succ,← prev,← term]
    exact add

private theorem to_times (r : ℤ) {x y : Hilbert p}
    (hx : (fun z => x z) =ᵐ[p.μ.prod p.μ] mark p s t)
    (h : Tendsto (fun L => birkhoffAverage ℝ (move p r) id L x) atTop (𝓝 y)) :
    TendstoInMeasure (p.μ.prod p.μ) (times p s t r) atTop (fun z => y z) := by
  apply (tendstoInMeasure_of_tendsto_Lp h).congr_left
  intro L
  filter_upwards [sum_along p s t r L hx,
    Lp.coeFn_smul (L:ℝ)⁻¹ (birkhoffSum (move p r) id L x)] with z sum scaled
  exact scaled.trans (by rw [Pi.smul_apply,smul_eq_mul,sum,times,div_eq_inv_mul])

/-- The forward and backward frequencies converge in measure to the same
invariant function on two independent copies of the stationary law. -/
theorem product_mean : ∃ F : Path A × Path A → ℝ, Measurable F ∧
    (∀ᵐ z ∂p.μ.prod p.μ, F (both 1 z) = F z) ∧
    TendstoInMeasure (p.μ.prod p.μ) (times p s t 1) atTop F ∧
    TendstoInMeasure (p.μ.prod p.μ) (times p s t (-1)) atTop F := by
  have m := mark_L2 p s t
  have reverse : ∀ x, move p (-1) (move p 1 x) = x := by
    simpa only [neg_neg] using cancel p (-1)
  obtain ⟨y,fix,fwd,back⟩ := common_limit (move p 1) (move p (-1))
    (contract p 1) (contract p (-1)) (cancel p 1) reverse (m.toLp _)
  refine ⟨fun z => y z,(Lp.stronglyMeasurable y).measurable,?_,
    to_times p s t 1 m.coeFn_toLp fwd,to_times p s t (-1) m.coeFn_toLp back⟩
  have e : (fun z => move p 1 y z) =ᵐ[p.μ.prod p.μ] (fun z => y (both 1 z)) :=
    Lp.coeFn_compMeasurePreserving y (preserve p 1)
  rw [fix] at e
  exact e.symm

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

/-! A common forward and backward limit on two independent trajectories
is read from the two common states. Each argument is factored separately.
All exceptional sets are handled under the original law or its product. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] (p : Law A) (s t : ℕ)

private def advance (i : ℕ) (a : Stream A) : Stream A := fun j => a (j+i)

private theorem advance_meas (i : ℕ) : Measurable (advance (A:=A) i) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- Both directions use the same operation of dropping an initial segment
of the observed half-line. -/
private theorem one_side {F : Path A × Path A → ℝ} {r : ℤ}
    (conv : TendstoInMeasure (p.μ.prod p.μ) (times p s t r) atTop F)
    (side : Path A → Stream A) (read : Stream A → ℕ) (mr : Measurable read)
    (states : ∀ᵐ x ∂p.μ, ∀ i : ℕ, p.state (shift (i*r) x) = read (advance i (side x))) :
    ∃ G : Stream A × Stream A → ℝ, Measurable G ∧
      ∀ᵐ z ∂p.μ.prod p.μ, F z = G (side z.1,side z.2) := by
  obtain ⟨seq,_,lim⟩ := conv.exists_seq_tendsto_ae
  let hit (i : ℕ) (z : Stream A × Stream A) : ℝ :=
    if read (advance i z.1) = s ∧ read (advance i z.2) = t then 1 else 0
  have mh (i : ℕ) : Measurable (hit i) := by
    have m := mr.comp (advance_meas (A:=A) i)
    exact Measurable.ite ((measurableSet_eq_fun (m.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun (m.comp measurable_snd) measurable_const))
      measurable_const measurable_const
  let avg (L : ℕ) (z : Stream A × Stream A) :=
    (∑ i ∈ Finset.range L, hit i z) / (L : ℝ)
  have ma (L : ℕ) : Measurable (avg L) :=
    (Finset.measurable_fun_sum _ (fun i _ => mh i)).div_const _
  refine ⟨fun z => limsup (fun j => avg (seq j) z) atTop,
    Measurable.limsup (fun j => ma (seq j)),?_⟩
  filter_upwards [lim,Measure.quasiMeasurePreserving_fst.ae states,
    Measure.quasiMeasurePreserving_snd.ae states] with z hz hx hy
  have eq (L : ℕ) : avg L (side z.1,side z.2) = times p s t r L z := by
    unfold avg times
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (if read (advance i (side z.1)) = s ∧ read (advance i (side z.2)) = t
      then (1 : ℝ) else 0) =
      (if p.state (shift (i*r) z.1) = s ∧ p.state (shift (i*r) z.2) = t then 1 else 0)
    rw [hx,hy]
  simp only [eq]
  exact hz.limsup_eq.symm

private theorem past_states :
    ∀ᵐ x ∂p.μ, ∀ i : ℕ, p.state (shift (i * (-1 : ℤ)) x) = p.left (advance i (past x)) := by
  refine ae_of_all _ fun x i => congrArg p.left ?_
  funext j
  change x (-(j : ℤ)-1 + i * (-1 : ℤ)) = x (-((j+i : ℕ) : ℤ)-1)
  congr 1
  omega

private theorem future_states :
    ∀ᵐ x ∂p.μ, ∀ i : ℕ, p.state (shift (i * (1 : ℤ)) x) = p.right (advance i (future x)) := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(p.moves i).quasiMeasurePreserving.ae p.agree] with x hx
  rw [mul_one,hx]
  apply congrArg p.right
  funext j
  simp only [advance,future_at,shift,Nat.cast_add]

private theorem sections (F : Path A × Path A → ℝ) {G H : Stream A × Stream A → ℝ}
    (mg : Measurable G) (mh : Measurable H)
    (left : ∀ᵐ z ∂p.μ.prod p.μ, F z = G (past z.1,past z.2))
    (right : ∀ᵐ z ∂p.μ.prod p.μ, F z = H (future z.1,future z.2)) :
    ∀ᵐ x ∂p.μ, ∃ g : ℕ → ℝ, ∀ᵐ y ∂p.μ, F (x,y) = g (p.state y) := by
  filter_upwards [Measure.ae_ae_of_ae_prod left,Measure.ae_ae_of_ae_prod right] with x hx hy
  have l : Measurable (fun z => G (past x,z)) := mg.comp measurable_prodMk_left
  have r : Measurable (fun z => H (future x,z)) := mh.comp measurable_prodMk_left
  have both : ∀ᵐ y ∂p.μ, G (past x,past y) = H (future x,future y) := by
    filter_upwards [hx,hy] with y e f
    exact e.symm.trans f
  obtain ⟨g,hg⟩ := p.factor l r both
  refine ⟨g,?_⟩
  filter_upwards [hx,hg] with y e f
  exact e.trans f

/-- Pick one representative section for a positive-mass state. First compare
two independent draws from that state against the same second argument.
Fubini then permits one draw to be fixed for almost every second argument. -/
private theorem state_row (F : Path A × Path A → ℝ) (mf : Measurable F)
    (rows : ∀ᵐ x ∂p.μ, ∃ g : ℕ → ℝ, ∀ᵐ y ∂p.μ, F (x,y) = g (p.state y))
    (cols : ∀ᵐ y ∂p.μ, ∃ g : ℕ → ℝ, ∀ᵐ x ∂p.μ, F (x,y) = g (p.state x))
    (a : ℕ) (ha : a ∈ p.active) :
    ∃ g : ℕ → ℝ, ∀ᵐ x ∂p.μ, p.state x = a → ∀ᵐ y ∂p.μ, F (x,y) = g (p.state y) := by
  let ν := p.atState a
  haveI : IsProbabilityMeasure ν := p.at_prob ha
  have paired : ∀ᵐ y ∂p.μ, ∀ᵐ z ∂ν.prod ν, F (z.1,y) = F (z.2,y) := by
    filter_upwards [cols] with y hy
    obtain ⟨g,hg⟩ := hy
    have fixed : ∀ᵐ x ∂ν, F (x,y) = g a := by
      apply (p.at_iff a).mpr
      filter_upwards [hg] with x hx e
      exact hx.trans (congrArg g e)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae fixed,
      Measure.quasiMeasurePreserving_snd.ae fixed] with z hz hw
    exact hz.trans hw.symm
  have m : MeasurableSet {v : Path A × (Path A × Path A) |
      F (v.2.1,v.1) = F (v.2.2,v.1)} :=
    measurableSet_eq_fun (mf.comp (measurable_snd.fst.prodMk measurable_fst))
      (mf.comp (measurable_snd.snd.prodMk measurable_fst))
  have same : ∀ᵐ z ∂ν.prod ν, ∀ᵐ y ∂p.μ, F (z.1,y) = F (z.2,y) :=
    (Measure.ae_ae_comm (p := fun y (z : Path A × Path A) => F (z.1,y) = F (z.2,y)) m).mp paired
  have ac : ν ≪ p.μ := ProbabilityTheory.cond_absolutelyContinuous
  obtain ⟨x,hx,g,hg⟩ := ((Measure.ae_ae_of_ae_prod same).and (ac.ae_le rows)).exists
  refine ⟨g,(p.at_iff a).mp ?_⟩
  filter_upwards [hx] with w hw
  filter_upwards [hw,hg] with y h e
  exact h.symm.trans e

theorem factor_mean (F : Path A × Path A → ℝ) (mf : Measurable F)
    (fwd : TendstoInMeasure (p.μ.prod p.μ) (times p s t 1) atTop F)
    (back : TendstoInMeasure (p.μ.prod p.μ) (times p s t (-1)) atTop F) :
    ∃ K : ℕ → ℕ → ℝ, F =ᵐ[p.μ.prod p.μ] tagged p K := by
  obtain ⟨G,mg,left⟩ := one_side p s t back past p.left p.left_m (past_states p)
  obtain ⟨H,mh,right⟩ := one_side p s t fwd future p.right p.right_m (future_states p)
  have rows := sections p F mg mh left right
  have cols := sections p (F ∘ Prod.swap) (mg.comp measurable_swap) (mh.comp measurable_swap)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae left)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae right)
  have get (a : ℕ) : ∃ g : ℕ → ℝ, ∀ᵐ x ∂p.μ, p.state x = a →
      ∀ᵐ y ∂p.μ, F (x,y) = g (p.state y) := by
    by_cases ha : a ∈ p.active
    · exact state_row p F mf rows cols a ha
    refine ⟨fun _ => 0,?_⟩
    filter_upwards [p.active_ae] with x hx e
    exact (ha (e ▸ hx)).elim
  choose K hK using get
  refine ⟨K,(Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mf (tagged_meas p K))).mpr ?_⟩
  filter_upwards [ae_all_iff.mpr hK] with x hx
  exact hx (p.state x) rfl

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

/-!
# Moving an independent-pair estimate to the original process

Cut at time L. The first state readings use only the past of the cut,
and the second ones use its future because their starting time is at
least L. The right-hand version of a state is used before splicing.
Agreement of the versions is invoked only on genuine trajectories.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A] (p : Law A) (s t : ℕ)

/-- A single truncation at zero works at every translated cut. -/
private theorem cut_control :
    Uniformly (fun L : ℕ => joint p.μ L) (fun _ => p.μ) := by
  intro η pos
  obtain ⟨D, lower, bound⟩ := truncate p.ac pos
  refine ⟨D, lower, fun L => ?_⟩
  have h := bound.map (measurable_shift (-(L:ℤ)))
  rwa [p.joint_back, (p.moves_back L).map_eq] at h

private theorem right_reads :
    ∀ᵐ y ∂p.μ, ∀ i : ℕ, p.right (future (shift i y)) = p.state (shift i y) := by
  refine ae_all_iff.mpr fun i => ?_
  exact ((p.moves i).quasiMeasurePreserving.ae p.agree).mono fun _ h => h.symm

/-- Use a past reading on the left, and a future reading on the right. -/
private def sample (n i : ℕ) (x : Path A) : ℕ × ℕ :=
  (p.state (shift i x), p.right (future (shift i (shift n x))))

private theorem sample_m (n i : ℕ) : Measurable (sample p n i) :=
  (p.state_m.comp (measurable_shift _)).prodMk
    (p.right_m.comp (future_m.comp ((measurable_shift _).comp (measurable_shift _))))

private theorem sample_splice {n L i : ℕ} (gap : L ≤ n) (early : i ≤ L)
    (x y : Path A) : sample p n i (splice L (x,y)) =
      (p.state (shift i x), p.right (future (shift i (shift n y)))) := by
  have left : past (shift i (splice L (x,y))) = past (shift i x) := by
    funext j
    change splice L (x,y) (-(j:ℤ)-1+i) = x (-(j:ℤ)-1+i)
    exact if_pos (by omega)
  have right : future (shift i (shift n (splice L (x,y)))) =
      future (shift i (shift n y)) := by
    funext j
    rw [future_at, future_at]
    change splice L (x,y) ((j:ℤ)+i+n) = y ((j:ℤ)+i+n)
    exact if_neg (by omega)
  rw [sample, Law.state, left, right]
  rfl

variable (K : ℕ → ℕ → ℝ)

private def discrepancy (n L : ℕ) (x : Path A) : ℝ :=
  |(∑ i ∈ Finset.range L, if sample p n i x = (s,t) then (1:ℝ) else 0) / L -
    Function.uncurry K (sample p n 0 x)|

private theorem discrepancy_m (n L : ℕ) : Measurable (discrepancy p s t K n L) := by
  have one (i : ℕ) : Measurable (fun x => if sample p n i x = (s,t) then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun (sample_m p n i) measurable_const)
      measurable_const measurable_const
  apply continuous_abs.measurable.comp
  exact ((Finset.measurable_fun_sum (Finset.range L) (fun i _ => one i)).div_const (L:ℝ)).sub
    ((measurable_of_countable (Function.uncurry K)).comp (sample_m p n 0))

private theorem discrepancy_eq {n L : ℕ} (x y z : Path A)
    (h : ∀ i : ℕ, i ≤ L → sample p n i z = (p.state (shift i x), p.state (shift i y))) :
    discrepancy p s t K n L z =
      |times p s t 1 L (x,y) - tagged p K (x,y)| := by
  have start := h 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, shift_zero, id_eq] at start
  unfold discrepancy times
  rw [start]
  congr 3
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi).le]
  simp only [mark, both, mul_one, Prod.map_fst, Prod.map_snd, Prod.mk.injEq]

private theorem comparison {n L : ℕ} (gap : L ≤ n) (ε : ℝ) :
    (joint p.μ L).real {x | ε ≤ discrepancy p s t K n L x} =
      (p.μ.prod p.μ).real {z | ε ≤ dist (times p s t 1 L z) (tagged p K z)} := by
  let B := {z | ε ≤ dist (times p s t 1 L z) (tagged p K z)}
  have m : MeasurableSet B :=
    measurableSet_le measurable_const ((times_meas p s t 1 L).dist (tagged_meas p K))
  let f := Prod.map (id : Path A → Path A) (shift (A:=A) n)
  have mf : Measurable f := measurable_id.prodMap (measurable_shift _)
  have eq : (p.μ.prod p.μ).map f = p.μ.prod p.μ := by
    rw [show f = Prod.map id (shift n) from rfl,
      ← Measure.map_prod_map p.μ p.μ measurable_id (measurable_shift _),
      Measure.map_id, (p.moves n).map_eq]
  have right : ∀ᵐ z ∂p.μ.prod p.μ, ∀ i : ℕ,
      p.right (future (shift i (shift n z.2))) = p.state (shift i (shift n z.2)) :=
    (measurePreserving_snd (μ := p.μ) (ν := p.μ)).quasiMeasurePreserving.ae
      ((p.moves n).quasiMeasurePreserving.ae (right_reads p))
  calc
    _ = (p.μ.prod p.μ).real (f ⁻¹' B) := by
      rw [joint, measureReal_def, Measure.map_apply (measurable_splice _)
        (measurableSet_le measurable_const (discrepancy_m p s t K n L)), ← measureReal_def]
      apply measureReal_congr
      filter_upwards [right] with z hz
      change (ε ≤ discrepancy p s t K n L (splice L z)) =
        (ε ≤ dist (times p s t 1 L (z.1, shift n z.2)) (tagged p K (z.1, shift n z.2)))
      rw [Real.dist_eq, discrepancy_eq p s t K z.1 (shift n z.2) _ (fun i hi => by
        rw [sample_splice p gap hi z.1 z.2, hz i])]
    _ = _ := by
      rw [measureReal_def, ← Measure.map_apply mf m, eq]
      rfl

/-- The deviation bound holds for all displacements at least the
averaging length, without a rate or a mixing hypothesis. -/
theorem transfer_mean
    (fwd : TendstoInMeasure (p.μ.prod p.μ) (times p s t 1) atTop (tagged p K)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ n : ℕ, L ≤ n →
      p.μ.real {x | ε ≤ |rowFreq p s t n L x - tagged p K (x, shift n x)|} < ε := by
  intro ε pos
  obtain ⟨δ, positive, bound⟩ := (cut_control p).small pos
  have lim := tendstoInMeasure_iff_measureReal_dist.mp fwd ε pos
  filter_upwards [lim.eventually (gt_mem_nhds positive)] with L small
  intro n gap
  have eq : p.μ.real {x | ε ≤ |rowFreq p s t n L x - tagged p K (x, shift n x)|} =
      p.μ.real {x | ε ≤ discrepancy p s t K n L x} := by
    apply measureReal_congr
    filter_upwards [(p.moves n).quasiMeasurePreserving.ae (right_reads p)] with x hx
    change (ε ≤ |times p s t 1 L (x, shift n x) - tagged p K (x, shift n x)|) =
      (ε ≤ discrepancy p s t K n L x)
    rw [discrepancy_eq p s t K x (shift n x) _ (fun i _ => by rw [sample, hx i])]
  rw [eq]
  apply bound L _ (measurableSet_le measurable_const (discrepancy_m p s t K n L))
  rw [comparison p s t K gap]
  exact small.le

end CutOverlaps.History.Junction.Witness.Windows.Rows
end

/-! A simultaneous shift preserves the separation of the two endpoints.
The resulting empirical frequency is a stationary time average. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Rows

variable {A : Type*} [MeasurableSpace A]

private theorem freq_avg (p : Law A) (s t n L : ℕ) :
    rowFreq p s t n L = Average.avg (shift 1)
      ((edge p s t n).indicator (fun _ => (1:ℝ))) L := by
  funext x
  rw [rowFreq, times, Average.avg, Drift.path_total]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : shift i (shift n x) = shift n (shift i x) := by
    funext j
    simp only [shift, add_assoc, add_comm (i:ℤ) (n:ℤ)]
  simp only [mark, both, mul_one, Prod.map_fst, Prod.map_snd, edge,
    Set.indicator_apply, mem_setOf_eq, eq]

private theorem freq_bounds (p : Law A) (s t n : ℕ) {L : ℕ} (hl : 0 < L)
    (x : Path A) : 0 ≤ rowFreq p s t n L x ∧ rowFreq p s t n L x ≤ 1 := by
  have b (z) : 0 ≤ mark p s t z ∧ mark p s t z ≤ 1 := by
    unfold mark
    split <;> simp
  rw [rowFreq, times]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (b _).1) (Nat.cast_nonneg _), ?_⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr hl)).mpr
  calc
    _ ≤ ∑ _i ∈ Finset.range L, (1:ℝ) := Finset.sum_le_sum fun _ _ => (b _).2
    _ = _ := by simp

/-- Concentration near any real number controls both the true edge
probability and the mean deviation from that probability. -/
theorem freq_price (p : Law A) (s t n : ℕ) {L : ℕ} (hl : 0 < L) {c ε : ℝ}
    (pos : 0 < ε) (small : ε < 1)
    (bound : p.μ.real {x | ε ≤ |rowFreq p s t n L x - c|} < ε) :
    |p.μ.real (edge p s t n) - c| ≤ 3 * ε ∧
      (∫ x, |rowFreq p s t n L x - p.μ.real (edge p s t n)| ∂p.μ) ≤ 6 * ε := by
  let F := rowFreq p s t n L
  let B := {x | ε ≤ |F x - c|}
  have mf : Measurable F :=
    (times_meas p s t 1 L).comp (measurable_id.prodMk (measurable_shift n))
  have mb : MeasurableSet B := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (mf.sub measurable_const))
  have event := edge_m p s t n
  have i := (integrable_const (μ := p.μ) (1:ℝ)).indicator event
  have fi : Integrable F p.μ := by
    rw [show F = _ from freq_avg p s t n L]
    exact Average.int_avg p.erg.toMeasurePreserving i L
  have mean_eq : (∫ x, F x ∂p.μ) = p.μ.real (edge p s t n) := by
    rw [show F = _ from freq_avg p s t n L,
      Average.average_integral p.erg.toMeasurePreserving (measurable_const.indicator event) i L hl,
      integral_indicator event, setIntegral_const, smul_eq_mul, mul_one]
  have good : ∃ y, |F y - c| < ε := by
    by_contra! h
    have all : B = univ := Set.eq_univ_of_forall h
    change p.μ.real B < ε at bound
    rw [all, probReal_univ] at bound
    exact small.not_ge bound.le
  obtain ⟨y, hy⟩ := good
  have dev : Integrable (fun x => |F x - c|) p.μ := (fi.sub (integrable_const _)).abs
  have estimate : (∫ x, |F x - c| ∂p.μ) ≤ 3 * ε := by
    have cost := (integrable_const (μ := p.μ) ε).add
      ((integrable_const (μ := p.μ) (1:ℝ)).indicator mb)
    refine (integral_mono dev cost ?_).trans ?_
    · intro x
      change |F x - c| ≤ ε + B.indicator (fun _ => (1:ℝ)) x
      by_cases h : x ∈ B
      · rw [indicator_of_mem h, add_comm]
        have bx := freq_bounds p s t n hl x
        have by' := freq_bounds p s t n hl y
        have d : |F x - F y| ≤ 1 := by
          unfold F
          exact abs_sub_le_iff.mpr
            ⟨(sub_le_self _ by'.1).trans bx.2, (sub_le_self _ bx.1).trans by'.2⟩
        exact (abs_sub_le _ (F y) _).trans (add_le_add d hy.le)
      rw [indicator_of_notMem h, add_zero]
      exact (lt_of_not_ge h).le
    rw [integral_add' (integrable_const _) ((integrable_const _).indicator mb),
      integral_const, probReal_univ, one_smul, integral_indicator mb, setIntegral_const,
      smul_eq_mul, mul_one]
    change p.μ.real B < ε at bound
    linarith only [bound, pos]
  have first : |p.μ.real (edge p s t n) - c| ≤ 3 * ε := by
    have h : (∫ x, F x - c ∂p.μ) = p.μ.real (edge p s t n) - c := by
      rw [integral_sub fi (integrable_const _), mean_eq, integral_const, probReal_univ, one_smul]
    rw [← h]
    exact abs_integral_le_integral_abs.trans estimate
  refine ⟨first, ?_⟩
  have center := integrable_const (μ := p.μ) |c - p.μ.real (edge p s t n)|
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (dev.add center) (Eventually.of_forall fun x => abs_sub_le (F x) c _)).trans ?_
  rw [integral_add' dev center, integral_const, probReal_univ, one_smul, abs_sub_comm c]
  linarith only [first, estimate]

/-- Repeating each diagonal window L times recovers the single-lag average. -/
theorem freq_eq (p : Law A) (s t n : ℕ) {L : ℕ} (hl : 0 < L) (x : Path A) :
    count (fun u : ℕ × ℕ => window p s t n L (u.1,u.1)) L x =
      rowFreq p s t (n+L) L x := by
  rw [count, pairs, Finset.sum_product, rowFreq, times]
  have e (i : ℕ) :
      (window p s t n L (i,i)).indicator (fun _ => (1:ℝ)) x =
        mark p s t (both (i*1) (x, shift (n+L : ℕ) x)) := by
    have step : shift ((L+n+i : ℕ) : ℤ) x = shift i (shift (n+L : ℕ) x) := by
      rw [Nat.add_comm L n, Nat.cast_add, shift_add]
      rfl
    simp only [window, Set.indicator_apply, mem_setOf_eq, step, mark, both, mul_one,
      Prod.map_fst, Prod.map_snd]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, e,
    ← Finset.mul_sum, sq]
  exact mul_div_mul_left _ _ (Nat.cast_pos.mpr hl).ne'

end CutOverlaps.History.Junction.Witness.Windows.Rows
end
