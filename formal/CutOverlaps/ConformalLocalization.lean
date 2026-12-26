import CutOverlaps.ConformalRatioChannel
import CutOverlaps.ConformalWeighted
import MobiusOverlaps.Avoidance

/-! The largest discrepancy has a fixed-length cylinder of comparable values. No differentiability of the attractor is used. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} [FiniteDimensional ℝ E]
variable [Finite A] [Nonempty A] {q : Core Ω f} (ho : o ∈ Ω)
open SectionForm

def heightDiff (K : Set E) (F G : Lift E) := sSup ((fun x => ‖delta F G x‖) '' K)

structure Samples (q : Core Ω f) (o : E) where
  L : ℝ
  large : 0 < L
  lip : regular (range (point f o)) q.U L
  C : ℝ
  one : 1 ≤ C
  fee : ∀ i, SectionForm.cost (range (point f o)) q.U (f i) C
  a : ℕ
  length : 0 < a
  tight : L * q.error a ≤ 1/2

include q ho in
theorem sampling [Nontrivial E] : Nonempty (Samples q o) := by
  let K := range (point f o)
  have sub : K ⊆ q.I := by rintro _ ⟨w,rfl⟩; exact q.member ho w
  have comp := q.compact_range ho
  obtain ⟨L,l,lip⟩ := relative q.c sub comp
  choose c ge fee using fun i => one_letter q.c sub comp (range_nonempty _)
    (f i) (q.inside_U i) (q.range_forward ho i)
  obtain ⟨C,le⟩ := (Set.finite_range c).bddAbove
  have lim := q.small.const_mul L
  rw [mul_zero] at lim
  obtain ⟨a,large,bound⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  obtain ⟨i⟩ := ‹Nonempty A›
  refine ⟨⟨L,l,lip,C,(ge i).trans (le (mem_range_self _)),?_,a,large,bound⟩⟩
  intro i F G hF hG r bd x hx
  exact (fee i F G hF hG r bd x hx).trans (mul_le_mul_of_nonneg_right (le (mem_range_self i))
    (dist_nonneg.trans (bd x hx)))

variable {F G : Lift E} (a : F.forward q.U) (b : G.forward q.U)

include ho a b in
theorem peaks : ∃ z, heightDiff (range (point f o)) F G = ‖delta F G (point f o z)‖ ∧
    bounded (range (point f o)) F G (heightDiff (range (point f o)) F G) := by
  have cont : ContinuousOn (fun x => ‖delta F G x‖) (range (point f o)) := by
    rintro _ ⟨w,rfl⟩
    have inside := q.c.sub (q.member ho w)
    exact ((F.eval_cont a inside).sub (G.eval_cont b inside)).norm.continuousWithinAt
  obtain ⟨_,⟨z,rfl⟩,h⟩ := (q.compact_range ho).exists_isMaxOn (range_nonempty _) cont
  have e : heightDiff (range (point f o)) F G = ‖delta F G (point f o z)‖ :=
    IsGreatest.csSup_eq ⟨mem_image_of_mem _ (mem_range_self z),by
      rintro _ ⟨y,hy,rfl⟩; exact h hy⟩
  refine ⟨z,e,fun y hy => ?_⟩
  rw [e,dist_eq_norm]
  exact h hy

include ho a b in
theorem reaches (s : Samples q o) : ∃ w : Path A, ∀ z,
    block 0 s.a z = block 0 s.a w →
    heightDiff (range (point f o)) F G ≤ 2 * ‖delta F G (point f o z)‖ := by
  obtain ⟨w,e,bd⟩ := peaks ho a b
  refine ⟨w,fun z same => ?_⟩
  let r := heightDiff (range (point f o)) F G
  have nn : 0 ≤ r := (norm_nonneg _).trans_eq e.symm
  have t := (norm_sub_norm_le (delta F G (point f o w)) (delta F G (point f o z))).trans
    ((dist_eq_norm _ _).ge.trans (s.lip _ _ a b _ bd _ (mem_range_self _) _ (mem_range_self _)))
  have u := t.trans (mul_le_mul_of_nonneg_left (q.prefix_close ho same.symm)
    (mul_nonneg s.large.le nn))
  rw [←e] at u
  unfold r at nn
  linarith only [u,mul_le_mul_of_nonneg_right s.tight nn]

end Core
end CutOverlaps.Lorentz
end

/-! All prefixes of one fixed length form a norming family, independent of the length and separation of the candidate products. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} [FiniteDimensional ℝ E]
variable [Finite A] [Nonempty A] {q : Core Ω f} (ho : o ∈ Ω)
open SectionForm
variable (s : Samples q o)
local notation "K₀" => range (point f o)

include ho s in
theorem Samples.norming :
    normsProducts f o (extend (A := A) (b := s.a)) 2 := by
  intro n x y r _ limit z hz
  have act (w : Path A) : (multiply f n w).forward q.U := by
    rw [←product_path]; exact product_forward f q.inside_U _
  obtain ⟨w,h⟩ := reaches ho (act x) (act y) s
  obtain ⟨_,_,bd⟩ := peaks ho (act x) (act y)
  have d := h (extend (block 0 s.a w)) (read_extend _)
  exact (bd z hz).trans (d.trans (mul_le_mul_of_nonneg_left
    ((dist_eq_norm _ _).ge.trans (limit _)) (by norm_num)))

variable {F G : Lift E} (a : F.forward q.U) (b : G.forward q.U)

include ho in
theorem height_nonneg (a : F.forward q.U) (b : G.forward q.U) :
    0 ≤ heightDiff K₀ F G := by
  obtain ⟨z,e,_⟩ := peaks ho a b
  exact (norm_nonneg _).trans_eq e.symm

include ho s a b in
theorem Samples.decrease (w : List A) :
    heightDiff K₀ F G ≤ s.C^w.length * heightDiff K₀ (F * product f w) (G * product f w) := by
  induction w generalizing F G with
  | nil => simp only [product,List.length_nil,pow_zero,one_mul,mul_one,le_refl]
  | cons i w ih =>
    have hf := F.forward_mul a (q.inside_U i)
    have hg := G.forward_mul b (q.inside_U i)
    obtain ⟨_,_,top⟩ := peaks ho hf hg
    obtain ⟨z,hz,_⟩ := peaks ho a b
    have t := s.fee i _ _ a b _ top _ (mem_range_self z)
    rw [dist_eq_norm] at t
    rw [hz,product,List.length_cons,pow_succ',mul_assoc,←mul_assoc F,←mul_assoc G]
    exact t.trans (mul_le_mul_of_nonneg_left (ih hf hg) (zero_le_one.trans s.one))

end Core
end CutOverlaps.Lorentz
end

/-! On a successful cylinder any tail serves as a norming point for the restricted discrepancy. The target depends only on the prefix. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} [FiniteDimensional ℝ E]
variable [Finite A] [Nonempty A] {q : Core Ω f} (ho : o ∈ Ω)
open SectionForm
variable (s : Samples q o)
local notation "K₀" => range (point f o)

def uniformOn (K : Set E) (F G : Lift E) : Prop :=
  ∀ x ∈ K, heightDiff K F G ≤ 2 * ‖delta F G x‖

variable {F G : Lift E} (a : F.forward q.U) (b : G.forward q.U)

omit [Finite A] [Nonempty A] [FiniteDimensional ℝ E] in
theorem admissible (q : Core Ω f) (n : ℕ) (x : Path A) :
    (multiply f n x).forward q.U := by
  rw [←product_path]
  exact product_forward f q.inside_U _

omit [Finite A] [Nonempty A] in
include ho q in
theorem transform (F G : Lift E) (n : ℕ) (x z : Path A)
    (agree : block 0 n z = block 0 n x) :
    delta F G (point f o z) =
      delta (F * multiply f n x) (G * multiply f n x) (point f o (shift n z)) := by
  have hz := q.c.sub (q.member ho (shift n z))
  rw [delta,delta,Lift.eval_mul _ _ (q.admissible n x) hz,Lift.eval_mul _ _ (q.admissible n x) hz,
    ← multiply_depends f n agree,q.prefix_point ho]

include ho s a b in
theorem Samples.target (j : ℕ) (w : Word A j) :
    ∃ u : Word A s.a, ∀ n ≥ j+s.a, ∀ x : Path A, block 0 j x = w → block j s.a x = u →
      uniformOn K₀ (F*multiply f n x) (G*multiply f n x) := by
  let U := multiply f j (extend w)
  have hf := F.forward_mul a (q.admissible j (extend w))
  have hg := G.forward_mul b (q.admissible j (extend w))
  obtain ⟨t,hit⟩ := reaches ho hf hg s
  obtain ⟨_,_,cap⟩ := peaks ho hf hg
  refine ⟨block 0 s.a t,fun n le x first last => ?_⟩
  have agree (v : Path A) : block 0 j (insertTail n x v) = block 0 j (extend w) :=
    (shorter_prefix ((Nat.le_add_right j _).trans le) (insert_block n x v)).trans
      (first.trans (read_extend w).symm)
  have next (v : Path A) : block 0 s.a (shift j (insertTail n x v)) = block 0 s.a t := by
    rw [←last,←inside_prefix le (insert_block n x v)]
    funext i
    simp only [block,shift,Nat.cast_zero,zero_add]
    rw [add_comm]
  have eq (v : Path A) :
      delta (F*multiply f n x) (G*multiply f n x) (point f o v) =
        delta (F*U) (G*U) (point f o (shift j (insertTail n x v))) := by
    rw [←q.transform ho F G j (extend w) _ (agree v),q.insert_point ho,delta,delta,
      Lift.eval_mul _ _ (q.admissible n x) (q.c.sub (q.member ho v)),
      Lift.eval_mul _ _ (q.admissible n x) (q.c.sub (q.member ho v))]
  obtain ⟨z,e,_⟩ := peaks ho (F.forward_mul a (q.admissible n x))
    (G.forward_mul b (q.admissible n x))
  rintro _ ⟨y,rfl⟩
  rw [e,eq,eq]
  exact (cap.norm (mem_range_self _)).trans (hit _ (next y))

end Core
end CutOverlaps.Lorentz
end

/-! A single cutoff on the spelling, with an exponentially small exceptional event for each pair. The pair need not be fixed in advance of the choice of cutoff. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} [FiniteDimensional ℝ E]
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {q : Core Ω f} (ho : o ∈ Ω)
open SectionForm
variable (s : Samples q o)
local notation "K₀" => range (point f o)
open Pulse
variable (p : Process A)

def screened (s : Samples q o) (p : Process A) (h : ℕ) (D : Set (Word A h)) (t : ℝ) : Prop :=
  s.a ≤ h ∧
    (p.law.map (block 0 h)).real Dᶜ ≤ 1/4 ∧
    ∀ F G : Lift E, F.forward q.U → G.forward q.U →
      (p.law.map (block 0 h)).real
        {w | w ∈ D ∧ ¬ uniformOn K₀ (F*Pulse.word f w) (G*Pulse.word f w)} ≤ t

include ho in
theorem Samples.allowance {κ : ℝ} (pos : 0 < κ) (small : κ < 1)
    (budget : p.budgeted s.a κ) {n : ℕ} (big : 0 < n) :
    ∃ D, screened s p (s.a*(2*n)) D ((1-κ)^n) := by
  let h := s.a*(2*n)
  let D := {w : Word A h | n ≤ p.score s.a κ (2*n) (extend w)}
  have mem (x : Path A) : block 0 h x ∈ D ↔ n ≤ p.score s.a κ (2*n) x := by
    simp only [D,mem_setOf_eq,(p.score_depends κ s.a (2*n)) (read_extend (block 0 h x))]
  have mass (U : Set (Word A h)) :
      (p.law.map (block 0 h)).real U = p.law.real (block 0 h ⁻¹' U) := by
    rw [Measure.real,Measure.map_apply (measurable_block _ _) (Set.toFinite U).measurableSet]
    rfl
  refine ⟨D,Nat.le_mul_of_pos_right _ (by omega),?_,?_⟩
  · rw [mass]
    apply le_trans _ (p.few_good budget big)
    exact measureReal_mono (fun x hx => lt_of_not_ge (fun e => hx ((mem x).mpr e)))
  intro F G a b
  choose target hit using fun j => s.target ho a b (s.a*j)
  rw [mass]
  apply le_trans _ (p.good_but_missed pos small target n)
  refine measureReal_mono ?_
  intro x hx
  refine ⟨(mem x).mp hx.1,?_⟩
  intro j le success
  apply hx.2
  rw [Pulse.word,product_path]
  exact hit j (block 0 (s.a*j) x) h (by
    rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ le) x rfl success.2

include ho s in
theorem Samples.prefix (hp : p.Positive) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → ∃ D, screened s p (B*n) D (period n) := by
  obtain ⟨κ,pos,lt,good⟩ := p.tail hp s.a (by norm_num : (0:ℝ) < 1/8)
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_pos.mpr lt).le (sub_lt_self _ pos)
  obtain ⟨b,big,le⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  refine ⟨s.a * (2*b),fun n live => ?_⟩
  rw [mul_assoc s.a,mul_assoc 2]
  obtain ⟨D,large,few,price⟩ := s.allowance ho p pos lt good (Nat.mul_pos big live)
  refine ⟨D,large,few,fun F G a c => (price F G a c).trans ?_⟩
  rw [period,tolerance_nat,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_pos.mpr lt).le _) le _

end Core
end CutOverlaps.Lorentz
end
