import LatticeDefects.Transfer

/-!
Uniform witnesses on a compact system. The zero-profile set is finite,
and every loss-free configuration belongs to it. Neither a density of
losses nor a quantitative propagation hypothesis is needed here.
-/

noncomputable section

namespace LatticeDefects

open Finset Real Filter

variable {Ω : Type*} [TopologicalSpace Ω] {p q : ℕ} {u : ℝ}

/-- Each nonzero point escapes the small closed arc by eastward
multiplication. Strict escape is used to obtain an open cover. -/
theorem escapes (hp : 2 ≤ p) (small : (p : ℝ)*u ≤ 1/2)
    {x : UnitAddCircle} (hx : x ≠ 0) : ∃ i : ℕ, u < ‖p^i • x‖ := by
  by_contra h
  have all (i : ℕ) : ‖p^i • x‖ ≤ u := le_of_not_gt fun hi => h ⟨i,hi⟩
  have step (i : ℕ) : ‖p^i • x‖ = (p : ℝ)^i * ‖x‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have low := (mul_le_mul_of_nonneg_left (all i)
        (Nat.cast_nonneg p : (0 : ℝ) ≤ p)).trans small
      rw [pow_succ', mul_smul, norm_scale _ low, ih, pow_succ', mul_assoc]
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨i,hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp').eventually
    (eventually_gt_atTop (u / ‖x‖))).exists
  exact (not_lt.mpr ((step i).symm.le.trans (all i)))
    ((div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hi)

theorem bounded_witness {F : Set Ω} (hF : IsCompact F)
    (U : Site → Set Ω) (openU : ∀ i, IsOpen (U i))
    (existsU : ∀ x ∈ F, ∃ i, x ∈ U i) :
    ∃ R : ℕ, ∀ x ∈ F, ∃ i ∈ box 0 R, x ∈ U i := by
  obtain ⟨I,hI⟩ := hF.elim_finite_subcover U openU
    (fun x hx => Set.mem_iUnion.mpr (existsU x hx))
  let size (i : Site) := i.1.natAbs + i.2.natAbs
  refine ⟨I.sup size, ?_⟩
  intro x hx
  obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (hI hx)
  have bd : size i ≤ I.sup size := Finset.le_sup hi
  refine ⟨i,mem_box.mpr ?_,hit⟩
  change i.1.natAbs + i.2.natAbs ≤ _ at bd
  simp only [Prod.fst_zero, Prod.snd_zero]
  omega

structure Model (Ω : Type*) [TopologicalSpace Ω] (p q : ℕ) where
  shift : Site → Ω → Ω
  shift_zero : ∀ x, shift 0 x = x
  shift_add : ∀ i j x, shift i (shift j x) = shift (j+i) x
  continuous_shift : ∀ i, Continuous (shift i)
  value : Ω → UnitAddCircle
  continuous_value : Continuous value
  orbit : ∀ x, Orbit p q (fun i => value (shift i x))
  loss : Set Ω
  clopen_loss : IsClopen loss

namespace Model

variable (D : Model Ω p q)

def profile (x : Ω) : ArrayLaw := fun i => D.value (D.shift i x)

def perfect : Set Ω := {x | ∀ i, D.shift i x ∉ D.loss}

def neutral : Set Ω := {x | ∀ i, D.profile x i = 0}

def spotted (R : ℕ) : Set Ω := ⋃ i ∈ box 0 R, D.shift i ⁻¹' D.loss

theorem spotted_iff {x : Ω} {R : ℕ} :
    x ∈ D.spotted R ↔ ∃ i ∈ box 0 R, D.shift i x ∈ D.loss := by
  simp only [spotted, Set.mem_iUnion₂, Set.mem_preimage, exists_prop]

theorem spotted_closed (R : ℕ) : IsClosed (D.spotted R) :=
  isClosed_biUnion_finset fun i _ => D.clopen_loss.isClosed.preimage (D.continuous_shift i)

theorem spotted_open (R : ℕ) : IsOpen (D.spotted R) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ =>
    D.clopen_loss.isOpen.preimage (D.continuous_shift i)

theorem neutral_shift {x : Ω} (hx : x ∈ D.neutral) (a : Site) :
    D.shift a x ∈ D.neutral := by
  intro i
  unfold profile
  rw [D.shift_add]
  exact hx (a+i)

theorem not_perfect_shift {x : Ω} (hx : x ∉ D.perfect) (a : Site) :
    D.shift a x ∉ D.perfect := by
  intro clean
  apply hx
  intro b
  have hb := clean (b-a)
  rwa [D.shift_add, add_sub_cancel] at hb

variable [CompactSpace Ω]

/-- The first enlargement detects every forbidden center, every
nonperfect zero-profile phase, and every mark. -/
theorem detection (hu : 0 < u) (fin : D.neutral.Finite)
    (zero : D.perfect ⊆ D.neutral)
    {absent : Set Ω} (closed : IsClosed absent) (excl : Disjoint absent D.perfect) :
    ∃ R : ℕ, absent ⊆ D.spotted R ∧ D.neutral \ D.perfect ⊆ D.spotted R ∧
              ∀ x, u ≤ ‖D.value x‖ → x ∈ D.spotted R := by
  let M := {x : Ω | u ≤ ‖D.value x‖}
  have hc : IsClosed M := isClosed_le continuous_const D.continuous_value.norm
  have hf : (D.neutral \ D.perfect).Finite := fin.subset fun _ hx => hx.1
  have cover : ∀ x ∈ (absent ∪ (D.neutral \ D.perfect)) ∪ M,
      ∃ i, x ∈ D.shift i ⁻¹' D.loss := by
    intro x hx
    by_contra none
    have clean : x ∈ D.perfect := fun i hi => none ⟨i,hi⟩
    rcases hx with (ha | hn) | hm
    · exact Set.disjoint_left.mp excl ha clean
    · exact hn.2 clean
    · have h := zero clean 0
      unfold profile at h
      rw [D.shift_zero] at h
      change u ≤ ‖D.value x‖ at hm
      rw [h,norm_zero] at hm
      exact hu.not_ge hm
  obtain ⟨R,hR⟩ := bounded_witness ((closed.isCompact.union hf.isCompact).union hc.isCompact)
    (fun i => D.shift i ⁻¹' D.loss)
    (fun i => D.clopen_loss.isOpen.preimage (D.continuous_shift i)) cover
  exact ⟨R, fun x hx => D.spotted_iff.mpr (hR x (Or.inl (Or.inl hx))),
    fun x hx => D.spotted_iff.mpr (hR x (Or.inl (Or.inr hx))),
    fun x hx => D.spotted_iff.mpr (hR x (Or.inr hx))⟩

/-- A change in the local phase test has a strictly marked witness
at uniformly bounded distance. -/
theorem transition (hp : 2 ≤ p) (small : (p : ℝ)*u ≤ 1/2)
    {r : ℕ} (detect : D.neutral \ D.perfect ⊆ D.spotted r) :
    ∃ R : ℕ, ∀ x ∈ D.spotted r, ∀ a ∈ box 0 1, D.shift a x ∉ D.spotted r →
      ∃ t ∈ box 0 R, u < ‖D.profile x t‖ := by
  let boundary := D.spotted r ∩ ⋃ a ∈ box 0 1, D.shift a ⁻¹' (D.spotted r)ᶜ
  have closed : IsClosed boundary :=
    (D.spotted_closed r).inter (isClosed_biUnion_finset fun i _ =>
      (D.spotted_open r).isClosed_compl.preimage (D.continuous_shift i))
  let U (i : Site) := {x | u < ‖D.profile x i‖}
  have op (i : Site) : IsOpen (U i) :=
    isOpen_lt continuous_const (D.continuous_value.comp (D.continuous_shift i)).norm
  have cover : ∀ x ∈ boundary, ∃ i, x ∈ U i := by
    intro x hx
    obtain ⟨a,_,outside⟩ := Set.mem_iUnion₂.mp hx.2
    obtain ⟨b,_,loss⟩ := D.spotted_iff.mp hx.1
    have np : x ∉ D.perfect := fun h => h b loss
    have nonzero : x ∉ D.neutral := fun h =>
      outside (detect ⟨D.neutral_shift h a, D.not_perfect_shift np a⟩)
    obtain ⟨b,hb⟩ : ∃ b, D.profile x b ≠ 0 := by
      by_contra no
      exact nonzero fun b => by_contradiction fun h => no ⟨b,h⟩
    obtain ⟨i,hi⟩ := escapes hp small hb
    have hf := (D.orbit x).forward b.1 b.2 i 0
    simp only [Nat.cast_zero,add_zero,pow_zero,mul_one] at hf
    refine ⟨(b.1+i,b.2), ?_⟩
    change u < ‖D.value (D.shift (b.1+i,b.2) x)‖
    rw [hf]
    exact hi
  obtain ⟨R,hR⟩ := bounded_witness closed.isCompact U op cover
  exact ⟨R, fun x hx a ha h => hR x ⟨hx,Set.mem_iUnion₂.mpr ⟨a,ha,h⟩⟩⟩

end Model
end LatticeDefects
