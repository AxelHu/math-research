import CutOverlaps.JunctionSubsidy

/-! Uniform truncation at a linear tariff for all lengths, including zero. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

variable {code : WordCode p S N}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem load_nn (d : IntegrableWords p S) (code : WordCode p S N) (n : ℕ) (x : Path A) :
    0 ≤ totalLoad code n x :=
  add_nonneg (raw_nn d code n x) (mul_nonneg (bits_nn _ _ _) log_two_pos.le)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem discard (d : IntegrableWords p S) (code : WordCode p S N)
    (pz : 0 < ζ) (n : ℕ) :
    p.μ.real {x | ¬ admissible code (tariff code / ζ) (block 0 n x)} ≤ ζ := by
  let Q := tariff code / ζ
  have pq : 0 < Q := div_pos (tariff_pos d code) pz
  by_cases l : n = 0
  · subst n
    have m : ∀ᵐ x ∂p.μ, admissible code Q (block 0 0 x) := by
      filter_upwards [supplies d code 0 Q] with x h
      apply h
      rw [totalLoad,WordInfo.empty_info]
      simp [WordCode.size,Report.post,reading,WordCode.serial,front,spanCost,chunk,Trip.factor]
    rw [measureReal_def,ae_iff.mp m,ENNReal.toReal_zero]
    exact pz.le
  have k : 0 < Q*n := mul_pos pq (Nat.cast_pos.mpr (Nat.pos_of_ne_zero l))
  have s := load_price d code n
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (load_nn d code n)) s.1 (Q*n)
  refine le_trans (b := p.μ.real {x | Q*n ≤ totalLoad code n x}) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [supplies d code n Q] with x hx e
    exact le_of_not_ge (fun a => e (hx a))
  apply (mul_le_mul_iff_right₀ k).mp
  refine (h.trans s.2).trans_eq ?_
  rw [mul_right_comm Q,show Q * ζ = tariff code from div_mul_cancel₀ _ pz.ne',mul_comm]

end Flight

end CutOverlaps.History.Junction
end

/-! Retain a finite set at each length before applying either
geometric probes or the exterior coloring. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

variable {code : WordCode p S N}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem base_lists (d : IntegrableWords p S) (code : WordCode p S N)
    (pz : 0 < ζ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ n, ∃ F : Set (Word A n), chosen code Q (ζ/2) F := by
  have e : 0 < ζ/4 := by positivity
  let Q := tariff code / (ζ/4)
  refine ⟨Q,div_pos (tariff_pos d _) e,fun n => ?_⟩
  obtain ⟨s,h⟩ := Bridge.finite_values (μ := p.μ) (measurable_block 0 n) e
  let F := {v : Word A n | v ∈ s ∧ admissible code Q v}
  refine ⟨F,s.finite_toSet.subset (fun _ x => x.1),?_,fun _ hv => hv.2⟩
  have u : {x | block 0 n x ∉ F} ⊆ {x | block 0 n x ∉ s} ∪
      {x | ¬ admissible code Q (block 0 n x)} :=
    fun _ a => not_and_or.mp a
  exact (measureReal_mono u).trans ((measureReal_union_le _ _).trans
    ((add_le_add h (discard d code e n)).trans_eq (by ring)))

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem trim_list (code : WordCode p S N)
    {U V : Set (Word A n)} (h : chosen code Q (ζ/2) F)
    (a : p.μ.real {x | block 0 n x ∉ U} ≤ ζ/4)
    (b : p.μ.real {x | block 0 n x ∉ V} ≤ ζ/4) :
    chosen code Q ζ (F ∩ (U ∩ V)) := by
  refine ⟨h.1.subset inter_subset_left,?_,fun _ e => h.2.2 _ e.1⟩
  have l : {x | block 0 n x ∉ F ∩ (U ∩ V)} ⊆ {x | block 0 n x ∉ F} ∪
      ({x | block 0 n x ∉ U} ∪ {x | block 0 n x ∉ V}) := by
    intro x hx
    exact (not_and_or.mp hx).imp id not_and_or.mp
  exact (measureReal_mono l).trans ((measureReal_union_le _ _).trans
    ((add_le_add h.2.1 ((measureReal_union_le _ _).trans (add_le_add a b))).trans_eq (by ring)))

end Flight

end CutOverlaps.History.Junction
end

/-! Fix one family of retained words and a bounded palette, independent
of the eventual cover-cost tolerance. Small lengths need only satisfy retention. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

variable {code : WordCode p S N}

theorem painted_lists (d : IntegrableWords p S) (code : WordCode p S N)
    (po : o ∈ S.carrier p) (pz : 0 < ζ) :
    ∃ (L : ℕ) (Q c C τ : ℝ) (F : ∀ n, Set (Word A n)) (col : ∀ n, Word A n → Fin L),
      0 < Q ∧ 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧
      (∀ n, chosen code Q ζ (F n)) ∧ ∀ᶠ n in atTop, Painted p S o (F n) (col n) c C τ := by
  obtain ⟨Q,pQ,base⟩ := base_lists d code pz
  have e : 0 < ζ/4 := by positivity
  obtain ⟨c,a,pc,pa,geo⟩ := d.probes po e
  let τ := a/12
  have pt : 0 < τ := by unfold τ; positivity
  obtain ⟨L,C,pC,paint⟩ := Bridge.coloring p e pt
  obtain ⟨r,hr⟩ := eventually_atTop.mp paint
  obtain ⟨_,tmp,_⟩ := hr r le_rfl
  have z (n) : ∃ (F : Set (Word A n)) (col : Word A n → Fin L),
      chosen code Q ζ F ∧ (r ≤ n → Painted p S o F col c C τ) := by
    obtain ⟨G,hG⟩ := base n
    by_cases hn : r ≤ n
    · obtain ⟨U,u,probes⟩ := geo n
      obtain ⟨V,col,v,ok⟩ := hr n hn
      refine ⟨G ∩ (U ∩ V),col,trim_list code hG u v,fun _ w hw => ⟨?_,?_⟩⟩
      · rw [show 12*τ = a by unfold τ; ring]
        exact probes w hw.2.1
      intro H m
      obtain ⟨fit,near⟩ := ok w hw.2.2 H m
      exact ⟨fit,fun w' hw' => near w' hw'.2.2⟩
    exact ⟨G,fun _ => tmp (fun _ => Classical.arbitrary A),
      ⟨hG.1,hG.2.1.trans (half_le_self pz.le),hG.2.2⟩,fun h => (hn h).elim⟩
  choose F col h using z
  exact ⟨L,Q,c,C,τ,F,col,pQ,pc,pC,pt,fun n => (h n).1,
    (eventually_ge_atTop r).mono fun n hn => (h n).2 hn⟩

end Flight

end CutOverlaps.History.Junction
end

/-! Backward annular covering for an integrably spelled countable
system. The coloring, posterior geometry and connecting inputs are all derived. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
open Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

variable {code : WordCode p S N}

theorem IntegrableWords.backward (d : IntegrableWords p S)
    (code : WordCode p S N) (w : S.stable p W) (lt : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (po : o ∈ S.carrier p)
    (p1 : 0 < c₁) (p2 : 0 < C₁) (pz : 0 < ζ) :
    Flight.Annuli code W o c₁ C₁ ζ := by
  obtain ⟨L,Q,c,C,τ,F,col,pQ,pc,pC,pt,chosen,paint⟩ := painted_lists d code po pz
  refine ⟨L,Q,F,col,pQ,chosen,fun ε pe => ?_⟩
  filter_upwards [paint,paid_covers d w lt strict d.pieces po p1 p2 pc pC pt pe Q]
    with n hn h
  apply h (F n) (col n) (chosen n).1 hn
  intro v hv
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans ((chosen n).2.2 v hv).1

end CutOverlaps.History.Junction
end
