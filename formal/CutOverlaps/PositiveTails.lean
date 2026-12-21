import CutOverlaps.FrequentCuts

/-! At each nonexceptional endpoint all prescribed continuations
of a fixed length have one common positive probability given
every possible finite prefix ending there. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Continuations
open Grid

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Process A) {a b : ℕ} {x : Path A} {L H θ η ε : ℝ}

theorem row_pull (x : Path A) (b : ℕ) :
    shift (b:ℤ) ⁻¹' row b (shift b x) = cylinder 0 (block 0 b x) := by
  have ident (z : Path A) : (rightReading A).read b (shift b z) = block 0 b z := by
    change block 0 b (shift (-(b:ℤ)) (shift b z)) = _
    have eq : shift (-(b:ℤ)) (shift b z) = z := by
      funext i
      simp [shift]
    rw [eq]
  ext y
  simp only [mem_preimage,row,mem_setOf_eq,ident,cylinder]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem cylinder_pull (b : ℕ) (v : Word A a) :
    shift (b:ℤ) ⁻¹' cylinder 0 v = cylinder b v := by
  ext y
  have e : block 0 a (shift b y) = block b a y := by
    funext i
    simp [block,shift,add_comm]
  simp only [cylinder,mem_preimage,mem_setOf_eq,e]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem initial_later (v : Word A a) : later 0 (cylinder 0 v) := by
  intro x y eq
  have e : block 0 a x = block 0 a y := by
    funext i
    exact eq _ (by omega)
  simp only [cylinder,mem_setOf_eq,e]

theorem supplies (positive : 0 < L) (size : ∀ v : Word A a, 2*θ ≤ p.law.real (cylinder 0 v))
    (ok : Comparison p L H θ (shift b x)) :
    p.good a (θ/L) (block 0 b x) := by
  intro v
  have h := (ok b _ (initial_later v) (cylinder_measurable 0 v)).1
  have m := row_measurable b (shift (b:ℤ) x)
  rw [←p.shift_measure m (b:ℤ),←p.shift_measure (m.inter (cylinder_measurable 0 v)) (b:ℤ),
    preimage_inter,row_pull,cylinder_pull] at h
  rw [div_mul_eq_mul_div,(div_le_iff₀ positive)]
  have t := mul_le_mul_of_nonneg_left (size v)
    (measureReal_nonneg (μ := p.law) (s := cylinder 0 (block 0 b x)))
  linarith only [h,t]

variable [Fintype A] [Nonempty A]

theorem all_prefixes (hp : p.Positive) (a : ℕ) (freq : 0 < η) (prob : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ E G : Set (Path A), MeasurableSet E ∧ MeasurableSet G ∧
      p.law.real E < ε*η ∧ p.law.real Gᶜ < ε ∧ (∀ x ∈ G, Sparse E η x) ∧
      ∀ x : Path A, ∀ b : ℕ, shift b x ∉ E → p.good a κ (block 0 b x) := by
  obtain ⟨v₀,_,minimal⟩ := Finset.exists_min_image (Finset.univ : Finset (Word A a))
    (fun v => p.law.real (cylinder 0 v)) Finset.univ_nonempty
  let θ := p.law.real (cylinder 0 v₀) / 2
  have pos : 0 < θ := half_pos (p.cylinder_pos hp v₀)
  have size (v : Word A a) : 2*θ ≤ p.law.real (cylinder 0 v) := by
    rw [show 2*θ = p.law.real (cylinder 0 v₀) by unfold θ; ring]
    exact minimal v (Finset.mem_univ _)
  obtain ⟨L,H,hL,_,E,G,mE,mG,eE,eG,ok,all⟩ := simultaneous p pos freq prob
  have good : 0 < L := zero_lt_one.trans_le hL
  exact ⟨θ/L,div_pos pos good,E,G,mE,mG,eE,eG,all,
    fun x b valid => supplies p good size (ok (shift b x) valid)⟩

end CutOverlaps.Continuations
