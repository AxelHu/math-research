import ConditionalPowers.OriginalReturnMidpoint
import ConditionalPowers.OriginalReturnFinite

/-! Finite generation by *actual neutral returns*. The argument uses the
noncommutative rectangle identity, with no assumption of a finite-state
presentation or of an a priori list of generators. -/

noncomputable section
open Set
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords ResonantClocks.Resonance

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Base F}
    {G : Type*} [Group G]

def readBlock (ρ : Words S.A → G) (w : Block S) := ρ w.letters

theorem Rectangle.relation {w x y z : Block S} (e : Rectangle w x y z)
    (ρ : Words S.A → G) (prod : ∀ a b, ρ (join a b) = ρ a * ρ b) :
    readBlock ρ w = readBlock ρ x * (readBlock ρ y)⁻¹ * readBlock ρ z ∧
    readBlock ρ y = readBlock ρ z * (readBlock ρ w)⁻¹ * readBlock ρ x := by
  obtain ⟨p,r,g,h,ew,ex,ey,ez⟩ := e
  simp only [readBlock,ew,ex,ey,ez,prod]
  constructor <;> group

variable (S) [Nonempty S.J] {Q : Type*} [Group Q] [Finite Q]

theorem generators (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q)
    (ρ : Words S.A → G) (prod : ∀ a b, ρ (join a b) = ρ a * ρ b)
    (H : Subgroup G) (component : ∀ w : Block S, w ∈ neutral S χ ↔ readBlock ρ w ∈ H) :
    ∃ D : Set (Block S), D.Finite ∧ D ⊆ neutral S χ ∧
      Subgroup.closure (readBlock ρ '' D) =
      Subgroup.closure (readBlock ρ '' neutral S χ) := by
  obtain ⟨T,_,cut⟩ := midpoint S hc χ
  let D := {w : Block S | w.time ≤ T} ∩ neutral S χ
  let K := Subgroup.closure (readBlock ρ '' D)
  have gen (n : ℕ) : ∀ w ∈ neutral S χ, w.time ≤ n → readBlock ρ w ∈ K := by
    induction n with
    | zero =>
      intro w _ hw
      rw [Nat.cast_zero] at hw
      exact (w.pos.not_ge hw).elim
    | succ n ih =>
      intro w hw hn
      rw [Nat.cast_succ] at hn
      by_cases h : w.time ≤ T
      · exact Subgroup.subset_closure ⟨w,⟨h,hw⟩,rfl⟩
      obtain ⟨x,y,z,e,hx,hz,tx,ty,tz⟩ := cut w (lt_of_not_ge h)
      obtain ⟨eq,eq'⟩ := e.relation ρ prod
      have hy : y ∈ neutral S χ := by
        apply (component y).mpr
        rw [eq']
        exact H.mul_mem (H.mul_mem ((component z).mp hz)
          (H.inv_mem ((component w).mp hw))) ((component x).mp hx)
      rw [eq]
      exact K.mul_mem (K.mul_mem (ih x hx (by linarith))
        (K.inv_mem (ih y hy (by linarith)))) (ih z hz (by linarith))
  refine ⟨D,(short_finite S T).inter_of_left _,inter_subset_right,
    le_antisymm (Subgroup.closure_mono (image_mono inter_subset_right)) ?_⟩
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,hw,rfl⟩
  exact gen _ w hw (Nat.le_ceil _)

end ConditionalPowers.OriginalReturnClass
