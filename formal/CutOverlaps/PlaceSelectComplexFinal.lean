import CutOverlaps.PlaceSelectComplexSolve
import CutOverlaps.PlaceSelectComplexSeed
import CutOverlaps.PlaceSelectFinal

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist


/-- One selected class works for every sufficiently large prescribed
length of the common connector. When it has at least two members,
one selected product has nonreal squared trace and shares no
complex eigenline with a second selected product. -/
theorem select (D : Finset Mat) (u : ∀ Y ∈ D, Signed Y) (f : Bright D)
    (S : Subring ℂ) (narrow : Places.Narrow ↑S) (all : ∀ Y ∈ D, ∀ i j, Y i j ∈ S) :
    ∃ m k : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type} (n : ℕ) (X : ι → Mat) (U : Finset ι) (w : ι → ℝ),
        (∀ i ∈ U, Short D n (X i)) → Set.InjOn X ↑U → (∀ i ∈ U, 0 ≤ w i) →
        ∃ E ⊆ U, c * (∑ i ∈ U, w i) ≤ ((n:ℝ)+1)^k * (∑ i ∈ E, w i) ∧
          ∀ l ≥ m, ∃ h ∈ Layer D l, Free X E h ∧ (2 ≤ E.card →
            ∃ i j : ↥E, ((X i*h).trace^2).im ≠ 0 ∧ Independent (X i*h) (X j*h)) := by
  obtain ⟨G,sub,d,s⟩ := f.schedule u
  have p : ∀ X ∈ G, Signed X := fun X h => Signed.word u (s.valid X h)
  obtain ⟨m,k,run⟩ := schedule_solve u narrow p d (Retains.of_subset sub) s
  refine ⟨m,k,((2:ℝ)^k)⁻¹,by positivity,?_⟩
  intro ι n X U w len inj pos
  let r : Sample D := ⟨ι,n,X,U,w,len,inj,pos⟩
  have allowed : r.Allowed G ↑S := by
    intro h _ i hi j hj _
    exact ((Contains.word all (r.short j hj).word).inv (r.signed u j hj)).mul
      (Contains.word all (r.short i hi).word)
  obtain ⟨E,e,cost,data⟩ := run r allowed
  refine ⟨E,e,?_,data⟩
  rw [inv_mul_le_iff₀ (by positivity),← mul_assoc,← mul_pow]
  exact cost

end Twist

end CutOverlaps.PlaceSelect
