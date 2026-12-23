import CutOverlaps.PlaceSelectChart

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect


variable {ι : Type} {X : ι → Mat} {U E : Finset ι} {v : Place} {h A : Mat} {i j : ι}

def tails (X : ι → Mat) (U : Finset ι) (h : Mat) : Submonoid Mat :=
  Submonoid.closure ((fun i => X i*h) '' (↑U : Set ι))

def Hit (X : ι → Mat) (U : Finset ι) (h : Mat) (i j : ι) : Prop :=
  ∃ A ∈ tails X U h, ∃ B ∈ tails X U h, Same (X i*h*A) (X j*h*B)

theorem Hit.mono (e : E ⊆ U) (g : Hit X E h i j) : Hit X U h i j := by
  have t : tails X E h ≤ tails X U h := Submonoid.closure_mono (image_mono e)
  obtain ⟨A,a,B,b,s⟩ := g
  exact ⟨A,t a,B,t b,s⟩

namespace Chart

theorem advance (q : Chart v) (s : q.transmits h)
    (g : ∀ i ∈ U, Controlled v q.C (q.reading (X i)))
    (t : A ∈ tails X U h) (z : Vec) (hz : Outside v q.C (q.L.mulVec z)) :
    Outside v q.C (q.L.mulVec (A.mulVec z)) := by
  induction t using Submonoid.closure_induction generalizing z with
  | mem B b =>
    obtain ⟨i,hi,rfl⟩ := b
    exact q.interior z s hz (g i hi)
  | one => simpa only [one_mulVec] using hz
  | mul B W _ _ x y =>
    rw [← mulVec_mulVec]
    exact x _ (y _ hz)

theorem start (q : Chart v) : ∃ z : Vec, Outside v q.C (q.L.mulVec z) := by
  refine ⟨q.L⁻¹.mulVec ![1,0],?_⟩
  rw [mulVec_mulVec,coadj q.l,one_mulVec]
  have e := q.axis.big
  simp [Outside]
  linarith

theorem head_eq (q : Chart v) (A : Mat) (z : Vec) (i : ι) :
    (q.reading (X i)).mulVec ((q.R⁻¹*h).mulVec (A.mulVec z)) =
      (q.L*(X i*h*A)).mulVec z := by
  simp only [reading,mulVec_mulVec,mul_assoc,coadj_assoc q.r]

def first (q : Chart v) (W : Mat) : ℝ := v (q.reading W 0 0)

theorem hit (q : Chart v) (s : q.transmits h)
    (g : ∀ t ∈ U, Controlled v q.C (q.reading (X t)))
    (p : ∀ t ∈ U, Signed (X t)) (a : q.first (X i) ≤ 2*q.first (X j))
    (b : q.first (X j) ≤ 2*q.first (X i))
    (hi : i ∈ U) (hj : j ∈ U) (e : Hit X U h i j) :
    mag v ((X j)⁻¹ * X i) ≤ q.limit := by
  obtain ⟨A,ha,B,hb,t⟩ := e
  obtain ⟨z,hz⟩ := q.start
  apply q.transfer
  refine quotient (g i hi) (g j hj) (q.sign_reading (p i hi)) (q.sign_reading (p j hj))
    (s _ (q.advance s g ha z hz)) (s _ (q.advance s g hb z hz)) a b ?_
  rw [q.head_eq, q.head_eq]
  rcases t.left q.L with t|t
  · exact .inl (congrArg (fun N => N.mulVec z) t)
  · exact .inr (by rw [t,Matrix.neg_mulVec])

end Chart

end CutOverlaps.PlaceSelect
