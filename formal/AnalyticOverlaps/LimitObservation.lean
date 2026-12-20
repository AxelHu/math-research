import AnalyticOverlaps.LimitRates

/-! The finite observation lemma is supplied for generic labels with
the stated geometric properties. Here those properties are verified
for the report and observation used in the alternating word. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Topology

variable {Λ A B : Type} {n K k r a N : ℕ}

def readProducts (π : Row Λ n → A) (K k : ℕ) :
    Row Λ (lengthRow n K k) → ProductPacket Λ A n K k :=
  products π ∘ readRow Λ n K k

variable [MetricSpace A] [MetricSpace B]

/-- The full product factors through the target products and guard
spellings. With common guards, telescoping through contractions bounds
the total distance by the sum of the individual target distances. -/
structure Fits (π : Row Λ n → A) (full : Row Λ (lengthRow n K k) → B)
    (join : ProductPacket Λ A n K k → B) : Prop where
  read : ∀ w, full w = join (readProducts π K k w)
  dist_le : ∀ u v : Row A k, ∀ g : Row (Row Λ (K*n)) (k-1),
    dist (join (u,g)) (join (v,g)) ≤ ∑ i, dist (u i) (v i)

variable [Fintype Λ]

def rowCode (t : ℕ) (join : ProductPacket Λ A n K k → B) : ProductPacket Λ A n K k → Set B :=
  component (edgeRadius (Fintype.card Λ) (lengthRow n K k) (observationLevel t)) ∘ join

def rowInfo (p : Λ → ℝ) (π : Row Λ n → A) (a r : ℕ)
    (join : ProductPacket Λ A n K (width r) → B) :=
  entropy (wordLaw p (lengthRow n K (width r)))
    (rowCode (scale a n r) join ∘ readProducts π K (width r))
    (report (atLevel (Fintype.card Λ) a n r) ∘ readProducts π K (width r))

/-- The geometric assumptions of the observation lemma at N.
The entropy uses bits, and the level index t is exactly 2^N. -/
def CubeAt {m : ℕ} (p : Λ → ℝ) (full : Row Λ m → B) (N : ℕ)
    (e : ℕ → ℝ) (c C J : ℝ) : Prop :=
  ∀ (R Y : Type) (F : Row Λ m → R) (Z : Row Λ m → Y),
    (∀ w v, F w = F v → dist (full w) (full v) ≤ tiny (((2^N : ℕ) : ℝ)/2)) →
    (∀ w v, Z w ≠ Z v → tiny (((2^N : ℕ) : ℝ)^4) ≤ dist (full w) (full v)) →
    entropy (wordLaw p m) Z F ≤ C*N*drop e c (2^N) + J

variable {π : Row Λ n → A} {full : Row Λ (lengthRow n K k) → B}
    {join : ProductPacket Λ A n K k → B}

omit [Fintype Λ] in
lemma Fits.cells (h : Fits π full join) {S : Type} (q : A → S)
    {d : ℝ} (hdiam : ∀ x y, q x = q y → dist x y ≤ d)
    (w v : Row Λ (lengthRow n K k))
    (hf : (report q ∘ readProducts π K k) w = (report q ∘ readProducts π K k) v) :
    dist (full w) (full v) ≤ k*d := by
  rw [h.read w, h.read v]
  simp only [Function.comp_apply] at hf
  generalize readProducts π K k w = x at hf ⊢
  generalize readProducts π K k v = y at hf ⊢
  rcases x with ⟨u,g⟩
  rcases y with ⟨s,l⟩
  have hg : g = l := congrArg Prod.snd hf
  subst l
  refine (h.dist_le u s g).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, d := sum_le_sum fun i _ =>
      hdiam (u i) (s i) (congrFun (congrArg Prod.fst hf) i)
    _ = _ := by simp

lemma Fits.observation_gap (h : Fits π full join) (t : ℕ)
    (w v : Row Λ (lengthRow n K k))
    (hne : (rowCode t join ∘ readProducts π K k) w ≠
      (rowCode t join ∘ readProducts π K k) v) :
    edgeRadius (Fintype.card Λ) (lengthRow n K k) (observationLevel t) <
      dist (full w) (full v) := by
  rw [h.read w, h.read v]
  exact lt_of_not_ge fun hnear => hne (close_component hnear)

theorem row_upper [Nonempty Λ] [Fintype A]
    {p : Λ → ℝ} {e : ℕ → ℝ} {c C J : ℝ}
    {full' : Row Λ (lengthRow n K (width r)) → B}
    {join' : ProductPacket Λ A n K (width r) → B}
    (hπ : Function.Surjective π)
    (hfit : Fits π full' join')
    (hs : SizeOK K (Fintype.card Λ) n (width r) (budget a n r) (scale a n r))
    (hcube : CubeAt p full' (budget a n r) e c C J) :
    rowInfo p π a r join' ≤ C * (budget a n r : ℝ) * drop e c (scale a n r) + J := by
  apply hcube _ _ _ _
  · intro w v he
    exact (hfit.cells _ (fun _ _ h => level_diameter Fintype.card_pos (product_count hπ) h)
      w v he).trans hs.diameter
  · intro w v hne
    exact hs.gap.trans (hfit.observation_gap _ w v hne).le

end AnalyticOverlaps.Limit
