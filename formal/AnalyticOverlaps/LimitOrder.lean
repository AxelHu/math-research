import AnalyticOverlaps.LimitMaps

/-! The random walk convention in Section 1 acts first by the first
letter. The row proof reads the outermost letter first. Reversing the
independent string preserves its law exactly. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ I : Type} [MetricSpace I]

def reverseWord (Λ : Type) (n : ℕ) : Row Λ n ≃ Row Λ n where
  toFun w i := w i.rev
  invFun w i := w i.rev
  left_inv := by intro w; funext i; simp
  right_inv := by intro w; funext i; simp

/-- First letter acts first. -/
def randomMap (f : Λ → C(I,I)) (n : ℕ) :=
  mapWord f n ∘ reverseWord Λ n

variable [Fintype Λ]

lemma reverse_law (p : Λ → ℝ) (n : ℕ) :
    push (reverseWord Λ n) (wordLaw p n) = wordLaw p n := by
  apply push_equiv
  intro w
  exact (Equiv.prod_comp Fin.revPerm (fun i => p (w i))).symm

/-- Entropy of the actual map. The logarithm is taken after the
probabilities of all of its spellings have been added. -/
def randomInfo (p : Λ → ℝ) (f : Λ → C(I,I)) (n : ℕ) :=
  info (wordLaw p n) (randomMap f n)

lemma randomInfo_eq {p : Λ → ℝ} (hp : ∀ i, 0 < p i) (f : Λ → C(I,I)) (n : ℕ) :
    randomInfo p f n = walkInfo p (value f) n := by
  have h : randomInfo p f n = info (push (reverseWord Λ n) (wordLaw p n)) (mapWord f n) :=
    (push_entropy (reverseWord Λ n) (wordLaw p n) (mapWord f n) (fun _ => ())).symm
  rw [h, reverse_law]
  exact info_congr (wordLaw_pos hp n)
    (fun _ _ he => Subtype.ext he) (fun _ _ he => congrArg Subtype.val he)

variable [CompactSpace I] {p : Λ → ℝ} {f : Λ → C(I,I)}

/-- Fekete's limit for the actual maps in the random walk convention. -/
def randomRate (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hf : Nonexpanding f) :=
  (walk_subadditive hp hp1 hf.twoPieces.concat).lim

theorem randomInfo_tendsto (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hf : Nonexpanding f) :
    Tendsto (fun n : ℕ => randomInfo p f n / n) atTop (𝓝 (randomRate hp hp1 hf)) := by
  simp only [randomInfo_eq hp]
  exact walk_converges hp hp1 hf.twoPieces.concat

end AnalyticOverlaps.Limit
