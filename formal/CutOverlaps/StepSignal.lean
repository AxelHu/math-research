import CutOverlaps.StepMesh
import CutOverlaps.StepChild
import CutOverlaps.StepFrequency
import CutOverlaps.PairProduct
import CutOverlaps.GroupGainHypothesis

/-! Uniformly over the tail of the sampled word, the two chosen
continuations are visible to a bounded test at the crossed level. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.Step
open GroupGain GroupGain.Prefix TestGeometry Phase Continuations

/-- A real observation on an arbitrary word product. -/
structure Scalar {A 𝕜 : Type*} (f : A → 𝕜 → 𝕜) (Z : Set 𝕜) where
  signal : ∀ {m : ℕ}, Word A m → 𝕜 → ℝ

variable {A 𝕜 : Type*} [Nonempty A] [RCLike 𝕜] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {q : Scalar f Z} {n l b m : ℕ} {z : 𝕜}

def size (f : A → 𝕜 → 𝕜) (Z : Set 𝕜) (P : Word A n) := scale f Z (extend P) n

theorem size_block (f : A → 𝕜 → 𝕜) (Z : Set 𝕜) (n : ℕ) (v : Path A) :
    size f Z (block 0 n v) = scale f Z v n :=
  scale_depends f Z n (read_extend _)

omit [RCLike 𝕜] in
theorem inside_tail (inv : ∀ a, MapsTo (f a) Z Z) (hz : z ∈ Z)
    (P : Word A n) (u : Word A l) (room : n+l ≤ b)
    (v : Path A) (hv : v ∈ cylinder 0 P ∩ cylinder n u) :
    ∃ t ∈ Z, product f (block 0 b v) z = product f P (product f u t) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [followed] at hv
  have eq : block 0 (n+l) v = Fin.append P u := hv
  refine ⟨product f (block 0 r (shift (n+l:ℕ) v)) z,Components.compose_invariant inv _ _ hz,?_⟩
  rw [read_product,compose_add,← read_product f (n+l) v,eq,product_append,read_product]
  rfl

def shiftValue (q : Scalar f Z) (L : ℕ) (W : Word A m) (z : 𝕜) (v : Word A b) :=
  bin L (q.signal W (product f v z))

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {x : Y → ℤ}
    {a h η : ℝ} {D L u : ℕ}

def PairBound (q : Scalar f Z) (a h ξ : ℝ) (v₀ v₁ : Word A l) :=
  ∀ {m n : ℕ} (W : Word A m) (P : Word A n),
    ∃ z₀ z₁ : ℝ, a * size f Z P ≤ |z₁-z₀| ∧ |z₁-z₀| ≤ h * size f Z P ∧
      (∀ t ∈ Z, |q.signal W (product f P (product f v₀ t)) - z₀| ≤ ξ * size f Z P) ∧
      (∀ t ∈ Z, |q.signal W (product f P (product f v₁ t)) - z₁| ≤ ξ * size f Z P)

def Scalar.Separated (q : Scalar f Z) : Prop :=
  ∃ a h : ℝ, 0 < a ∧ 0 < h ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ l : ℕ, ∃ v₀ v₁ : Word A l, PairBound q a h ξ v₀ v₁

theorem distinguish (inv : ∀ a, MapsTo (f a) Z Z) (hz : z ∈ Z)
    (pa : 0 < a) (ph : 0 < h) (pos : 0 < η) (M : Margins a h η D)
    {v₀ v₁ : Word A l} (pair : PairBound q a h M.ξ v₀ v₁)
    (W : Word A m) (P : Word A n) (room : n+l ≤ b)
    (low : M.β * period u ≤ 2^D * size f Z P)
    (high : size f Z P ≤ M.β * period u)
    (hu : u ≤ L) (hk : M.K ≤ L-u) (read : η ≤ contrast μ x (2^(L-u))) :
    ∃ g : ℤ → ℝ, (∀ z, g z ∈ Icc 0 1) ∧
      ∀ v ∈ cylinder 0 P ∩ cylinder n v₀, ∀ w ∈ cylinder 0 P ∩ cylinder n v₁,
        η*M.α/8 ≤ response μ x g (shiftValue q L W z (block 0 b w)) -
          response μ x g (shiftValue q L W z (block 0 b v)) := by
  obtain ⟨z₀,z₁,lo,hi,left,right⟩ := pair W P
  obtain ⟨lh,rh⟩ := M.position pa ph hu hk low high lo hi
  obtain ⟨g,range,det⟩ := separate (by positivity) M.pos pos read _ _ lh rh
  refine ⟨g,range,?_⟩
  intro v hv w hw
  obtain ⟨t,ht,eq⟩ := inside_tail inv hz P v₀ room v hv
  obtain ⟨t',ht',eq'⟩ := inside_tail inv hz P v₁ room w hw
  unfold shiftValue
  rw [eq,eq']
  exact det _ _ (M.perturb hu hk high (left t ht)) (M.perturb hu hk high (right t' ht'))

end CutOverlaps.Step
