import ExposureLength.PairWitness

/-! Projection to the first factor. At each step two forms keep
track of the previous cuts, including the zero set on the second axis. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


theorem no_drift {a b : E →ₗ[ℝ] ℝ} (hd : ¬drift K) (ha : a ∈ DualPos K)
    (hb : ∀ x ∈ K, a x = 0 → b x ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, b x ≤ c * a x := by
  by_contra! hn
  exact hd ⟨a,ha,b,hb,hn⟩

theorem correct {a b : E →ₗ[ℝ] ℝ} (hd : ¬drift K) (ha : a ∈ DualPos K)
    (hb : ∀ x ∈ K, a x = 0 → 0 ≤ b x) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, a x ≤ (c • a + b) x := by
  obtain ⟨t,ht,he⟩ := no_drift (b := -b) hd ha
    (fun x hx hx' => neg_nonpos.mpr (hb x hx hx'))
  refine ⟨t+1,by linarith only [ht],?_⟩
  intro x hx
  have hm := he x hx
  rw [LinearMap.neg_apply] at hm
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith only [hm]

def tests (X : Set (E × V)) (g : E × V →ₗ[ℝ] ℝ) :=
  {a : E →ₗ[ℝ] ℝ | ∀ z ∈ X, right g z.2 = 0 → a z.1 ≤ 0}

def shadow (K : Set E) (X : Set (E × V)) (g : E × V →ₗ[ℝ] ℝ) :=
  subcone K (fun a : tests X g => a.val)

structure Track (L : Set V) (X : Set (E × V)) (g : E × V →ₗ[ℝ] ℝ)
    (A : Set (E × V)) (B : Set E) (a : E →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ) : Prop where
  pos : b ∈ DualPos L
  small : ∀ z ∈ X, right g z.2 = 0 → a z.1 + b z.2 ≤ 0
  zero : ∀ x ∈ B, a x = 0
  fst : ∀ x ∈ B, (x,0) ∈ A
  snd : ∀ y ∈ L, b y = 0 → (0,y) ∈ A

variable {X A : Set (E × V)} {B : Set E} {a : E →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] ℝ}

theorem start_track (hk : ConeHyp K) (hl : ConeHyp L) (X : Set (E × V))
    (hg : g ∈ DualPos (K ×ˢ L)) :
    Track L X g (cut (K ×ˢ L) g) (cut K (left g)) 0 (right g) := by
  refine ⟨right_pos hk hg,?_,fun _ _ => rfl,?_,?_⟩
  · exact fun _ _ he => by simp [he]
  · exact fun _ hx => ⟨⟨hx.1,hl.zero⟩,hx.2⟩
  exact fun _ hy he => ⟨⟨hk.zero,hy⟩,he⟩

theorem allowed_left (hx : X ⊆ K ×ˢ L) (hb : b ∈ DualPos L)
    (hs : ∀ z ∈ X, right g z.2 = 0 → a z.1 + b z.2 ≤ 0)
    (ha : a ∈ DualPos B) : a ∈ allowed (shadow K X g) B := by
  have hm : a ∈ tests X g := by
    intro z hz he
    exact le_trans (le_add_of_nonneg_right (hb _ (hx hz).2)) (hs z hz he)
  exact ⟨ha,fun _ hz => hz.2 ⟨a,hm⟩⟩

end TangentChains.Pair
