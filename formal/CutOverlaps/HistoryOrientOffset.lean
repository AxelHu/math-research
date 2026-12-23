import CutOverlaps.HistoryOrientRead

/-! The first prefix localizes the image. The shift in the
derivative cocycle depends only on the visible coordinates. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} (P : X → List A) (R : Y → List A) (B : Z → List A)
    (L : Bool → List A) (T : ℕ → Bool → List A)

abbrev rest (u : Record X Y Z J (m+1)) : Record X Y Z J m :=
  (Fin.tail u.1,Fin.tail u.2)

def ahead (φ : A → ℂ → ℂ) (P : X → List A) (z : ℂ) :
    {m : ℕ} → (Fin m → Env X Y J × Bool) → ℂ
  | 0, _ => z
  | _+1, s => RealMultipliers.word φ (P (s 0).1.1.1.1) 0

def offset (φ : A → ℂ → ℂ) (P : X → List A) (R : Y → List A) (z : ℂ) :
    {m : ℕ} → (Fin m → Env X Y J × Bool) → ℂ
  | 0, _ => 0
  | _+1, s => Complex.log (deriv (RealMultipliers.word φ (R (s 0).1.1.1.2))
      (ahead φ P z (Fin.tail s))) + offset φ P R z (Fin.tail s)

def Short (φ : A → ℂ → ℂ) (I : Set ℂ) (N : ℕ) (P : X → List A) :=
  ∀ x, ∀ z ∈ I, ∀ w ∈ I, dist (RealMultipliers.word φ (P x) z)
    (RealMultipliers.word φ (P x) w) ≤ period N

omit [Fintype A] in
theorem composite_step (u : Record X Y Z J (m+1)) :
    composite P R B L T (m+1) u = segment P R B L T (u.1 0) (u.2 0) ++
      composite P R B L T m (rest u) := rfl

include d in
theorem thin (pos : 0 < m) (short : Short φ I N P)
    (u v : Record X Y Z J m) (known : v.1 = u.1) (hz : z ∈ I) :
    dist (W (composite P R B L T m u) z) (W (composite P R B L T m v) z) ≤ period N := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [composite_step,segment,front,List.append_assoc]
    rw [word_append,word_append φ (P (v.1 0).1.1.1.1),Function.comp_apply,Function.comp_apply,known]
    exact short _ _ (d.stays _ hz) _ (d.stays _ hz)

include d in
theorem ahead_mem (s : Fin m → Env X Y J × Bool) (hz : z ∈ K) :
    ahead φ P z s ∈ K := by
  cases m
  · exact hz
  exact maps d _ d.base.zero

include d in
theorem ahead_dist (short : Short φ I N P) (u : Record X Y Z J m) (hz : z ∈ I) :
    dist (W (composite P R B L T m u) z) (ahead φ P z u.1) ≤ period N := by
  cases m
  · change dist z z ≤ _
    rw [dist_self]
    exact (period_pos N).le
  simp only [composite_step,segment,front,List.append_assoc,ahead]
  rw [word_append,Function.comp_apply]
  exact short _ _ (d.stays _ hz) _ d.origin

theorem head_term (f : Env X Y J → Bool → Z → ℂ) (u : Record X Y Z J (m+1)) :
    PlaneGain.selected f (m+1) u =
      f (u.1 0).1 (u.1 0).2 (u.2 0) + PlaneGain.selected f m (rest u) := by
  rw [PlaneGain.selected,Fin.sum_univ_succ]
  rfl

end CutOverlaps.History.Oriented
