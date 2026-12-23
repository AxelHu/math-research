import CutOverlaps.HistoryOrientSmooth

/-! Read the actual group up to the beginning of its last word.
Neither the last word nor the external input moves the angle choice. -/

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

abbrev Env (X Y : Type) (J : ℕ) := ((X × Y) × Fin J) × Bool
abbrev Record (X Y Z : Type) (J m : ℕ) := Draw (Env X Y J) Z m

def sample (φ : A → ℂ → ℂ) (R : Y → List A) (B : Z → List A) (y : Y) (w : Z) :=
  RealMultipliers.word φ (B w) (RealMultipliers.word φ (R y) 0)

def front (s : Env X Y J) (b : Bool) (w : Z) :=
  (P s.1.1.1 ++ L b) ++ (T s.1.2.val s.2 ++ B w)

def segment (s : Env X Y J × Bool) (w : Z) :=
  front P B L T s.1 s.2 w ++ R s.1.1.1.2

def composite : (m : ℕ) → Record X Y Z J m → List A
  | 0, _ => []
  | m+1, u => segment P R B L T (u.1 0) (u.2 0) ++
      composite m (Fin.tail u.1,Fin.tail u.2)

variable {L}

def signal (D : ℝ) (p : LogPair φ V L) (s : Env X Y J) (b : Bool) (w : Z) :=
  let v := Complex.log (deriv (W (front P B L T s true w)) (W (R s.1.1.2) 0))
  if b then v else v + direction p T D (P s.1.1.1) s.1.2.val s.2 (sample φ R B s.1.1.2 w)

omit [Fintype A] in
theorem displacement (D : ℝ) (p : LogPair φ V L) (s : (X × Y) × Fin J) (b : Bool) (w : Z) :
    vectors (signal P R B T D p) s b w =
      direction p T D (P s.1.1) s.2.val b (sample φ R B s.1.2 w) := by
  simp only [vectors,PlaneGain.pairDelta,signal,Bool.false_eq_true,if_false,if_true,
    add_sub_cancel_left]

include d in
theorem sample_mem (y : Y) (w : Z) : sample φ R B y w ∈ K :=
  maps d _ (maps d _ d.base.zero)

include d in
theorem frame (p : LogPair φ V L) (u : Uniform p K D T a h)
    (s : (X × Y) × Fin J) :
    Frame (samples (sample φ R B) J s) (vectors (signal P R B T D p) s) a h := by
  have e : vectors (signal P R B T D p) s =
      fun b w => direction p T D (P s.1.1) s.2.val b (sample φ R B s.1.2 w) :=
    funext fun b => funext (displacement P R B T D p s b)
  rw [e]
  exact u.frame _ (sample_mem d R B s.1.2) _ _

end CutOverlaps.History.Oriented
