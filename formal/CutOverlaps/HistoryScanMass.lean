import CutOverlaps.HistoryScanTime

/-! A uniformly positive mass of fresh rows detects each
separated pair, even after both prefixes are perturbed. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Clock (Dial dialLaw)
open Frame (mark clock)
variable {q : Pack A} {b : A} {s h N : ℕ}

def successful (q : Pack A) (φ : A → ℂ → ℂ) (o : ℂ) (m v : ℕ) (e γ : ℝ) (P Q : List A) :=
  {w : Word q.R m | Walk.Responds q.paths (q.point φ) o v e γ
    (RealMultipliers.word φ (P++q.row w)) (RealMultipliers.word φ (Q++q.row w))}

namespace Draw
variable (p : Draw q i b s h)


open Disks
open Shield (toll)
open Frame (depth)
local notation "W" => RealMultipliers.word φ
variable {j : Fin (s+1)} {u t : Fin (h+1)}
    {w : Word p.Wheel (m+1)}

variable [Fintype A] (g : Ground F K D I V i r)
variable {R J c H v L : ℕ} {η : ℝ}
open Clock (half)

variable {ε e S α B : ℝ} {M U d : ℕ}

def share (H N : ℕ) (η : ℝ) := η / (((H:ℝ)+1)*((N:ℝ)+1))

def mass (d m H N : ℕ) (η : ℝ) :=
  ((1/2:ℝ)^(d+2))^(m+1) * share H N η / 2

theorem mass_pos (d m H N : ℕ) (pos : 0 < η) : 0 < mass d m H N η := by
  unfold mass share
  positivity

variable (tune : Frame.Recipe g α B η (tick g m) c J M ε e S)
include p tune

theorem mass_lower (o : ℂ) (P Q : List A) (idx : j.val < d)
    (gap : Frame.Gap φ I (P ++ mark i b s j.val) (Q ++ mark i b s j.val) α B (period v))
    (enough : 2*((R:ℝ)+1)*L ≤ ((m:ℝ)+1)*bits ‖r‖) (live : n ≤ L*h)
    (small : tolls g m ≤ n) (early : error g m ≤ n) (pad : J ≤ s)
    (freq : Frequent q φ D R n η) (hn : 1 ≤ n) (short : ∀ a, (q.word a).length ≤ N*n)
    (delay : h ≤ n) (high : Frame.charge φ P + lead g N m R c J*n ≤ v)
    (fine : period U ≤ e*period v) :
    mass d m (tick g m) 1 η ≤ (Scan.law q (m+1)).real
      (successful q φ o (m+1) U (e*period v) (η/8/Walk.scale M) P Q) := by
  let T := successful q φ o (m+1) U (e*period v) (η/8/Walk.scale M) P Q
  have pos : 0 ≤ share (tick g m) 1 η := by
    have := tune.cost
    unfold share
    positivity
  refine le_trans ?_ (p.pay j T pos ?_)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_of_le_one (by positivity) (by norm_num : (1/2:ℝ) ≤ 1)
          (by omega : j.val+2 ≤ d+2)) _) pos) (by norm_num)
  intro w hw
  have hgap : Frame.Gap φ I (p.head P w) (p.head Q w) α B (period v) := by
    rw [head,head,(p.ready_at hw 0).1]
    exact gap
  have keep (t : Fin (h+1)) (k : ℕ) (early : t.val < h/2) (large : J ≤ k)
      (good : Good q φ D η k) (hit : Clock.crossing c (tick g m) v k (p.level φ r P w t)) :
      t ∈ p.success T w := by
    have late : J ≤ p.power w t := by unfold power; omega
    change _ ∈ T ∨ _ ∈ T
    simp only [T,successful,mem_setOf_eq,p.straight P hw early.le,p.straight Q hw early.le,
      p.next P hw early,p.next Q hw early]
    exact tune.pair g q o hgap hit late large good fine
  have visit_all := visit freq (p.level φ r P w) (p.one_tick g P hw)
    (p.reaches g P hw enough live small) (p.room g P hw hn short early high)
    (p.success T w) keep
  have big : (h:ℝ)+1 ≤ (((1:ℕ):ℝ)+1)*n := by
    norm_num
    linarith only [show (h:ℝ) ≤ n by exact_mod_cast delay,show (1:ℝ) ≤ n by exact_mod_cast hn]
  apply (mul_le_mul_of_nonneg_left big pos).trans
  rw [share,←mul_assoc,←div_div,div_mul_cancel₀ _ (by positivity),
    div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr visit_all

end Draw

end CutOverlaps.History.Sets.Scan
