import CutOverlaps.PacketProducts

/-! Concavity of an entropy increment in the form required for
averaging a different model of every history cell. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells Transfer
variable {K F : Type*} [Fintype K] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (D : Cells F) (X : F → Space K)

def localValue (x : F) := Kernel.sample P (D.atPoint x)

def localH (n : ℕ) (x : F) :=
  H (localValue P D x).mass n (fun y => X ((localValue P D x).value y))

theorem mean_localH (n : ℕ) :
    (∫ x, localH P D X n x ∂P) =
      entropy P Set.univ (observation n X) D := by
  simp only [localH,as_mesh,localValue]
  exact Kernel.expected D P (fun y => mesh (2^n) (X y))

theorem mean_increment (u k : ℕ) :
    (∫ x, (localH P D X (u+k) x - localH P D X u x) ∂P) ≤
      increment P u k X := by
  rw [integral_sub Integrable.of_finite Integrable.of_finite,mean_localH,mean_localH,
    increment_eq]
  have h := Shared.signal P (observation (u+k) X) D (observation u X)
  linarith only [h,entropy_mono P MeasurableSet.univ (observation (u+k) X) (D.snd (observation u X))]

theorem averaged_bound (u k : ℕ) (g : F → ℝ)
    (bound : ∀ x, 0 < P.real (D.atPoint x) →
      g x ≤ localH P D X (u+k) x - localH P D X u x) :
    ∫ x, g x ∂P ≤ increment P u k X := by
  apply le_trans _ (mean_increment P D X u k)
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  filter_upwards [Kernel.live D P] with x hx
  exact bound x hx

theorem realised_bound {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Fintype T] {Q : Measure T} [IsProbabilityMeasure Q] {f : T → F} {x : F}
    (live : 0 < P.real (D.atPoint x)) (law : localLaw P (D.atPoint x) Q f) (u k : ℕ) :
    localH P D X (u+k) x - localH P D X u x = increment Q u k (fun y => X (f y)) :=
  local_increment (sample_law P _ live) law u k X

end CutOverlaps.Dictionary.Packet
