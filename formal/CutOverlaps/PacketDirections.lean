import CutOverlaps.PacketMoment

/-! From the independence of the product sample to exact second
moments in every direction, including zero-variance directions. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Narrow
variable {K E : Type*} [Fintype K] {m : ℕ} {p : Fin m → Law E}

theorem eval_integral (i : Fin m) (g : Fin (p i).size → ℝ) :
    (∫ x, g (x i) ∂Narrow.copies p) = ∑ a, (p i).weight a * g a := by
  have push : MeasurePreserving (fun x : Samples p => x i) (Narrow.copies p) (p i).mass :=
    measurePreserving_eval (fun j => (p j).mass) i
  have h : (∫ a, g a ∂(Narrow.copies p).map (fun x => x i)) = ∫ x, g (x i) ∂Narrow.copies p :=
    integral_map push.measurable.aemeasurable (Integrable.of_finite (f := g)).aestronglyMeasurable
  rw [push.map_eq,(p i).integrate] at h
  exact h.symm

theorem orthogonal (y : ∀ i, Fin (p i).size → ℝ)
    (h : ∀ i, ∑ a, (p i).weight a * y i a = 0) {i j : Fin m} (hne : j ≠ i) :
    (∫ x, y i (x i) * y j (x j) ∂Narrow.copies p) = 0 := by
  have hr : rectangle p Set.univ := fun _ _ _ _ _ => Set.mem_univ _
  have ha := Narrow.factor p hr i (fun x => y i (x i)) (fun x => y j (x j))
    (fun x z => by simp [replace]) (fun x z => by simp [replace,hne]) id id
  simp only [id_eq,probReal_univ,one_mul,setIntegral_univ] at ha
  rw [ha,eval_integral i (y i),h i,zero_mul]

theorem sum_squares (y : ∀ i, Fin (p i).size → ℝ)
    (h : ∀ i, ∑ a, (p i).weight a * y i a = 0) :
    (∫ x, (∑ i, y i (x i))^2 ∂Narrow.copies p) = ∑ i, second (p i).weight (y i) := by
  simp only [pow_two,sum_mul,mul_sum]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),
    sum_eq_single i (fun j _ hne => orthogonal y h (i := j) (j := i) (Ne.symm hne)) (by simp)]
  simp only [←pow_two]
  exact eval_integral i (fun a => (y i a)^2)

theorem projected_second {V : Terms p K} {σ : K → ℝ} (hc : centred V)
    (hd : diagonal V σ) (t : K → ℝ) :
    (∫ x, (arg t (packetSum V x))^2 ∂Narrow.copies p) = ∑ j, (σ j*t j)^2 := by
  simp_rw [spread]
  exact (sum_squares (projected V t) (hc t)).trans (hd t)

theorem axis_second {V : Terms p K} {σ : K → ℝ} (hc : centred V)
    (hd : diagonal V σ) (j : K) :
    (∫ x, (packetSum V x j)^2 ∂Narrow.copies p) = (σ j)^2 := by
  have h := projected_second hc hd (fun l => if l = j then 1 else 0)
  simpa [arg,ite_mul,mul_ite,ite_pow] using h

end CutOverlaps.Dictionary.Packet
