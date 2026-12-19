import OrbitImages.Flags.Gap

/-! Finite rank data imply actual attainment. These elementary
closures apply to the objective at a fixed parameter, with no topology
on the set of competing subspaces. -/

open Set

namespace OrbitRange

variable {X A B C : Type*} {f : X → A} {g : X → B}

theorem finite_combine (hf : (range f).Finite) (hg : (range g).Finite)
    (op : A → B → C) : (range fun x => op (f x) (g x)).Finite := by
  apply ((hf.prod hg).image (fun p => op p.1 p.2)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨(f x,g x),⟨mem_range_self _,mem_range_self _⟩,rfl⟩

theorem finite_const (a : A) : (range fun _ : X => a).Finite :=
  (finite_singleton a).subset (by rintro _ ⟨_,rfl⟩; exact mem_singleton _)

theorem finite_nat (n : ℕ) (f : X → ℕ) (hf : ∀ x, f x ≤ n) :
    (range fun x => (f x : ℝ)).Finite := by
  apply ((finite_Iic n).image (fun k : ℕ => (k:ℝ))).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨f x,hf x,rfl⟩

theorem finite_min {f : X → ℝ} (hf : (range f).Finite) (P : X → Prop)
    (hp : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  have h : (f '' {x | P x}).Finite := hf.subset (image_subset_range _ _)
  obtain ⟨x,hx⟩ := hp
  obtain ⟨_,⟨a,ha,rfl⟩,hm⟩ := Set.exists_min_image _ id h ⟨_,x,hx,rfl⟩
  exact ⟨a,ha,fun y hy => hm _ ⟨y,hy,rfl⟩⟩

open OrbitFlags OrbitImages.ConnectedRank
variable {L : Type*} [Lattice L] [BoundedOrder L]

theorem finite_dim (r : Rank L) (a : X → L) : (range fun x => r.dim (a x)).Finite :=
  finite_nat (r.val ⊤) _ (fun _ => r.strict.monotone le_top)

theorem finite_pair (r : Rank L) (s : ℝ) (a b v : X → L) :
    (range fun x => pair r (a x) (b x) s (v x)).Finite := by
  have hw := finite_combine (finite_dim r a) (finite_dim r b) (fraction s)
  have hu := finite_combine (finite_const (X := X) (1:ℝ)) hw (· - ·)
  exact finite_combine (finite_combine hu (finite_dim r (fun x => v x ⊓ a x)) (· * ·))
    (finite_combine hw (finite_dim r (fun x => v x ⊓ b x)) (· * ·)) (· + ·)

end OrbitRange
