namespace SharpChain

universe u v

variable {X : Type u} {Y : Type v}

/-- No complete rectangle with two different vertices on each side. -/
def FourFree (R : X → Y → Prop) : Prop :=
  ∀ ⦃x x' : X⦄ ⦃y y' : Y⦄, R x y → R x y' → R x' y → R x' y' → x = x' ∨ y = y'

end SharpChain
