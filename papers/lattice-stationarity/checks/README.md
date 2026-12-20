# Arithmetic examples

Use Python 3.11 or newer with the standard library. Keep assertions enabled.

```sh
python3 frames.py
python3 quartic.py
```

## Framed maps

The four maps have ratio $1/2$ and rotations
$\operatorname{diag}(R,SC^j)$, $j=0,1,2,3$, where $R$ has first column
$(3/5,4/5)$, $C$ is a quarter turn and $S$ is reflection in the first
axis of the second plane. The rotations on the last plane generate
the eight symmetries of a square. The square of the first rotation
has dense powers on the first plane since $2\cos(\arg R)=6/5$ is
not an algebraic integer. Thus the identity component acts as the
full circle on the first plane and fixes the second pointwise.

The script verifies noncommutation, full affine span by translations
of equal-linear-part loops, and the failure of projecting letters
before the finite action. It removes coordinate three after taking
the action. It checks every ordered pair of length-four root loops
with a fixed four-letter guard. All comparisons use integer numerators
with common denominators.

## Quartic exact overlap

Write $P=X^4-X^3-X^2-X+1$, $t=X+X^{-1}$, and
$t_\pm=(1\pm\sqrt{13})/2$. The script forms
$z=(t-2)^l X^{-j}$ in $\mathbb Z[X]/(P)$ and finds a polynomial
$A$ of length $N$ with coefficients of absolute value at most two
representing $z$. Since $z(X^{-1})=X^{2j}z(X)$, the reversed
coefficients followed by $2j-1$ zeros and the negatives of the
original coefficients give a zero sum. Both runs have nonzero sums.

Decimal arithmetic proposes rounded coefficients by following the
neutral directions. The script verifies every equality and inequality
about the actual digits and maps in the quartic order using integers.
It also inserts a common nonconstant guard when its length permits.
The six examples illustrate the construction. The all-length assertion
is proved in Section 6.
