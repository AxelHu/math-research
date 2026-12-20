# Two tests for the translation argument

Run the following in this directory with Python 3.10 or newer.

```bash
python3 check-guards.py
```

The checks use the standard library and exact integers. They test two
possible shortcuts in Sections 5 and 6. The first removes the common
transverse directions. The second replaces the least Taylor order by a
fixed cutoff. Both shortcuts fail. The script checks instances of the
families below and does not prove the general results in the paper.

## One exceptional rotation

Use $\mathbb R^3=\mathbb C\oplus\mathbb R$ and ratio $1/2$ throughout.
Write $a=2+i$, $b=2\bar a$ and $\lambda=a/b$. Let $U$ multiply the
complex plane by $a/\bar a$ and fix the last axis. The half-turn $V$
about the first axis conjugates in the plane and negates the last
coordinate. Thus $VUV=U^{-1}$. Letters with rotation $U$ have all
Gaussian digit translations with both coordinates of absolute value at
most 5. We use the zero digit on $V$. One may add a zero-translation
copy of $U$ around the first axis to make the closed rotation group
$\mathrm{SO}(3)$, and one letter translating in the last coordinate
to make the affine span full. Indeed the rotation angle of $U$ is an
irrational multiple of $\pi$ since the nonintegral sum $6/5$ of an
eigenvalue and its reciprocal cannot be a rational algebraic integer
if the eigenvalue is a root of unity. The two full circles generate
the rotation group by the Euler angle decomposition.

Consider two runs of $n$ letters with rotation $U$, separated by
$\ell=n/10$ letters $VU^{\ell-1}$ with zero digits, for $20\mid n$.
This spacer is the concatenation of two guards of length $n/20$.
Identical initial and terminal guards may also be added. Define

$$
 x=\frac{2\bar a^{\ell-1}}{a^{n-2}},\qquad
 z=\lambda^n x,\qquad y=-\frac{2^{\ell+1}}{\bar a^{n-\ell-1}}.
$$

The runs can be chosen to give translations $z$ and $y$. Indeed both
have modulus at most one, and multiplication by $b^{n-1}$ gives the
Gaussian integers $a^2\bar a^{\ell-2}$ and $-2^{n+\ell}\bar a^\ell$.
To represent $v=C/b^k$, $k>0$, round to the nearest Gaussian integer,
then add one of $0,\pm1,\pm i$ to get $d$ with $C-db^k\equiv0\bmod a$.
These corrections give the five residues and $b$ is invertible modulo $a$.
The new input $(v-d)/\lambda$ has denominator dividing $b^{k-1}$ and
modulus at most $2(1+1/\sqrt2)$. All rounded and corrected digits have
both coordinates of absolute value at most 5. At $k=0$ take the last
digit as it stands.

The total translation vanishes exactly since

$$
 z+\tfrac12\lambda^n\overline{\lambda^{\ell-1}y}=0.
$$

This gives the same full map as using zero digits on both runs.
The products in each run have unchanged linear parts. At the prime
$a$ the input state after the first run is $x$ of order $2-n$.

In the basis $x_1+i x_2,x_1-i x_2,x_3$ at that prime, rotation $U$ is
diagonal with expansion factors $5,1,1/5$ in decreasing order, while
$V$ exchanges the two plane coordinates. The ratio $1/2$ is a unit.
The exponents of the $U$ law are $\log_2 5,0,-\log_2 5$. Every interval
of the displayed spelling satisfies the exterior upper bounds, including
for the inverses. Each individual guard and run has exterior log norms
within $\log_2 5$ of its prescribed totals in every degree. Across the
flip the two expanding lines are exchanged. The top exterior norm in
degree two for both runs and the spacer together is $5^{\ell-1}$,
instead of a bounded fraction of $5^{2n+\ell-1}$. This violates precisely
the required transverse estimate. The construction does not use the
outer words that enforce a common projective ball.

## Taylor orders cannot be bounded in advance

Let $J_i v=e_i\times v$ for the cyclic basis of $\mathbb R^3$. Use
the rational rotation family

$$
 C_i(t)=I+\frac{2t J_i+2t^2J_i^2}{1+t^2}.
$$

Take a transcendental real parameter, allow each rotation and its
inverse as separate letters, and also allow the identity. All letters
have contraction ratio $1/2$. Use zero translations apart from one
identity-rotation letter with translation $e_2$. For specialization
at $t=0$ we can include two constant irrational rotations about
distinct coordinate axes as above, so the specialized rotation group
still has full span on the irreducible summands.

Set $W_{0,i}=C_i$ and $W_{k+1,i}=[W_{k,i+1},W_{k,i+2}]$ using
$[P,Q]=PQP^{-1}Q^{-1}$ and cyclic subscripts. Each word has $4^k$
letters. The relation $[J_{i+1},J_{i+2}]_{\mathrm{Lie}}=J_i$ gives

$$
 W_{k,i}=I+2^{2^k} t^{2^k} J_i+O(t^{2^k+1}).
$$

Indeed the first difference of the group commutator from the identity
is obtained by multiplying $PQ-QP$ by $P^{-1}Q^{-1}$. This doubles
the order at every step.

Make a run of the $W_{k,1}$ letters, the translating letter, and the
reversed inverse rotations of the first part. Compare with a run
using idle letters in the two outer portions. The full linear
products agree. The translation difference is

$$
 2^{-4^k}(W_{k,1}-I)e_2 .
$$

Its order at zero is exactly $2^k$ although the alphabet is fixed.
With run $k$ first and run $k-1$ second, the earliest nonzero
translation and the earliest nonzero coefficient of least total degree
belong to different runs. Tail padding with idle letters equalizes
the two lengths without changing the differences.

The script multiplies truncated series through degree 66, checking
orthogonality and the predicted leading coefficients directly for all
three axes. It makes no assertion that the displayed nonzero differences
give a collision with all guards present. The small-order estimate under
a collision in Section 6 uses the function-field valuations before
passing to the specialized number field.
