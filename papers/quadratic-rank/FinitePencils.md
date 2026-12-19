# A sharp finite test for the normalized pencil

This note accompanies [Section 3](paper.pdf) and the [Lean statements](Statement.lean). Let $K$ be a field and let $U,X$ be finite-dimensional $K$-spaces, with $\dim U=u$. The output space $Y$ need not be finite-dimensional. Consider maps $E:U\to U$, $F:X\to U$, $C:U\to Y$ and $D:X\to Y$.

For any set $S$ of more than $u$ distinct scalars the following conditions are equivalent.

1. The operator $B(x)(a,v)=(xa+Ea+Fv,Ca+Dv)$ has rank at most $u$ at every $x\in S$.
2. $D=0$ and $CE^nF=0$ for every $n\ge 0$.
3. The rank bound holds at every $x\in K$.

The implication from the sample to the identities has a short proof by eigenvectors.

## Obstruction from one column

Fix $v\in X$. Put $b=Fv$ and $d=Dv$. At each tested $x$ restrict the last input to scalar multiples of $v$. The resulting map on $U\times K$ has rank at most $u$. Thus there is a nonzero pair $(a,t)$ with

$$
 xa+Ea+tb=0,\qquad Ca+td=0.
$$

If $d\ne 0$, choose a linear functional $\phi$ with $\phi(d)=1$. Then $t=-\phi(Ca)$, so $a\ne0$ and

$$
 [b\,(\phi\circ C)-E]a=xa.
$$

This would supply more than $u$ distinct eigenvalues of a single endomorphism of $U$. Hence $d=0$. Now $Ca=0$. Apply $C$ to the first equation. This replaces $(C,d)$ by $(CE,Cb)$ in the same pair of relations. Iterating gives $CE^n b=0$ for every $n$. No inverse of a sampled pivot appears.

[One-column relation and eigenvectors](../../formal/QuadraticRank/Pencil.lean) · [Iteration](../../formal/QuadraticRank/Powers.lean)

## Converse and sharpness

Let $W=\bigcap_{n\ge0}\ker(CE^n)$. It contains the range of $F$, is preserved by $E$ and is killed by $C$. If $D=0$, the restriction of $B(x)$ to $W\times X$ takes values in $W\times\{0\}$. Its kernel has dimension at least $\dim X$, which proves the full rank bound for all scalars.

For any prescribed finite $S$ of size $u$, take $U=K^S$, $E$ diagonal with entries $-a$ for $a\in S$, $F=C=0$ and $D$ the identity on $K$. The rank bound holds exactly on $S$ while $D\ne0$. In particular the sample size for obtaining the identities cannot be lowered. If $S=K$ this also distinguishes identities in a parameter from equality on every element of a small field.

[Invariant subspace](../../formal/QuadraticRank/Kernel.lean) · [Prescribed samples](../../formal/QuadraticRank/Sharp.lean)

## Application to quadrics

The background chart uses $D=0$, $CF=0$ and $CEF=0$. In the homogeneous chart a distinguished coordinate changes the middle block to $(t,a)\mapsto (r(a),tv_0+Ea)$, the incoming map to $(0,F)$ and the outgoing map to $(c,C)$. The first two conditions are unchanged. The third becomes $CEF+c\,rF=0$, so $rF\ne0$ determines $c$ uniquely. These statements are proved in [Schur](../../formal/QuadraticRank/Schur.lean).

The tests here apply to a fixed linear pencil. Choosing a normalization point for a multivariable Jacobian is a separate polynomial interpolation step in the paper.
