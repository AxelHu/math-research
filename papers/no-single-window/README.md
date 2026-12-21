<!-- 234 geometry -->
# No single dimension rate window for a three-map self-similar set

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/NoSingleWindow.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Preprint 234, AxelHu with Codex. We give a negative answer to [Question 1.7 of Banaji, Rutar and Troscheit](https://doi.org/10.1007/s12220-025-02099-w). For an integer $B\ge6$, use the three maps $x\mapsto(x+a)/B$ with

$$
 a\in\{0,1,\tau\},\qquad \tau=\prod_{j\ge1}(1+B^{-N_j}),\qquad
 N_1=16,\quad N_{j+1}=2^{N_j}.
$$

The system is exponentially separated and fails weak separation. The Hausdorff and quasi-Assouad dimensions are $\log_B3$, while the Assouad dimension is one. For every dimension function, either every member of its rate window gives prescribed dimension at least $\log_B5$, or every member gives upper dimension at most $\log_B5$. Sections 2–5 give a separate proof of this obstruction.

## Several intermediate levels

Write $R=B^{-t}$ and $w(t)=t\psi(R)$. Define $L_1(t)=t$ and $L_{h+1}(t)=\log_2 L_h(t)$ for large $t$. For every $h\ge1$, all fixed positive multiples of $w(t)=L_h(t)^\beta$ with $0<\beta<1$ give both dimensions equal to

$$
 \theta_h=\min\{1,\log_B(2^{h+1}+1)\}.
$$

Theorem 2 confines every window to a single interval $[\theta_i,\theta_{i+1}]$ with $i\ge0$. Increasing $B$ lets three maps require arbitrarily many windows. Theorem 3 computes the transitions when $w(t)\sim cL_h(t)$ and $h\ge2$. At $h=1$, linear widths give $\theta_0$.

For the transitions, a column of delayed copies is an alphabet of integer vectors. Its dimension is computed in Theorem 11 using [the exact quotient entropy formula](https://github.com/AxelHu/exact-overlaps/blob/1585e00d322f1ed7742d7a585b2e1c9f6f0dcb9f/paper/main.tex#L156). The dimension must be capped at each integer chain length before interpolation. At $B=6$, $h=2$ and $c=11/2$ this gives about $0.998634$.

[Addenda on the first rate window and the cost of scheduled writes](README-first-window.md) · [Window checks](../../tools/check_first_window.py) · [Schedule checks](../../tools/check_scheduled_writes.py)

## Verification

The Lean part proves the following results.

* [State](../../formal/NoSingleWindow/State.lean) and [Weights](../../formal/NoSingleWindow/Weights.lean) construct legal columns and give the exact weighted identity for an arbitrary number of injection and holding steps.
* [Position](../../formal/NoSingleWindow/Position.lean) counts active columns and checks when compensations can meet. [Mixed](../../formal/NoSingleWindow/Mixed.lean) constructs, extends and verifies the mixed radix schedules.
* [Chain](../../formal/NoSingleWindow/Chain.lean), [Visible](../../formal/NoSingleWindow/Visible.lean) and [Letters](../../formal/NoSingleWindow/Letters.lean) prove the cardinality of the set of visible letters as defined in the paper, including length zero. The proof counts each fibre once.
* [Window](../../formal/NoSingleWindow/Window.lean) and [Split](../../formal/NoSingleWindow/Split.lean) deduce the obstruction from explicit bounds on a general two-scale function. The local covering bounds for this particular attractor, the transition argument and the dimension theorems about the vector laws are proved in the paper. The library does not establish the analytic dimension results end to end.

Use the repository's pinned Lean environment. The audit checks all ten library modules, including the entry point. Their only permitted axiom dependencies are propositional extensionality, classical choice and quotient soundness.

```sh
lake build NoSingleWindow
lake env lean -t0 -j1 -DwarningAsError=true papers/no-single-window/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/no-single-window/Audit.lean
set -- NoSingleWindow
for file in formal/NoSingleWindow/*.lean
do
  set -- "$@" "NoSingleWindow.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
```

The finite checks use the Python 3.10+ standard library. Run without optimization so that assertions are active.

```sh
for name in check layers schedules irrational_chain chain_carries
do
  python3 -B "papers/no-single-window/checks/$name.py" || exit 1
done
```

The [first delay](checks/check.py) and [layer](checks/layers.py) calculations include exact polynomial identities. The [schedules](checks/schedules.py) test shared columns, nested addresses, partial rows and distinct vectors that merge into a single scalar. The [scalar inequalities](checks/irrational_chain.py) use integer powers after clearing denominators. The [carry checks](checks/chain_carries.py) test conditional residue counts and ambiguous observations.
