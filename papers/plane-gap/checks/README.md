# Independent finite checks

Run the scripts in this directory with the Python standard library. Assertions should be enabled.

```sh
python3 selected.py
python3 stopped.py
python3 parameters.py
```

**selected.py** enumerates all events of positive probability on a nonuniform eight-point law, including a point of mass zero. It then computes conditional and ordinary information under every origin on a two-dimensional periodic grid. Four independent ternary digits have different laws. The script checks invariance of the conditioned scores under replacement of the known digit, compares the summed variance to the coordinate comparison cost, and tests a different extremal strip in each coarse cell. The unaveraged exponential sums are evaluated by exact rational products.

**stopped.py** uses a similarity of ratio $1/2$ with rotation $(3+4i)/5$ and a similarity of ratio $1/4$ with reflection. It enumerates every possible sequence of stopped prefixes through scale 13. The proxies are either planar cells or first-coordinate cells. Parents, reports, cell weights and the allowed-report cost use rational arithmetic. The targets are assigned using the finite terminal point. Exponential moments and tails are checked at 16 arguments for each observation.

**parameters.py** checks the profile optimization including both endpoints, the powers in the nonlinear resolution step at three regularity exponents, and the rank conditions on a rational grid for
$\phi(u,x,y)=x+x^2/8+(u+i u^2)y$. Here the derivative in $y$ can vanish at $u=0$, while the derivative in $x$ and the joint position-velocity derivative stay invertible.

Logarithms, exponentials and the averaged variance checks use floating-point arithmetic. The scripts check finite identities and examples. The limiting projection and dimension conclusions require the proofs in the paper.
