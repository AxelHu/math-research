# Orthogonal projection from full product sources

The two [product conclusions](../../formal/ConditionalPowers/ProductProjection.lean)
use the same positive Bernoulli weights, coding maps and duration data.
Each factor is taken in the affine span of its coded set. The domain of
the analytic observation is open and preconnected. In addition to these
geometric data, the hypotheses include the source, image and projected
local dimensions, lower semicontinuity of the two projected dimension
functions, and the rank and cost relations. Write $t>k$ for the image
dimension, $r=q+k$ for the maximum derivative rank, and $b=k(m-k)$.

## Shared inputs

For ordinary linear maps use the coordinate set $\mathrm{Fin}(k)$.
For the joint map with an extra row use
$\mathrm{Option}(\mathrm{Fin}(k))$. The two calls to
[the grid theorem](../../formal/ConditionalPowers/ProjectionInputs.lean)
give both stopping-frame identities and both uniform grid estimates.
The two chart semicontinuity assertions follow by continuous
composition. Compact coding and finiteness of the alphabets supply
the radius and duration bounds. The zero-cost whole-space test gives
$t\le r$, so $q\ge1$.

These same data enter both the [full plane law](../../formal/ConditionalPowers/OriginalGrassmannProductLaw.lean)
and the [single approximant theorem](../../formal/ConditionalPowers/OriginalApproximantProductLaw.lean).
The affine spans imply the required nonconstancy on the coded product.
Analytic nullity and Borel Frostman extraction are proved within the
source results. The actual projection law has a decomposition into
regular projected cylinder measures and both exact conditional dimensions.
A countable Schubert union and a Borel remainder cover its failures, with
respective dimensions at most $b+k-\lceil t\rceil$ and $b-q$.

## Products chosen after the threshold

The [set theorem](ProductProjectionStatement.lean) starts with only
$\dim_H S\le t$. For every $k\le a<t$ it asks for a full product
model of image dimension $u>a$ with positive mass on a Borel subset
of $S$. The model may depend on $a$, with a common maximal derivative
rank $r$. Neither a preselected approximating sequence nor a single
extremal model is required.

The mass distribution estimate on each inner subset forces
$\dim_H S\ge u$, hence equality $\dim_H S=t$. Applying the
[set transfer](SetProjections.md) gives positive projected volume and
exact Lebesgue essential supremum $t-k$ over the projected set outside
the same exceptional cover. The theorem still requires existence of
the indicated product models. An unrestricted Frostman measure alone
does not supply their source structure.
