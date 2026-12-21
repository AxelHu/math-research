"""Independent exact checks for equations in the high-pin supplement.

Requires Python 3 and SymPy. All polynomial identities use exact arithmetic.
These identities do not verify the entropy, reflection or equality arguments.
"""
from sympy import Integer, Rational as Q, cancel, factor, sqrt, symbols, together

s, r, p, delta, rho, h, w = symbols("s r p delta rho h w")
lam = p - 2*s
t = r + delta
sigma = (t - p + r - 1) / r
nu = 1 - sigma
D = sigma - delta
b1 = r - 1 - s
c1 = p - r + 2 - s
tau = symbols("tau")
eta = tau * sigma / (c1 * nu)
xi = ((r+1) * tau - D) / nu
A = r + (1-tau)*lam - xi
z = (w+r*h)/(r+1)
ex, F, U, V, b = symbols("ex F U V b")
M = (rho + ex + F)/2
Ww = nu*w + U - F/r
Wh = nu*z - F/r + U/(r+1) + V
Wb = b-M


def verify(label, left, right):
    difference = cancel(together(left - right))
    if difference != 0:
        raise AssertionError((label, factor(difference)))
    print("OK", label, flush=True)


# Three constraints on gamma=(r+1)*tau after taking the convex combination.
verify("weight sum", 1-eta-tau, 1-tau*(sigma+c1*nu)/(c1*nu))
verify("U coefficient", (1-xi)/(r+1)+tau-eta*(b1-c1),
       (1-delta-(r+1)*tau*b1*sigma/c1)/((r+1)*nu))
verify("monotonicity", r*tau-xi, (D-tau*(1+r*sigma))/nu)
verify("strict residual on F",
       A/2 - (1-xi+tau+(1-tau)*(lam+1))/r - ((r-1)/2-1/r),
       (1-xi+(1-tau)*lam)*(r-2)/(2*r))

prefix = c1*nu*w - (b1-c1)*U - (lam+1)*F/r
mid = Ww - r*(M-h+Wh) + lam*Wb
lhs = (-D*z + U/(r+1) + V + eta*prefix + tau*mid)
rhs = (-tau*r/2 + ((r+1)*tau-D)*z + r*tau*(Q(1,2)-M-Wh)
       + tau*lam*Wb + (1/(r+1)+tau-eta*(b1-c1))*U + V
       - (tau+eta*(lam+1))*F/r)
verify("two simultaneous charges", lhs, rhs)
reduced = (lhs - (r*tau-xi)*(Q(1,2)-M-Wh)
           - ((1-xi)/(r+1)+tau-eta*(b1-c1))*U)
budget = ((r+lam)*M-lam/2+(t-1-p/2+lam/2)*(1-2*b)
          - F/r + reduced - (1+lam/2-ex))
final = ((1+A/2)*ex + (1-xi)*V + (2*(t-1-p/2)+(1-tau)*lam)*(Q(1,2)-b)
         + (A/2-(1-xi+tau+eta*(lam+1))/r)*F
         + (r*(1-tau)-2-lam-A*(1-rho))/2)
verify("final inequality", budget, final)
margin = r*(1-tau)-2-lam-A*(1-rho)
previous = (r+lam)*rho-2-2*lam-D*(1-rho)/nu
verify("exact gain", margin-previous, tau*((r+1+lam*nu)*(1-rho)/nu-r))
a0, b0, y0 = s-1, r+s-p-1, 1-rho
poly = (2*r+lam-1)*y0**2 + ((r+lam-2)*a0+(r-1)*b0)*y0-a0*(a0+b0)
verify("previous uncapped quadratic", (previous*(s-rho)).subs(delta,rho-b0), -poly)

cuts = [c1*nu/(sigma+c1*nu), (1-delta)*c1/(b1*sigma*(r+1)), D/(1+r*sigma)]


def check_example(dim, source, pin, winner=None):
    rank = int(pin)
    values = {p: Integer(dim-1), r: Integer(rank), s: source,
              rho: source+pin-dim, delta: pin-rank}
    bounds = [factor(x.subs(values)) for x in cuts]
    assert 0 < values[rho] < 1 and source > 1
    assert 2*rank-dim+1 >= 3 and D.subs(values) > 0
    chosen = min(bounds)
    if winner is not None:
        assert chosen == bounds[winner] and bounds.count(chosen) == 1
    values[tau] = chosen
    for c in (eta, 1-eta-tau, (1-xi)/(r+1)+tau-eta*(b1-c1), r*tau-xi,
              1-r*tau, A/2-(1-xi+tau+eta*(lam+1))/r):
        assert factor(cancel(c.subs(values))) >= 0
    new = factor(cancel(margin.subs(values)))
    old = factor(cancel(previous.subs(values)))
    assert old < 0
    print("d", dim, "s", source, "t", pin, "old", old, "new", new)
    return new


verify("dimension four endpoint",
       check_example(4, Q(3,2), (31+sqrt(1201))/20, 0), 0)
verify("dimension six endpoint",
       check_example(6, Q(5,2), (89+sqrt(641))/28, 2), 0)
verify("below the half-rank threshold",
       check_example(4, Q(149,100), Q(331,100)), Q(17637,443650))
verify("dimension four interior", check_example(4, Q(3,2), Q(329,100)), Q(251,10580))
verify("dimension six interior", check_example(6, Q(5,2), Q(409,100)), Q(917,30900))
