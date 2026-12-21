"""Independent low-order checks for equal-atom stability, Sections 3--10."""
from sympy import (
    Matrix, Poly, Rational as Q, S, binomial, cancel, diff, expand,
    symbols
)

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def eq(a, b):
    assert cancel(a-b) == 0, (a,b)


def trunc(expr, variable, degree):
    p = Poly(expr, variable)
    return sum(p.nth(i)*variable**i for i in range(degree+1))


def forcing(P, s, E, G, U, H):
    # Cubic homogeneous form in the six arguments.
    return (E*(s**2 + s*P/3 + P**2/3 + E*P/2
               + H*(3*s-P)/4 + H**2/6)
            + G*P*(7*s/3+P+H/2) + 5*U*P**2/3)


def cubic_from_update():
    a, s, E, G, U, H = symbols("a s E G U H")
    lam = 1-a*s
    # Newton identities for the power sums of the ratios.
    l2 = s**2-2*E
    l3 = s*l2-E*s+3*G
    l4 = s*l3-E*l2+G*s-4*U
    # Multiplication by lambda before extracting mass coefficients.
    new_s = lam*s-a*(s-l2)
    new_H = H*(1+a**2*E+a**3*(s*E+G))
    new_l2 = (lam-a)**2*l2+2*(lam-a)*a*l3+a**2*l4
    new_E = (new_s**2-new_l2)/2
    new_C1 = (new_s-lam+new_H)/2
    new_C2 = new_E/3 + new_C1*(new_s-lam+2*new_C1)/6
    fourth_log = E*s**2+2*s*G+U-E**2/2
    val = fourth_log+expand(new_C1).coeff(a,3)+expand(new_C2).coeff(a,2)
    eq(val, forcing(S.One,s,E,G,U,H))
    print("Cubic forcing recovered from the two lower coefficients")

    m, l = symbols("m l")
    p = symbols("x0:5")
    F = forcing(*p,0)
    from sympy import expand_func
    base = {p[i]:expand_func(binomial(m,i)) for i in range(5)}
    num = sum(diff(F,p[i]).subs(base)*expand_func(binomial(l,i)) for i in range(5))
    quotient, rem = Poly(num,l).div(Poly(2*m+l,l))
    eq(quotient.nth(3),Q(5,72))
    eq(quotient.nth(2),(m-1)/4)
    eq(rem.nth(0),-3*m**2*(m-1)*(3*m+1)/8)
    for n in (2,3,4,5):
        def finite_difference(start):
            return sum((-1)**i*binomial(n,i)*quotient.eval(start+i) for i in range(n+1))
        tail = -finite_difference(m)/n
        gap = (-1)**(n+1)*finite_difference(m-n)/n
        eq(tail,{2:(1-11*m)/24,3:Q(5,36)}.get(n,0))
        eq(gap,{2:-11*(m-1)/24,3:-Q(5,36)}.get(n,0))
    print("Cubic division and both finite differences")


def triple_limits():
    D, P, q, B, C = symbols("D Pi q B C")
    t, w = symbols("t w")
    gaps = t**2+t*(1-t)*D*w+(1-t)**2*P*w**2
    tail = (1+q*w*(t-1)+(q**2-B)*w**2*(t-1)**2/2
            +(q**3-3*q*B+2*C)*w**3*(t-1)**3/6)
    gen = trunc(gaps*tail,w,3)
    # Compute derivatives and integrate with respect to the integration
    # variable. Truncate in w before each product in the cubic expression.
    p = [t**i*diff(gen,t,i)/S([1,1,2,6,24][i]) for i in range(5)]
    H = gen.subs(t,0)
    # Quotient ring w^4=0 via sparse polynomial arithmetic.
    from sympy import ring, QQ
    R, *entries = ring("w,t,D,Pi,q,B,C",QQ)
    def compact(poly):
        return R.from_dict({i:v for i,v in poly.items() if i[0]<=3})
    alg_p = [R.from_expr(entry) for entry in p]
    alg_h = R.from_expr(H)
    poly = compact(forcing(*alg_p,alg_h))
    assert all(i[1]>0 for i in poly)
    by_weight = [0 for _ in range(4)]
    for mon, coeff in poly.items():
        d, e, *powers = mon
        term = S(coeff)/e
        for v,k in zip((D,P,q,B,C),powers):
            term *= v**k
        by_weight[d] += term
    reference = [Q(11,54), D/405+22*q/81,
                 D**2/810+37*D*q/405-3*q**2/16+11*P/360-3*B/16,
                 2*D**3/3645+37*D**2*q/1215-7309*D*q**2/34020
                 +931*q**3/5832+(D/216-11*q/540)*P+(2*q/9-809*D/3780)*B+7*C/216]
    denominator = (3-D*w+q*w)**2*(1-D*w+q*w+H)/2
    target = sum(row*w**i for i,row in enumerate(reference))
    for i, actual in enumerate(by_weight):
        eq(actual,expand(denominator*target).coeff(w,i))
    print("All shape monomials through weight 3, including mixed gap-tail terms")

def double_coefficients():
    r = symbols("r")
    v = r/2
    l = 1-v
    e = 1-r
    T = r*l

    def solve(p, multiplier, forcing):
        result = 0*r
        origin_slope = diff(multiplier,r).subs(r,0)
        for k in range(p+1):
            # Multiply by l^2 to work in the polynomial ring.
            difference = forcing+multiplier*result.subs(r,T)-result
            poly = Poly(cancel(l*l*difference),r)
            assert all(poly.nth(i)==0 for i in range(k+1))
            result += r**k * poly.nth(k+1)/(Q(k,2)-origin_slope)
        return result

    M = solve(5,e,r/l)
    M_new = M.subs(r,T)
    derivative = diff(M,r).subs(r,T)
    f = solve(4,e/l,v*e/l**2-v*e*M_new/l)
    g = solve(4,e**2/l,v**2*(2-v)/l**2-2*v**2*e*derivative)
    eq(trunc(M,r,3),1+r/3+5*r**2/24+37*r**3/240)
    rows = Matrix([[f.coeff(r,k),g.coeff(r,k),-Q(k,2)*M.coeff(r,k)]
                   for k in range(2,5)])
    assert rows == Matrix([[Q(1,24),Q(1,5),-Q(5,24)],
                           [Q(3,160),Q(39,160),-Q(37,160)],
                           [Q(1,720),Q(797,2880),-Q(343,1440)]])
    assert rows.det()==Q(91,1382400)
    print("Two leading atoms, drift and determinant",rows.det())
    P2 = trunc(M,r,2)
    shape = 1/(8*l)+(25-5*r)/96
    eq(r/l+e*P2.subs(r,T)-P2,r**4*shape)
    assert (4*shape+r*diff(shape,r)).subs(r,Q(1,2)) < Q(5,3)
    # Direct check of the integral source via its t derivative at fixed r.
    t = symbols("t")
    h = r/(2-r)
    tp = (1-h)*t+h*t**2
    eq(T.subs(r,r*(1-t)),T*(1-tp))
    eq(r*(r*(1-t))/(4*(1-r*(1-t)/2)),h/(1+h*t)-r/2)
    print("Endpoint residual and double generating transform")


def check_moment_endpoints():
    k,d = symbols("k d",positive=True)
    x=(1+d)/(k+1)
    y=1-k*x
    s=(1+k*d**2)/(k+1)
    eq(k*x**2+y**2,s)
    lower=3*s/(k+1)-2/(k+1)**2-k*(k-1)*d**3/(k+1)**2
    eq(k*x**3+y**3,lower)
    print("Moment interval and occupancy formulas")


if __name__=="__main__":
    cubic_from_update()
    double_coefficients()
    triple_limits()
    check_moment_endpoints()
