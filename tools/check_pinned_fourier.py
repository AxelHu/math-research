"""Exact checks for Section 11 of paper.tex. Run with python3 -B tools/check_pinned_fourier.py."""
from sympy import Matrix, Poly, Rational, cancel, diff, symbols


def check_jet():
    radius, radial, second, cosine, sine = symbols("r B C c s")
    third = second**2 / radial - second / radius
    jet = third * cosine**3 + 3 * (second/radius-radial/radius**2)*cosine*sine**2
    second_rate = radial * sine**2 / (radius**2*cosine**2)
    actual = diff(jet, radius) + diff(jet, second) * second_rate
    k = radius*second/radial
    expected = radial/(radius**3*cosine) * (
        k*cosine**4+(5-k)*cosine**2*sine**2+3*sine**4
    )
    assert cancel(actual-expected) == 0
    print("jet variation with B,w fixed: OK")


def check_branch():
    d, f, b, c, j, y = symbols("d f b c j y")
    rate = y/d * (b/j-1)
    assert cancel((-y-d*rate)*j + b*y) == 0
    actual = b*(-y-f*rate)-c*(-y-d*rate)
    expected = y*b/(d*j) * ((f-d)*j+d*c-f*b)
    assert cancel(actual-expected) == 0
    print("moving root and first variation: OK")


def sylvester_pair(G, H, variable, degree):
    rows = []
    for form in G, H:
        poly = Poly(form, variable)
        assert poly.degree() <= degree
        coefficients = [poly.nth(i) for i in range(degree,-1,-1)]
        for shift in range(degree):
            rows.append([0]*shift + coefficients + [0]*(degree-1-shift))
    return Matrix(rows)


def check_resultant(degree, exponents, points, direction):
    h, v = symbols("h v")
    e, f = direction
    d2, d3 = points
    assert e**2+f**2 == 1

    def terms(point, exponent):
        x, y = point
        X, Y = x+v*y, -y+v*x
        if degree == 4:
            form = exponent*X**4+(5-exponent)*X**2*Y**2+3*Y**4
        else:
            form = X**2+3*Y**2
        return form, Y*(x**2+y**2)**(degree//2)

    F1, Q1 = terms((e,f), exponents[0])
    F2, Q2 = terms((h*e-d2,h*f), exponents[1])
    F3, Q3 = terms((h*e-d3,h*f), exponents[2])
    G = F1*Q2-h*F2*Q1
    H = F2*Q3-F3*Q2
    G0 = G.subs(h,0)
    H0 = H.subs(h,0)
    matrix = sylvester_pair(G0,H0,v,degree+1)
    assert matrix.det() == 0
    variation = sylvester_pair(diff(G,h).subs(h,0),diff(H,h).subs(h,0),v,degree+1)
    first = 0
    for i in range(matrix.rows):
        tmp = matrix.copy()
        tmp[i,:] = variation[i,:]
        first += tmp.det()

    def true_resultant(f1, f2):
        p1 = Poly(f1,v)
        p2 = Poly(f2,v)
        assert p1.degree() == degree
        assert p2.degree() == degree + 1
        return p1.resultant(p2)

    J = F1.subs(v,0)
    b2, b3 = exponents[1:] if degree == 4 else (1,1)
    first_on_root = d2**degree*d3**degree * f*b2/(d2*J) * (
        (d3-d2)*J+d2*b3-d3*b2
    )
    expected = (-d2**(degree+1))**(degree+1)*true_resultant(F1,H0)*first_on_root
    assert first != 0 and first**2 == expected**2, (first,expected)


if __name__ == "__main__":
    check_jet()
    check_branch()
    total = 0
    for degree, exponents in [(4,(2,3,4)), (4,(-3,2,-1)), (2,(1,1,1))]:
        for points in [(2,5), (-2,1), (3,-7)]:
            for direction in [(Rational(3,5),Rational(4,5)),
                              (Rational(-12,13),Rational(5,13))]:
                check_resultant(degree,exponents,points,direction)
                total += 1
    print("collinear Sylvester first variations:",total,"exact checks passed")
