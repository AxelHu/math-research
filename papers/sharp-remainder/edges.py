"""Rational signs for the scalar comparison and two outer edges.
The coefficient lists P0, P1 are identical to those of Preprint 191.
"""
from math import comb
from sympy import QQ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("Enable assertions")

R, x, t = ring("x t",QQ)
eps = QQ(1, 10**8)
third = QQ(1,3)
half = QQ(1,2)
P0 = (
    2083333333333375, 1541666666634167, 1190972226342317, 894841068799686,
    610310029615043, 335918622359944, 98268437220073, -66674432848877,
    -104099199109676, -36138061357634, -47785440006925, 574096452438952,
    -625769238274228, 219906128014800,
)
P1 = (
    2037037037037893, 1574074073403595, 1333333420053340, 1138541556268547,
    908894783888763, 602808412942069, 251611814678286, -247063855973621,
    211320007179848, -1757869386001856, 3154421839058041, -1478109572048294,
    -466910988006769, 482069320329485,
)
coeffs = (P0, P1)


def P(z, i=0):
    out = R.zero
    for a in reversed(coeffs[i]):
        out = out*z + a
    return 1 + z/3 + z**2*out/10**16


def exact(p,q):
    a,b = p.div(q)
    assert not b and a*q == p
    return a


def certify(tag,p,extra=(0,0)):
    a,b = [n+k for n,k in zip(p.degrees(),extra)]
    # Unnormalized Bernstein coefficients.
    vals = [[sum((v*comb(a-i,u-i)*comb(b-j,w-j) for (i,j),v in p.items()
                  if i<=u and j<=w), QQ.zero) for u in range(a+1)] for w in range(b+1)]
    key = min((v,u,w) for w,row in enumerate(vals) for u,v in enumerate(row))
    print(tag, "degrees", a,b, "minimum positive at", key[1:])
    assert key[0]>0

def across(p):
    return p.compose(x,(1+x)/2)


def scalar():
    # The slope 5/12 - 7 eps allows for the derivative error of P0.
    v=P(x)
    slope=QQ(5,12)-7*eps
    certify("small slope",exact(v.diff(x)-6*eps*x-third-slope*x,x).compose(x,x/2))
    certify("first half",exact(1-(1-x/2)*(v+2*eps*x*x+x/6),x*x).compose(x,x/2))
    l=1-x/2
    y=x*l
    m_hi=P(y)+2*eps*y*y
    dm_lo=v.diff(x).compose(x,y)-6*eps*y
    derivative=1+l*l*((1-x)**2*dm_lo-m_hi)
    certify("large slope",across(derivative-l*l*(third+slope*x)))
    certify("large crossing",across(derivative+l*l/6-half))
    # On the small leader edge the argument remains in [0,3/8].
    q=exact(P(x,1)-1-x/3,x*x)
    interval=QQ(3,8)*x
    certify("small leader value", (QQ(1,3)-2*eps-q).compose(x,interval))
    # For a derivative bound of f1 use (m1'-1/3)/x-2*f1.
    certify("small leader scaled slope", (x*(QQ(3,4)-q.diff(x))+eps).compose(x,interval))


def chord():
    # t is the relative difference of the two leaders in the limiting law.
    r=x
    R0=1-r/2
    v=r*R0
    u=r*(1-r*(1-t*t)/2)
    rho=1-r*(1-t*t)/2
    a,b=r*(1+t)/2,r*(1-t)/2
    lam=1-b
    K=1-u/2
    m=P(v)+2*eps*v*v
    slope=third+(QQ(5,12)-7*eps)*v
    shifted=m+(u-v)*slope
    n=2*a*rho*K*R0
    n+=(1-r)*(1-a)*R0*((rho-t)*K*shifted+t)
    n-=lam*rho*K*((1-t)*(r+R0*(1-r)*m)+t)
    certify("outer chord",exact(n,r**3*t*(1-t)*(1-r)))


def small():
    r=x
    j=(2+t)/3
    b=r*j
    lam=1-b
    k=j*(2*j-1)/2
    den=lam*(lam+r*r*k)
    L=exact(1-b*b/2-(1+2*b)*den,r*r)
    rest=(1-2*j)/3+k+j*(2*j-half)
    cost=lam**2*(1+11*eps)+3*r*lam**3/4
    certify("small leader derivative",L+den*(rest-cost))


if __name__=="__main__":
    scalar()
    chord()
    small()
