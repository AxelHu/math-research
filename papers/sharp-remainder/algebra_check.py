"""Independent symbolic checks for the interior derivative estimates in paper.tex.

Run with Python 3.10+ and SymPy. This file is supplementary.
The interval proof check_partials.py uses only the standard library.
"""
from sympy import Rational as Q, Symbol, cancel, diff, log, symbols, together

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def check(description, expression):
    assert cancel(together(expression)) == 0, description
    print("OK", description, flush=True)


r, y, u, z, t = symbols("r y u z t")
j = 1-y
b = r*j
lam = 1-b
v = u+2*y-1
k = u*z/2
e = r**2*k
gamma = r*v/(2*lam)
d = 1-gamma
c = 2*y*j+u*z
rho = 1-r*c
x = r*rho
sigma = 1-r*z*d
q = u*sigma/rho
w = v*(1+e/lam)/rho
S = sigma*rho
L = r*k/lam
T = c+z*d*rho
B = v*(7*j-y+2*u)/(12*lam)+y/3
slope = 1+d+d**2
tau = (log(1+e/lam)/e-1-b)/r**2+B+k*slope/3
A = z*((7*j-y+2*u+2*v-3*z/(lam+e)-2*k*r*(1+2*d))/(12*lam)
       +z*slope/6)
K = 1/(4-2*r)

check("T", T-(1-S)/r)
check("q-u", q-u-r*u*(c-z*d)/rho)
check("q_z", diff(q,z)-r*u*(q-d)/rho)
check("q_u", diff(q,u)-(sigma+u*diff(sigma,u)+q*r*z)/rho)
check("w_z", diff(w,z)-r*u*(w+gamma)/rho)
check("w_u", diff(w,u)-(1+e/lam+v*diff(sigma,u)+w*r*z)/rho)
check("z tau derivative",
      diff(z*tau,z)-(j**2-(1+b)*k)/(lam+e)-B-2*k*slope/3)
a = Symbol("a")
gap = a*(2+a)/(2*(1+a))-log(1+a)
check("trapezoid log gap slope", diff(gap,a)-a**2/(2*(1+a)**2))
tau_gap = diff(z*tau,u)-A-z*gap.subs(a,e/lam)/(u*e*r**2)
check("z tau u derivative", tau_gap.subs(log(1+e/lam),Symbol("log_value")))

# Independent coefficient checks for F(x,q,w), x F_t, F_q and D(x).
C = sigma*rho**2/r
check("z F coefficient", diff(C,z)+d*rho**2+2*S*u)
check("z t F_t coefficient", C*diff(x,z)/x+S*u)
check("z F_q coefficient", C*diff(q,z)-S*u*(q-d))
check("z D(x) coefficient", C*diff(w,z)-S*u*(w+gamma))
check("u F coefficient", diff(C,u)-r*z*rho**2/(2*lam)+2*z*S)
check("u t F_t coefficient", C*diff(x,u)/x+z*S)
check("u F_q coefficient", C*diff(q,u)-S/r-S*(L+z*(q-d)))
check("u D(x) coefficient", C*diff(w,u)-S/r-S*(L+z*(w+gamma)))

U = u/j
check("upper y cancellation",
      (B-d*K)/j-(6-4*r-(16-4*r)*j+U*(1+4*j+2*u+3*r/(2-r)))/(12*lam))
check("first z derivative loss",
      ((j**2-(1+b)*k)/(lam+e)-lam*j**2/(2*lam+r**2*j**2))
      -(j**2-2*k)/((lam+e)*(2*lam+r**2*j**2)))
check("middle u width", j**2/(2*y)-(1-2*y)-((1-2*y)**2+y**2)/(2*y))
check("sigma at 2y", sigma.subs(z,2*y)-((1-r)*(1-r*y)+r**2*y*u)/lam)
check("delta at 2y", (c-z*d).subs(z,2*y)-2*y*(u-y+gamma))

small = {z:j, u:1-2*y+y*t}
G = u+2*lam*y*(1-t)+lam**2*u
bracket = (3*u+6*j*(lam*j-y/lam*(1-t)*(1-lam)**2)/G
           +v/lam+2*gamma*u*(1-lam)/lam)
check("sigma at j", (sigma-lam-(1-lam)*gamma).subs(small))
check("rho at j", (rho-lam*(1-2*j*gamma)).subs(small))
check("delta at j", (c-z*d-j*(v+gamma)).subs(small))
check("G", (G-2*j*(lam+e)).subs(small))
check("A at j", (A-j*bracket/12-j**2*slope/6).subs(small))

def P(time, prob):
    return 1-time-3*prob*(1-2*time)


check("H coefficient cancellation",
      S*(P(x,q)-P(r,u))/r-(S*r*c*(1-6*u)-3*sigma*u*(c-z*d)*(1-2*x)))

psi, dot_psi = symbols("psi dot_psi")
alpha = 1-r/2
R = r*alpha
M = r/alpha+(1-r)*(1+R/3+R**2*psi)
f = 1/(2-r)-Q(1,2)+r/6+(1-r)*alpha**2*psi
check("large argument f0", (M-1-r/3)/r**2-f)
expression = r*(1/(2-r)**2+Q(1,6)-alpha*(2-3*r/2)*psi)+(1-r)**2*alpha*dot_psi
check("large argument t f0'",
      r*(diff(f,r)+diff(f,psi)*diff(R,r)*dot_psi/R)-expression)
