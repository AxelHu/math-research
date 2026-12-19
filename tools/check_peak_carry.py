"""Independent numerical checks for two equiprobable ternary digits.

The exact integers in the carry computation precede conversion to floating
point. Eigenvalues and the last transfer steps are numerical diagnostics,
not interval arithmetic. No result of this program enters the proofs.
"""
from math import comb, log, pi
import argparse
import mpmath as mp
import numpy as np

def peak():
    return mp.fprod(mp.cos(mp.pi / 3**n) for n in range(1, 100))

def collision(m):
    # The prefix difference carries that can return to zero have |j|<m/2.
    states = list(range(-((m-1)//2), (m-1)//2+1))
    def entry(i,j):
        n = m + j - 3*i
        return mp.mpf(comb(2*m,n))/4**m if 0 <= n <= 2*m else mp.mpf(0)
    matrix = mp.matrix([[entry(i,j) for j in states] for i in states])
    vals = mp.eig(matrix, left=False, right=False)
    lam = max(abs(z) for z in vals)
    return mp.log(3*lam) / (2*peak()**(2*m))

def matrices(m):
    # Read bottom digit first. Incoming carry i, next carry j, output r.
    size = (m+1)//2
    def row(i,j,r):
        a = r+3*j-i
        return comb(m,a) if 0 <= a <= m else 0
    M = np.array([[[row(i,j,r) for j in range(size)] for i in range(size)]
                  for r in range(3)],dtype=object)
    assert all(x == 2**m for x in M.sum(axis=(0,2)))
    return M

def carry_bounds(m,k,b):
    M = matrices(m)
    v = M.sum(axis=2)
    for _ in range(k):
        v = np.concatenate([v @ A.T for A in M],axis=0)
    # Each row is the exact weight for a word of length k+1, by initial carry.
    v = v.reshape(3**k,3,-1)
    total = v.sum(axis=1,keepdims=True)
    assert (v>0).all()
    # Subtract integer numerator before dividing, even when probabilities
    # are indistinguishable from 1/3 in the ordinary float mantissa.
    u = np.log1p(np.asarray((3*v-total)/total,dtype=float)) / b
    return u.min(axis=2),u.max(axis=2)

def tripling_samples(m,k):
    # Midpoint discretization of reversed output. The latest digit becomes
    # the first ternary digit of the location in the current wave.
    zz = np.arange(3**(k+1))
    x = np.zeros_like(zz,dtype=float)
    for j in range(k+1):
        x += (zz%3)/3**(j+1)
        zz //= 3
    x += .5/3**(k+1)
    return (2*np.cos(2*pi*x - (m%4)*pi/2)).reshape(-1,3)

def pressure(u,t,steps=350):
    # Rows are contexts. Successors of i are 3*(i mod 3^(k-1)) + r.
    # Collatz-Wielandt bounds at each iteration.
    n = u.shape[0]
    A = np.exp(t*u)/3
    v = np.ones(n)
    lo,hi = -np.inf,np.inf
    for _ in range(steps):
        y = (A.reshape(3,n//3,3)*v.reshape(1,n//3,3)).sum(axis=2).ravel()
        ratio = y/v
        lo,hi = max(lo,log(ratio.min())/t),min(hi,log(ratio.max())/t)
        if hi-lo < 2e-11:
            break
        v = y/y.max()
    return lo,hi

def endpoint(u,steps=220):
    n = u.shape[0]
    v = np.zeros(n)
    lo,hi = -np.inf,np.inf
    for _ in range(steps):
        # Damping kills the period-two oscillation without changing the
        # max-plus additive eigenvalue.
        y = (u.reshape(3,n//3,3)+v.reshape(1,n//3,3)).max(axis=2).ravel()
        lo,hi = max(lo,(y-v).min()),min(hi,(y-v).max())
        if hi-lo < 2e-11:
            break
        v = (v+y)*.5
        v -= v.max()
    return lo,hi

def report(m,k,t):
    theta = peak()
    b = float(theta**m)
    lo,hi = carry_bounds(m,k,b)
    power = t/b
    assert power > 1
    ratio = power/(power-1)
    lower = pressure(lo,t)[0]*ratio
    upper = pressure(hi,t)[1]*ratio
    val = pressure(tripling_samples(m,k),t)
    eps = 2*pi/3**(k+1)
    pinf = 2 if m%2==0 else 2**.5
    return (m,float(collision(m)),endpoint(lo)[0],endpoint(hi)[1],pinf,
            power,lower,upper,val[0]-eps,val[1]+eps)

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--depth',type=int,default=8)
    p.add_argument('--t',type=float,default=2.0)
    p.add_argument('--m',type=int,nargs='+',default=[6,7,10,11,14,15,18,19,22,23,26,27])
    args = p.parse_args()
    mp.mp.dps = 70
    print('# theta',mp.nstr(peak(),35),'k',args.depth,'t',args.t)
    print('m  D2_ratio  max_lo  max_hi  beta  q  transition_lo  transition_hi  pressure_lo  pressure_hi')
    for m in args.m:
        print(*[format(x,'.11g') for x in report(m,args.depth,args.t)],flush=True)
