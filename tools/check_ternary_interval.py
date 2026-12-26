"""Certify the example with normal (1,2) using integer arithmetic.

Python 3.10+ standard library. Every lower (upper) endpoint is rounded
down (up). The natural logarithms use an explicit geometric tail bound.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor


SCALE = 10**30
PLACES = 12


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def log_series(x):
    require(1 <= x <= 2, 'unreduced argument')
    t = (x-1)/(x+1)
    terms = 32
    lower = 2*sum(t**j/j for j in range(1,2*terms,2))
    first = 2*terms+1
    tail = 2*t**first / (first*(1-t*t))
    return floor(SCALE*lower), ceil(SCALE*(lower+tail))


TWO = log_series(Fraction(2))


@lru_cache(maxsize=None)
def log_range(value):
    e = value.bit_length()-1
    low,high = log_series(Fraction(value,1 << e))
    return low + e*TWO[0], high + e*TWO[1]


THREE = log_range(3)


def entropy(counts,n):
    frequencies = Counter(counts)
    require(sum(k*num for k,num in frequencies.items()) == 4**n, (n,'total'))
    low,high = (2*n*4**n*item for item in TWO)
    for k,num in frequencies.items():
        if k:
            a,b = log_range(k)
            low -= k*num*b
            high -= k*num*a
    require(0 <= low <= high, (n,'integer enclosure'))
    return Fraction(low,4**n*THREE[1]), Fraction(high,4**n*THREE[0])


def decimal(x,up):
    factor = 10**PLACES
    rounded = (ceil if up else floor)(factor*x)
    return f'{rounded//factor}.{rounded%factor:0{PLACES}d}'


def certify():
    # Each pair of bits produces one of 0,1,2,3 exactly once.
    data = [1]
    last_full = last_residue = (Fraction(0),Fraction(0))
    rows = ['length\tmean_lower\tstep_lower\tstep_upper\tmean_upper\twinner']
    for n in range(1,13):
        new = [0]*(3*len(data)+1)
        for i,count in enumerate(data):
            new[3*i] += count
            new[3*i+1] = new[3*i+2] = new[3*i+3] = count
        data = new
        size = 3**n
        require(len(data) == 1+3*(size-1)//2, (n,'support'))
        residues = data[:size]
        for i,value in enumerate(data[size:]):
            residues[i] += value
        full = entropy(data,n)
        residue = entropy(residues,n)
        mean_low,mean_high = residue[0]/n,full[1]/n
        low = residue[0]-last_residue[1]
        high = full[1]-last_full[0]
        require(low <= high, (n,'inverted interval'))
        if n == 12:
            require(mean_high < 1, (n,'line not certified'))
        else:
            require(full[0] > n, (n,'plane not certified'))
        winner = 'line' if mean_high < 1 else 'plane'
        rows.append('\t'.join([str(n),decimal(mean_low,False),decimal(low,False),
                               decimal(high,True),decimal(mean_high,True),winner]))
        last_full,last_residue = full,residue
    return rows


if __name__ == '__main__':
    print('\n'.join(certify()))
