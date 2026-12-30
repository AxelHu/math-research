#!/usr/bin/env python3
"""Finite braid-word checks for the two-axis manuscript by the Artin action."""


def inverse(word):
    return tuple(-i for i in reversed(word))


def reduce_free(word):
    out = []
    for letter in word:
        if out and letter == -out[-1]:
            out.pop()
        else:
            out.append(letter)
    return tuple(out)


def action(n, word):
    images = [(i+1,) for i in range(n)]
    for a in word:
        i = abs(a)-1
        x, y = images[i:i+2]
        if a > 0:
            images[i:i+2] = [reduce_free(x+y+inverse(x)), x]
        else:
            images[i:i+2] = [y, reduce_free(inverse(y)+x+y)]
    return images


def same(n, left, right):
    assert action(n, left) == action(n, right), (n, left, right)


def R(i):
    return tuple(range(1, i+1))


def D(i):
    return R(i)+R(i)[::-1]


def J(n, k):
    up = tuple(range(n-k, n))
    return up[::-1]+up


def X(u, v):
    return tuple(a for j in range(1, u+1) for a in range(v+j-1, j-1, -1))


def U(n, k, h):
    t = (n+1,)
    return J(n+1, k)+t+J(n+1, h)+t


def tests():
    same(3, (-1, 2, 1), (2, 1, -2))
    for n in range(1, 10):
        for k in range(1, n+1):
            same(n+1, R(n-1)*k+J(n+1, k), (R(n)+(n,))*k)
            for h in range(k, n+1):
                left = U(n, k, h)
                same(n+2, left, J(n+2, h+1)+J(n+1, k))
                same(n+2, left, (n, n+1)+U(n-1, k-1, h-1)+(n+1, n))
    for j in range(7):
        for c in range(7):
            for ell in range(6):
                n = j+c+ell
                T = tuple(range(j+c+1, n+1))
                B = tuple(range(c+1, c+j+1))
                same(n+1, B+X(j, c), X(j, c+1))
                same(n+1, inverse(J(n+1, ell))+J(n+1, c+ell),
                     inverse(T)+J(j+c+1, c)+T)
                same(n+1, inverse(R(n))+D(c)+R(n),
                     inverse(T)+X(j, c)+J(j+c+1, c)+inverse(X(j, c))+T)
                t = n-c
                E = R(t)+tuple(a+t for a in D(c))+inverse(R(t))
                same(n+1, inverse(R(n))+E+R(n), J(n+1, c))
    print("All requested braid-word checks passed.")


if __name__ == "__main__":
    assert __debug__
    tests()
