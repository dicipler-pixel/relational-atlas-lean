"""Labelled braid response audit. Python 3.10+, NumPy. Run without -O."""
import csv
import hashlib
import json
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent


def smoothings(word):
    """Closed braid as a pair of perfect matchings on 4*n half-edges.
    Vertical unsmoothed wiring is fixed. Smoothing 0 connects top to
    bottom and smoothing 1 connects the top pair and the bottom pair.
    """
    n = len(word)
    m = 1 + max(map(abs, word))
    arcs = [[] for _ in range(m)]
    strands = list(range(m))
    for k, g in enumerate(word):
        j = abs(g)-1
        strands[j], strands[j+1] = strands[j+1], strands[j]
        for h in range(2):
            arcs[j+h].append(4*k+h)
    # For these words every strand participates and each closure is a knot.
    seen = set()
    j = 0
    while j not in seen:
        seen.add(j)
        j = strands[j]
    assert len(seen) == m and all(arcs)
    wire = [-1]*(4*n)
    for arc in arcs:
        for x, y in zip(arc, arc[1:]+arc[:1]):
            wire[x+2], wire[y] = y, x+2
    assert sorted(wire) == list(range(4*n))
    counts = []
    for s in range(1 << n):
        used = bytearray(4*n)
        loops = 0
        for i in range(4*n):
            if used[i]:
                continue
            loops += 1
            while not used[i]:
                used[i] = 1
                i ^= (1 if s >> (i//4) & 1 else 2)
                used[i] = 1
                i = wire[i]
        counts.append(loops)
    return np.asarray(counts)


def walsh(M):
    d = 1
    while d < len(M):
        L = M.reshape(-1, 2, d, M.shape[1])
        a, b = L[:, 0].copy(), L[:, 1]
        L[:, 0] = a+b
        L[:, 1] = a-b
        d *= 2
    return M


def responses(w):
    """XOR convolution of the loop weight with A^(n-2*popcount(x xor s))."""
    n = len(w)
    z = 1 << n
    size = np.fromiter((k.bit_count() for k in range(z)), dtype=np.int64)
    circles = smoothings(w)
    C = int(max(circles))
    assert n <= 14 and 1 <= circles.min() and 3*n+C-1 < 63
    # Separate loop classes, then combine Walsh multipliers by Hamming weight.
    H = walsh(np.eye(C, dtype=np.int64)[circles-1])
    mid = n+2*(C-1)
    B = np.zeros((z, 2*mid+1), dtype=np.int64)
    for h in range(n+1):
        def factor(l, neg=False):
            return [(-1 if neg and i%2 else 1)*comb(l, i) for i in range(l+1)]
        # Coefficients in descending exponent steps of 2.
        mul = np.convolve(factor(n-h), factor(h, True))
        P = np.zeros((C, 2*mid+1), dtype=np.int64)
        for c in range(C):
            # Multiply by (-A^2 - A^-2)^c.
            for j in range(c+1):
                right = mid+n+2*c-4*j
                P[c, right-2*n:right+1:2] += ((-1)**c*comb(c, j))*mul[::-1]
        B[size == h] = H[size == h] @ P
    walsh(B)
    assert not np.any(B % z)
    B //= z
    x, a = np.nonzero(B)
    p = 3*(n-2*size[x])-(a-mid)
    assert not np.any(p % 4)
    p //= 4
    assert np.max(abs(p)) <= 2*n
    neg = sum((g < 0) << j for j, g in enumerate(w))
    J = np.zeros((z, 4*n+1), dtype=np.int64)
    J[neg ^ x, 2*n+p] = ((-1)**n)*B[x,a]
    assert np.array_equal(J[::-1], J[:, ::-1])
    assert (J.sum(axis=1)==1).all()
    assert not (J @ np.arange(-2*n, 2*n+1)).any()
    D = np.abs(J @ ((-1)**np.arange(4*n+1)))
    assert (D%2==1).all()
    return J, D, circles


def roots(J, order):
    """Residue coefficients at primitive prime order (5 or 7) up to common rotation."""
    assert order in (5, 7)
    R = np.stack([J[:, j::order].sum(axis=1) for j in range(order)], axis=1)
    assert abs(R).max() < 10**7  # protects int64 autocorrelation
    C = np.stack([(R*np.roll(R, a, axis=1)).sum(axis=1) for a in range(order)], axis=1)
    return R[:, :-1]-R[:, -1:], C[:, :-1]-C[:, -1:]


def depth(y, a, b, masks, size):
    diff = y[masks|a] != y[masks|b]
    if diff.ndim > 1:
        diff = np.any(diff, axis=1)
    return int(size[masks[diff]].min()) if np.any(diff) else -1


def detector(w, i, j):
    """Geometric certificates requiring no polynomial inference."""
    if w[i] != w[j]:
        return ''
    a = abs(w[i])
    U, V = w[i+1:j], w[j+1:]+w[:i]
    if any(all(abs(abs(t)-a)!=1 for t in s) for s in (U,V)):
        return 'commuting'
    if all(abs(t)!=a for t in U+V):
        if a == 1:
            return 'exchange-left'
        if a == max(map(abs,w)):
            return 'exchange-right'
        return 'interior-two'
    return ''


def recuts(w, i, j):
    for signed in (True, False):
        u,v = ([x*(-1 if k==l else 1) for k,x in enumerate(w)] for l in (i,j))
        if not signed:
            u,v = ([x>0 for x in seq] for seq in (u,v))
        assert [k for k in range(len(w)) if u[k]!=v[k]] == [i,j]
        rot = any(u==v[k:]+v[:k] for k in range(len(w)))
        rev = any(u==(v[k:]+v[:k])[::-1] for k in range(len(w)))
        yield int(not rot), int(not (rot or rev))


def main():
    raw = (ROOT/'braids.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='4f603a2a097a5f29a7df6c74f5572bdb0bf805f22559491b632d4f6f2bd49121'
    data = json.loads(raw)
    cases = Counter()
    cert = Counter()
    recut = Counter()
    sensors = defaultdict(set)
    nstate = contexts = persctx = gains = reciprocal = 0
    words = set()
    gain_switches = set()
    with (ROOT/'persistent.csv').open('w', newline='') as f:
        out = csv.writer(f,lineterminator='\n')
        out.writerow(['word','i','j','certificate','contexts','signed_cyclic_split',
                      'signed_dihedral_split','sign_cyclic_split','sign_dihedral_split'])
        for k,w in data.items():
            n = len(w)
            total = 1 << n
            nstate += total
            x = np.arange(total)
            size = np.fromiter((int(a).bit_count() for a in x),dtype=np.int64)
            J,D,circles = responses(w)
            R,M = roots(J,7)
            Q,_ = roots(J,5)
            for i,j in combinations(range(n),2):
                a,b = 1<<i,1<<j
                s = x[(x&(a|b))==0]
                contexts += len(s)
                d = depth(D,a,b,s,size)
                full = depth(J,a,b,s,size)
                # One separating example is not needed to prove equality.
                # These tests compare all common sign contexts.
                sev = depth(R,a,b,s,size)
                mag = depth(M,a,b,s,size)
                fifth = depth(Q,a,b,s,size)
                assert full == sev
                cases[d,full,mag,fifth] += 1
                if d != 0 and full == 0:
                    words.add(k)
                    gain_switches.update([(k,i),(k,j)])
                    gains += 1
                    reciprocal += int(np.array_equal(J[a],J[b,::-1]))
                proof = detector(w,i,j)
                assert bool(proof) == (d==-1) == (full==-1)
                if d != -1:
                    continue
                assert w[i]==w[j]
                assert np.array_equal(circles[s|a], circles[s|b])
                cert[proof] += 1
                sensors[k].add(abs(w[i]))
                persctx += len(s)
                (c1,b1),(c2,b2) = recuts(w,i,j)
                recut.update(dict(signed_cyclic=c1,signed_dihedral=b1,sign_cyclic=c2,sign_dihedral=b2))
                out.writerow([k,i+1,j+1,proof,len(s),c1,b1,c2,b2])
            if k=='6_3':
                assert [dict((int(t)-2*n,int(J[a,t])) for t in np.flatnonzero(J[a]))
                        for a in (1,16)] == [{1:1,3:1,4:-1},{-1:1,-3:1,-4:-1}]
    print('words, pairs, assignments, paired contexts, persistent contexts',
          len(data),sum(cases.values()),nstate,contexts,persctx)
    print('depths (-1 = persistent): determinant, Jones=complex7, magnitude7, complex5, count')
    for q in sorted(cases):
        print(*q,cases[q])
    print('gains, distinct words, distinct switches, reciprocal',gains,len(words),len(gain_switches),reciprocal)
    print('certificates',sorted(cert.items()))
    print('recut splits', sorted(recut.items()))
    print('active slots',sum(map(len,sensors.values())),sorted(Counter(len(sensors[k]) for k in data).items()))
    assert (len(data),sum(cases.values()),nstate,contexts,persctx)==(249,12371,537848,8657086,654558)
    assert (gains,len(words),len(gain_switches),reciprocal)==(322,51,307,213)


if __name__=='__main__':
    main()
