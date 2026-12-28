"""Small examples for the accepted and deliberately changed statements."""
from itertools import combinations
import json


def code(d):
    return ((d - 1) // 4 if d % 4 == 1 else -((d + 1) // 4)) % 4


def table(x, n):
    result = []
    for s in range(1 << n):
        y = x ^ s
        z = [1 - ((y >> i) & 1) - ((y >> (i+1)) & 1) for i in range(0, n, 2)]
        result.append(abs(1 - 4 * sum(i*j for i, j in combinations(z, 2))))
    return tuple(result)


def record(t, r, size=2):
    return tuple(code(d) % 2 for s, d in enumerate(t)
                 if (s >> r) & 1 == 0 and s.bit_count() <= size)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def fibres(n):
    all_tables = set(table(x, n) for x in range(1 << n))
    result = {}
    for r in range(n):
        groups = {}
        for t in all_tables:
            groups.setdefault(record(t, r), []).append(t)
        result[r] = sorted(map(len, groups.values()))
    return result


def selection_audit(n, length):
    # Test every subset of the allowed undirected edges at the expected
    # length. An accepted choice must separate every fixed-graph fibre.
    response = set(table(x, n) for x in range(1 << n))
    edges = [(i, j) for i, j in combinations(range(n), 2) if i//2 != j//2]

    def read(t, i, j):
        a, b = 1 << i, 1 << j
        mixed = (code(t[a]) + code(t[b]) - code(t[0]) - code(t[a+b])) % 4
        check(mixed in (1, 3), 'edge coefficient')
        return int(mixed == 3)

    report = {}
    for r in range(n):
        options = [edge for edge in edges if r not in edge]
        valid, failed = [], []
        for choice in combinations(options, length):
            labels = {(record(t, r), tuple(read(t, *e) for e in choice)) for t in response}
            separates = len(labels) == len(response)
            class_pairs = {(i//2, j//2) for i, j in choice}
            check(separates == (len(class_pairs) == length), 'class-pair criterion')
            (valid if separates else failed).append(choice)
        check(bool(valid), 'no working off-root list')
        report[r] = {'separating': valid, 'nonseparating': failed}
    return report


def trial():
    # For K_{2,2}, reversing both hub signs preserves the whole low record.
    a, b = table(0, 4), table(3, 4)
    check((a[0], b[0]) == (3, 5), 'baseline')
    check(all(code(x) % 2 == code(y) % 2 for x, y in zip(a, b)), 'low vector')
    four = fibres(4)
    check(all(v == [2] * 4 for v in four.values()), 'four-site fibre')

    # K_{2,2} at mixed signs and an edgeless response agree at every
    # baseline and singleton, yet disagree at a pair for every omitted site.
    mixed, empty = table(0b0101, 4), (1,) * 16
    for r in range(4):
        check(record(mixed, r, 1) == record(empty, r, 1), 'singleton tie')
        check(record(mixed, r) != record(empty, r), 'pair separates')

    # In the octahedral graph, select one bit in each opposite pair.
    # This vector lies in the adjacency kernel but changes the low baseline.
    v = 0b010101
    adj = [sum(1 << j for j in range(6) if i//2 != j//2) for i in range(6)]
    check(all((v & row).bit_count() % 2 == 0 for row in adj), 'kernel')
    c, d = table(0, 6), table(v, 6)
    check((c[0], d[0]) == (11, 1), 'octahedron baseline')
    check(code(c[0]) % 2 != code(d[0]) % 2, 'nonzero correction')
    six = fibres(6)
    check(all(u == [4] * 8 for u in six.values()), 'six-site fibre')
    return {'K22_selections': selection_audit(4, 1),
            'octahedron_selections': selection_audit(6, 2),
            'K22_baselines': [a[0], b[0]], 'K22_fibres_by_root': four,
            'K22_singleton_collision_with_constant_table': True,
            'octahedron_kernel_vector': [i for i in range(6) if (v >> i) & 1],
            'octahedron_baselines': [c[0], d[0]], 'octahedron_fibres_by_root': six}


if __name__ == '__main__':
    print(json.dumps(trial(), sort_keys=True))
