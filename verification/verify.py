"""Exact, finite, independent checks for the proofs. Python 3.10+, no dependencies."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def resampling():
    # Uniform on positions. Equal and contradictory observations stay separate.
    pts = tuple(product(range(3), (0, 1)))
    tests = accepted = mass = repetitions = contradictions = 0
    minimum = Q(1)
    for k in range(1, 4):
        for s in combinations_with_replacement(pts, k):
            fits = [sum((h >> x & 1) != y for x, y in s) for h in range(8)]
            assert all(((k + 1) * err <= k) == (err == 0) for err in fits)
            # Exact counts of all nine-draw words, grouped by observed positions.
            weights = Counter({0: 1})
            for _ in range(9):
                nxt = Counter()
                for seen, w in weights.items():
                    for i in range(k):
                        nxt[seen | (1 << i)] += w
                weights = nxt
            assert sum(weights.values()) == k**9
            first = {}
            for seen in weights:
                first[seen] = [h for h in range(8)
                               if all((h >> x & 1) == y for i, (x, y) in enumerate(s)
                                      if seen >> i & 1)]
            for mask in range(1, 256):
                cls = [h for h in range(8) if mask >> h & 1]
                true = min(fits[h] for h in cls) == 0
                # Proper total ERM on realized words, default on inconsistent ones.
                outputs = {a: next((h for h in first[a] if mask >> h & 1), cls[0])
                           for a in weights}
                count = sum(w for a, w in weights.items() if (k+1)*fits[outputs[a]] <= k)
                assert (count > 0) == true
                if true:
                    assert 2*count >= k**9
                    minimum = min(minimum, Q(count, k**9))
                    accepted += 1
                tests += 1
                repetitions += len(set(s)) < k
                contradictions += len({x for x, _ in s}) < len(set(s))
                mass += k**9
    print(f"Uniform resampling: {tests} class/sample tests, {accepted} realized, {mass} words counted")
    print(f"Repeated observations: {repetitions}, contradictory samples: {contradictions}, min success: {minimum}")


def star(e, j):
    return frozenset(((e, 0), (e, j)))


def query(e):
    return (((e, 0), 1),) + tuple(((e, j), 0) for j in range(1, e + 2))


def loss(h, s):
    return sum((x in h) != y for x, y in s)


def total_learner(s, event):
    # event(e,t) says that the unique presentation occurred at stage t.
    # Each call is a bounded test. No access to the completed enumeration.
    m = len(s)
    active = {e for (e, _), _ in s}
    candidates = [star(max(active, default=-1) + 1, 1)]
    for e in sorted(active):
        candidates.extend(star(e, j) for j in range(1, e + 2))
        times = set(range(m + 1))
        times.update(j-e-2 for (d, j), _ in s if d == e and j >= e + 2)
        candidates.extend(star(e, e+2+t) for t in sorted(times) if event(e, t))
    return min(candidates, key=lambda h: loss(h, s))


def family(stages):
    # Complete finite reference catalogue, plus one wholly unseen block.
    hs = [star(e, j) for e in range(len(stages)) for j in range(1, e+2)]
    hs += [star(e, e+2+t) for e, t in enumerate(stages) if t is not None]
    return tuple(hs + [star(len(stages), 1)])


def dimension_and_queries():
    @lru_cache(None)
    def depth(hs):
        if len(hs) <= 1:
            return 0
        best = 0
        for x in set().union(*hs):
            a = tuple(h for h in hs if x in h)
            b = tuple(h for h in hs if x not in h)
            if a and b:
                best = max(best, 1 + min(depth(a), depth(b)))
        return best
    pairs = queries = deleted = 0
    for times in product((None, 0, 2, 7), repeat=3):
        hs = family(times)
        universe = sorted(set().union(*hs))
        assert depth(hs) == 2
        assert any(len({x in h for h in hs}) == 2 for x in universe)
        for x, y in combinations(universe, 2):
            assert len({(x in h, y in h) for h in hs}) < 4
            pairs += 1
        for e, t in enumerate(times):
            s = query(e)
            assert (min(loss(h, s) for h in hs) == 0) == (t is not None)
            queries += 1
            if t is None:
                for i in range(len(s)):
                    assert min(loss(h, s[:i] + s[i+1:]) for h in hs) == 0
                    deleted += 1
    print(f"Block classes: 64, VC=1, Littlestone=2, pairs: {pairs}, queries: {queries}, single deletions: {deleted}")


def empirical_comparison():
    # All multisets on these points. Include late witnesses, invalid leaves,
    # both labels, mixed blocks and duplicates. Compare to the full catalogue.
    coords = ((0, 0), (0, 1), (0, 9), (1, 0), (1, 1), (1, 2), (1, 10), (1, 3))
    pts = tuple(product(coords, (0, 1)))
    cases = missed = sharp = 0
    worst = Q(0)
    for stages in product((None, 0, 2, 7), repeat=2):
        hs = family(stages)

        def event(e, t):
            return e < len(stages) and stages[e] == t

        for m in range(1, 5):
            slack = max((Q(1, e+2) for e, t in enumerate(stages) if t is not None and t > m),
                        default=Q(0))
            for s in combinations_with_replacement(pts, m):
                out = total_learner(s, event)
                assert out in hs
                opt = min(loss(h, s) for h in hs)
                gap = Q(loss(out, s)-opt, m)
                assert 0 <= gap <= slack
                worst = max(worst, gap)
                missed += gap > 0
                sharp += gap == slack and gap > 0
                cases += 1
    assert sharp and missed
    print(f"Exact empirical optimization: {cases} cases, {missed} strict gaps, {sharp} at the bound, max gap: {worst}")


def unseen_labels():
    # Hold an ordered word fixed. Test the involution and all prediction
    # error masks, which simultaneously handle all first labelings.
    cases = 0
    for m in range(1, 4):
        for n in (2*m, 2*m+1):
            for w in product(range(n), repeat=m):
                unseen = ((1 << n) - 1) ^ sum(1 << i for i in set(w))
                assert unseen.bit_count() >= n-m
                for mask in range(1 << n):
                    other = unseen ^ mask
                    assert unseen ^ other == mask
                    assert all(((mask ^ other) >> i & 1) == 0 for i in w)
                    assert 10*max(mask.bit_count(), other.bit_count()) > n
                    cases += 1
    print(f"Unseen-label pairs: {cases} oriented mask/word tests")


def late_stages():
    # The same block, one observation before discovery and at discovery.
    # The learner sees no special leaf in either input.
    cases = 0
    for e in range(24):
        for repetitions in range(1, 7):
            s = repetitions * query(e)
            t = len(s)+1
            def event(d, u):
                return d == e and u == t
            before = total_learner(s, event)
            after = total_learner(s+s[:1], event)
            assert Q(loss(before,s), len(s)) == Q(1, e+2)
            assert loss(after, s+s[:1]) == 0
            assert after == star(e, e+2+t)
            # Observing the special point directly must bypass the stage cutoff.
            early = (((e,e+2+t),1),)
            assert total_learner(early, event) == after
            cases += 1
    print(f"Sharp delayed-leaf instances with before/at/observed checks: {cases}")


def arithmetic():
    cases = 0
    for d, a, b in product(range(9), range(1, 9), range(1, 9)):
        r = 4
        while 2*b*(5*a*(r+1))**d > 2**r or (r+2)**d > 2*(r+1)**d:
            r += 1
        for m in range(2*a*r, 2*a*r + 100):
            assert 2*b*(2*m+1)**d <= 2**(m//(2*a))
            cases += 1
    print(f"Integer VC tail inequalities: {cases}")
    lengths = set()
    for e in range(48):
        k = e+2
        p = Q(1, 2*k)
        assert p*(1-p)**(k-1) > Q(1, 4*k)
        for t in range(64):
            m = 2**(e+1)*(2*t+1)
            assert m >= k and m > t and m not in lengths
            lengths.add(m)
        for q in range(101):
            x = Q(q, 100)
            assert k*x*(1-x)**(k-1) <= 1
    print(f"Fixed learner: {len(lengths)} distinct trigger lengths, 48 exact lower and 4848 upper checks")


if __name__ == "__main__":
    resampling()
    unseen_labels()
    late_stages()
    dimension_and_queries()
    empirical_comparison()
    arithmetic()
    print("All exact checks passed.")
