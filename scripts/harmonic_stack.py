#!/usr/bin/env python3
"""The harmonic series as a distribution over the keyboard, scored against tuning schemes.

The distribution
    Every key of an 88-key piano is taken as a root, with the stack of its first six
    harmonics on a 12-note keyboard: the root, and the keys 12, 19, 24, 28 and 31 above it
    (C2 C3 G3 C4 E4 G4). The harmonics are not weighted. 57 stacks fit on the keyboard.
    The roots are weighted in one of two ways: every root equally, or by key, taking only
    the stacks on the I, IV and V of a major key, equally.
    The statements about the distribution itself are proved in TuningLean/HarmonicStack.lean.

The scores (computed here, not proved)
    Octave links    how many tuned octaves lie between two notes of a stack, along the
                    scheme's own tuning sequence. Each tuned octave is where the strings'
                    unevenness and the tuner's error enter.
    Contrapuntal    interval alignment: how far the steps between neighbouring notes of a
                    stack (5th, 4th, major 3rd, minor 3rd) stand from pure between their
                    fundamentals, in cents.
    Chordal         octave spans: how far harmonics 2 to 6 of a stack stand from the root's
                    harmonics, in cents. Two references are given: the whole-number ratios of
                    the root's fundamental, and the root string's own partials.
    Skew            what the tuned links between two notes let in, in cents. Every tuned link
                    carries an independent error: the tuner's, and on an octave also the
                    string's, whose stiffness lies off the smooth curve by some fraction, so
                    that the octave is off by that fraction of its stretch. The variances add
                    along the tuning sequence. With alignment taken as a root mean square,
                    combined^2 = alignment^2 + skew^2.
    Every tuned octave is matched to the 2nd partial of its lower string.

The strings
    The smooth Steinway B curve of path.py in the PATH repository, or one stiffness for every
    string, swept over a range.

The schemes
    reference   one octave F3-E4 in equal steps, every other key by octaves
    meantone    the Romantic Meantone procedure as published, with the bridge an exact mean 3rd
    nodrop      the same, with chain two built by 5ths up and 4ths down, no octave inside it
    baroque     the Baroque Clavitone procedure as published
    helmholtz   Stretched Helmholtz as published: one chain of eleven pure 5ths, folded by three
                octaves from C6 down to C3
    chains      seven chains of pure 5ths spanning the keyboard, joined by six matched octaves
                C4-C5 to F4-F5. The octaves of one key in seven are left about 17 cents wide.
    pythagorean Equal Pythagorean: the same chains, joined by six octaves each widened by a
                seventh of the Pythagorean comma, so that every octave is equally wide

Historical colored tunings, for comparison
    Each is set in the octave F3-E4 by 5ths up and 4ths down, from E-flat round to G-sharp,
    every 5th narrowed between fundamentals by its share of a comma, and every other key
    reached by octaves. The 5th from G-sharp to E-flat is left over.
    On matched octaves the octaves take part of the comma in every one of these tunings: the
    twelve 5ths on twelve neighbouring keys and the seven octaves on the lowest seven of them
    share it. The tuning sequence decides which 5ths are eased. Set inside one octave, a
    tuning has seven of its 5ths eased by one stretch each (Routes.in_octave_chain); the
    clavitone sequences, which span about three octaves, put the stretch on their gap 5ths
    (Routes.fourth_route, HybridMean.stretch_gaps).
    quarter-comma meantone   eleven 5ths a quarter of the syntonic comma narrow; the one left
                             over is the wolf, about 36 cents wide
    Pythagorean              eleven pure 5ths; the one left over is the wolf, the Pythagorean
                             comma narrow
    Grammateus               the naturals by pure 5ths and each sharp halfway between its
                             neighbours (1518), which leaves B-F# and B-flat to F each half
                             the Pythagorean comma narrow. Here it is set by its 5ths
    Kirnberger I             pure 5ths, but D-A the syntonic comma narrow and F#-C# the schisma
    Kirnberger II            pure 5ths, but D-A and A-E each half the syntonic comma narrow
                             and F#-C# the schisma
    Kirnberger III           C-G-D-A-E a quarter of the syntonic comma narrow, F#-C# the schisma
    Werckmeister III         C-G-D-A and B-F# a quarter of the Pythagorean comma narrow
    Vallotti                 F-C-G-D-A-E-B a sixth of the Pythagorean comma narrow

The Pleyel tuning, for comparison
    The traditional French tuning by beat rates, as pleyel.py of the tuning repository gives
    it after Cordier. It is a procedure on the strings, not a tree of beatless links:
    A3 from the fork; in the octave F3-F4 the nine major 3rds F-A to C#-F and the 6ths F-D,
    F#-D# and G-E are made to beat at the rates equal temperament has on strings with no
    inharmonicity, and the 6th A-flat to F to beat like the 3rd D-flat to F; above, each note
    makes a 10th that beats like the 3rd on the same bass, which is an octave matching the 4th
    partial of the lower note to the 2nd of the upper, the first three notes above the octave
    being set by octaves matched to the 2nd partial; below, octaves matched to the 2nd partial.
    The notes of the octave are found by least squares, since they have one beat rate more than
    they need. With no inharmonicity the 6th A-flat to F of equal temperament does not beat like
    the 3rd D-flat to F, so the tuning stands up to about two cents from equal temperament
    there; without that 6th it is equal temperament exactly. No skew is counted for it, since
    the notes of its octave are each set against several others at once.
    Its key color is set beside the others by the correlation of the twelve keys' scores.

Counts and places
    Good major 3rds and wolves are counted for every tuning, and each clavitone sequence is
    placed in the comma triangle by the seven octaves it folds through and its tempered 5ths
    (TuningLean/Triangle.lean, Color.lean, TriangleRoutes.lean).

Run:  python3 scripts/harmonic_stack.py
"""
import collections
import itertools
from math import log2, sqrt

NAMES = ['C', 'C#', 'D', 'D#', 'E', 'F', 'F#', 'G', 'G#', 'A', 'A#', 'B']
INDEX = {n: i for i, n in enumerate(NAMES)}
LO, HI = 21, 108                                # MIDI numbers of A0 and C8
KEYS = list(range(LO, HI + 1))
STACK = {1: 0, 2: 12, 3: 19, 4: 24, 5: 28, 6: 31}
STEPS = [("8th", 1, 2), ("5th", 2, 3), ("4th", 3, 4), ("major 3rd", 4, 5), ("minor 3rd", 5, 6)]
ROOTS = [r for r in KEYS if r + STACK[6] <= HI]
P5, P4, MEAN3, JUST3 = log2(1.5), log2(4 / 3), log2(9 * sqrt(5) / 16), log2(5 / 4)
WIDE = 12 * P5 / 7                              # the octave of Equal Pythagorean Temperament
SYNTONIC, PYTHAGOREAN = log2(81 / 80), 12 * P5 - 7
SCHISMA = PYTHAGOREAN - SYNTONIC
CIRCLE = ['D#', 'A#', 'F', 'C', 'G', 'D', 'A', 'E', 'B', 'F#', 'C#', 'G#']


def key(name):
    return 12 * (int(name[-1]) + 1) + INDEX[name[:-1]]


def name(k):
    return f"{NAMES[k % 12]}{k // 12 - 1}"


def nominal(k):
    return 440 * 2 ** ((k - 69) / 12)


def steinway(k):
    """Inharmonicity coefficient of key k: the Steinway B formula of path.py."""
    x = nominal(k)
    return 5.22964e-6 + 1.21012e-6 * x + 8.3666e-10 * x * x - 0.007927 / x + 0.429601 / (x * x)


def uniform(c):
    return lambda k: c


def chain(names):
    """Links between consecutive notes: a 5th, a 4th, the bridge 3rd, or an octave, by their span."""
    kind = {7: '5', 5: '4', 4: 'm', 12: 'o'}
    return [(key(a), key(b), kind[abs(key(b) - key(a))]) for a, b in zip(names, names[1:])]


def spread(links, anchors):
    """Reach every remaining key by octaves from the anchors."""
    seen = {x for link in links for x in link[:2]}
    for a in anchors:
        for step in (12, -12):
            x = key(a)
            while LO <= x + step <= HI:
                if x + step not in seen:
                    links.append((x, x + step, 'o'))
                    seen.add(x + step)
                x += step
    return links


def reference():
    f3 = key('F3')
    return spread([(f3, f3 + i, 'e') for i in range(1, 12)], [name(f3 + i) for i in range(12)])


def meantone(drop=True):
    links = chain(['C3', 'G3', 'D4', 'A4', 'E5', 'B5']) + chain(['B5', 'B4']) + chain(['D4', 'F#4'])
    if drop:
        links += chain(['F#4', 'C#5', 'C#4', 'C#3', 'G#3', 'D#4', 'A#4', 'F5'])
        anchors = ['C3', 'C#5', 'D4', 'D#4', 'E5', 'F5', 'F#4', 'G3', 'G#3', 'A4', 'A#4', 'B5']
    else:
        links += chain(['F#4', 'C#5', 'G#4', 'D#5', 'A#4', 'F5'])
        anchors = ['C3', 'C#5', 'D4', 'D#5', 'E5', 'F5', 'F#4', 'G3', 'G#4', 'A4', 'A#4', 'B5']
    return spread(links, anchors)


def baroque():
    links = chain(['A#2', 'F3', 'C4', 'G4', 'D5', 'A5'])
    links += [(key('C4'), key('E4'), 'j')] + chain(['E4', 'E3', 'B2', 'F#3', 'C#4', 'G#4', 'D#5'])
    anchors = ['C4', 'F3', 'A#2', 'G4', 'D5', 'A5', 'E4', 'B2', 'F#3', 'C#4', 'G#4', 'D#5']
    return spread(links, anchors)


def helmholtz():
    links = chain(['C#3', 'F#2']) + chain(['C#3', 'G#3', 'D#4', 'A#4', 'F5', 'C6'])
    links += chain(['C6', 'C5', 'C4', 'C3']) + chain(['C3', 'G3', 'D4', 'A4', 'E5', 'B5'])
    anchors = ['F#2', 'C#3', 'G#3', 'D#4', 'A#4', 'F5', 'C6', 'G3', 'D4', 'A4', 'E5', 'B5']
    return spread(links, anchors)


def chains(join='o'):
    return [(x, x + 7, '5') for x in range(LO, HI - 6)] + [(60 + c, 72 + c, join) for c in range(6)]


def circle(narrow):
    """A temperament set in the octave F3-E4 by 5ths up and 4ths down, from E-flat round to G-sharp.

    `narrow` gives, by the lower note of a 5th, how far that 5th is narrowed, in octaves.
    The 5th from G-sharp to E-flat is left over. Every other key is reached by octaves.
    """
    f3 = key('F3')
    where = {n: f3 + (INDEX[n] - INDEX['F']) % 12 for n in CIRCLE}
    links = [(where[a], where[b], '5' if where[b] > where[a] else '4', narrow.get(a, 0))
             for a, b in zip(CIRCLE, CIRCLE[1:])]
    return spread(links, [name(f3 + i) for i in range(12)])


def some(notes, amount):
    return {n: amount for n in notes}


def least_squares(rows, rhs):
    """The least-squares solution of a small linear system, by its normal equations."""
    n = len(rows[0])
    a = [[sum(r[i] * r[j] for r in rows) for j in range(n)] + [sum(r[i] * y for r, y in zip(rows, rhs))]
         for i in range(n)]
    for i in range(n):
        pivot = max(range(i, n), key=lambda k: abs(a[k][i]))
        a[i], a[pivot] = a[pivot], a[i]
        for k in range(i + 1, n):
            m = a[k][i] / a[i][i]
            a[k] = [x - m * y for x, y in zip(a[k], a[i])]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (a[i][n] - sum(a[i][j] * x[j] for j in range(i + 1, n))) / a[i][i]
    return x


def pleyel(coef, sixth=True):
    """Pitches in octaves of the Pleyel tuning on strings of stiffness `coef`: see the docstring above.

    Without `sixth`, the 6th A-flat to F is left at the rate of equal temperament like the others.

    Partial n of a string sounds n (1 + coef (n^2 - 1) / 2) times its fundamental, as in the
    rest of this script, so every beat rate is linear in the fundamentals.
    """
    def partial(k, n):
        return n * (1 + coef(k) * (n * n - 1) / 2)

    a3, lo, hi = key('A3'), key('F3'), key('F4')
    free = [x for x in range(lo, hi + 1) if x != a3]
    f = {a3: 220.0}
    rows, rhs = [], []

    def equation(terms, target):
        row = [0.0] * len(free)
        for k, c in terms:
            if k == a3:
                target -= c * f[a3]
            else:
                row[free.index(k)] += c
        rows.append(row)
        rhs.append(target)

    for a in range(lo, lo + 9):                 # the 3rds, at the rates of equal temperament
        equation([(a + 4, partial(a + 4, 4)), (a, -partial(a, 5))], 4 * nominal(a + 4) - 5 * nominal(a))
    for a in range(lo, lo + 3):                 # the 6ths, likewise
        equation([(a + 9, partial(a + 9, 3)), (a, -partial(a, 5))], 3 * nominal(a + 9) - 5 * nominal(a))
    a, b = lo + 3, hi
    if sixth:                                   # the 6th A-flat to F beats like the 3rd D-flat to F
        equation([(b, partial(b, 3) - partial(b, 4)), (a, -partial(a, 5)), (b - 4, partial(b - 4, 5))], 0.0)
    else:
        equation([(b, partial(b, 3)), (a, -partial(a, 5))], 3 * nominal(b) - 5 * nominal(a))
    f.update(zip(free, least_squares(rows, rhs)))
    for x in range(hi + 1, HI + 1):             # upward
        n = 4 if x - 16 in f else 2             # a 10th beating like the bass's 3rd, or an octave
        f[x] = partial(x - 12, n) * f[x - 12] / partial(x, n // 2)
    for x in range(lo - 1, LO - 1, -1):         # downward, by octaves
        f[x] = f[x + 12] / partial(x, 2)
    return {k: log2(f[k] / f[LO]) for k in KEYS}


SCHEMES = [("reference octave, equal", reference), ("Romantic Meantone as published", meantone),
           ("  without the octave drop", lambda: meantone(False)),
           ("Baroque Clavitone as published", baroque), ("Stretched Helmholtz as published", helmholtz),
           ("chains of 5ths, matched joins", chains),
           ("Equal Pythagorean", lambda: chains('w'))]
HISTORIC = [("quarter-comma meantone", lambda: circle(some(CIRCLE, SYNTONIC / 4))),
            ("Pythagorean, wolf 5th", lambda: circle({})),
            ("Grammateus", lambda: circle(some(['B', 'A#'], PYTHAGOREAN / 2))),
            ("Kirnberger I", lambda: circle({'D': SYNTONIC, 'F#': SCHISMA})),
            ("Kirnberger II", lambda: circle({**some('DA', SYNTONIC / 2), 'F#': SCHISMA})),
            ("Kirnberger III", lambda: circle({**some('CGDA', SYNTONIC / 4), 'F#': SCHISMA})),
            ("Werckmeister III", lambda: circle(some('CGDB', PYTHAGOREAN / 4))),
            ("Vallotti", lambda: circle(some('FCGDAE', PYTHAGOREAN / 6)))]


# The circles of the clavitone tunings with pure octaves, set inside one octave like the
# historical tunings: what each would be on a piano without its sequence across the keyboard.
FOLDED = [("Romantic Meantone as published", "  its circle set in one octave",
           lambda: circle({'B': SYNTONIC / 2, 'F': SYNTONIC / 2 + SCHISMA})),
          ("Baroque Clavitone as published", "  its circle set in one octave",
           lambda: circle({'A': SYNTONIC, 'D#': SCHISMA})),
          ("Stretched Helmholtz as published", "  its circle set in one octave",
           lambda: circle({'B': PYTHAGOREAN}))]
SCHEME = dict(SCHEMES + HISTORIC + [(a + b, build) for a, b, build in FOLDED])
PROCEDURES = [("Pleyel, by beat rates", pleyel)]    # pitches straight from the strings, with no tree of links
KIND = {'o': 0, 'w': 0, '5': 1, '4': 1, 'm': 2, 'j': 2, 'e': 3}   # octave, 5th or 4th, bridge 3rd, equal step


def tune(links, coef):
    """Pitches in octaves, and what lies between every two keys along the tree of links.

    A link is (a, b, kind), or (a, b, kind, narrow) for a 5th narrowed by `narrow` octaves, or
    the 4th that is its complement. paths[a][b] is (octaves, 5ths and 4ths, bridge 3rds, equal
    steps, squared stretch): the number of tuned links of each kind between a and b, and the
    sum over the octaves among them of the square of the stretch in cents of a matched octave
    on its lower string.
    """
    def octave(lo):
        return 1 + log2(1 + 1.5 * coef(lo))

    def size(a, b, t, narrow):
        if t == 'o':
            return octave(a) if b == a + 12 else -octave(b)
        if t == 'w':
            return WIDE if b > a else -WIDE
        if t == '5':
            return P5 - narrow if b > a else narrow - P5
        if t == '4':
            return P4 + narrow if b > a else -P4 - narrow
        if t == 'm':
            return MEAN3 if b > a else -MEAN3
        if t == 'j':
            return JUST3 if b > a else -JUST3
        return (b - a) / 12

    def weight(a, b, t):
        w = [0, 0, 0, 0, 0.0]
        w[KIND[t]] = 1
        if t in 'ow':
            w[4] = (1200 * (octave(min(a, b)) - 1)) ** 2
        return tuple(w)

    graph = collections.defaultdict(list)
    for a, b, t, *narrow in links:
        narrow = narrow[0] if narrow else 0
        graph[a].append((b, size(a, b, t, narrow), weight(a, b, t)))
        graph[b].append((a, size(b, a, t, narrow), weight(a, b, t)))
    assert all(k in graph for k in KEYS) and len(links) == len(KEYS) - 1, "the links must form a tree"
    pitch = {KEYS[0]: 0.0}
    queue = [KEYS[0]]
    for x in queue:
        for y, s, _ in graph[x]:
            if y not in pitch:
                pitch[y] = pitch[x] + s
                queue.append(y)
    paths = {}
    for start in KEYS:
        d = {start: (0, 0, 0, 0, 0.0)}
        queue = [start]
        for x in queue:
            for y, _, w in graph[x]:
                if y not in d:
                    d[y] = tuple(u + v for u, v in zip(d[x], w))
                    queue.append(y)
        paths[start] = d
    return pitch, paths


def mean(values):
    values = list(values)
    return sum(values) / len(values)


def roots_of_key(tonic):
    """The stacks on the I, IV and V of the major key on pitch class `tonic` (0 is C)."""
    return [r for r in ROOTS if (r - tonic) % 12 in (0, 5, 7)]


def links_per_pair(paths, roots=ROOTS):
    pairs = list(itertools.combinations(STACK.values(), 2))
    return mean(paths[r + a][r + b][0] for r in roots for a, b in pairs)


def links_per_step(paths, roots=ROOTS):
    return {label: mean(paths[r + STACK[i]][r + STACK[j]][0] for r in roots) for label, i, j in STEPS}


def between(pitch, i, j, roots=ROOTS):
    """For harmonics i < j of each stack: the cents from the pure ratio j/i, and the two keys."""
    for r in roots:
        a, b = r + STACK[i], r + STACK[j]
        yield 1200 * (pitch[b] - pitch[a] - log2(j / i)), a, b


def steps_of(pitch, roots=ROOTS):
    """Contrapuntal terms: the steps of each stack above the 8th."""
    return [t for _, i, j in STEPS[1:] for t in between(pitch, i, j, roots)]


def spans_of(pitch, roots=ROOTS):
    """Chordal terms: harmonics 2 to 6 of each stack against the root."""
    return [t for n in range(2, 7) for t in between(pitch, 1, n, roots)]


def links(terms, paths):
    """Mean tuned links between the two keys of each term: octaves, 5ths and 4ths, 3rds, equal steps."""
    return [mean(paths[a][b][k] for _, a, b in terms) for k in range(4)]


def variance(path, octave, other, strings):
    """Variance in cents squared of the distance between two keys.

    Every tuned link carries an independent error: `octave` cents on an octave and `other`
    cents on any other link (the tuner's), and on an octave also `strings` times its stretch
    (the string's stiffness off the smooth curve by that fraction).
    """
    return octave ** 2 * path[0] + other ** 2 * (path[1] + path[2] + path[3]) + strings ** 2 * path[4]


def alignment(terms):
    return sqrt(mean(d * d for d, _, _ in terms))


def skew(terms, paths, octave, other, strings):
    return sqrt(mean(variance(paths[a][b], octave, other, strings) for _, a, b in terms))


def combined(terms, paths, octave, other, strings):
    return sqrt(mean(d * d + variance(paths[a][b], octave, other, strings) for d, a, b in terms))


def contrapuntal(pitch, roots=ROOTS):
    """Mean distance in cents of the steps of each stack, above the 8th, from pure."""
    def off(r, i, j):
        return abs(1200 * (pitch[r + STACK[j]] - pitch[r + STACK[i]] - log2(j / i)))
    return mean(off(r, i, j) for r in roots for _, i, j in STEPS[1:])


def cents_off(pitch, coef, partials, roots=ROOTS):
    """Chordal score: mean distance in cents of harmonics 2 to 6 of each stack from the root's."""
    def target(r, n):
        return log2(n * (1 + coef(r) * (n * n - 1) / 2)) if partials else log2(n)
    return mean(abs(1200 * (pitch[r + STACK[n]] - pitch[r] - target(r, n))) for r in roots for n in range(2, 7))


def colored(tuned):
    """The clavitone tunings beside historical colored tunings, by key."""
    tuned = tuned + [(label, tune(build(), steinway)) for label, build in HISTORIC]
    tuned += [(label, (build(steinway), None)) for label, build in PROCEDURES]

    def flat_of(label):
        """The same tuning on strings with no inharmonicity."""
        return dict(PROCEDURES)[label](uniform(0)) if label in dict(PROCEDURES) else tune(SCHEME[label](), uniform(0))[0]

    scores = (("contrapuntal", lambda p, r: contrapuntal(p, r)),
              ("chordal", lambda p, r: cents_off(p, steinway, False, r)))
    print("Colored tunings by key, Steinway B strings: stacks on the I, IV and V of each major key")
    for title, score in scores:
        print(f"  {title}")
        print(f"  {'':32s} " + " ".join(f"{NAMES[t]:>5s}" for t in range(12)) +
              "   best        worst    all roots   under reference")
        ref = [score(tuned[0][1][0], roots_of_key(t)) for t in range(12)]
        for label, (pitch, _) in tuned:
            v = [score(pitch, roots_of_key(t)) for t in range(12)]
            lo, hi = min(range(12), key=v.__getitem__), max(range(12), key=v.__getitem__)
            print(f"  {label:32s} " + " ".join(f"{x:5.2f}" for x in v) +
                  f"   {NAMES[lo]:2s} {v[lo]:5.2f}    {NAMES[hi]:2s} {v[hi]:5.2f}    {score(pitch, ROOTS):5.2f}   "
                  f"{sum(1 for x, y in zip(v, ref) if x < y - 0.005):2d} keys")
    print()
    print("The steps of the stacks in each tuning's best contrapuntal key: mean cents from pure,")
    print("and the worst single step over the whole keyboard, signed")
    print(f"  {'':32s} {'key':>4s} " + " ".join(f"{label:>10s}" for label, _, _ in STEPS) +
          "    " + " ".join(f"{'worst ' + label.split()[-1]:>10s}" for label, _, _ in STEPS))
    for label, (pitch, _) in tuned:
        v = [contrapuntal(pitch, roots_of_key(t)) for t in range(12)]
        best = min(range(12), key=v.__getitem__)
        inkey = [mean(abs(d) for d, _, _ in between(pitch, i, j, roots_of_key(best))) for _, i, j in STEPS]
        worst = [max((d for d, _, _ in between(pitch, i, j)), key=abs) for _, i, j in STEPS]
        print(f"  {label:32s} {NAMES[best]:>4s} " + " ".join(f"{x:10.2f}" for x in inkey) +
              "    " + " ".join(f"{x:+10.2f}" for x in worst))
    print()

    def profile(pitch):
        return [contrapuntal(pitch, roots_of_key(t)) for t in range(12)]

    def likeness(a, b):
        """The correlation of two rows of twelve keys, or None if either is level."""
        ma, mb = mean(a), mean(b)
        va, vb = sum((x - ma) ** 2 for x in a), sum((y - mb) ** 2 for y in b)
        if min(va, vb) < 1e-9:
            return None
        return sum((x - ma) * (y - mb) for x, y in zip(a, b)) / sqrt(va * vb)

    def cell(x, width):
        return f"{'level':>{width}s}" if x is None else f"{x:{width}.2f}"

    whose = PROCEDURES[0][0]
    mine = profile(dict(tuned)[whose][0])
    bare = profile(pleyel(steinway, sixth=False))
    still = profile(flat_of(whose))
    print("The key color of the Pleyel tuning beside each other tuning: the contrapuntal scores of")
    print("the twelve major keys. Depth is the worst key less the best. Likeness is the correlation")
    print("of the twelve scores with the Pleyel tuning's: as scored above; moved to the key where it")
    print("is greatest, in keys up; against the Pleyel tuning without its 6th A-flat to F; and with")
    print("no inharmonicity in either")
    print(f"  {'':32s} {'best':>8s} {'worst':>8s} {'depth':>6s}   {'likeness':>8s} {'greatest at':>14s} "
          f"{'no 6th':>7s} {'no inharm.':>11s}")
    for label, (pitch, _) in tuned:
        v = profile(pitch)
        lo, hi = min(range(12), key=v.__getitem__), max(range(12), key=v.__getitem__)
        moved = [(likeness([v[(t - m) % 12] for t in range(12)], mine), m) for m in range(12)]
        top = max((x for x in moved if x[0] is not None), default=(None, 0))
        at = f"{'':>14s}" if top[0] is None else f"{top[1]:>+7d} {top[0]:6.2f}"
        print(f"  {label:32s} {NAMES[lo]:>2s} {v[lo]:5.2f} {NAMES[hi]:>2s} {v[hi]:5.2f} {v[hi] - v[lo]:6.2f}   "
              f"{cell(likeness(v, mine), 8)} {at} {cell(likeness(v, bare), 7)} "
              f"{cell(likeness(profile(flat_of(label)), still), 11)}")
    print()
    schisma, half, equal, tol = 1200 * SCHISMA, 1200 * SYNTONIC / 2, 1200 * (1 / 3 - JUST3), 0.005

    def by_name(pitch):
        return [mean(abs(d) for d, a, _ in between(pitch, 4, 5) if a % 12 == c) for c in range(12)]

    ref_name = by_name(tuned[0][1][0])
    ref_each = {a: abs(d) for d, a, _ in between(tuned[0][1][0], 4, 5)}
    print("How many major 3rds are good. With no inharmonicity, of the twelve by name: how many lie")
    print(f"within a schisma of pure ({schisma:.2f} cents), within half a syntonic comma ({half:.2f}), and")
    print(f"nearer pure than equal temperament's ({equal:.2f}); and how many 5ths are wider than pure.")
    print(f"On the Steinway B strings, of the {len(ref_each)} major 3rds of the stacks: how many lie within half a")
    print("syntonic comma of pure, and nearer pure than the same 3rd of the reference octave; of the")
    print("twelve by name, how many are nearer pure than the reference's; and the twelve in order")
    print(f"  {'':32s} {'pure':>5s} {'half':>5s} {'equal':>6s} {'wide':>5s}    {'half':>5s} {'better':>6s} "
          f"{'names':>6s}    mean cents from pure by name, in order")
    for label, (pitch, _) in tuned:
        flat = flat_of(label)
        v, w, f3 = by_name(flat), by_name(pitch), key('F3')
        wide = sum(1 for x in range(f3, f3 + 12) if 1200 * (flat[x + 7] - flat[x] - P5) > tol)
        each = [(abs(d), a) for d, a, _ in between(pitch, 4, 5)]
        print(f"  {label:32s} {sum(x <= schisma + tol for x in v):5d} {sum(x <= half + tol for x in v):5d} "
              f"{sum(x < equal - tol for x in v):6d} {wide:5d}    "
              f"{sum(d <= half + tol for d, _ in each):5d} {sum(d < ref_each[a] - tol for d, a in each):6d} "
              f"{sum(x < y - tol for x, y in zip(w, ref_name)):6d}    " + " ".join(f"{x:5.1f}" for x in sorted(w)))
    print()
    whole = 1200 * SYNTONIC

    def far(flat, span, pure, least):
        f3 = key('F3')
        return {x % 12 for x in range(f3, f3 + 12) if abs(1200 * (flat[x + span] - flat[x] - pure)) >= least}

    print(f"Wolves. With no inharmonicity, of the twelve of each by name: 5ths a syntonic comma ({whole:.2f}")
    print("cents) or more from pure, and major and minor 3rds farther from pure than that, which is")
    print("where pure 5ths put them. 4ths and 6ths are the same notes inverted. On the Steinway B")
    print(f"strings: how many of the {4 * len(ROOTS)} steps of the stacks above the 8th fall on those notes, and how")
    print("far from pure they stand there, signed, from the least to the most")
    print(f"  {'':32s} {'5ths':>5s} {'major':>6s} {'minor':>6s}    {'steps':>5s}    cents from pure on the Steinway B strings")
    for label, (pitch, _) in tuned:
        flat = flat_of(label)
        w5, wM, wm = (far(flat, 7, P5, whole - tol), far(flat, 4, JUST3, whole + tol),
                      far(flat, 3, log2(6 / 5), whole + tol))
        on = {"5th": w5, "4th": {(c + 7) % 12 for c in w5}, "major 3rd": wM, "minor 3rd": wm}
        cells, count = [], 0
        for step, i, j in STEPS[1:]:
            hits = [d for d, a, _ in between(pitch, i, j) if a % 12 in on[step]]
            count += len(hits)
            if hits:
                cells.append(f"{step}s {min(hits, key=abs):+.1f} to {max(hits, key=abs):+.1f}")
        print(f"  {label:32s} {len(w5):5d} {len(wM):6d} {len(wm):6d}    {count:5d}    " + ", ".join(cells))
    print()
    comma = 1200 * PYTHAGOREAN
    print(f"Where the comma goes ({comma:.2f} cents): the twelve 5ths on twelve neighbouring keys and the")
    print("seven octaves on the lowest seven of them share it. Cents taken by the octaves, and the")
    print("two narrowest 5ths with how far each is eased from its size on pure octaves")
    windows = [key('F2'), key('F3'), key('F4')]
    print(f"  {'':32s} " + "  ".join(f"{'from ' + name(w):>42s}" for w in windows))
    for label, (pitch, _) in tuned:
        flat = flat_of(label)
        row = []
        for w in windows:
            taken = sum(1200 * (pitch[x + 12] - pitch[x] - 1) for x in range(w, w + 7))
            gaps = sorted(range(w, w + 12), key=lambda x: pitch[x + 7] - pitch[x])[:2]
            cells = []
            for x in gaps:
                now = 1200 * (P5 - (pitch[x + 7] - pitch[x]))
                pure = 1200 * (P5 - (flat[x + 7] - flat[x]))
                cells.append(f"{NAMES[x % 12]:2s} {now:5.2f} ({pure - now:+5.2f})")
            row.append(f"{taken:5.2f}   " + "  ".join(cells))
        print(f"  {label:32s} " + "  ".join(f"{cell:>42s}" for cell in row))
    print()
    byname = dict(tuned)
    print("The sequences in the comma triangle (TriangleRoutes.lean): the seven octaves each sequence")
    print("folds through, and its tempered 5ths where it is tuned. Cents of the comma each takes,")
    print("and their total, which is the comma on any strings")
    routes = [("Romantic Meantone as published", ['B3', 'B4', 'C3', 'C4', 'C#3', 'C#4', 'F4'],
               [('B3', 'near gap'), ('F4', 'far gap')]),
              ("Stretched Helmholtz as published", ['F#2', 'F#3', 'C3', 'C4', 'C5', 'B3', 'B4'],
               [('B3', 'gap'), ('F5', 'F-C')]),
              ("Baroque Clavitone as published", ['B2', 'A3', 'A4', 'A#2', 'A#3', 'E3', 'D#4'],
               [('A3', 'near gap'), ('D#4', 'far gap'), ('E3', 'E-B')])]
    for label, octaves, fifths in routes:
        pitch = byname[label][0]
        taken = sum(1200 * (pitch[key(x) + 12] - pitch[key(x)] - 1) for x in octaves)
        shares = [(what, 1200 * (P5 - (pitch[key(x) + 7] - pitch[key(x)]))) for x, what in fifths]
        print(f"  {label:34s} octaves {taken:5.2f} ({100 * taken / comma:4.1f}%)   " +
              "   ".join(f"{what} {x:+6.2f}" for what, x in shares) +
              f"   total {taken + sum(x for _, x in shares):5.2f}")
    print()
    print("The stretch versions: each clavitone sequence against its own circle set inside one")
    print("octave. The widest gap 5th from F3 in cents narrow, cents in the best and worst keys,")
    print(f"and cents with every root equally. Then, of the {len(ref_each)} major 3rds of the stacks, how many lie")
    print("within half a syntonic comma of pure and how many nearer pure than the reference")
    print("octave's, and the twelve by name in order, in mean cents from pure")
    print(f"  {'':34s} {'gap':>10s}   {'contrapuntal: best':>18s} {'worst':>9s} {'roots':>6s}   "
          f"{'chordal: best':>14s} {'worst':>9s} {'roots':>6s}   {'half':>4s} {'better':>6s}")
    for label, suffix, build in FOLDED:
        for title, pitch in ((label, byname[label][0]), (suffix, tune(build(), steinway)[0])):
            w = key('F3')
            x = min(range(w, w + 12), key=lambda x: pitch[x + 7] - pitch[x])
            cells = [f"{NAMES[x % 12]:2s} {1200 * (P5 - (pitch[x + 7] - pitch[x])):6.2f}"]
            for _, score in scores:
                v = [score(pitch, roots_of_key(t)) for t in range(12)]
                lo, hi = min(range(12), key=v.__getitem__), max(range(12), key=v.__getitem__)
                cells.append(f"{NAMES[lo]:>12s} {v[lo]:5.2f} {NAMES[hi]:>3s} {v[hi]:5.2f} {score(pitch, ROOTS):6.2f}")
            each = [(abs(d), a) for d, a, _ in between(pitch, 4, 5)]
            cells.append(f"{sum(d <= half + tol for d, _ in each):4d} {sum(d < ref_each[a] - tol for d, a in each):6d}")
            print(f"  {title:34s} " + "   ".join(cells) + "    " + " ".join(f"{x:5.1f}" for x in sorted(by_name(pitch))))
    print()
    print("Skew of the colored tunings, every root equally: tuned links between the two notes,")
    print("and skew per cent of the tuner's error on every link")
    for title, terms_of in (("contrapuntal", steps_of), ("chordal", spans_of)):
        print(f"  {title}")
        print(f"  {'':32s} {'octaves':>8s} {'others':>7s} {'every link':>11s} {'strings':>8s}")
        for label, (pitch, paths) in tuned:
            if paths is None:
                continue
            terms = terms_of(pitch)
            n = links(terms, paths)
            print(f"  {label:32s} {n[0]:8.2f} {sum(n[1:]):7.2f} {skew(terms, paths, 1, 1, 0):11.2f} "
                  f"{skew(terms, paths, 0, 0, 0.1):8.2f}")


def main():
    print(f"{len(ROOTS)} stacks, roots {name(ROOTS[0])} to {name(ROOTS[-1])}")
    print()
    print("The distribution: how many stacks have each step's lower note in each twelve keys from A0")
    for label, i, _ in STEPS:
        counts = [sum(1 for r in ROOTS if (r + STACK[i] - LO) // 12 == block) for block in range(8)]
        print(f"  {label:10s} {counts}   lowest at {name(LO + STACK[i])}")
    print()
    print("Octave links between two notes of a stack, every root equally")
    for label, build in SCHEMES:
        _, paths = tune(build(), steinway)
        steps = links_per_step(paths)
        print(f"  {label:32s} all pairs {links_per_pair(paths):4.2f}   " +
              "  ".join(f"{s} {v:4.2f}" for s, v in steps.items()))
    print()
    print("Cents, Steinway B strings, every root equally")
    print(f"  {'':32s} {'contrapuntal':>13s} {'chordal: fundamental':>21s} {'chordal: partials':>18s}")
    for label, build in SCHEMES:
        pitch, _ = tune(build(), steinway)
        print(f"  {label:32s} {contrapuntal(pitch):13.2f} {cents_off(pitch, steinway, False):21.2f} "
              f"{cents_off(pitch, steinway, True):18.2f}")
    print()
    print("Cents by key, Steinway B strings: stacks on the I, IV and V of each major key")
    for title, score in (("contrapuntal", lambda p, r: contrapuntal(p, r)),
                         ("chordal, from the fundamental's ratios", lambda p, r: cents_off(p, steinway, False, r)),
                         ("octave links per pair", None)):
        print(f"  {title}")
        print(f"  {'':32s} " + " ".join(f"{NAMES[t]:>5s}" for t in range(12)))
        for label, build in SCHEMES:
            pitch, paths = tune(build(), steinway)
            values = [links_per_pair(paths, roots_of_key(t)) if score is None else score(pitch, roots_of_key(t))
                      for t in range(12)]
            print(f"  {label:32s} " + " ".join(f"{v:5.2f}" for v in values))
    print()
    tuned = [(label, tune(build(), steinway)) for label, build in SCHEMES]
    print("Skew, every root equally. Cents are root mean squares.")
    print("  links: tuned octaves and other tuned links between the two notes, on average")
    print("  skew per cent of the tuner's error, if only octaves carry it, and if every link does")
    print("  skew per 10% that a string's stiffness lies off the smooth curve")
    print("  combined: alignment and skew together, at 1 cent on every link and 10% on the strings")
    for title, terms_of in (("contrapuntal", steps_of), ("chordal", spans_of)):
        print(f"  {title}")
        print(f"  {'':32s} {'alignment':>9s} {'octaves':>8s} {'others':>7s} {'octaves only':>13s} "
              f"{'every link':>11s} {'strings':>8s} {'combined':>9s}")
        for label, (pitch, paths) in tuned:
            terms = terms_of(pitch)
            n = links(terms, paths)
            print(f"  {label:32s} {alignment(terms):9.2f} {n[0]:8.2f} {sum(n[1:]):7.2f} "
                  f"{skew(terms, paths, 1, 0, 0):13.2f} {skew(terms, paths, 1, 1, 0):11.2f} "
                  f"{skew(terms, paths, 0, 0, 0.1):8.2f} {combined(terms, paths, 1, 1, 0.1):9.2f}")
    print()
    print("Skew by step: alignment / skew per cent on every link / skew per 10% on the strings")
    spans = STEPS + [("12th", 1, 3), ("double 8th", 1, 4)]
    print(f"  {'':32s} " + " ".join(f"{label:>18s}" for label, _, _ in spans))
    for label, (pitch, paths) in tuned:
        row = []
        for _, i, j in spans:
            terms = list(between(pitch, i, j))
            row.append(f"{alignment(terms):5.2f} /{skew(terms, paths, 1, 1, 0):5.2f} /{skew(terms, paths, 0, 0, 0.1):5.2f}")
        print(f"  {label:32s} " + " ".join(f"{cell:>18s}" for cell in row))
    print()
    print("Skew by register: per cent on every link / per 10% on the strings, contrapuntal,")
    print("by the lower note of the step, in twelves of keys from A0")
    for label, (pitch, paths) in tuned:
        row = []
        for block in range(1, 7):
            terms = [t for t in steps_of(pitch) if (t[1] - LO) // 12 == block]
            row.append(f"{skew(terms, paths, 1, 1, 0):5.2f} /{skew(terms, paths, 0, 0, 0.1):5.2f}")
        print(f"  {label:32s} " + "  ".join(row))
    print()
    print("How exactly a 5th must be set for a scheme to skew no more than the reference octave:")
    print("the error of a 5th or 4th as a share of the error of an octave, with the reference's")
    print("equal steps and the bridge 3rds carrying the error of an octave")
    for title, terms_of in (("contrapuntal", steps_of), ("chordal", spans_of)):
        ref = links(terms_of(tuned[0][1][0]), tuned[0][1][1])
        row = []
        for label, (pitch, paths) in tuned[1:]:
            n = links(terms_of(pitch), paths)
            room = ref[0] + ref[3] - n[0] - n[2]
            row.append(f"{label.strip()} {sqrt(room / n[1]):4.2f}" if room > 0 else f"{label.strip()} never")
        print(f"  {title:12s} " + ";  ".join(row))
    print()
    colored(tuned)
    print()
    cstar = ((1.5 ** 12 / 2.0 ** 7) ** (1 / 7) - 1) / 1.5
    print(f"Chordal cents with one stiffness for every string (Equal Pythagorean coefficient {cstar:.6f})")
    print("  from the fundamental's ratios / from the root string's partials")
    print(f"  {'coefficient':>11s}  " + "  ".join(f"{label.strip():>30s}" for label, _ in SCHEMES))
    for c in (0, 0.0001, 0.0003, 0.0006, 0.001, cstar, 0.0016, 0.002, 0.003):
        row = []
        for _, build in SCHEMES:
            pitch, _ = tune(build(), uniform(c))
            row.append(f"{cents_off(pitch, uniform(c), False):14.2f} /{cents_off(pitch, uniform(c), True):14.2f}")
        print(f"  {c:11.6f}  " + "  ".join(row))


if __name__ == "__main__":
    main()
