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
    chains      seven chains of pure 5ths spanning the keyboard, joined by six matched octaves
                C4-C5 to F4-F5. The octaves of one key in seven are left about 17 cents wide.
    pythagorean Equal Pythagorean: the same chains, joined by six octaves each widened by a
                seventh of the Pythagorean comma, so that every octave is equally wide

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


def chains(join='o'):
    return [(x, x + 7, '5') for x in range(LO, HI - 6)] + [(60 + c, 72 + c, join) for c in range(6)]


SCHEMES = [("reference octave, equal", reference), ("Romantic Meantone as published", meantone),
           ("  without the octave drop", lambda: meantone(False)),
           ("Baroque Clavitone as published", baroque), ("chains of 5ths, matched joins", chains),
           ("Equal Pythagorean", lambda: chains('w'))]


KIND = {'o': 0, 'w': 0, '5': 1, '4': 1, 'm': 2, 'j': 2, 'e': 3}   # octave, 5th or 4th, bridge 3rd, equal step


def tune(links, coef):
    """Pitches in octaves, and what lies between every two keys along the tree of links.

    paths[a][b] is (octaves, 5ths and 4ths, bridge 3rds, equal steps, squared stretch): the
    number of tuned links of each kind between a and b, and the sum over the octaves among
    them of the square of the stretch in cents of a matched octave on its lower string.
    """
    def octave(lo):
        return 1 + log2(1 + 1.5 * coef(lo))

    def size(a, b, t):
        if t == 'o':
            return octave(a) if b == a + 12 else -octave(b)
        if t == 'w':
            return WIDE if b > a else -WIDE
        if t == '5':
            return P5 if b > a else -P5
        if t == '4':
            return P4 if b > a else -P4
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
    for a, b, t in links:
        graph[a].append((b, size(a, b, t), weight(a, b, t)))
        graph[b].append((a, size(b, a, t), weight(a, b, t)))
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
