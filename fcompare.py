"""Compare a program's output with the expected (gfortran's), allowing for
differences in how numbers are formatted: list-directed output with wide
fields and many digits matches compact output of the same values.

    python fcompare.py EXPECTED ACTUAL [--strict-punct] [--stream] [-v]

Each line is split into tokens: numbers, and runs of other characters.
Numbers match when their values agree to the precision of the one printed
with fewer digits (0.123 matches 0.123000003; 0.124 does not); an INTEGER
token must equal the other exactly. Other tokens must be equal. Blanks are
ignored, and so are commas, semicolons and parentheses between tokens
unless --strict-punct is given. Lines are compared one by one, or with
--stream as one sequence of tokens (for output whose line breaks differ).
Blank lines at the end are ignored. Exit status 0 when the outputs match,
1 when they differ (the first difference is printed), 2 for a usage error.
"""
import math
import re
import sys

NUM = re.compile(r'[+-]?(?:\d+\.?\d*|\.\d+)(?:[eEdDqQ][+-]?\d+|(?<=\d)[+-]\d{3})?|[+-]?(?:Infinity|Inf|NaN)\b',
                 re.IGNORECASE)
PUNCT = set(',;()')


def tokens(line, strict_punct=False):
    """The tokens of line: (True, text) for a number, (False, text) else."""
    out = []
    pos = 0
    for m in NUM.finditer(line):
        # (A number glued to a word, as x1 or e5, is part of the word.)
        if m.start() > 0 and (line[m.start() - 1].isalnum() or line[m.start() - 1] == '_'):
            continue
        if m.end() < len(line) and (line[m.end()].isalpha() or line[m.end()] == '_'):
            continue
        out += words(line[pos:m.start()], strict_punct)
        out.append((True, m.group()))
        pos = m.end()
    out += words(line[pos:], strict_punct)
    return out


def words(text, strict_punct):
    """The tokens of text that holds no number."""
    out = []
    for w in text.split():
        if not strict_punct:
            w = w.strip(''.join(PUNCT))
            if not w:
                continue
        out.append((False, w))
    return out


def value(text):
    """The value of number token text, and the size of a unit in its last
    printed digit (0 for an INTEGER token)."""
    t = text.lower().replace('d', 'e').replace('q', 'e')
    if re.fullmatch(r'[+-]?(infinity|inf)', t):
        return (-math.inf if t.startswith('-') else math.inf), 0.0
    if re.fullmatch(r'[+-]?nan', t):
        return math.nan, 0.0
    # (gfortran writes 1.0+100 for an exponent of three digits.)
    m = re.fullmatch(r'([+-]?[\d.]+)([+-]\d{3})', t)
    if m:
        t = m.group(1) + 'e' + m.group(2)
    mant, _, exp = t.partition('e')
    if '.' not in mant and not exp:
        return float(int(mant)), 0.0
    frac = len(mant.partition('.')[2])
    return float(t), 10.0 ** (int(exp or 0) - frac)


def numbers_match(a, b):
    """Whether number token b (printed) matches a (expected)."""
    va, ua = value(a)
    vb, ub = value(b)
    if math.isnan(va) or math.isnan(vb):
        return math.isnan(va) and math.isnan(vb)
    if math.isinf(va) or math.isinf(vb):
        return va == vb
    # (An INTEGER expected is an INTEGER printed: 2.0 for it is a REAL. A REAL
    # expected may be printed without a point, as C's %g writes 2.0.)
    if ua == 0:
        return ub == 0 and va == vb
    # (Each printed value is the true one rounded to its last digit: they
    # agree when within half a unit of the coarser of the two.)
    unit = max(ua, ub)
    return abs(va - vb) <= 0.5 * unit * (1 + 1e-9) + 1e-300


def tokens_match(x, y):
    if x[0] and y[0]:
        return numbers_match(x[1], y[1])
    return x == y


def lines_of(text):
    lines = text.replace('\r', '').split('\n')
    while lines and not lines[-1].strip():
        lines.pop()
    return lines


def compare(expected, actual, strict_punct=False, stream=False):
    """None when the outputs match, else a description of the first
    difference."""
    el, al = lines_of(expected), lines_of(actual)
    if stream:
        et = [t for l in el for t in tokens(l, strict_punct)]
        at = [t for l in al for t in tokens(l, strict_punct)]
        for i, (x, y) in enumerate(zip(et, at)):
            if not tokens_match(x, y):
                return 'token %d: expected %r, got %r' % (i + 1, x[1], y[1])
        if len(et) != len(at):
            return 'expected %d tokens, got %d' % (len(et), len(at))
        return None
    for i, (e, a) in enumerate(zip(el, al)):
        et, at = tokens(e, strict_punct), tokens(a, strict_punct)
        bad = [k for k, (x, y) in enumerate(zip(et, at)) if not tokens_match(x, y)]
        if bad or len(et) != len(at):
            what = ('token %d: expected %r, got %r' % (bad[0] + 1, et[bad[0]][1], at[bad[0]][1]) if bad
                    else 'expected %d tokens, got %d' % (len(et), len(at)))
            return 'line %d: %s\n  expected: %s\n  got:      %s' % (i + 1, what, e, a)
    if len(el) != len(al):
        return 'expected %d lines, got %d' % (len(el), len(al))
    return None


def main(argv):
    args = [a for a in argv if not a.startswith('-')]
    opts = [a for a in argv if a.startswith('-')]
    if len(args) != 2 or any(o not in ('--strict-punct', '--stream', '-v') for o in opts):
        print(__doc__, file=sys.stderr)
        return 2
    texts = [open(f, encoding='utf-8', errors='replace', newline='').read() for f in args]
    diff = compare(texts[0], texts[1], '--strict-punct' in opts, '--stream' in opts)
    if diff is None:
        if '-v' in opts:
            print('match')
        return 0
    print(diff)
    return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
