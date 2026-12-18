"""Exact sign-breakdown threshold for missing task-label contrasts.

Use fractions or integers for unnormalised times. Supply sign=+1 when the
baseline contrast is claimed positive, or -1 when it is claimed negative.
Return None for an unbounded strict sign. Raise ValueError if even the
uncorrected sign is not guaranteed. The returned count and ordering recover
a limiting label assignment, including for tied times.
"""
from fractions import Fraction


def worst_relative_error(times, differences, sign):
    if sign not in (-1, 1) or len(times) != len(differences) or not times:
        raise ValueError("Expected paired nonempty data and a sign of +1 or -1")
    known_mass = {-1: Fraction(0), 0: Fraction(0), 1: Fraction(0)}
    missing = []
    known_label_sum = 0
    for index, (time, label) in enumerate(zip(times, differences)):
        mass = Fraction(time)
        if mass < 0:
            raise ValueError("Negative task time")
        if label is None:
            missing.append((mass, index))
        elif label in (-1, 0, 1):
            value = sign * label
            known_mass[value] += mass
            known_label_sum += value
        else:
            raise ValueError("Unexpected task-label contrast")
    missing.sort()
    unknown_mass = sum((mass for mass, _ in missing), Fraction(0))
    if sum(known_mass.values()) + unknown_mass == 0:
        raise ValueError("Positive total time required")
    n = len(times)
    m = len(missing)
    prefix = Fraction(0)
    least = None
    worst_count = None
    for k in range(m + 1):
        center = Fraction(known_label_sum + 2*k - m, n)
        positive = known_mass[1] + prefix
        negative = known_mass[-1] + unknown_mass - prefix
        gain = (1-center)*positive + max(-center, 0)*known_mass[0]
        loss = (1+center)*negative + max(center, 0)*known_mass[0]
        if gain <= loss:
            raise ValueError("Strict baseline sign fails for a compatible assignment")
        if loss:
            ratio = gain / loss
            if least is None or ratio < least:
                least, worst_count = ratio, k
        if k < m:
            prefix += missing[k][0]
    return least, worst_count, [index for _, index in missing]