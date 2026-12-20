"""Sharp attained endpoints for occupational E1 contrasts. Run on Colab."""
import contextlib
import io
import itertools
import json
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import rater_sensitivity as reference


def lower_endpoint(rows, gamma):
    if not rows or gamma < 1:
        raise ValueError("Expected tasks and a distortion factor of at least one")
    masses = {-1: 0, 0: 0, 1: 0}
    missing = []
    known_sum = 0
    for weight, label in rows:
        if weight < 0:
            raise ValueError("Negative task time")
        if label is None:
            missing.append(weight)
        else:
            masses[label] += weight
            known_sum += label
    missing.sort()
    unknown_time = sum(missing)
    if sum(masses.values()) + unknown_time <= 0:
        raise ValueError("Zero total task time")
    prefix = 0
    best = None
    for k in range(len(missing) + 1):
        positive = masses[1] + prefix
        negative = masses[-1] + unknown_time - prefix
        numerator = positive - gamma * negative
        zero_factor = gamma if numerator >= 0 else 1
        denominator = positive + gamma * negative + zero_factor * masses[0]
        equal_mean = Fraction(known_sum + 2*k - len(missing), len(rows))
        endpoint = Fraction(numerator, denominator) - equal_mean
        if best is None or endpoint < best:
            best = endpoint
        if k < len(missing):
            prefix += missing[k]
    return best


def check_exhaustive(rows, gamma, endpoint):
    """At the true endpoint every centered sum is >=0 and one equals zero."""
    missing = [i for i, (_, label) in enumerate(rows) if label is None]
    labels = [label for _, label in rows]
    if len(missing) > 12:
        raise ValueError("Occupation outside the pinned enumeration frame")
    attained = False
    for corner in itertools.product((-1, 1), repeat=len(missing)):
        for i, label in zip(missing, corner):
            labels[i] = label
        center = Fraction(sum(labels), len(rows)) + endpoint
        terms = [w * (v - center) for (w, _), v in zip(rows, labels)]
        worst = sum(min(z, gamma*z) for z in terms)
        if worst < 0:
            raise ValueError("A completion violates the claimed bound")
        attained |= worst == 0
    if not attained:
        raise ValueError("No compatible completion attains the claimed bound")


def main():
    old = json.loads(Path("sensitivity.json").read_text())
    details = {}
    point = Fraction(1, 100)
    for times, expected in [([102, 49], point), ([101, 49], Fraction(3, 398))]:
        rows = list(zip(times, [1, 0]))
        if lower_endpoint(rows, 2) != expected:
            raise ValueError("Boundary example differs")
        check_exhaustive(rows, 2, expected)

    # The existing join calls radius once per occupation, in the same order as
    # the details it emits. Carry each interval inside that occupation's record.
    def measure(rows, prior):
        reverse = [(w, -d if d is not None else None) for w, d in rows]
        lo = lower_endpoint(rows, 2)
        hi = -lower_endpoint(reverse, 2)
        if lower_endpoint(rows, 1) != Fraction(prior["lo"]) or -lower_endpoint(reverse, 1) != Fraction(prior["hi"]):
            raise ValueError("Upper or lower endpoint differs at the original weights")
        check_exhaustive(rows, 2, lo)
        check_exhaustive(reverse, 2, -hi)
        return dict(lo=str(lo), hi=str(hi), sign=prior["sign"],
                    corners=0, critical_ratio=None, unbounded=False)

    buffer = io.StringIO()
    with patch.object(reference, "radius", measure), contextlib.redirect_stdout(buffer):
        reference.analyze()
    result = json.loads(buffer.getvalue())
    if result["input_sha256"] != old["input_sha256"] or set(result["details"]) != set(old["details"]):
        raise ValueError("Occupation inventory or source fingerprint differs")
    for code, record in result["details"].items():
        details[code] = {key: record[key] for key in ("lo", "hi")}
    lo = [Fraction(record["lo"]) for record in details.values()]
    hi = [Fraction(record["hi"]) for record in details.values()]
    strict = dict(positive=sum(x > 0 for x in lo), negative=sum(x < 0 for x in hi))
    if strict != old["strict_signs_retained"]["2"]:
        raise ValueError("Sign counts differ from the stored exhaustive run")
    return dict(input_sha256=result["input_sha256"], occupations=len(details), gamma=2,
                strict_signs=strict, at_least_one_point=dict(positive=sum(x >= point for x in lo),
                negative=sum(x <= -point for x in hi)), details=details)


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
