"""Reproduce the two analyses first; then check every sorted threshold."""
import contextlib
import io
import json
from pathlib import Path
import rater_sensitivity as reference
from sorted_threshold import worst_relative_error


def probe(rows, prior):
    sign = prior["sign"]
    result = {"sign": sign, "critical_ratio": None, "unbounded": False, "corners": 0}
    if sign in ("positive", "negative"):
        weights, labels = zip(*rows)
        threshold, _, indices = worst_relative_error(weights, labels, 1 if sign == "positive" else -1)
        result.update(critical_ratio=str(threshold) if threshold is not None else None,
                      unbounded=threshold is None, corners=len(indices) + 1)
    return result


def main():
    old = json.loads(Path("sensitivity.json").read_text())
    reference.radius = probe
    result = io.StringIO()
    with contextlib.redirect_stdout(result):
        reference.analyze()
    new = json.loads(result.getvalue())
    if new["input_sha256"] != old["input_sha256"] or set(new["details"]) != set(old["details"]):
        raise ValueError("Source or occupational frame differs")
    for occupation, record in old["details"].items():
        if any(record[key] != new["details"][occupation][key] for key in ("sign", "critical_ratio", "unbounded")):
            raise ValueError("Threshold differs for " + occupation)
    if new["strict_signs_retained"] != old["strict_signs_retained"]:
        raise ValueError("Sensitivity counts differ")
    return {"occupations": new["occupations"], "candidate_assignments_for_strict_signs": new["assignments"],
            "counts": new["strict_signs_retained"], "input_sha256": new["input_sha256"]}

if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))