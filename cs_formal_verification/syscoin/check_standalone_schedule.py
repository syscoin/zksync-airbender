"""Compare public worker decisions through the first WHIR query join.

Each capture must separately pass the complete standalone work replay.
Ordinary calls and OS scheduling inputs are absent from these files.
A divergence diagnoses different worker commands after a common public
worker prefix. It cannot establish the cause of the scheduling difference.
"""
import argparse
from itertools import combinations
from pathlib import Path

from check_app_work import (
    ATOMIC, NONCE, PREFIX, PROBE, REPORT, START, VERIFY, WORD, exact, read, require,
)
from check_standalone_work import replay


def public(directory):
    with (directory / "starts.le32").open("rb") as starts, \
            (directory / "events.le32").open("rb") as events, \
            (directory / "observations.le32").open("rb") as stream:
        pending = {}
        tick = 0
        while True:
            tag, = read(stream, WORD)
            if tag == 0:
                job, = read(stream, WORD)
                index, seed, width, cores, check, report = read(starts, START)
                require(index == job and not pending, "Bad launch")
                command = ("launch", job)
                notice = seed, width, cores, check, report
            elif tag in (1, 2):
                job, lane, nonce, previous = read(stream, ATOMIC)
                command = ("poll" if tag == 1 else "publish", lane)
                notice = job, lane, nonce, previous
            elif tag == 3:
                job, lane, nonce, _, passed = read(stream, PROBE)
                # The recorder filled these result fields after the issue.
                # Ticket numbers use the complete worker clock.
                pending[tick] = passed
                command = ("issue", lane)
                notice = job, lane, nonce
            elif tag == 4:
                ticket, = read(stream, NONCE)
                require(ticket in pending, "Completion without an issue")
                command = ("complete", ticket)
                notice = ticket, pending.pop(ticket)
            elif tag == 5:
                event, = read(stream, WORD)
                require(not pending, "Unfinished probe at event")
                if event == 8:
                    return
                command = ("event", event)
                if event % 2 == 0:
                    notice = read(events, VERIFY)
                else:
                    report = read(events, REPORT)
                    notice = report, tuple(read(events, PREFIX) for _ in range(report[-1]))
            elif tag == 6:
                event, = read(stream, WORD)
                command = ("digest", event)
                notice = exact(stream, 32)
            else:
                raise ValueError("Unknown worker record")
            yield command, notice
            tick += 1


def compare(left, right):
    a, b = public(left), public(right)
    try:
        for tick, ((first, x), (second, y)) in enumerate(zip(a, b, strict=True)):
            if first != second:
                print(f"PASS distinct decisions after {tick} shared worker records, "
                      f"{first[0]} {first[1]} vs {second[0]} {second[1]}")
                return
            if x != y:
                print(f"Different public replies at {tick} prevent a comparison of later commands")
                return
        print("Identical decisions and notices before event 8")
    finally:
        a.close()
        b.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", nargs="+", type=Path)
    paths = parser.parse_args().captures
    if len(paths) < 2:
        parser.error("supply at least two captures")
    for i, path in enumerate(paths):
        print(f"CHECK capture {i}")
        replay(path)
    for (i, left), (j, right) in combinations(enumerate(paths), 2):
        print(f"CHECK pair {i} {j}")
        compare(left, right)
