"""Replay the optional CPU event stream of one complete public fixture search."""
from hashlib import blake2s, sha256
from pathlib import Path
from runpy import run_path
from struct import Struct
import argparse

PROBES = run_path(str(Path(__file__).with_name("check_probes.py")))
EVENT = Struct("<4Q")
VERIFY = Struct("<19I")
CHUNK = 65536
NONE = (1 << 64) - 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


def replay(role, packets, directory):
    raw = (Path(__file__).resolve().parents[2] / "fixtures/native/erc20_320.le32").read_bytes()
    require(sha256(raw).hexdigest() == PROBES["PIN"], "Unexpected fixture")
    seed, bits, recorded = PROBES["inputs"](role, PROBES["RAW"].unpack(raw))
    record = (directory / "verification.bin").read_bytes()
    require(len(record) == VERIFY.size, "Expected one full verification")
    check = VERIFY.unpack(record)
    require(check[:8] == tuple(seed) and check[10] == bits, "Verification seed or width")
    digest = blake2s(record[:40]).digest()
    require(digest == record[44:] and check[11] < 1 << (32 - bits), "Final digest")
    draw = (directory / "draw.bin").read_bytes()
    chain = digest
    for _ in range(5 if role == "memory" else 1):
        chain += blake2s(chain[-32:]).digest()
    require(draw == chain, "Host draw")
    reduced = (directory / "reduced.bin").read_bytes()
    n = 42 if role == "memory" else 12
    fmt = Struct(f"<{n}I")
    used = fmt.unpack_from(draw, 4)
    require(reduced == fmt.pack(*(x % 2013265921 for x in used)), "Challenge reduction")
    require((directory / "last.bin").read_bytes() == draw[-32:], "Retained state")
    chosen = check[8] + (check[9] << 32)
    packet = PROBES["PACKET"]
    with (directory / "events.bin").open("rb") as events, packets.open("rb") as data:
        tag, width, cores, deterministic = EVENT.unpack(events.read(EVENT.size))
        require(tag == 0 and width == bits and 1 <= cores <= 192 and deterministic <= 1, "Header")
        serial = bits <= 16
        n = 1 if serial else cores
        if n == 1 or deterministic:
            require(chosen == recorded, "Unexpected winner for the pinned fixture")
        # Keep the issue count apart from the completed count. A different
        # worker may publish while this worker still has an outstanding hash.
        counts = [0] * n
        phase = ["issue" if serial else "poll"] * n
        live = {}
        matches = {}
        winner = NONE
        position = 0
        issued = 0
        prefix = blake2s(record[:32])
        while True:
            position += 1
            raw = events.read(EVENT.size)
            require(len(raw) == EVENT.size, "Missing finalization")
            op, w, a, b = EVENT.unpack(raw)
            if op == 5:
                require((w, a, b) == (chosen, 0, 0) and chosen == winner, "Wrong winner")
                require(not live and all(p == "done" for p in phase), "Premature join")
                break
            if op == 3:
                require(w in live and a == b == 0, "Unknown completion")
                lane, nonce, ok = live.pop(w)
                require(phase[lane] == "wait", "Unexpected completion")
                if ok:
                    matches[lane] = nonce
                    phase[lane] = "done" if serial else "publish"
                    if serial:
                        winner = nonce
                else:
                    phase[lane] = "issue" if serial or counts[lane] % CHUNK else "poll"
                continue
            require(w < n, "Unknown worker")
            block, offset = divmod(counts[w], CHUNK)
            nonce = (block * n + w) * CHUNK + offset
            if op == 1:
                require(phase[w] == "poll" and (a, b) == (nonce, winner), "Poll")
                stop = b <= a if deterministic else b != NONE
                phase[w] = "done" if stop else "issue"
            elif op == 2:
                require(phase[w] == "issue" and (a, b) == (nonce, issued), "Issue")
                candidate = data.read(packet.size)
                lane, lo, hi, first, flag = packet.unpack(candidate)
                h = prefix.copy()
                h.update(candidate[4:12])
                require(lane == w and lo + (hi << 32) == a, "Packet binding")
                require(first == int.from_bytes(h.digest()[:4], "little")
                        and flag == int(first < 1 << (32 - bits)), "Probe digest")
                live[position] = (w, a, flag)
                phase[w] = "wait"
                counts[w] += 1
                issued += 1
            elif op == 4:
                require(phase[w] == "publish" and a == matches[w] and b == winner, "Update")
                if deterministic or winner == NONE:
                    winner = min(winner, a)
                phase[w] = "done"
            else:
                raise ValueError("Unexpected event")
        require(events.read(EVENT.size) == EVENT.pack(6, 0, 0, 0), "Digest order")
        require(events.read(EVENT.size) == EVENT.pack(7, winner, 0, 0), "Report order")
        require(not events.read(1) and not data.read(1), "Trailing input")
    print(f"PASS {role} deterministic={deterministic} probes={issued} "
          f"workers={n} matches={len(matches)} winner={winner} events={position+3}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("role", choices=["memory", "unified", "blake"])
    parser.add_argument("packets", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    replay(args.role, args.packets, args.directory)
