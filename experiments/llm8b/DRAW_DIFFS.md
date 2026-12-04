# Draw-level evaluation losses and group-level strength comparisons

## Replication evaluation losses

ΔNLL is the finished network policy's mean next-token negative log-likelihood minus the local policy's, in nats per predicted token. Positive values favor local. Each entry uses 32 windows covering the first 16,384 tokens of that text, with 511 predicted tokens per window. Each policy mean was recomputed from its stored window losses and checked against its archived NLL. The fields are `policies` for WikiText-2 test and `extra_domain.policies` for *Pride and Prejudice*. The policy keys are `task_select` (network) and `local_select`. See [replication protocol](experiments/20261008_decision/docs/specs/REPLICATION.md) and [loss computation](experiments/20261008_decision/src/replicate.py).

| Model | Draw | WikiText-2 test ΔNLL | Novel ΔNLL |
| --- | --- | --- | --- |
| Qwen3-8B | 1 | +0.00692097 | -0.00961745 |
| Qwen3-8B | 2 | -0.02245444 | +0.00619317 |
| Qwen3-8B | 3 | -0.02167653 | -0.00897724 |
| Llama-3-8B | 1 | +0.01205986 | +0.05313779 |
| Llama-3-8B | 2 | +0.00426874 | +0.02923262 |
| Llama-3-8B | 3 | +0.00499096 | +0.01297491 |

Llama draw 3 favored local on both texts, as did draws 1 and 2. Its novel gap was the smallest of the three.

## Strength agreement and selection-score margins

R denotes the Table II replication and C the 4K selection control. In every model/draw pair, the ordered window offsets and token hashes agree for fitting (2,048 tokens) and selection (4,096). The evaluation intervals changed from [0, 16384) to [65536, 81920) on each text. The 4K control also added 8,192 diagnostic training tokens. For each policy we joined the two decision logs by zero-based block and group, checked the three candidate scores, and compared the installed strengths exactly. All **1,088 of 1,088** group choices agree. See [control design](experiments/20261008_selection_controls/docs/specs/PROTOCOL.md) and [control implementation](experiments/20261008_selection_controls/src/scale_selection.py).

The gap is the runner-up selection score minus the best score for a single group. Exact ties have gap zero. For this comparison a near-tie has a positive gap at most `1e-6`, measured in the policy's own units (summed per-map MSE for local, nats per token for network). This reporting cutoff has no role in choosing a strength. Both implementations choose the smallest strength at an exact tie. The tie and margin columns give replication / control.

| Model | Draw | Policy | Identical / compared | Exact ties R / C | Near-ties R / C | Smallest positive gap R / C |
| --- | --- | --- | --- | --- | --- | --- |
| Qwen3-8B | 1 | local | 144/144 | 1 / 1 | 2 / 2 | 3.51858e-07 / 3.51858e-07 |
| Qwen3-8B | 1 | network | 144/144 | 1 / 1 | 1 / 0 | 9.53674e-07 / 1.04308e-06 |
| Qwen3-8B | 2 | local | 144/144 | 1 / 1 | 1 / 1 | 2.53983e-07 / 2.53983e-07 |
| Qwen3-8B | 2 | network | 144/144 | 1 / 1 | 0 / 0 | 8.10623e-06 / 8.31485e-06 |
| Llama-3-8B | 1 | local | 128/128 | 1 / 1 | 12 / 12 | 7.79073e-09 / 7.79073e-09 |
| Llama-3-8B | 1 | network | 128/128 | 1 / 1 | 0 / 0 | 2.86102e-06 / 3.03984e-06 |
| Llama-3-8B | 2 | local | 128/128 | 1 / 1 | 12 / 12 | 6.75084e-09 / 6.75084e-09 |
| Llama-3-8B | 2 | network | 128/128 | 1 / 1 | 0 / 0 | 2.26498e-05 / 2.22921e-05 |

The Qwen draw-1 network decision at block 0, attention output, illustrates the cutoff. Both runs chose 0.5. The gap was 9.53674e-7 in replication and 1.04308e-6 in the control. The recorded strengths agree even at this margin. The corresponding records are `experiments/20261008_decision/results/qwen3_replicate_1/decisions.jsonl:6` and `experiments/20261008_selection_controls/results/qwen3_draw1_n4096/decisions.jsonl:4`.

## Qwen3-8B group strengths

Each cell lists the four common strengths in execution order, **query/key/value, attention output, gate/up, down**. Each value represents the paired replication and control entries. Both tables use zero-based block numbers.

| Block | Draw 1 local | Draw 1 network | Draw 2 local | Draw 2 network |
| --- | --- | --- | --- | --- |
| 0 | 0 1 1 0.5 | 0 0.5 0.5 1 | 0 1 1 0.5 | 0 1 1 0 |
| 1 | 1 1 1 1 | 1 0 0 0 | 1 1 1 1 | 0 0 1 1 |
| 2 | 1 1 0 1 | 0 0 0.5 0 | 1 1 0.5 1 | 0 0 0 0 |
| 3 | 1 1 1 1 | 0 1 0 0 | 1 1 1 1 | 0 1 0 0.5 |
| 4 | 1 1 1 1 | 0 0 0.5 0 | 1 1 1 1 | 0.5 1 1 0 |
| 5 | 1 1 1 1 | 1 1 0 0 | 1 1 1 1 | 0 0 0 0 |
| 6 | 1 1 1 0.5 | 0 1 0 1 | 1 1 1 0 | 1 0 0 0.5 |
| 7 | 1 1 1 1 | 0 1 0 1 | 1 1 1 1 | 1 1 1 1 |
| 8 | 1 1 1 0.5 | 0.5 0 0 0.5 | 1 1 1 0.5 | 1 0 0 0 |
| 9 | 1 1 1 0.5 | 0.5 0 1 0 | 1 1 1 0.5 | 1 0 0 0.5 |
| 10 | 1 1 1 0.5 | 0.5 0 0 0 | 1 1 1 0.5 | 1 0 0.5 0 |
| 11 | 1 1 1 0.5 | 0 1 0 0 | 1 1 1 0.5 | 0 1 0 0.5 |
| 12 | 1 1 1 0.5 | 0 0 0 0 | 1 1 1 0.5 | 0.5 0.5 0.5 0 |
| 13 | 1 1 1 0.5 | 0 0 0 0.5 | 1 1 1 0.5 | 1 1 0 0 |
| 14 | 1 1 1 0.5 | 0.5 1 0.5 0.5 | 1 1 1 0.5 | 0 0.5 1 0 |
| 15 | 1 1 1 0.5 | 0 0 0 1 | 1 1 1 0.5 | 0 0 0.5 1 |
| 16 | 1 1 1 0 | 0 0 1 0 | 1 1 1 0.5 | 0 0.5 0.5 0 |
| 17 | 1 1 1 0.5 | 1 0 0.5 0 | 1 1 1 0.5 | 0 0 0.5 0 |
| 18 | 1 1 1 0.5 | 0.5 0 0 0 | 1 1 1 0.5 | 0.5 0 0 0 |
| 19 | 1 1 1 0.5 | 0.5 0.5 1 1 | 1 1 1 0.5 | 0 0 0 0 |
| 20 | 1 1 1 0.5 | 0.5 0 1 1 | 1 1 1 0.5 | 0 0 0 0 |
| 21 | 1 1 1 0.5 | 0 0 0 0 | 1 1 1 0.5 | 0 0 0 0 |
| 22 | 1 1 1 0.5 | 0 0 0 0.5 | 1 1 1 0.5 | 0 0 0 0 |
| 23 | 1 1 1 0.5 | 0 0 1 0 | 1 1 1 0.5 | 0 0 1 0 |
| 24 | 1 1 1 0.5 | 0.5 0 0.5 0 | 1 1 1 0.5 | 0 0 1 0.5 |
| 25 | 1 1 1 0.5 | 0.5 0 1 0.5 | 1 1 1 0.5 | 0 0.5 0 0 |
| 26 | 1 1 1 0.5 | 1 0 0 0 | 1 1 1 0.5 | 0 1 1 1 |
| 27 | 1 1 1 0.5 | 1 0 0 0 | 1 1 1 0.5 | 1 0 1 1 |
| 28 | 1 1 1 0.5 | 0 0 0.5 1 | 1 1 1 0.5 | 0 0 0.5 0 |
| 29 | 1 1 0.5 0.5 | 0 1 0 0 | 1 1 0.5 0.5 | 0 0 0 0 |
| 30 | 1 1 0.5 0.5 | 1 0 0 1 | 1 1 0.5 0.5 | 0.5 0 0.5 1 |
| 31 | 0.5 1 0.5 0.5 | 0.5 1 0 0 | 0.5 1 0.5 0.5 | 1 0.5 0 0 |
| 32 | 1 1 0.5 0.5 | 0.5 0 0.5 0 | 0.5 1 0.5 0.5 | 1 0 0 0 |
| 33 | 0.5 1 0.5 0.5 | 1 0 0 0 | 1 1 0.5 0.5 | 0 0 0 0 |
| 34 | 0.5 1 0.5 0.5 | 0.5 0.5 0.5 0.5 | 0.5 1 1 0 | 0 0.5 0 0.5 |
| 35 | 1 1 1 1 | 0 0 0 0 | 1 1 1 1 | 0 0 0 0 |

## Llama-3-8B group strengths

| Block | Draw 1 local | Draw 1 network | Draw 2 local | Draw 2 network |
| --- | --- | --- | --- | --- |
| 0 | 0 1 1 0.5 | 0 1 1 0.5 | 0 1 1 0.5 | 0 1 0 1 |
| 1 | 1 1 1 1 | 0 0.5 0.5 0.5 | 1 1 1 1 | 0.5 1 1 0 |
| 2 | 1 1 1 0.5 | 0 1 0 1 | 1 1 1 0.5 | 0 1 0 0 |
| 3 | 1 1 1 0.5 | 0 1 0 0 | 1 1 1 0.5 | 1 1 0 0 |
| 4 | 1 1 1 0.5 | 0 0 0 1 | 1 1 1 0.5 | 0.5 0.5 0 1 |
| 5 | 1 1 1 0.5 | 0.5 1 0 0.5 | 1 1 1 0.5 | 0 0.5 0 0.5 |
| 6 | 1 1 1 0.5 | 1 0 0.5 0.5 | 1 1 1 0.5 | 1 0 0 0.5 |
| 7 | 1 1 1 0.5 | 0 0 0 0 | 1 1 1 0.5 | 0 1 1 0 |
| 8 | 1 1 1 0.5 | 0 0 0 0 | 1 1 1 0.5 | 0 0.5 0.5 0 |
| 9 | 1 1 1 0.5 | 0.5 0 0 0.5 | 1 1 1 0.5 | 0.5 1 0 0 |
| 10 | 1 1 1 0.5 | 0.5 0.5 0 0 | 1 1 1 0.5 | 1 0 0 0 |
| 11 | 1 1 1 0.5 | 0 0 0 0 | 1 1 1 0.5 | 1 0 0 0.5 |
| 12 | 1 1 1 0.5 | 0 0 1 1 | 1 1 1 0.5 | 0 0 0 0 |
| 13 | 1 0.5 1 0.5 | 0 1 0 0.5 | 1 1 1 0.5 | 0 0 1 0 |
| 14 | 1 1 1 0.5 | 0.5 1 0.5 0 | 1 1 1 0.5 | 0 0 0 0 |
| 15 | 1 0.5 1 0.5 | 0 0 0 0 | 1 1 1 0.5 | 0.5 0.5 1 0 |
| 16 | 1 1 1 0.5 | 0 0.5 0 0 | 1 1 1 0.5 | 0.5 0.5 0.5 0 |
| 17 | 1 1 1 0.5 | 0.5 1 1 0 | 1 1 1 0.5 | 0.5 0.5 0 0.5 |
| 18 | 1 1 1 0.5 | 0 0.5 0 0.5 | 1 1 1 0.5 | 0.5 0 0.5 0 |
| 19 | 1 1 1 0.5 | 0.5 0.5 0.5 0 | 1 1 1 0.5 | 1 0 1 1 |
| 20 | 0.5 1 1 0.5 | 1 1 1 0 | 1 1 1 0.5 | 0 0 1 0 |
| 21 | 0.5 1 1 0.5 | 0 0 1 0.5 | 1 1 1 0.5 | 0 0 0.5 0.5 |
| 22 | 0.5 1 1 0.5 | 0.5 1 0 0 | 1 1 1 0.5 | 0.5 0 0 0 |
| 23 | 0.5 1 0.5 0.5 | 0 0 0 0 | 1 1 1 0.5 | 0 0 0.5 1 |
| 24 | 0.5 1 0.5 0.5 | 0 0 0 0 | 1 1 1 0.5 | 0.5 0 0 0.5 |
| 25 | 0.5 1 0.5 0.5 | 1 0.5 0.5 0 | 1 1 1 0.5 | 1 0.5 0.5 0 |
| 26 | 0.5 1 0.5 0.5 | 0.5 0.5 0 0.5 | 1 1 1 0.5 | 1 0 0 0 |
| 27 | 0.5 1 0.5 0.5 | 0.5 0.5 0 0 | 1 1 1 0.5 | 0 1 0 0 |
| 28 | 0.5 1 0.5 0.5 | 0 1 0.5 0 | 1 1 1 0.5 | 0 0.5 0 0.5 |
| 29 | 0.5 1 0.5 0.5 | 1 1 0.5 0.5 | 0.5 1 1 0.5 | 0 0.5 0 0 |
| 30 | 0.5 1 0.5 0.5 | 0 0 1 1 | 1 1 1 0.5 | 1 0 0.5 0.5 |
| 31 | 0.5 1 0.5 0.5 | 0 1 0 0 | 1 1 1 1 | 0.5 1 0.5 0 |

## Reproduce the tables

Run this Python 3 script from the directory containing `experiments/`. It reads only JSON and JSONL records and writes the tables to standard output.

```python
import json
from math import isclose, isfinite
from pathlib import Path
from statistics import mean

root = Path("experiments")
rep = root / "20261008_decision/results"
ctl = root / "20261008_selection_controls/results"
models = {"Qwen3-8B": ("qwen3", 36), "Llama-3-8B": ("llama3", 32)}
policies = {"local": "local_select", "network": "task_select"}
near = 1e-6  # Descriptive cutoff in each policy's native selection-score units.


def read(path):
    return json.loads(path.read_text())


def table(headers, rows):
    for row in [headers, ["---"] * len(headers), *rows]:
        print("| " + " | ".join(map(str, row)) + " |")
    print()


def loss(record):
    values = record["sequence_nll"]
    assert len(values) == 32 and record["scored_tokens"] == 32 * 511
    value = mean(values)
    assert isclose(value, record["nll"], rel_tol=0, abs_tol=1e-12)
    return value


def decisions(run, policy, layers):
    chosen, gaps = {}, {}
    for line in (run / "decisions.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["policy"] != policy:
            continue
        for choice in row["choices"]:
            key = (row["layer"], choice["group"])
            assert key not in chosen
            scores = sorted((s["score"], s["alpha"]) for s in choice["scores"])
            assert sorted(a for _, a in scores) == [0, 0.5, 1]
            assert all(isfinite(v) for v, _ in scores)
            assert choice["alpha"] == scores[0][1]
            chosen[key] = choice["alpha"]
            gaps[key] = scores[1][0] - scores[0][0]
    assert set(chosen) == {(b, g) for b in range(layers) for g in range(4)}
    return chosen, gaps


def compare_inputs(original, control):
    a, b = read(original / "data.json"), read(control / "data.json")
    assert Path(b["base_run"]).name == original.name
    for split, count in [("cal", 4), ("select", 8)]:
        starts = b["starts"][split]
        assert len(starts) == count
        assert a["offsets"][split] == [[x, x + 512] for x in starts]
        assert a["token_hashes"][split] == b["token_hashes"][split]
    for split in ["eval", "eval_extra"]:
        assert a["offsets"][split] == [[0, 16384]]
        assert b["starts"][split] == list(range(65536, 81920, 512))
        assert a["token_hashes"][split] != b["token_hashes"][split]


def tie_counts(gaps):
    exact = sum(g == 0 for g in gaps.values())
    close = sum(0 < g <= near for g in gaps.values())
    smallest = min(g for g in gaps.values() if g > 0)
    return exact, close, smallest


loss_rows, match_rows, schedules = [], [], {}
for model, (slug, layers) in models.items():
    for draw in (1, 2, 3):
        original = rep / f"{slug}_replicate_{draw}"
        r = read(original / "results.json")
        row = [model, draw]
        for domain in (r["policies"], r["extra_domain"]["policies"]):
            local = loss(domain["local_select"])
            network = loss(domain["task_select"])
            row.append(f"{network-local:+.8f}")
        loss_rows.append(row)
        if draw == 3:
            continue
        control = ctl / f"{slug}_draw{draw}_n4096"
        compare_inputs(original, control)
        for name, policy in policies.items():
            a, gaps_a = decisions(original, policy, layers)
            b, gaps_b = decisions(control, policy, layers)
            matches = sum(a[k] == b[k] for k in a)
            ties_a, near_a, min_a = tie_counts(gaps_a)
            ties_b, near_b, min_b = tie_counts(gaps_b)
            match_rows.append([model, draw, name, f"{matches}/{len(a)}",
                               f"{ties_a} / {ties_b}", f"{near_a} / {near_b}",
                               f"{min_a:.6g} / {min_b:.6g}"])
            schedules[model, draw, name] = (a, b)

print("## Replication evaluation losses\n")
table(["Model", "Draw", "WikiText-2 test ΔNLL", "Novel ΔNLL"], loss_rows)
print("## Strength agreement and selection-score margins\n")
table(["Model", "Draw", "Policy", "Identical / compared", "Exact ties R / C",
       "Near-ties R / C", "Smallest positive gap R / C"], match_rows)

for model, (_, layers) in models.items():
    print(f"## {model} group strengths\n")
    rows = []
    for layer in range(layers):
        row = [layer]
        for draw in (1, 2):
            for name in policies:
                a, b = schedules[model, draw, name]
                values = []
                for g in range(4):
                    x, y = a[layer, g], b[layer, g]
                    values.append(f"{x:g}" if x == y else f"{x:g}/{y:g}")
                row.append(" ".join(values))
        rows.append(row)
    table(["Block", "Draw 1 local", "Draw 1 network",
           "Draw 2 local", "Draw 2 network"], rows)
```
