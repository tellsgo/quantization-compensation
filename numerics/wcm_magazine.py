"""Reproduce every figure and table of the magazine companion article
"Regenerative Layers" (IEEE Wireless Communications) from this repository.

Fig. 1 and Table I are a schematic and a table of conditions with no data.
Fig. 2  gain of full correction against depth: closed form of Eq. (1) and the
        saved simulation of numerics/crosscheck_numpy.py (results_sim1.json).
Fig. 3  smallest activation-noise example: one scalar layer of unit weight,
        unit signal power, inherited error scaling the signal by z, noise power 0.1.
Table II  mean perplexity over three draws, experiments/llm8b/20261008_decision.
Fig. 4  network rule minus local rule, mean NLL difference over draws 1 and 2 of
        experiments/llm8b/20261008_selection_controls (4096 selection tokens).

Every value is compared with the value printed in the article. Standard library only.
usage: python numerics/wcm_magazine.py
"""
import json, math, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FAIL = []


def check(name, got, want, tol):
    ok = abs(got - want) <= tol
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}: {got:.6g} (article {want})")
    if not ok:
        FAIL.append(name)


def gain_closed(nu, L):
    return 10 * math.log10(((1 + nu) ** L - 1) / sum(nu ** k for k in range(1, L + 1)))


# ---------------- Fig. 2 ----------------
print("Fig. 2: gain of full correction (dB) against depth")
LS = [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64]
CURVES = {1e-4: [0, 3.01008, 4.77121, 6.02082, 7.78216, 9.03199, 10.7938, 12.044, 13.8067, 15.0578, 16.8222, 18.0751],
          0.01: [0, 2.98875, 4.77093, 6.04204, 7.84653, 9.13963, 10.9884, 12.3262, 14.2657, 15.696, 17.8255, 19.4525],
          0.05: [0, 2.90565, 4.76433, 6.12216, 8.10355, 9.57686, 11.7959, 13.5169, 16.261, 18.5451, 22.5194, 26.1531]}
for nu, ys in CURVES.items():
    for L, y in zip(LS, ys):
        check(f"closed form nu={nu} L={L}", gain_closed(nu, L), y, 6e-4 * max(1, abs(y)))
for L, y in zip(LS, [0, 3.0103, 4.77121, 6.0206, 7.78151, 9.0309, 10.7918, 12.0412, 13.8021, 15.0515, 16.8124, 18.0618]):
    check(f"reference 10log10 L at L={L}", 10 * math.log10(L), y, 6e-4 * max(1, abs(y)))
MARKS = {1e-4: [-0.0246986, 3.01808, 6.03606, 9.04952, 12.0254, 15.0812, 18.0805],
         0.01: [-0.00130742, 2.97385, 6.04419, 9.13449, 12.3555, 15.7068, 19.4054],
         0.05: [0.0106165, 2.89823, 6.09175, 9.55486, 13.5196, 18.4774, 26.1215]}
sim = json.load(open(os.path.join(ROOT, "numerics", "results_sim1.json")))["gain_paired"]
for nu, ys in MARKS.items():
    rows = sorted([r for r in sim if abs(r["nu"] - nu) < 1e-12], key=lambda r: r["L"])
    for r, y in zip(rows, ys):
        check(f"simulation nu={nu} L={r['L']}", r["gain_db"], y, 6e-6 * max(1, abs(y)))

# ---------------- Fig. 3 ----------------
print("Fig. 3: scalar layer, noise power 0.1, values at z = 0.5")
k, z = 0.1, 0.5
check("no correction (1-z)^2+k", (1 - z) ** 2 + k, 0.35, 1e-9)
check("noise-blind target k/z^2", k / z ** 2, 0.40, 1e-9)
check("noise-aware target k/(z^2+k)", k / (z ** 2 + k), 0.285714, 1e-6)

# ---------------- Table II ----------------
print("Table II: mean perplexity over three draws")
R = os.path.join(ROOT, "experiments", "llm8b")
POL = [("None", "rtn"), ("Fixed 1/2", "qep_half"), ("Local", "local_select"), ("Network", "task_select")]
TAB = {("qwen3", "wiki"): [12.643, 12.320, 12.119, 11.970], ("qwen3", "novel"): [12.875, 12.618, 12.665, 12.613],
       ("llama3", "wiki"): [8.264, 8.031, 8.018, 8.075], ("llama3", "novel"): [5.786, 5.625, 5.586, 5.766]}
wins = 0
for (m, dom), vals in TAB.items():
    runs = [json.load(open(os.path.join(R, "20261008_decision", "results", f"{m}_replicate_{i}", "results.json"))) for i in (1, 2, 3)]
    pick = (lambda d: d["policies"]) if dom == "wiki" else (lambda d: d["extra_domain"]["policies"])
    for (lab, key), v in zip(POL, vals):
        check(f"{m} {dom} {lab}", sum(pick(d)[key]["ppl"] for d in runs) / 3, v, 5.0001e-4)
    wins += sum(pick(d)["qep_half"]["ppl"] < pick(d)["rtn"]["ppl"] for d in runs)
check("fixed one half beats no correction (comparisons)", wins, 12, 0)

# ---------------- Fig. 4 ----------------
print("Fig. 4: network rule minus local rule, mean NLL over draws 1 and 2 (Llama-3-8B)")
C = [json.load(open(os.path.join(R, "20261008_selection_controls", "results", f"llama3_draw{i}_n4096", "results.json"))) for i in (1, 2)]
for split, lab, want in [("select", "selection", -0.0210), ("diag", "held-out", 0.0084), ("eval", "WikiText-2", 0.0069), ("eval_extra", "novel", 0.075)]:
    diff = sum(d["policies"]["task_select"][split]["nll"] - d["policies"]["local_select"][split]["nll"] for d in C) / 2
    check(f"Fig. 4 {lab}", diff, want, 5.0001e-4 if lab == "novel" else 5.0001e-5)

print(f"\n{'ALL CHECKS PASS' if not FAIL else 'FAILED: ' + '; '.join(FAIL)}")
sys.exit(1 if FAIL else 0)
