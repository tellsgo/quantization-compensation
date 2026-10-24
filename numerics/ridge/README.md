# Ridge damping breaks the comparison

Exact certificates for the supplement section "Damping breaks the comparison".

```sh
python3 numerics/ridge/ridge_counterexamples.py
```

Standard library only. The script enumerates every sign history with rational arithmetic, about 3 s. It builds two four-stage linear cascades with the ridge-damped correction:

| Instance | Ridge | Final error difference (compensated − uncompensated) | Final signal-moment difference |
|---|---|---|---|
| one signal | constant 85/16 | 149/450 | 629/450 |
| two signals | trace-proportional tr(G)/d, the rule of the 8B experiments | ≈ 1.0553 | ≈ 1.9090 |
| the same, with sign noise ±1/1000 at the two middle stages | constant | ≈ 0.3210 | ≈ 1.3875 |
| the same, with sign noise ±1/1000 at the two middle stages | trace | ≈ 0.9782 | ≈ 1.8297 |

Every rounding error has independent fair-sign entries (zero at a stage with s = 0). The second-moment map is therefore s² tr(·) I and is common to both schemes, which are the hypotheses of Theorem 8. The paper's values were obtained independently in two other implementations.
