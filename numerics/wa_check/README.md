# Exact check of Theorem 12 (quantized stage inputs)

```sh
python3 numerics/wa_check/check_quantized_inputs.py
```

Requires NumPy (object arrays only), about 6 s. The script runs 120 small linear cascades by exact rational enumeration of the weight-rounding and signal-noise trees. The cascades cover narrowing and widening stages, fewer signals than rows, zero, singular and near-zero noise covariances, correlated sign-valued noise and several strengths. At every stage it checks that both moment orderings hold by **all principal minors**. Across the runs, 132 of the input moment matrices were singular. It also recomputes the dynamic-scaling counterexample (Example 14) exactly.

Outputs: `results.json`, `dynamic_absmax_exact.json`, `singular_inverse.json`, `ridge_not_joint.json`; console output in `stdout.txt`. These are finite checks, not a proof. The proof is in Section S1 of the supplement.
