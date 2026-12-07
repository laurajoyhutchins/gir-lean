# Finite coefficient audits

Independent Python checks of the signed retrieval, advice enumeration, coefficient truncation and first-coordinate ownership mechanisms. These are bounded experiments, not a Lean replay or a correctness proof. The saved JSON results are historical experiment outputs; regenerate them before claiming results for changed implementations.

Run with Python 3:

~~~sh
python3 experiments/coefficient-audit/gir_coeff_audit.py
python3 experiments/coefficient-audit/gir_coeff_audit_v2.py --seeds 2000 --out /tmp/gir-audit
~~~
