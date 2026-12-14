# Experimental shadow verification

The standalone optimal-CI prototype has a GIR adapter. It is installed outside the repository, rather than vendoring a second planner and evidence database. This bridge is opt-in and changes no existing CI workflow, qualification rule or mathematical declaration.

Use a trusted copy of the `gir-shadow-verifier` distribution. Build its Lean planner under the pinned Lean toolchain as described in its README. Prepare the pinned Mathlib and Lake dependencies using GIR's normal setup procedure. Keep the verifier, receipt database and key outside the checkout.

```sh
python3 scripts/shadow_verify.py \
  --bundle /absolute/path/to/gir-shadow-verifier \
  --state /absolute/path/to/gir-verification-state \
  --lean /absolute/path/to/lean-4.36.0-linux/bin/lean \
  --toolchain-id "$TRUSTED_RUNTIME_AND_PACKAGE_DIGEST"
```

The adapter reads the clean committed checkout and uses `Project.qualification_modules()` for its module inventory. It derives dependency-bound identities and invokes the verified Lean planner. It then runs `verify.py dependency-cache` and `verify.py full`, checks replay-log coverage, and publishes module receipts only after successful qualification. It reports predicted reusable modules, actual replay module timings and receipt storage size. `--plan-only` only predicts; it issues no receipts and performs no proof qualification.

The runtime digest is an externally established SHA-256 identity for the trusted toolchain, package artifacts and execution environment. The adapter is not a security boundary for untrusted Lean programs. It conservatively binds all other tracked repository inputs, so even documentation edits change its context. No native declaration-level receipts are used, and no kernel checks are skipped. Do not use this command as a replacement for a required CI check. Full GIR/Mathlib qualification of the adapter remains to be performed; the distribution has been tested on a small real Git/Lake fixture.
