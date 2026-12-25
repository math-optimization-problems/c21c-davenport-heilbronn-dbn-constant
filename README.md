# Davenport-Heilbronn de Bruijn-Newman Constant (`C_21c >= 0.230607361896454...`)

Lean 4.36.0 formalization of a 150-digit rational lower bound on the non-real zero threshold of the heat-evolved Davenport-Heilbronn function (`teorth/optimizationproblems` constant `21c`).

## Packages

- `lower-bound-lean/` — Lean 4.36.0 + Mathlib v4.36.0 formalization proving `DavenportHeilbronnDBN.dh_nonreal_simple_zero` and `DavenportHeilbronnDBN.dh_eventual_real_zeros_threshold` at the exact 150-digit rational parameter `t0Bound = 0.230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218141782180005804588917640053949`.

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

Licensed under the Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International License (`CC-BY-NC-SA-4.0`). See `LICENSE` for the license text.
