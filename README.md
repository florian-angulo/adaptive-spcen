# Causal Adaptive sPCEN

Code, Lean 4 proofs, and reproduction scripts for **Causal Adaptive sPCEN for Sub-Kilobyte Bioacoustic Event Detection** (Florian Angulo).

- paper/: LaTeX source, bibliography, figures, and compiled PDF (paper_adaptive_spcen_neurips_en.pdf).
- ormal/: Lean 4.36.0 formalization (daptive_spcen_proof.lean, 0 sorry).
- ust/: Core daptive_spcen.rs implementation (including 100,000-iteration stress test) and ench_adaptive_spcen.rs (--release RTF and 16/16 ablation).