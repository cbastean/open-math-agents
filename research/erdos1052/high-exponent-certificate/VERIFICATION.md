# Local kernel verification

The pinned Lean 4.33.1 kernel checked all 165 finite support checkpoints and the final unrestricted high-exponent theorem. The closure used the eight merged Open Math Agents parent reductions identified in the reproduction instructions.

```text
'E5HighFamily.no_high_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The 21 checkpoint batches used 2277.5 wall-clock seconds in total on this Windows machine. The largest worker's recorded peak resident memory was 9,886,212,096 bytes. Those measurements exclude the separate builds of the mathematical and search-soundness modules.
