# Memory without moving: Lean 4 proofs for OEIS A404022 and A404023

A program asks for blocks of memory and frees them in any order. Blocks never move. At most n cells are in use at any time. How many cells are always enough?

This repo has Lean 4 proofs of every term I submitted to the OEIS for two sets of block sizes.

| Sequence | Block sizes | a(1), a(2), ... |
|---|---|---|
| [A404022](https://oeis.org/A404022) | 1, 2, 3 | 1, 2, 4, 6, 7, 9, 11, 13, 14, 16, 18, 20, 22, 23 |
| [A404023](https://oeis.org/A404023) | 1, 2, 3, 4 | 1, 2, 4, 6, 8, 9, 12, 14, 15, 18, 20, 22, 24 |

The longer story is in [this post](https://yash-wali-analytics.vercel.app/blog/memory-without-moving).

## What is proved

The final theorems are `A404022.all_terms` in [A404022.lean](A404022.lean) and `A404023.all_terms` in [A404023.lean](A404023.lean). Each one is a list of statements like `IsN 14 [1, 2, 3] 23`. This one says that with block sizes 1, 2, 3 and at most 14 cells in use, 23 cells are always enough and 22 are not.

[Allocator/Game.lean](Allocator/Game.lean) defines `IsN` and the rules of the game. To know what the theorems mean, that's the file to read.

## How each term is proved

A search program found two certificates for each term. They are in `certs/`.

- The `.win` file is a set of boards for a(n) cells. An allocator that stays inside the set never fails.
- The `.lose` file is a strategy for a(n) - 1 cells. It forces a failure whatever the allocator does.

[Allocator/Checker.lean](Allocator/Checker.lean) has a checker for each kind, and a proof that a certificate it accepts means what it claims. The search program isn't in this repo. Neither is the separate C checker that the OEIS comments mention. The proofs don't rely on either of them. A wrong certificate would be rejected. [Controls.lean](Controls.lean) tests that with altered certificates and wrong claims.

## What you have to trust

Terms 1 to 5 are checked by Lean's kernel. From n = 6 up the checks are too big for that, so they use `native_decide`, which runs the checker as compiled code. For those terms you also trust Lean's compiler and the C toolchain. `#print axioms` at the end of each final file lists every use.

There's no `sorry` and no Mathlib.

## Build

Install [elan](https://github.com/leanprover/elan). It fetches the right Lean version (4.36.0).

```
lake build                    # terms 1 to 10 of both sequences, and the controls
scripts/unpack.sh             # unpacks the larger certificates
lake build A404022 A404023    # all terms
```

On my Mac (Apple M1 Pro, 16 GB) the first command takes about 40 seconds. All terms took 36 minutes with six jobs at a time (`LEAN_NUM_THREADS=6`) and used up to 4.6 GB of memory. The repo is a download of about 110 MB, and the unpacked certificates need another 770 MB of disk. Lean itself takes about 3 GB. Term 13 of A404023 is the slowest. Its four parts took 26 minutes each.

## License

MIT
