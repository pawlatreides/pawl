# Pawlcolator

A pool that takes the other side of SOL/USDC perp trades on toly's
[percolator-lean](https://github.com/aeyakovenko/percolator-lean) programs. Trading fees are auctioned for PAWL, and
that PAWL is burned.

**Status: written and tested on local copies of the mainnet programs. Not deployed, and not reviewed by anybody outside.
Do not use it with money.**
PAWL's own program and vault are separate and do not change.

- [SPEC.md](SPEC.md): how it works, what is proved, what is not, and the risks. Settings marked "proposed" can change.
- [program](program): the pool program in Lean 4 (11 actions, no admin action), and proofs about its
  entry point. Not proved: that an exit always succeeds, whole histories, `Open`'s two calls to Core, the compiler.
- [Spec.lean](Spec.lean): the rules as a small Lean model, with proofs. It is not the on-chain code.
- [sim](sim): runs the design on local copies of the deployed programs.

```bash
pawlcolator/program/build.sh   # build and certify the program (the first build is slow)
pawlcolator/program/prove.sh   # check the proofs about it
pawlcolator/program/break.sh   # remove one check at a time: a proof must fail
cd pawlcolator/sim && npm ci
npm run fetch                  # download the programs from mainnet and compare their hashes
npm run program                # the built program with the real ones: actions and attacks
npm run flow                   # deposits, trades, exits, a crash, the burn
npm run ending                 # the price feed dies for good
```

`sim/vendor` has unchanged files of toly's percolator-cli under its Apache-2.0 license.
