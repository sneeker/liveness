# liveness

Dead store elimination for a small imperative language in Lean 4 with a proof that the optimised program terminates exactly when the original does and ends with the same value in every observed variable

Liveness is computed backwards and loops are solved as a least fixed point by Kleene iteration which is the method from Kildall's [A unified approach to global program optimization](https://doi.org/10.1145/512927.512945) (POPL 1973)

Three stores with only `x` observed at the end:

<p align="center"><img src="meta/dse.gif" alt="" width="860"></p>

```sh
lake exe tests
```

Going up from the exit `x := 30` writes `x` so nothing above it needs `x` and the first store is dead. Nothing reads `y` at all. `optimise` gives `skip; skip; x := 30` and `optimiseCompact` cleans that up to `x := 30`

## The theorem

```lean
theorem dse_correct (s : Stmt) (L : VarSet) : ObsEquiv L s (optimise s L)
```

where `L` is the set of variables observed at the end and

```
ObsEquiv L s t := ∀ σ,
  (∀ σ₁, Terminates s σ σ₁ → ∃ σ₂, Terminates t σ σ₂ ∧ Agree L σ₁ σ₂) ∧
  (∀ σ₂, Terminates t σ σ₂ → ∃ σ₁, Terminates s σ σ₁ ∧ Agree L σ₁ σ₂)
```

A terminating run on either side has to be matched by a terminating run on the other so the pass cannot make a hanging loop finish or a finishing loop hang. States are total functions `String → Int` and the small step relation is deterministic

It is proved twice. `dse_correct` goes by induction on big step derivations with agreement on the loop's live set as the invariant. `dse_correct_sim` is a small step simulation where a source step is matched by one target step or by none when the source is running a store that was removed

## Loops

```
liveIn (x := e) L     = (L \ {x}) ∪ FV(e)      if x ∈ L
                      = L                      otherwise
liveIn (while e s) L  = μX. L ∪ FV(e) ∪ liveIn s X
```

The iteration starts at `∅` and stops at the first `X` with `F X ⊆ X`. It terminates by well founded recursion on how many variables of `L ∪ FV(e) ∪ vars s` are still missing from `X` so there is no iteration bound to pick. `liveness_sound` says that two runs of `s` from states agreeing on `liveIn s L` end in states agreeing on `L`

`compact` deletes the `skip`s left behind and `foldConstants` folds constant expressions and guards. Each has the same `ObsEquiv` theorem and `optimiseCompact_idem` shows a second run changes nothing

## Building

```sh
lake build
lake env lean Tests/Axioms.lean
```

`lake exe tests` runs 21 cases through the solver and the verified interpreter. The second command prints the axioms behind the 17 main theorems and they are `propext`, `Classical.choice` and `Quot.sound` only

Lean 4.34.0 with no dependencies. `paper/main.pdf` has the long version
