# Resolution in the verified cases

`PositiveReduction.lean` proves resolution in characteristic zero and reduces the exact Left to Solve target to normal surfaces and threefolds in positive characteristic. `TargetCases.lean` proves the dimension-at-most-one case over an arbitrary perfect field.

The modules use Lean 4.33.1. The target definitions come from [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The characteristic-zero proof applies [Hironaka's formalization at 29f3df9](https://github.com/resolutionorg/hironaka/tree/29f3df958d023a944de44adcca91a18e5dabec88). The `Singularity` directory contains the curve-normalization modules adapted to this toolchain from [singularity-lean at 3c7e33e](https://github.com/tamnd/singularity-lean/tree/3c7e33e5a727e311d688db5f81cd597d1ace4754).
