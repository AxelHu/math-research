# Local supplement to *Line segments and affine images of self-similar sets*

`Bridge.lean` deduces strong separation's two consequences for the target, then invokes the general result with a nonconstant affine image. `Routes.lean` checks the project dependencies, including the absence of the older final theorem from this route.

Use a prepared [checkout](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d) of entropy-and-tensors at 718c7450b1c71325da75f55ed386fa8d35541c4d, with the pinned toolchain (Lean 4.29.0), Lake dependencies and mathlib cache. Run `bash verify.sh /absolute/path/to/entropy-and-tensors`. This builds the three selected libraries, checks both papers' statements and audits, then elaborates the supplement with warnings fatal and replays Bridge.

A second mode, `bash verify.sh --overlay`, is only for an already validated library and an absolute LEAN_PATH. It checks the supplement alone. No modifications to the proof library or its lakefile are required. This supplement does not certify the exposition, illustrative examples or attribution of earlier work.
