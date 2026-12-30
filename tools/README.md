# Reproduction

[Home](../README.md) · [Papers](../papers/README.md) · [Lean libraries](../formal/README.md)

Start at the root of a clean checkout. Install Lean via elan. This
[toolchain](../lean-toolchain) and [Mathlib manifest](../lake-manifest.json)
are pinned. Fetch the cached dependencies once:

~~~sh
lake exe cache get
~~~

Follow the verification section of the desired paper. To build every root-project
library and replay its local declarations, use:

~~~sh
set -e
lake build
for entry in formal/*.lean; do
    test -f "$entry" || continue
    name=${entry##*/}
    lake env leanchecker -v "${name%.lean}"
done
~~~

For an individual article, use the library named in its catalogue entry.
An independent statement or audit, when supplied in the paper folder,
is checked separately with Lean after building the library.
The verification notes distinguish complete formalizations from checks
of key steps.

## Catalogue

With Python 3.11 or later, run the following without network access:

~~~sh
python3 tools/catalog.py
~~~

The checker verifies local references, the paper/library match and
reachability from each registered library. To refresh the paper and Lean
index pages after adding an entry, use the same command with
`--write`. Entry numbers are stable and need not be consecutive.

Papers with a separate toolchain link directly to their project under
[standalone](../standalone/llt-graphs/). The catalogue checks each entry file
and its project metadata. For an extension with a sibling dependency
the entry explicitly links its Lake project as Lean dependencies.
A manuscript-only article marks its verification section with
<code>&lt;!-- proof: manuscript --&gt;</code> and links its finite
checks as Examples. It has no entry in the Lean index. Build and replay these proofs from the project
directory using its own instructions. Integrated [collections](../collections/)
list their pinned base revisions beside the additional proofs.

Each default Lake target corresponds to a numbered paper. A shared library outside the default targets must be imported by a paper, possibly transitively. The checker also follows the explicit roots of shared [common-state proofs](../monographs/exact-overlaps/quotients/states/README.md).
