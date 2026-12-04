# Lean formalization

Lean 4 formalization of R. Motta, *Uniqueness and non-uniqueness pairs for the fractional Laplacian*
([arXiv:2604.12997](https://arxiv.org/abs/2604.12997v2) ·
[companion page](https://rcdmotta.github.io/papers/fractional-laplacian-uniqueness/)).
Lean 4.36.0 and Mathlib 4.36.0, pinned in `lean-toolchain` and `lake-manifest.json`.

## Build

With [Lean](https://lean-lang.org/install/) and [git](https://git-scm.com/downloads) installed, this downloads only this folder and compiles it:

```sh
git clone --depth 1 --filter=blob:none --no-checkout https://github.com/rcdmotta/rcdmotta.github.io.git flup-lean
cd flup-lean
git sparse-checkout set --no-cone /papers/fractional-laplacian-uniqueness/lean/
git checkout
cd papers/fractional-laplacian-uniqueness/lean
lake exe cache get && lake build    # the first run downloads Mathlib, several GB
```

No `sorry`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`. Cited results enter
as explicit hypotheses, never as axioms: `GevreyBumps` (§4.1), `DeBranges.Toolbox` (§5.3) and
`CSExtension` (§2.2). To list every declaration with its axioms:

```sh
mkdir -p verification && lake env lean scripts/ExtractDecls.lean    # writes verification/decls.json
```

## Source digest

The digest shown on the companion page is computed from this folder by

```sh
python3 - <<'EOF'
import hashlib, pathlib as p
fs = sorted(p.Path('FractionalLaplacianUP').rglob('*.lean')) + [p.Path(n) for n in
     ('FractionalLaplacianUP.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json')]
h = hashlib.sha256()
for f in fs: h.update(str(f).encode()); h.update(f.read_bytes())
print(h.hexdigest()[:12])
EOF
```
