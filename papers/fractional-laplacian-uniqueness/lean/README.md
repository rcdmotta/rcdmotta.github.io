# Lean formalization

Lean 4 formalization of R. Motta, *Uniqueness and non-uniqueness pairs for the fractional Laplacian*
([arXiv:2604.12997v2](https://arxiv.org/abs/2604.12997v2)), presented on the
[companion page](https://rcdmotta.github.io/papers/fractional-laplacian-uniqueness/).
Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`.

Only the source is kept here. Mathlib and the compiled files (the folder `.lake`, several GB) are
downloaded and created by Lake on your computer. The versions are pinned: `lean-toolchain` fixes the
version of Lean, and `lake-manifest.json` the exact commit of Mathlib and of the other libraries it
needs, so everyone compiles against the same code.

## Getting the code

Install Lean with its version manager `elan` (see <https://lean-lang.org/install/>):

```
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

Then download this folder alone (the rest of the website is not needed):

```
git clone --depth 1 --filter=blob:none --sparse https://github.com/rcdmotta/rcdmotta.github.io.git
cd rcdmotta.github.io
git sparse-checkout set papers/fractional-laplacian-uniqueness/lean
cd papers/fractional-laplacian-uniqueness/lean
```

## Checking the proofs

From this folder (the first run downloads several GB and takes a while):

```
lake exe cache get                          # Mathlib's compiled files
lake build                                  # compiles the library
mkdir -p verification
lake env lean scripts/ExtractDecls.lean     # writes verification/decls.json
```

`verification/decls.json` lists every declaration of the library with its statement, its
dependencies and its axioms, as `#print axioms` reports them. Every proof is complete: the source
contains no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`, the
standard axioms of Lean and Mathlib. Published results that are not proved here enter as explicit
hypotheses, never as axioms: `GevreyBumps` (compactly supported Gevrey functions, §4.1),
`DeBranges.Toolbox` (the cited results of §5.3) and `CSExtension` (the Caffarelli–Silvestre
extension, (2.3)).

## Source digest

The companion page names this source by a digest: the SHA-256 of the files
`FractionalLaplacianUP/**/*.lean`, `FractionalLaplacianUP.lean`, `lakefile.toml`, `lean-toolchain`
and `lake-manifest.json`, taken in this order (the `.lean` files of the folder sorted by path), each
contributing its path relative to this folder followed by its contents. The page shows its first
12 hexadecimal digits. To recompute it, from this folder:

```
python3 -c "import hashlib,pathlib as p;h=hashlib.sha256();fs=sorted(p.Path('FractionalLaplacianUP').rglob('*.lean'))+[p.Path(n) for n in ('FractionalLaplacianUP.lean','lakefile.toml','lean-toolchain','lake-manifest.json')];[(h.update(str(f).encode()),h.update(f.read_bytes())) for f in fs];print(h.hexdigest()[:12])"
```
