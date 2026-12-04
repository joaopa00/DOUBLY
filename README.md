# Brizolis–Straus (1976) en Lean 4

Formalisation de « A basis for the ring of doubly integer-valued polynomials »,
J. reine angew. Math. 286/287, 187–195.

Lean v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Compiler

    lake exe cache get
    lake build
    lake env lean Verification.lean

`Verification.lean` affiche l'énoncé du théorème 1 et les axiomes utilisés.
Seuls `propext`, `Classical.choice` et `Quot.sound` doivent apparaître
(pas de `sorryAx`).

## Contenu (espace de noms `BrizolisStraus`)

| Article | Lean | Fichier |
|---|---|---|
| Définitions 1–2 | `Zp`, `mem_Zp_iff_ord_nonneg` | Basic |
| Définition 3, relation (1) | `Rpk`, `R1p`, `R1`, `mem_R1_iff_forall` | Basic |
| Lemme 2 | `lemma2` | Basic |
| Lemme 5 et construction des a^(k) | `lemma5`, `aseq` | Theorem1 |
| Lemmes 1, 3, 4 | `lemma1`, `lemma3`, `lemma4` | Main |
| **Théorème 1** (i)–(vi) et base | `theorem1` | Main |
| Corollaire 1 | `corollary1` | Corollary |
| Tables I et II | `tableI`, `tableII_basis` | Corollary |
| Remarque de l'introduction | `no_basis_of_binomial_multiples` | Corollary |

La « Remarque » asymptotique qui suit l'énoncé du théorème 1 (estimation de k en
log n / log p) n'est pas formalisée.

## Écarts avec le texte imprimé

1. **Théorème 1 (vi).** L'article écrit g_{k,n} = Σ p a^(k-1)_{ps} C(x, n-ps).
   La version démontrée est Σ p a^(k-1)_s C(x, n-ps).
   `theorem1_vi_as_printed_is_false` montre que la forme imprimée est
   incompatible avec (ii), (iv) et (v) à partir de k = 2.
2. **Table II.** Les f9 et f10 imprimés ne sont pas dans R^1
   (`tableII_printed_f9_f10_false`). Versions correctes :
   - f9  = 420 C(x,9)  - 30 C(x,5) - 2 C(x,3)
   - f10 = 420 C(x,10) + 30 C(x,6) + 4 C(x,4)
3. **Indices.** Dans `theorem1`, (v) et (vi) sont écrits avec k+1 à la place de k.
   λ_0 = 0, et C(x, n-s) est omis quand s > n.
