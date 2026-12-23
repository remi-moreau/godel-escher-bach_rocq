
# Gödel, Escher, Bach in Rocq

This project explores how to formalize in Rocq the formal systems presented by
Douglas Hofstadter in *Gödel, Escher, Bach: An Eternal Golden Braid*. The book
weaves together ideas from mathematics, logic, music, art, and cognitive
science, using the work of Kurt Gödel, Johann Sebastian Bach, and M. C. Escher
to explore patterns, symbols, self-reference, and the nature of meaning.

The current starting point is Hofstadter's MIU formal system. The files in
[`src/`](src/) encode its symbols, formation rules, and derivations in Rocq.
They also explore two representations of MIU strings: lists of symbols in
[`src/miu.v`](src/miu.v), and an explicit syntax with a separately defined
notion of equality in [`src/miu_no_list.v`](src/miu_no_list.v). The list-based
development includes a proof that `MU` is not a theorem of the system.

> **Disclaimer:** This is a personal side project, pursued either to understand better the book, or just for fun (I don't know which motivation wins yet – probably both equally). It is not affiliated with Douglas Hofstadter or the book's publisher.

> **Use of AI:** All definitions and statements are written by me, along with some proofs. Some other proofs were written with the help of AI, in which case it is clearly specified at the head of the proof.

> **Warning:** The reference book for this project is the French version of the book, edited by Dunod. Formal systems name are thus the French ones, which may differ from the English ones.

## Building

The following commands install Rocq 9.2.0 and its standard library on Ubuntu
or Debian. They assume opam 2.1 or later and a fresh opam switch:

```sh
sudo apt update
sudo apt install opam build-essential m4 pkg-config libgmp-dev
opam init
opam switch create rocq-geb ocaml-base-compiler.4.14.1
eval "$(opam env --switch=rocq-geb)"
opam repo add rocq-released https://rocq-prover.org/opam/released
opam update
opam install 'rocq-core=9.2.0' rocq-prover

rocq compile src/miu.v
rocq compile src/miu_no_list.v
```

Run the compilation commands from the repository root.

## Reference

Hofstadter, Douglas R. *Gödel, Escher, Bach: An Eternal Golden Braid*. Basic
Books, 1979. [Publisher's page](https://www.hachettebookgroup.com/titles/douglas-r-hofstadter/g%c3%b6del-escher-bach/9780465026562/).