# Additional regression suite over nonnegative integers

This suite preserves the earlier computational checks. It uses a different system from the signed construction in Section 3 of the article. The article makes no use of the 71- or 1,386-state sizes below. The direct construction in Section 2 and the finite certificate verifier are documented in the main [replay instructions](README.md).

Run these commands from `reproduce/` with Python 3.10 or later, standard library only.

```sh
python3 -B code/check.py
python3 -B code/reduction.py code/examples/unbounded.json --stage base
python3 -B code/reduction.py code/examples/unbounded.json --stage affine
python3 -B code/reduction.py code/examples/unbounded.json --stage scalar
python3 -B code/h10.py code/h10-examples/root.json
python3 -B code/h10.py code/h10-examples/no-root.json
```

The first command verifies the polynomial identities and performs three command-line round trips for each of `bounded.json`, `empty.json` and `unbounded.json`. It includes 16 further cases with seed 261026832, a synthetic sparse case, seven invalid inputs and six single-polynomial cases. For each of the three small quadratic lists the dimensions are 10, 40 and 71 at the successive stages. The last two commands give 71 states, one input, integral drift of degree two and 235 terms. The frozen outputs are [root.json](output/examples/root.json) and [no-root.json](output/examples/no-root.json). `--output PATH` writes a new file.

The input formats coincide with the signed version but here the variables range over the nonnegative integers. The single-polynomial compiler reserves a free first coordinate. For a quadratic list in \(d\) variables and \(\ell\) equations, write \(D=d+1\). Use the article's homogenized matrices \(A_j\), constant \(K\), angular coordinates \(x\), planar states \(z\) and controls \(u,v,b,Y\). Additional inputs \(\lambda\) have \(D\) components. The tested formulas are
\[
\begin{aligned}
 M_0&=1+\|x\|^2,\qquad \epsilon=K^{-2},\\
 R_0&=(x_0-6)(7b-Y_0)-\lambda_0^2,\qquad R_j=x^\top A_jY,\\
 E_0&=\|Y-bx\|^2+\sum_{j=0}^{\ell}R_j^2+
                  \sum_{i=1}^d(Y_i-\lambda_i^2)^2,\\
 \dot x&=u,\qquad
 \dot z_i=-z_i+u_iJz_i+b^2 e+v_i,\\
 \dot H&=-H+\epsilon\bigl(x_1-(b-M_0)^2\bigr)-E_0-1
       -Db^2-\langle v,E\rangle-4\|x\|^2\|v\|^2 .
\end{aligned}
\]
Here \(e=(1,0)^\top\) and \(E=(e,\ldots,e)\). The checks recompute these equations, the pairing derivative and homogenization, the two changes of height, and the scalar substitution. The additional sign constraints account for the different dimensions. `h10.py` then changes the first height coordinate and clears denominators while fixing the last control direction.

The 1,386-state stress test uses \(d=59,\ell=60\), \(k_1=k_2^2\), \(k_j=0\) for \(3\le j\le59\), and two zero equations. This synthetic input tests the algebra at that size. It does not construct a universal Diophantine polynomial or prove a numerical dimension bound for hardness. The results in the article fix the dimensions by existence of a representation of one binary relation.
