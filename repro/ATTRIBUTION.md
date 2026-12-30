# Attribution, Prior Art, and License Disclosures

Copyright (c) 2026 Keven Crick. All code, Lean 4 proof modules, verification scripts, and documentation in this repository are released under the **Apache License, Version 2.0** (`LICENSE`). No third-party code or Lean dependencies (`lake-manifest.json` has `"packages": []`) are bundled in this repository.

## Direct Contemporary Prior Art and Open-Problem Boundary

1. **Kangjin Han, Jeong-Hoon Ju, Taehyeong Kim, Yeongrak Kim, and Saerom Sim (2026), *Ranks of monomials and elementary symmetric polynomials*, `arXiv:2612.34894v1` (21 Dec 2026):**
   - **Theorem 1.1(ii) and Theorem 4.3:** determine the complex cactus rank `cR(x_1^{a_1} ... x_n^{a_n}) = prod_{i=1}^{n-1} (a_i + 1)` (`1 <= a_1 <= ... <= a_n`), e.g. `C = 24 / 4 = 6` for `(1, 2, 3)`.
   - **Remark 4.4 (p. 11):** explicitly notes equality for equal exponents (`C = B`) and leaves the general mixed-multiplicity ordinary tensor rank `R(x_1^{a_1} ... x_n^{a_n})` between `C` and `R_S = prod_{i=2}^n (a_i + 1)` open for future work. Our all-field two-span simultaneous-basis-deletion proof (`Mix.general_monomial_rank_lower_bound`, `Mix.all_lists`) resolves this exact problem across all orders and mixed multiplicities.

2. **Yilin Liu (2026), *The tensor rank of the permanent*, `hexagon:2611.01113v1` (26 Nov 2026; distinct from `arXiv:2611.01113v1`):**
   - **Theorem 1.1 and Theorem 3.1:** prove the all-field uniform truncation bound and exact rank for equal-exponent monomials `D_{a,...,a}` and the `n x n` permanent `perm_n` whenever `|mu_d(F)| = d`.
   - **Theorem 4.1:** establishes rigidity and root-of-unity necessity for uniform powers (`R_F(D_{n,d}) = d^{n-1} iff |mu_d(F)| = d` for `n,d ≥ 2`, common multiplicity `d−1`, `(n, d) != (2, 2)`), explaining why `R_{F_2}(D_{2,2}) = 5 > 3`.
   - **Theorem 5.1:** handles unequal exponents strictly for Segre cactus rank `C = P / (1 + max_i b_i)`. The uniform proof does not apply at short cut length `L = a_1 + 1` whenever `max_i b_i > a_1`; our simultaneous two-span basis deletion (`Basis.lean`, `Drop.lean`) overcomes this obstruction.

3. **Yilin Liu (2026), *The border Waring rank of powers of a square-free monomial*, `hexagon:2611.01115v1` (26 Nov 2026):**
   - Establishes geometric border Waring rank `d^{n-1}` for `(x_1 ... x_n)^{d-1}` in characteristic zero plus partial unequal-exponent border Waring rank certificates; distinct from unrestricted ordinary tensor rank.

4. **Benjamin Lovitz (2026), *A 27 x 27 x 27 counterexample to Comon's conjecture*, `arXiv:2609.28292v1` (23 Sep 2026):**
   - **Theorem 1.1:** constructs a symmetric rational cubic tensor of size `27 x 27 x 27` with ordinary rank `55` and symmetric rank `56` over `Q`, `R`, and `C`. Establishes that general Comon's conjecture is false over `Q`, `R`, `C`; our theorem settles strictly the monomial family.

5. **Jong In Han and Jeyoung Song (2026), *The rank of the 5 x 5 permanent tensor is sixteen*, `arXiv:2608.09708v2` (10 Aug 2026, rev. 27 Aug 2026)** and **Kristoffer Josefsson (2026), *Exact Waring rank of even-degree elementary symmetric polynomials*, `hexagon:2612.04922v1` (20 Dec 2026):**
   - Related 2026 works on permanent and elementary-symmetric polynomial ranks (distinct from mixed-multiplicity monomial ordinary tensor rank).

## Foundational Comon, Waring, Cactus, Binary, Real, and Permanent Literature

6. **Pierre Comon, Gene Golub, Lek-Heng Lim, and Bernard Mourrain (2008), *Symmetric Tensors and Symmetric Tensor Rank*, SIAM J. Matrix Anal. Appl. 30(3):1254-1279 (`doi:10.1137/060661569`):** formulates Comon's conjecture equating ordinary and symmetric rank for symmetric tensors.
7. **Yaroslav Shitov (2018), *A Counterexample to Comon's Conjecture*, SIAM J. Appl. Algebra Geom. 2(3):428-443 (`doi:10.1137/17M1131970`, preprint `arXiv:1705.08740v2`; distinct from `arXiv:1705.00740v1`)** and **Jan Draisma (2024), *Erratum: A Counterexample to Comon's Conjecture*, SIAM J. Appl. Algebra Geom. 8(1):225 (`doi:10.1137/23M1623781`):** complex and real counterexamples and the cubic erratum.
8. **Kexin Wang and Anna Seigal (2023), *Lower bounds on the rank and symmetric rank of real tensors*, J. Symbolic Comput. 118:69-92 (`doi:10.1016/j.jsc.2023.01.004`, `arXiv:2202.11740v2`):** real order-6 counterexamples to Comon's conjecture.
9. **Enrico Carlini, Maria Virginia Catalisano, and Anthony V. Geramita (2012), *The solution to the Waring problem for monomials and the sum of coprime monomials*, J. Algebra 370:5-14 (`doi:10.1016/j.jalgebra.2012.07.028`, `arXiv:1110.0745v1`):** Corollary 3.3 determines complex Waring rank `R_S(x^a) = prod_{i=2}^n (a_i + 1)` and Corollary 3.8 gives explicit power decompositions.
10. **Weronika Buczynska, Jaroslaw Buczynski, and Zach Teitler (2013), *Waring decompositions of monomials*, J. Algebra 378:45-57 (`doi:10.1016/j.jalgebra.2012.12.011`, `arXiv:1201.2922v3`):** classifies minimal complex Waring decompositions of monomials.
11. **J. M. Landsberg and Zach Teitler (2010), *On the Ranks and Border Ranks of Symmetric Tensors*, Found. Comput. Math. 10(3):339-366 (`doi:10.1007/s10208-009-9055-3`, `arXiv:0901.0487v2`):** foundational symmetric rank and border-rank bounds.
12. **Kristian Ranestad and Frank-Olaf Schreyer (2011), *On the rank of a symmetric form*, J. Algebra 346(1):340-342 (`doi:10.1016/j.jalgebra.2011.07.032`, `arXiv:1104.3648v1`):** Corollary 2 establishes symmetric cactus rank `C` for monomials.
13. **Lin Chen, Eric Chitambar, Runyao Duan, Zhengfeng Ji, and Andreas Winter (2010), *Tensor Rank and Stochastic Entanglement Catalysis for Multipartite Pure States*, Phys. Rev. Lett. 105(20):200501 (`doi:10.1103/PhysRevLett.105.200501`, `arXiv:1003.3059v3`):** Theorem 3(a) proves complex binary (`n = 2`) Dicke-state tensor rank `max(a, b) + 1`.
14. **Xinzhen Zhang, Zheng-Hai Huang, and Liqun Qi (2016), *Comon's Conjecture, Rank Decomposition, and Symmetric Rank Decomposition of Symmetric Tensors*, SIAM J. Matrix Anal. Appl. 37(4):1719-1728 (`doi:10.1137/141001470`):** proves Comon's equality over `R` and `C` for binary symmetric tensors (Cor. 3.12) and when `R(T) <= d` (Thms 3.8, 4.2).
15. **Fulvio Gesmundo, Alessandro Oneto, and Emanuele Ventura (2019), *Partially Symmetric Variants of Comon's Problem Via Simultaneous Rank*, SIAM J. Matrix Anal. Appl. 40(4):1453-1477 (`doi:10.1137/18M1225422`, `arXiv:1810.07679v2`):** Theorem 3.8 covers partially symmetric monomial rank when one block has size `d - k` with `k <= min_i alpha_i`.
16. **Shmuel Friedland (2016), *Remarks on the Symmetric Rank of Symmetric Tensors*, SIAM J. Matrix Anal. Appl. 37(1):320-337 (`doi:10.1137/15M1022653`, `arXiv:1505.00860v4`).**
17. **Mats Boij, Enrico Carlini, and Anthony V. Geramita (2011), *Monomials as sums of powers: The real binary case*, Proc. AMS 139(9):3039-3043 (`doi:10.1090/S0002-9939-2011-11018-9`, `arXiv:1005.3050v1`)** and **Enrico Carlini, Mario Kummer, Alessandro Oneto, and Emanuele Ventura (2017), *On the real rank of monomials*, Math. Z. 286(1-2):571-577 (`doi:10.1007/s00209-016-1774-y`, `arXiv:1602.01151v3`):** Theorem 3.5 proves real vs. complex monomial Waring rank equality iff `min_i alpha_i = 1`.
18. **David G. Glynn (2010), *The permanent of a square matrix*, Eur. J. Combin. 31(7):1887-1891 (`doi:10.1016/j.ejc.2010.01.010`)** (permanent decompositions). **Siddharth Krishna and Visu Makam (2018), *On the tensor rank of 3 x 3 permanent and determinant*, `KrishnaMakam2018`, `arXiv:1801.00496v1` (1 January 2018), Theorem 1.3**; journal version **Krishna and Makam (2021), *On the tensor rank of the 3 x 3 permanent and determinant*, Electron. J. Linear Algebra 37:425-433 (`doi:10.13001/ela.2021.5107`):** the determinant and permanent tensors coincide in characteristic two, giving `R_{F_2}(perm_3) = 5 > 4`. The weighted symmetric rank seven over GF(2) is proved separately in the paper.

## Verification Tooling and Companion Pure-Init Lean 4 Releases

19. **Leonardo de Moura and Sebastian Ullrich (2021), *The Lean 4 Theorem Prover and Programming Language*, CADE-28, LNCS 12699:625-635 (`doi:10.1007/978-3-030-79876-5_37`); Mario Carneiro (2024), *Lean4Lean: Verifying a Typechecker for Lean, in Lean*, `arXiv:2403.14064v3`; and the independent Rust kernel `nanoda` (`0.4.31`).**
20. **Companion pure-`Init` Lean 4.37.0 tensor-rank releases by Keven Crick (2026):**
    - *Algebraic Border Rank of the One-Layer Boundary Shell of Matrix Multiplication*, Zenodo v1.0.0 (`doi:10.5281/zenodo.25769232`, Concept DOI `doi:10.5281/zenodo.25769231`).
    - *Exact Characteristic-2 Border Rank of the Exterior Product Tensor and the All-Characteristic Rank Dichotomy of Alternating and Hollow Symmetric Tensors*, Zenodo v1.0.1 (`doi:10.5281/zenodo.25737918`, Concept DOI `doi:10.5281/zenodo.25733615`).
    - *Exact Border Rank of the Exterior Product Tensor Over Every Field of Characteristic Not 2*, Zenodo v1.0.1 (`doi:10.5281/zenodo.25737912`, Concept DOI `doi:10.5281/zenodo.25728689`).
