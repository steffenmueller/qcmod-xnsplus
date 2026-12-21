# X_ns^+(31): unipatch at p = 13 with (deg_y Q, deg_x Q) = (16, 35)   (24 Nov 2026)

> Working notes of the chart search, kept as a record. Paths such as `N31/`, `unipatch/`, `balanced/`, `review/`, `opt/`, `x/`, `patches/`, `engine/` and `gonality/` refer to the working tree of that search, which is not part of this repository; of the files cited, only those in this folder are included. See "Provenance of the chart" in the [Xns31-QC README](../../../README.md). The (16, 35) equation `Xns31_p13_u35_Q.m` is [model/patch.m](../../../model/patch.m).

`Xns31_p13_u35_Q.m`: Q monic in y, coefficients in Z[1/2][x], 334 terms, numerators at most 164 bits.
It replaces deg_x Q = 64 of `../unipatch/` (same x, same prime, same 21 good disks).

* x = 1/(x16 - 2), as in `../unipatch/` (x16 = the degree-16 pencil `../unipatch/pencil16_1.magma`).
  Its polar divisor is D_inf = P3 + P13 (P3 = cubic CM point of discriminant -907).
* y has poles only at infinity: order 3 at P3, order 2 at P13 (y in L(3 P3 + 2 P13), degree 35).  So Q is monic
  with no leading coefficient, and all its finite singularities are nodes.
  In the certified balanced basis b_1..b_16 of `../balanced/` (pole orders 0, 2, 2, 3^13):
  y = (-33x^3 - 384x^2 - 312x + 256) + (-16x - 31) b_2 + 4x b_3 + 2418 b_4 + 155 b_5 - ... (`U35Coordinates` in the file).
  Q is the characteristic polynomial of multiplication by y, computed exactly from the multiplication table that
  `../review/cert_bases.m` certifies; no reconstruction is involved.

## Checked exactly (`../opt/u35_final.m`, log `u35_final.log`, 8 s)
| | |
|---|---|
| x-degrees of the coefficients of y^16, ..., y^0 | 0, 3, 6, 9, 11, 13, ..., 35 |
| disc_y Q | B_86 * N_239^2 (86 simple branch points, 239 nodes) |
| r_Q | degree 325; mod 13: degree 325, squarefree, no root in F_13 |
| good disks at 13 | 21 of 21 |
| reduction mod 13 | genus 28; 21 and 260 places of degree 1 and 2 (= Hecke); infinity = places of degree 3, 5, 8, unramified |
| rational points (D: x, y) | -4: (0, 235); -7: (-1/3, -305/9); -8: (-1/3, 46/3); -16: (-2/3, 193/3); -19: (-1/2, 493/4); -28: (-1, 83); -67: (-2/3, -25/27); -163: (-2, -1646) - 8 distinct good disks |

## Compared with `../unipatch/`
| | (16, 64) | (16, 35) |
|---|---|---|
| monic Q: terms, total size | 561, 64 kbit | 334, 36 kbit |
| largest coefficient | 186 bits | 164 bits |
| leading coefficient of the compact form | 5x^2+5x+1 (two 15-fold points) | none |
| deg r_Q | 315 | 325 |
| paper's bound p d_x^4 d_y^2 (n^2 + d_x d_y n), n = 40 | 5.9 | 1 |
| W0 (basis in powers of y) | 32 Mbit | 64.5 Mbit (measured on the same y before recentring) |

The integral bases (`../balanced/`) do not depend on y and are unchanged.  W0 and an engine checkpoint for this Q have not been produced.

## Why not smaller (same x, p = 13; `../opt/rr_table.log`, `../opt/scan_*.log`)
deg_x Q = deg y for a monic Q, and y must have its poles on P3 and P13.  The Riemann-Roch table gives the possible degrees:
30 (10 P3), 31 (6 P3 + P13), 32 (2 P3 + 2 P13), 33 (11 P3), 34 (7 P3 + P13), 35 (3 P3 + 2 P13).
* 30, 31, 32: every class of y fails at 13 (14 of 14 each).
* 33: unipatches exist (4 of 121 small classes) but with 2,400-bit coefficients (693 kbit); 419 nodes, r of degree 505.
* 34: unipatches exist (3 of 121) with 880-bit coefficients (226 kbit); 329 nodes, r of degree 415.
* 35: 57 of 1,433 small classes; this file is the smallest found (after recentring y by a quadratic polynomial in x).
