# Proof: at least 24 cubes of each size

[中文版](PROOF.zh.md)

**Problem.** Take $k$ cubes of each of the sides 1, 2, 3, 4 and fill a rectangular box with them, without gaps or overlaps. What is the smallest possible $k$?

**Theorem.** The smallest $k$ is **24**, attained by the box $8\times12\times25$.

The proof is elementary and does not depend on a computer. The computer checks described at the end are separate from it.

Below, an *s-cube* is a cube of side $s$, and a *set* is one cube of each side 1, 2, 3, 4. A set has volume $1+8+27+64=100$.

---

## Step 0. Everything is on the integer grid

**(a) No cube is tilted.** Suppose some cubes are not parallel to the box, and let $v$ be a vertex of the convex hull of the union of all tilted cubes.

- Near $v$, the box and each non-tilted cube are unions of octants, where the octants are cut out by the three planes through $v$ parallel to the faces of the box. So near $v$ the part left for the tilted cubes is also a union of whole octants.
- Since $v$ is a vertex of the hull, no segment inside the hull has $v$ in its interior. Two different octants always point in opposite directions along some axis, so together they would give such a segment. Hence the part left for the tilted cubes is **exactly one octant**.
- Every tilted cube containing $v$ has $v$ as a vertex, and there it fills exactly one eighth of a small ball around $v$. So there is only one such cube, and it fills the octant. Then it is parallel to the box, a contradiction.

**(b) All coordinates are integers.** Put the origin at a corner of the box. If some cube has a non-integer left coordinate, choose one with the smallest such coordinate $t>0$. Its left face does not lie on the wall, so another cube touches it from the left, with right coordinate $t$ and left coordinate $t$ minus an integer. That is a smaller non-integer coordinate, a contradiction. The other two directions are the same.

**(c) The sides of the box are integers**, because the far wall touches the face of some cube.

So the box is an $a\times b\times c$ array of unit cells, and

$$abc=100k .$$

A 4-cube has to fit, so $a,b,c\ge4$.

---

## Step 1. No side is 4, 5, 6 or 7

Suppose one side is $a\in\lbrace 4,5,6,7\rbrace$. Stand the box so that this side is vertical, and divide it into vertical columns of $a$ cells.

**$a=5,6,7$.** A column is shorter than 8, so it meets at most one 4-cube. Each 4-cube occupies 16 columns, so exactly $16k$ columns meet a 4-cube. Each of them has $a-4$ cells left, which must be filled by cubes of side at most $a-4$.

| height | volume to fill | cubes that fit | their total volume |
|---|---|---|---|
| 7 | $48k$ | sides 1, 2, 3 | $36k$ |
| 6 | $32k$ | sides 1, 2 | $9k$ |
| 5 | $16k$ | side 1 | $k$ |

There is never enough.

**$a=4$.** A column meets at most one 3-cube, so $9k$ columns meet a 3-cube. Each has one cell left, which needs a unit cube. That takes $9k$ unit cubes, but there are only $k$.

So every side is at least 8. This holds for **every** $k$.

---

## Step 2. No side is 10

Suppose one side is 10. Cut the box into 10 slices along it and paint slices **3, 4, 7, 8** red.

```
slice   1  2  3  4  5  6  7  8  9  10
red     .  .  #  #  .  .  #  #  .  .
```

- Any 3 consecutive slices include at least 1 red one, so each 3-cube has at least $1\times9=9$ red cells.
- Any 4 consecutive slices include at least 2 red ones, so each 4-cube has at least $2\times16=32$ red cells.

So at least $9k+32k=41k$ red cells are needed. But there are only $\frac4{10}\cdot100k=40k$ red cells, a contradiction.

This also holds for **every** $k$.

---

## Step 3. For $k\le23$ only four boxes remain

Now $8\le a\le b\le c$, no side is 10, and $abc=100k\le2300$. So $a\le13$ and $a\in\lbrace 8,9,11,12,13\rbrace$.

- **$a=8$.** Then $2bc=25k$, so $k=2m$ and $bc=25m\le275$, which gives $8\le b\le16$.
  - If $5\nmid b$, then $25\mid c$. Since $b\ge8$, we have $c\le34$, so $c=25$ and $b=m\le11$. This leaves $b=8,9,11$.
  - If $5\mid b$, then $b=15$, since 10 is excluded. Then $5\mid c$ and $15\le c\le18$, so $c=15$.
- **$a=9$.** Then $9\mid k$, so $k=9$ or $18$ and $bc=100$ or $200$ with $9\le b\le14$. Only $b=10$ divides, and it is excluded.
- **$a=11$.** Then $k=11$ or $22$ and $bc=100$ or $200$ with $11\le b\le14$. Nothing divides.
- **$a=12$.** Then $3bc=25k$, so $k=3m$ and $bc=25m\le175$, which gives $b=12$ or $13$. Since $5\nmid b$, we need $25\mid c$, but $c\le14$.
- **$a=13$.** Then $k=13$ and $bc=100$, but $bc\ge169$.

Four boxes remain, and **each has a side equal to 8**:

$$8\times8\times25\ (k=16),\quad 8\times9\times25\ (k=18),\quad 8\times15\times15\ (k=18),\quad 8\times11\times25\ (k=22).$$

---

## Step 4. If a side is 8, slices 3 and 6 contain only 3-cubes and 4-cubes

Cut the box into 8 slices along the side of length 8 and paint slices **3 and 6** red.

```
slice   1  2  3  4  5  6  7  8
red     .  .  #  .  .  #  .  .
```

Any 3 or 4 consecutive slices include at least one red one. So each 3-cube has at least 9 red cells, each 4-cube has at least 16, and together they need at least $25k$. The number of red cells is $\frac28\cdot100k=25k$, **exactly the same**.

So there is no slack:

- every 3-cube and every 4-cube meets **exactly one** red slice;
- the red slices contain **no** 1-cubes and **no** 2-cubes.

In other words, each red slice is a $b\times c$ rectangle tiled by $3\times3$ and $4\times4$ squares, and the two slices together use all $k$ 3-cubes and all $k$ 4-cubes.

---

## Step 5. The four boxes are impossible

Consider a line of cells in a red slice. It splits into segments of length 3 and 4.

**$8\times8\times25$.** A line of length 8 must be $4+4$, so the red slices contain no 3-cubes. They should contain all 16. Contradiction.

**$8\times9\times25$.** A line of length 9 must be $3+3+3$, so the red slices contain no 4-cubes. Contradiction.

**$8\times11\times25$.** A line of length 11 must consist of one 3 and two 4s. So in each red slice the 3-cubes cover exactly $3\times25=75$ cells. But each 3-cube covers 9 cells of the slice, and 75 is not a multiple of 9. Contradiction.

**$8\times15\times15$ ($k=18$).** This one takes three steps.

1. *Each red slice has nine 3-cubes and nine 4-cubes.* Let a slice contain $u$ 3-cubes and $v$ 4-cubes. Then $9u+16v=225$, so $9\mid v$, and $16v\le225$ gives $v\in\lbrace 0,9\rbrace$. The two slices together contain 18 4-cubes, so $v=9$ and $u=9$ in both.

2. *The 3-cubes cover a cross of width 3.* A line of length 15 is either five 3s (a *pure* line) or one 3 and three 4s (a *mixed* line, with 12 cells in 4-cubes). The 4-cubes cover $9\cdot16=144=12\cdot12$ cells, so there are exactly 12 mixed rows and 3 pure rows, and likewise for columns. Every cell of a 4-cube lies in a mixed row and a mixed column. There are exactly 144 such cells, so **these cells are exactly the ones covered by 4-cubes, and all other cells are covered by 3-cubes**.

   Take a $3\times3$ square covering a cell in a pure row and a mixed column. Its three cells in that mixed column are not in 4-cubes, so their three rows are pure. Hence the three pure rows are consecutive, and so are the three pure columns. So the 3-cubes cover the union $H$ of a horizontal and a vertical strip of width 3.

3. *The 2-cubes do not fit.* Look at the columns of height 8 perpendicular to the slices. Each meets a 3-cube or 4-cube in slice 3 and a different one in slice 6. So it contains $4+4$ (nothing left), $4+3$ (one cell left) or $3+3$ (two cells left). A 2-cube uses two cells in each of 4 columns, so all four columns are of type $3+3$, and no column meets two 2-cubes. Projected onto slice 3, the 18 2-cubes give **18 disjoint $2\times2$ squares inside $H$**.

   Every $2\times2$ square in $H$ lies entirely in one of the two strips: if one of its rows is not in the horizontal strip, then both cells of that row are in the vertical strip, hence so are both columns. A $2\times2$ square inside a strip of width 3 covers two cells of the **centre line** of that strip. The two centre lines have $15+15-1=29$ cells in total, but 18 disjoint squares would need 36. Contradiction.

So no $k\le23$ is possible.

### A shorter way to exclude these boxes

The four boxes can also be excluded with weights, and the length of the third side does not matter. This is the version used in the Lean files. Give each line of cells parallel to the third side a weight, depending on its position in the $8\times b$ cross-section. A set has volume 100, so the box offers each set $\frac{100}{8b}$ times the sum of the weights.

| cross-section | weights | least per layer for sides 1, 2, 3, 4 | a set needs | available |
|---|---|---|---|---|
| 8 × 8 | 1 at rows 3, 6 and columns 3, 6 | 0, 0, 1, 1 | 7 | 6.25 |
| 8 × 9 | 1 at rows 3, 6 and columns 2, 3, 4, 6, 7, 8 | 0, 0, 2, 3 | 18 | ≈ 16.67 |
| 8 × 11 | 1 at rows 3, 6 and columns 3, 6, 9 | 0, 0, 1, 1 | 7 | ≈ 6.82 |
| 8 × 15 | 2 at rows 3, 6 and odd columns; 1 at the other rows and even columns | 0, 2, 6, 10 | 62 | ≈ 61.67 |

A set needs $1\cdot m_1+2\cdot m_2+3\cdot m_3+4\cdot m_4$, where $m_s$ is the least weight per layer, because an $s$-cube has $s$ layers. The numbers can be checked with [`verify/check_weights.py`](verify/check_weights.py).

---

## Step 6. $k=24$ works

Use the box $8\times12\times25$ of volume 2400:

| cubes | arrangement | block |
|---|---|---|
| 24 of side 4 | $2\times3\times4$ | $8\times12\times16$ |
| 24 of side 3 | $2\times4\times3$ | $6\times12\times9$ |
| 24 of side 2 | $1\times6\times4$ | $2\times12\times8$ |
| 24 of side 1 | $2\times12\times1$ | $2\times12\times1$ |

The last three blocks form an $8\times12\times9$ box, which completes the first block to $8\times12\times25$. Coordinates are in [`data/tiling-24.csv`](data/tiling-24.csv). $\blacksquare$

This tiling is not new. It has the same structure as the 24-of-each tiling already shown on the Math Magic page. **The new part is the proof that it is optimal.**

---

## Remark: for $k=24$ the box is unique

For $k=24$, six boxes have all sides at least 8. Four of them have a side equal to 10 and are excluded by Step 2. The box $8\times15\times20$ has an $8\times15$ cross-section and is excluded by the table after Step 5. So $8\times12\times25$ is the only possible box. It may still have other tilings.

## Computer checks

Two methods were applied to all 226 integer boxes with $1\le k\le24$, including those excluded by hand above.

1. **Exhaustive search** ([`prove/cpsat.py`](prove/cpsat.py), CP-SAT): 225 boxes are infeasible and only $8\times12\times25$ is feasible.
2. **Weight certificates** ([`prove/cert.py`](prove/cert.py) finds them, [`verify/check_cert.py`](verify/check_cert.py) checks them in exact integer arithmetic): give each cell a weight so that $k$ sets must cover more weight than the whole box has. The same 225 boxes have such a certificate, and $8\times12\times25$ has none.

[`verify/check_steps.py`](verify/check_steps.py) also checks by enumeration the individual claims in Steps 1 to 5. Results for each box are in [`data/boxes.csv`](data/boxes.csv).

## Lean

The theorem, the uniqueness of the box and the bound in the appendix are formalized in Lean 4, including Step 0 with rotated cubes and real side lengths. See [`lean/README.md`](lean/README.md).

---

## Appendix: sides 1 to 5 need at least 18 of each

**Theorem.** If $k\ge1$ cubes of each of the sides 1, 2, 3, 4, 5 fill a box, then $k\ge18$.

Step 0 applies without change. A set now has volume $1+8+27+64+125=225$, so $abc=225k$, and $a,b,c\ge5$.

**One side.** Cut the box into slices along a side of length $a$ and give each slice a weight. The table lists the least total weight of $s$ consecutive slices for $s=1,\dots,5$. An $s$-cube covers $s^2$ cells in each slice, which gives the weight that a set needs. The box offers each set $225/a$ times the sum of the slice weights.

| side | slice weights | least for $s=1,\dots,5$ | a set needs | available |
|---|---|---|---|---|
| 5 | 0 0 1 0 0 | 0, 0, 1, 1, 1 | 50 | 45 |
| 6 | 0 0 1 1 0 0 | 0, 0, 1, 2, 2 | 91 | 75 |
| 7 | 0 0 0 1 0 0 0 | 0, 0, 0, 1, 1 | 41 | ≈ 32.14 |
| 8 | 0 0 0 1 1 0 0 0 | 0, 0, 0, 1, 2 | 66 | 56.25 |
| 9 | 0 1 1 0 2 0 1 1 0 | 0, 1, 2, 2, 4 | 154 | 150 |
| 10 | 0 0 1 1 0 0 1 1 0 0 | 0, 0, 1, 2, 2 | 91 | 90 |
| 11 | 0 0 0 1 0 0 0 1 0 0 0 | 0, 0, 0, 1, 1 | 41 | ≈ 40.91 |
| 12 | 0 0 1 1 1 0 0 1 1 1 0 0 | 0, 0, 1, 2, 3 | 116 | 112.5 |
| 16 | 0 1 1 1 1 0 1 1 1 1 0 1 1 1 1 0 | 0, 1, 2, 3, 4 | 170 | 168.75 |

So no side has length 5 to 12 or 16. This holds for every $k$.

**Four boxes remain for $k\le17$.** Let $13\le a\le b\le c$ with $abc=225k\le3825$. Then $a\le15$.

- $a=13$ or $14$: then $k=a$ and $bc=225$, so $b=c=15$.
- $a=15$: then $bc=15k\le255$. Since $17\cdot17>255$ and 16 is excluded, $b=15$ and $c=k$, so $c=15$ or $17$.

**These four boxes.** Mark a cell if each of its coordinates is in the given list. Every 4-cube and every 5-cube then contains at least the stated number of marked cells.

| box | $k$ | coordinates | 4-cube | 5-cube | needed | marked cells |
|---|---|---|---|---|---|---|
| 13 × 15 × 15 | 13 | 3, 4, 5, 7, 9, 10, 11 along 13; 4, 8, 12 along both 15s | 2 | 3 | 65 | 63 |
| 14 × 15 × 15 | 14 | 4, 8, 12 along every side | 1 | 1 | 28 | 27 |
| 15 × 15 × 15 | 15 | 4, 8, 12 along every side | 1 | 1 | 30 | 27 |
| 15 × 15 × 17 | 17 | 4, 8, 12 along both 15s; 3, 4, 5, 8, 9, 10, 13, 14, 15 along 17 | 2 | 3 | 85 | 81 |

In each case more marked cells are needed than there are. So $k\ge18$. $\blacksquare$

The numbers in this appendix can be checked with [`verify/check_weights.py`](verify/check_weights.py).
