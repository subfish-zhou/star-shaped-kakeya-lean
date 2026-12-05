# Pricing full needles by tangencies to a prescribed convex body

Let K be a planar star about O and C a fixed compact convex body with O in its interior. For any direction with a chosen unit witness disjoint from the interior of C on its entire SUPPORTING LINE, let n be the normal oriented from O toward that line, let h>0 be the line distance from O, and d(n) the support function of C about O. Thus 0<d(n)<=h. Dilating the needle from O by d(n)/h leaves it in K and places it on the supporting line of C with normal n. Its length is d(n)/h. For any measurable family of such directions Q one has
  8 |K outside int(C)| >= integral_Q [d(n)/h]^2 dq.
The right side may use the largest such ratio over all available needles at each q; equivalently test compact subsets or measurable selections arbitrarily close to the supremum. For unrestricted outer-area sets use a Borel open cover and the same area comparison for measurable selections from its unit triangles; a direct parameterwise result for bounded compact K follows from compact projections. In particular at most 8|K| projective angular measure of directions can admit a complete unit needle sitting on any support line of one fixed convex body.

Indeed, parameterize the tangent line by F(theta,t)=d(n)n+t u for a moving orthonormal frame. For a.e. theta its Jacobian is |t plus or minus d'(theta)|. The support function is Lipschitz. The absolute-value integral over any interval of length l is at least l^2/4. Any point outside C belongs to at most TWO distinct supporting lines, by the two extreme rays of its convex cone of viewing directions toward C; boundary points of C form an area-null set. Choose only one normal and one segment for each unoriented needle direction, including the case of flat boundary faces. The area formula on bounded t intervals, then monotone exhaustion, gives the displayed inequality. This argument also works without a star if the actual chosen segments are already tangent.

For C=B_r, splitting the same tangent records into material outside B_R for R>=r gives the stronger sectional formula
  |K outside B_R| >= (1/2) integral_{|h(q)|>=r} [r^2/(4 h(q)^2) - (R^2-r^2)]_+ dq.
Here the Jacobian is |t| and one integrates |t|1_{|t|>=sqrt(R^2-r^2)} on an interval of length r/|h|; a centered interval minimizes the integral.

In particular for r0<=|h(q)|<=H on Q, write J(r)=int_{Q:|h(q)|>=r} (r/|h(q)|)^2 dq. Elementary integration gives the exact identity |Q|=J(r0)+2 int_{r0}^H J(r) dr/r. Therefore
 |K| >= |Q|/[8(1+2 log(H/r0))].
Retaining the exterior area in the same identity instead gives
 |Q| <= 8 |K outside B_r0|+16 int_{r0}^H |K outside B_r| dr/r.
Any purported near-optimal selection in which all positive heights fit in a narrow multiplicative band is excluded quantitatively. A fixed nonzero line distance for every witness forces area at least pi/8, even with completely arbitrary projected arm split and sign. A centered line of height identically zero instead gives pi/4 since rays in different projective directions are disjoint in area. These deductions allow true needles of either crossing or exterior type.
