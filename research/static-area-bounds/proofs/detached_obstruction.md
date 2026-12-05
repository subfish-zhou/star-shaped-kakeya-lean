# Why separate pricing of two noncollinear arms cannot reach the current upper value

In the flat two-sheet formulation keep each ideal slope q and its two projected reaches p and 1-p, but allow the complete positive and negative half-segments to have distinct intercepts at the transverse axis. Each half segment and its whole triangle with O must still be included. This strictly relaxes the collinearity constraint at the level of feasible placements. Let c_split be the resulting infimum per unit slope measure. The following explicit comparison is independent of all numerical searches:
  pi c_split <= 4 pi (pi-3)/9 = 0.19770064...
Consequently a proposed lower proof that uses only hypotheses valid in this relaxation cannot establish the current physical upper of about 0.2435 by proving pi times the corresponding flat lower bound. This is a limitation on such a method and does not lower the unrestricted physical upper.

For 0<=q<=1 take p=(2-q)/3 and 1-p=(1+q)/3. Put the positive endpoint on the ray of slope zero and the negative endpoint on the ray of slope one. In each half-plane use a segment of slope q ending there, and fill its triangle to O. The two intercepts are -pq and -(1-p)(1-q); they coincide only for q=1/2. At projected radius s>0 the positive angular-slope section is [-B(s),0], where
  B(s)=max_(0<=q<=1) q(p/s-1)_+ = 3(2/3-s)^2/(4s)   if 0<s<2/3,
and zero beyond 2/3. Indeed the concave quadratic is maximized at q=(2-3s)/2. The negative slope section is the reflected [1,1+B(s)]. Apart from zero-measure endpoints both lie outside the served interval [0,1].

Use arbitrarily dilute translated and shear-compressed copies on each remaining source interval, as in dilute_rigidity.md. For completeness, at each fixed positive radius repeat the same local pattern with a very long period L. A fraction 1/L of a phase is served at that stage and hence will not receive descendants. A disjoint fraction B(s)/L is marked as material on the given sheet before it is served, for L sufficiently large at fixed s. Subsequent copies are placed at arbitrarily fine scale on the unserved source intervals. On a uniformly sampled phase the eventual occupancy has upper bound B(s)/(1+B(s)), the probability that marking precedes service. Equivalently sum the geometric series with continuation fraction 1-(1+B(s))/L. Other phases already marked can receive future copies without paying a second material charge there. The fixed-level average is realized to arbitrary error by finite-depth fine subdivisions of the phase intervals, or independent uniform shifts and averaging; only finitely many radii are needed for inner and outer Riemann bounds away from zero. Terminal filling of unserved phases by radial segments costs a vanishing area and covers every slope. Wraparound at very small s costs at most a disk-floor proportional to s^2 per period. Then let L grow. All these operations preserve the two half-segments separately.

With a=2/3, 4s/3+(a-s)^2=s^2+a^2, so
  c_split <= 2 int_0^a s (a-s)^2/(s^2+a^2) ds
          = 2a^2 int_0^1 [t-2+2/(1+t^2)]dt
          = 4(pi-3)/9.
A more elaborate rational multi-action replay gives smaller relaxed examples (see detachcost1.log for an outward bound 0.187287247 in physical units), but the elementary formula suffices to exhibit the obstruction.
