# Exact one-sided primary completion and finite adaptive patterns

Let the positive projected reach of every full needle be the same p, and provide a free entire opposite sheet up to 1-p. At signed slope q write z for its positive endpoint slope. The positive material contains z and the entire interval between z and z+(p/s-1)(z-q) for 0<s<=p. Work in the mean-cost flat model and assume the positive sheet already contains all phases up to radius a<=p.

If the allowed focus sign is restricted to z>=q, the exact extra mean area infimum is

    U_right(a,p) = integral_a^p s(1-s/p) ds
                 = (p^2-3a^2+2a^3/p)/6.

For the lower bound let L be the total phase length of an open cover of the material section at radius s. If the pivot lies in component [v,w], its assigned source q is between v-(w-v)/(p/s-1) and w. This follows by minimizing possible q=z-(w-z)/(p/s-1) over z>=v. Thus all supplied q fit in one-sided enlarged components of total length <=p L/(p-s). On a circle, a whole-circle component is immediate. Approximate by open covers, and integrate the resulting lower density 1-s/p. For the upper, in a long phase period put the single source block [-1,0] focused at 0. Its material interval at radius s is [0,p/s-1], disjoint from the supplied block in measure on the line. Iterate the same procedure on missing slopes as in dilute_rigidity.md. In the large-period limit the density is (p/s-1)/(1+p/s-1)=1-s/p, at every s in (0,p). Use finite depth and provide all remaining records with z=q, whose positive reach is p and opposing cost is free. Every angular portion receives a full needle, and both the sign condition and the fixed primary split survive shearing, scaling and tiling. Mirroring the entire angular line proves the other fixed-sign case.

Permitting both signs strictly improves this value at a=0. Use two blocks [-1,0] and [c,c+1] with respective foci 0,c, c>0. At lambda=p/s-1 let U be total material length divided by 2, V its length exterior to the sources divided by 2. For lambda<=c/2 both equal lambda. On [c/2,c] both equal c/2. On [c,c+1] one has U=lambda-c/2,V=c/2. For lambda>=c+1, U=lambda-c/2,V=lambda-c/2-1. The repeated same-action density becomes U/(1+V). Twice the mean positive cost divided by p^2, from 0 to p, equals

  (c^4+7c^3+18c^2+18c+12)/(3(c+1)(c+2)^3).

The last integral comes from s ds = -p^2 d(lambda)/(1+lambda)^3. Its minimum for c>0 is at 1+sqrt(5), below 1/3. Note that V outside [c,c+1] uses two source blocks and the factor of 2 is essential.

For a general finite rational set of source intervals each with constant focus, U=|E_s|/d and V=|E_s outside D|/d, d=|D|. At p=1 these are piecewise affine in lambda=1/s-1, since all level interval endpoints are affine in lambda. Breakpoints are intersections of endpoint lines and of source boundaries. In particular the cost C(i)=integral_(i/K)^1 s U(s) ds is rational. For small duty f and finite K we can keep the visible sets s>=1/K disjoint from their periodic copies. On unsupplied phases, the transition intensity to a new floor k/K is w(k)=V(k/K)-V((k+1)/K). Absorbing the return to floor i gives the competitor

   [ C(i) + sum_(k>i) w(k) v(k) ] / [1+V((i+1)/K)].

At K the value is zero. The eventual incomplete source measure after a finite number of rounds decays geometrically and the terminal z=q fill has uniformly bounded cost. Ceil C and each w, floor the denominator contribution, and use only previously certified positive costs. The integer computation oneparticle.py implements this evaluation and compares uniform paid increments in radius. For arbitrary positive p scale area by p^2, and round an available normalized floor a/p down to the grid. This gives a valid two-sheet leaf whenever the opposing baseline b is at least 1-p. The other sheet can take the primary role.

For the unrestricted-sign one-sheet infimum U(a,p), the sharp lower-order pricing of a tiny baseline is uniform. Both signs give the scalar bound |E_s| >= (p-s)/(p+s) per full period; the one-sided component extensions are now allowed at both ends. Hence for 0<=a<=p,
  0 <= U(a,p)-U(0,p)+a^2/2 <= integral_0^a 2s^2/(p+s) ds <= 2a^3/(3p).
The lower comparison prepays a full baseline. The upper removes the uniformly necessary area below a from an arbitrary near-minimizer for U(0,p). This does not require a lower bound on individual intercepts.
