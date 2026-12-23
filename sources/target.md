# How many equilibrium schedules minimize cooperation?

## Setting

Two players act simultaneously at dates \(0,1,\ldots\), with perfect monitoring, no errors, common discount \(0<d<1\), and payoffs summed with weights \(d^t\). The stage payoffs at CC, CD, DC, DD are respectively
\((R,R),(S,T),(T,S),(P,P)\), with \(T>R>P>S\). Sustainable means realized deterministically by a subgame-perfect equilibrium. Exclude perpetual DD. Initially restrict outcomes to CC and DD, encoded by 1 and 0. Write
\[
 g=(T-R)/(R-P),\quad V_t(x)=\sum_{s\ge1}d^s x_{t+s},\quad
 \underline a(x)=\liminf_{N\to\infty}N^{-1}\sum_{t=0}^{N-1}x_t.
\]
Let \(f(d,g)\) be the infimum of \(\underline a\) on these paths. Let \(\mathcal M\) be the set attaining it and \(\mathcal M_0\) the subset with an actual limiting frequency. On sequences use distance \(2^{-j}\) at first differing date \(j\), zero for equality. Define
\[
 h(d,g)=(\log 2)\dim_H\mathcal M
\]
with natural logarithms. Let \(P_n\) count length-\(n\) binary words whose infinite repetition belongs to \(\mathcal M\), counting distinct words with their starting phases, allowing smaller periods.

### Frequency coordinates and elementary thresholds

Sustainability is equivalent to \(V_t\ge g\) at each one. Nontrivial paths exist exactly on \(D_g=[g/(1+g),1)\). Cooperation every \(n\)-th date is sustainable exactly for \(d\ge(g/(1+g))^{1/n}\). Some sustainable schedule has a DD after a CC exactly for \(d^2/(1-d)\ge g\). At \(g=1\) the thresholds for permanent cooperation and for an interruption are \(1/2\) and \((\sqrt5-1)/2\), respectively.

For \(0<a\le1\) set
\[
 U(a,d)=\sum_{k\ge1}d^{\lceil k/a\rceil},\qquad L(a,d)=U(a-,d).
\]
On \(D_g\), \(f=\min\{a:U(a,d)\ge g\}\), and \(f=a\) exactly for \(L(a,d)\le g\le U(a,d)\). For fixed \(g>0\), \(f\) is continuous nonincreasing onto \((0,1]\). Each reduced rational \(a=p/q\) has a closed nondegenerate plateau with left and right endpoints solving \(U=g\) and \(L=g\), respectively, where
\[
 U=\frac{\sum_{k=1}^p d^{\lceil kq/p\rceil}}{1-d^q},\qquad
 L=U-\frac{(1-d)d^q}{1-d^q}.
\]
Irrational levels are singletons and their union has Hausdorff dimension zero.

## Theorem 1. Dimension and periodic counting

Throughout \(D_g\), \((\log 2)\dim_H\mathcal M_0=h\). For irrational \(f\) or \(f=1\), \(h=0\). For \(a=f=p/q<1\) reduced, put
\[
 r=d^q,\quad B=\frac{U(p/q,d)-g}{1-d}\in[0,r/(1-r)].
\]
Then
\[
 h=\lim_{m\to\infty}\frac{\log P_{mq}}{mq},\qquad
 h>0\ \Longleftrightarrow\ B>r .
\]
More precisely, for \(n\in q\mathbb N_{>0}\) let \(A_n\) count strings \(x_1,\ldots,x_n\) with
\(\sum_{i=1}^j x_i\le\lfloor ja\rfloor\) for every \(1\le j\le n\), passing \(V_t\ge g\) at all ones from 0 to \(n\) with \(x_0=1\) and \(x_i=1\) for \(i>n\). For every integer \(H\ge q\) with
\(d^H((1-d)^{-1}+(1-d)^{-2})<1\), set \(C_n=(n+2)^2 2^{2H+q+2}\). Then
\[
 \frac{A_n}{C_n}\le \min(P_n,e^{nh})\le
 \max(P_n,e^{nh})\le C_n A_n.
\]
There is a family of at least \(A_n/C_n\) distinct length-\(n\) words, each with \(na\) ones, whose arbitrary infinite concatenations belong to \(\mathcal M_0\). If \(g<U\) these concatenations have a common strictly positive margin \(V_t-g\) at all ones, for each fixed \(n\).

## Theorem 2. An exact reduction of the periodic counts

For reduced \(a=p/q<1\) on its plateau, suppose either
\[
 d+r<1\qquad\text{or}\qquad B<\min\{d^{q-1},r+r^2\}.
\]
Put \(b=r/(1-r)-B\). For \(m\ge1\) let \(Q_m(r,b)\) count **nonzero** length-\(m\) words \(y\), repeated periodically, satisfying
\(\sum_{k\ge1}r^k y_{j+k}\ge b\) at every \(y_j=1\). Then
\[
 P_{mq}=q Q_m(r,b).
\]
Explicitly, on integer dates take \(w_i=\lfloor ia\rfloor-\lfloor(i-1)a\rfloor\). For each \(j\) with \(y_j=0\), interchange the letters 10 at \(jq,jq+1\). The resulting words with the \(q\) shifts \(0,\ldots,q-1\) give a bijection onto the counted schedules, using the same shift convention throughout.

For fixed \(d\) and \(p/q<1\), as \(g\) varies so that \(\epsilon=B-r\downarrow0\) from above within the plateau, with \(M=\log(1/\epsilon)/\log(1/r)\),
\[
 h\sim\frac{\log M}{qM}.
\]

## Theorem 3. The jumps and variation of the dimension

Fix any \(g>0\). On each closed rational plateau \(h\) is continuous and nondecreasing. Its only discontinuities on \(D_g\) are the right endpoints of the plateaus \(p/q<1\). There the left limit equals its positive value and the right limit is zero. At such an endpoint with \(d+d^q<1\),
\[
 h=\frac{\log 2}{q},\qquad P_{mq}=q(2^m-1).
\]
For example, for \((T,R,P,S)=(8,7,1,-6)\) at \(d=1/2\), \(f=1/2\), the minimizers have dimension \(1/2\), and \(P_{2m}=2(2^m-1)\). Immediately to the right, the dimension tends to zero.

On every compact subinterval of \(D_g\) all sufficiently large denominators have this exact jump size whenever their right endpoint is in the subinterval.

For \(s>0\) and a compact interval \(I\subset D_g\) on which \(f\) is nonconstant, put
\[
 \mathcal V_s(h;I)=\sup_{d_0<\cdots<d_k\text{ in }I}
 \sum_{i=1}^k |h(d_i,g)-h(d_{i-1},g)|^s .
\]
Then \(\mathcal V_s(h;I)<\infty\) **if and only if** \(s>2\).

## Four outcomes

Allow all four outcomes, with the same exclusion of perpetual DD. If \(T+S\le 2P\), the nonempty domain is still \(D_g\). The componentwise least pair of individual lower cooperation frequencies is \((f,f)\). Define the cost at a date as half the number of cooperators. Its minimum lower average is \(f\). The sets minimizing this lower average and minimizing with an actual limiting average both have Hausdorff dimension \(h/\log 2\) in the same first-difference metric, and the periodic cost minimizers are exactly the binary ones. The CC indicator of every nontrivial sustainable path is itself a nonzero sustainable binary schedule for every discount if and only if \(T+S\le 2P\).
