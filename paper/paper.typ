#set document(title: "Positive correlations in series-parallel O(n) rotor networks", author: "Jinbo Zhang",date:none)
#let navy = rgb("#17364b")
#let green = rgb("#006c64")
#let gray = rgb("#415666")
#let pale = rgb("#eaf4f2")
#let ruling = rgb("#b9cbd2")
#let sans = "Noto Sans"
#let small(body) = text(font:sans, size:9.5pt, fill:gray, body)
#let label(body) = text(font:sans, size:10pt, weight:700, fill:green, body)
#let sect(body) = block(above:13pt, below:7pt)[#text(font:sans, size:13pt, fill:navy, weight:700, body)]
#let title(body) = block(above:0pt, below:9pt)[#text(font:sans, size:19pt, fill:navy, weight:700, body)]
#let cap(body) = block(above:10pt,below:7pt)[#set par(leading:3pt); #small(body)]
#let result(body) = block(fill:pale, inset:10pt, width:100%, stroke:(left:2.5pt+green), above:9pt,below:9pt)[#body]
#set page(paper:"a4",margin:(left:53pt,right:53pt,top:58pt,bottom:54pt),
 header: [#small[OPENRSI-PHYSICS   /   PC-621] #h(1fr) #small[STATISTICAL MECHANICS]
 #v(-4pt)#line(length:100%,stroke:.65pt+ruling)],
 footer: [#line(length:100%,stroke:.65pt+ruling)
 #v(-4pt)#small[Jinbo Zhang   ·   Research note   ·   13 December 2026] #h(1fr) #small[#context counter(page).display("1 / 1", both:true)]] )
#set text(font:"Libertinus Serif",size:13.4pt,fill:rgb("#142b38"),lang:"en")
#set par(justify:true,leading:7.1pt,spacing:11.5pt)
#show raw: set text(font:"DejaVu Sans Mono",size:8.8pt,fill:green)
#show link: set text(fill:green)
#show math.equation.where(block:true): set block(above:8pt,below:8pt)
#set table(inset:(x:6pt,y:4.7pt),stroke:(x:.4pt+ruling,y:.5pt+ruling))
#let head(body) = text(font:sans,size:9pt,weight:700,fill:navy,body)
#let cov = math.op("Cov")
#let weight = math.op("Var")
#let mathcal = math.cal
#let fn(label, body) = [#text(fill:navy,weight:700)[#label.] #body]
#let b(title) = text(weight:700, fill:navy, title)
#let E = math.bb("E")
#let EE = $bb(E)$
#let pc = "https://github.com/OpenRSI-Foundation/physics-commons/issues/"

#block(below:10pt)[#set par(leading:5pt)
#text(font:sans,size:23pt,fill:navy,weight:700)[Positive correlations in series-parallel\ $O(n)$ rotor networks]]
#text(size:14pt,weight:700)[Jinbo Zhang] #h(8pt) #small[University of California, Irvine]

#result[
#b[Main result.] In a finite ferromagnetic $O(n)$ model with $n>=3$, any two bond powers have nonnegative covariance if the interaction and observation graph has no $K_4$ minor. The conclusion still holds with arbitrary unobserved networks attached through pairs of sites on this graph, as specified in Theorem A.
]

The assertion for two linear bond energies gives monotonicity of one spin correlation under strengthening another coupling. In dimension four this includes the series-parallel extension discussed after Conjecture 4.11 of Tomar [1]. We obtain the correlation inequality directly. The conjecture about zeros of entire functions is left open.

#align(center)[#image("graphs.svg",width:93%)]
#grid(columns:(1.55fr,1fr),gutter:16pt,
  small[Theorem A. The two colored bonds are observed. The complete graph on five vertices attaches through its left and right poles.],
  small[Theorem B. Two products are interleaved on a pentagon with two unobserved chords.])
#sect[Two extensions]
The argument allows nonnegative combinations of zonal harmonics on each of the two bonds. For ordinary exponential interactions, it also handles two products of bond powers on disjoint sets of edges of the same cycle. The ambient graph may have chords and further series-parallel branches.

#sect[Method]
In the shifted variable $u=(1+t)/2$, a beta integral and a second-moment estimate preserve ultra log-concavity under spherical convolution. A separate matrix theorem turns ordinary coefficient log-concavity into positivity of second-order minors in the harmonic basis. A complex substitution at antipodal spins handles general two-terminal attachments in every dimension $n>=3$.

#cap[Physics Commons PC-621 · Written partial result with three Lean supplements. The case of unrestricted products and graphs remains open here.]
#pagebreak()
#title[1   Statements]
Spins $sigma_x$ on a finite graph are independent uniform points of $S^(n-1)$ before weighting. Write $t_e=sigma_x dot sigma_y$ and $u_e=(1+t_e)/2$ on a bond $e=x y$. The Gibbs weight is $exp(sum_e J_e t_e)$, with arbitrary finite $J_e>=0$. Add any observed nonedge with zero coupling before testing the graph condition. Self-pairs give the constant one and can be removed. Write $P_i$ for the degree-$i$ Gegenbauer polynomial with parameter $(n-2)/2$ and $P_i (1)=1$. Call $sum_i a_i P_i$ an admissible test if the sum is finite, $a_i>=0$ and some $a_i>0$. Every power $t^p$ is admissible by the three-term recurrence in Section 7.

#sect[Theorem A · Two tests and arbitrary attachments]
Let $H$ be a finite simple graph with no $K_4$ minor. On each edge allow any nonzero weight from
$ cal(P) = { w(u) = sum_(k>=0) w_k u^k : w_k >= 0, quad sum_k w_k < infinity }. $
One may attach arbitrary finite graphs with weights in $cal(P)$ whose interiors are disjoint from each other and from $H$. Each meets $H$ at a single vertex or at the two ends of an edge of $H$. Edges of weight one may be used to designate these pairs. For any $e,f$ of $H$, including $e=f$, and any admissible tests $A,B$,
$ cov(A(t_e),B(t_f)) >= 0. $
In the Gibbs case with every edge of $H$ positively coupled, for nonconstant tests this is strict exactly when the two edges belong to the same block, a bridge counting as its own block. Here the extra networks have ordinary ferromagnetic Gibbs weights too.

#sect[Theorem B · Two groups on a common cycle]
On the $K_4$-minor-free graph itself with ordinary Gibbs weights, let $F,G$ be products of nonnegative integer powers of the $t_e$. In each nontrivial block where both occur, require their edge supports to be disjoint and contained together in a single simple cycle. No restriction is needed on bridges. Then $cov(F,G)>=0$. For positive couplings the inequality is strict exactly when some block is used by both. The same holds for products of admissible tests under the additional condition that, in any nontrivial block used by only one product, its nonconstant factors also lie on a common cycle.

#cap[In Theorem B, “used” refers to nonconstant factors. A nontrivial block here is a 2-connected block with at least three vertices. Theorem A does not require any restriction on the graphs inside the attachments.]
#pagebreak()
#title[2   Which networks enter the proof?]
A two-terminal network has two distinguished vertices. A single edge is the starting case. Joining the right terminal of one network to the left of another gives a series composition. Identifying the corresponding pairs of terminals gives a parallel composition. Interiors are always private. A network built in this way will be called a two-terminal series-parallel network.

#sect[Cutting the block open]
The block decomposition reduces invariant moments to products. Indeed, at a cut vertex, condition on its spin. The subgraphs are then independent, while simultaneous rotation makes each conditional expectation of a product of bond tests constant. Iterate this observation and use component independence.

Fix any edge $x y$ in a 2-connected $K_4$-minor-free block $H$. Then $H - x y$ with poles $x,y$ is two-terminal series-parallel. This follows from [2, Lemma 2.2] and [3, Theorem 3.3 and Corollary 3.4]. Equivalently, for a block, one can put any adjacent pair at the terminals and remove the corresponding edge. Every edge in a two-terminal series-parallel network lies on a simple terminal path, by induction on the joins. Thus, given two distinct edges in a block, open at the first and take a terminal path containing the second. Adding the first back produces a common cycle $C$.

#result[
#b[Path rule.] The simple terminal path $C - x y$ follows both children of a series join and exactly one child of a parallel join. Thus at a parallel join the unused child carries no observation. To restore $C$, append the removed edge in series to a fresh copy of the first pole, then evaluate the resulting kernel with both outside spins equal.
]

This also explains the role of the common cycle. For instance, a theta graph with three branches permits a test on each of two arbitrary bonds. A simultaneous set of marks in all three branches might not lie on a common cycle.

#sect[The unmarked kernels]
After integrating interior spins, a network gives a function of the dot product of its terminal spins. Throughout Sections 3–6 we write this function in the shifted variable $u$. Parallel composition multiplies the functions. Series composition integrates over the shared spin. It will suffice to work first with strictly positive coefficients that give entire functions. Section 11 removes the restriction for Theorem A.
#pagebreak()
#title[3   Two coefficient orders]
For a power series $f(u)=sum_(k>=0) f_k u^k$ with $f_k>0$, put $a_k=k!f_k$. We say $f$ has #b[ultra log-concave coefficients] if $a_(k+1)/a_k$ decreases weakly with $k$. This implies $f_k<=a_0 (a_1/a_0)^k\/k!$, so $f$ is entire. It also implies ordinary log-concavity,
$ f_i f_(j+1) <= f_(i+1) f_j quad (0<=i<=j). $
Every $e^(J(2u-1))$ with $J>0$ belongs to this class. In this note “increasing” and “decreasing” allow equality unless accompanied by “strictly.”

#sect[Logarithmic derivatives]
Let $D=f^((k))$ be a derivative of arbitrary order. At $x>0$ use the probability weights proportional to $a_(k+j) x^j \/ j!$ on $j>=0$. Then
$ frac(D'(x), D(x)) = bb(E) [ a_(k+j+1)/a_(k+j) ], quad x frac(D'(x), D(x)) = bb(E) j. $
The derivative of an expectation with respect to $log x$ is its covariance with $j$. It follows that the first quantity decreases and the second increases. Indeed the first function of $j$ decreases, and the second covariance is a variance. The differentiations are justified by factorial decay. In particular $D'' D <= (D')^2$. We will use both monotonicities.

#sect[Parallel composition]
Here is a direct proof of closure under multiplication. If $b_j=j!g_j$ is a second such sequence, write
$ c_m=m! [u^m](f g)=sum_(j=0)^m binom(m,j) a_j b_(m-j). $
Normalize the summands to a probability law. Pascal’s identity gives
$ c_(m+1)/c_m=bb(E)_m [a_(j+1)/a_j+b_(m-j+1)/b_(m-j)]. $
Under the change from $m$ to $m+1$, the law of $j$ shifts upwards. The likelihood ratio on the old support is proportional to
$ (m+1)/(m+1-j) dot b_(m+1-j)/b_(m-j), $
which increases with $j$, and the extra mass is at $m+1$. The same holds for the complementary index by symmetry. Thus both expectations decrease. This proves ultra log-concavity of the product.

#cap[This closure is a classical property of ultra log-concave sequences [4]. Only the positive case is needed here.]
#pagebreak()
#title[4   Series composition at the antipode]
Put $a=(n-1)/2$ and let $omega_n$ be uniform probability on $S^(n-1)$. Use $x,y$ for complementary real variables, $y=1-x$. Write $(b)_k=b(b+1) dots (b+k-1)$ with $(b)_0=1$ and let $nu_a$ be the probability measure proportional to $(x y)^(a-1) dif x$ on the unit interval.

For unit poles $v,w$ with $u=(1+v dot w)/2$ set
$ h(u)=(f star_n g)(u) = integral f((1+v dot sigma)/2) g((1+w dot sigma)/2) dif omega_n (sigma). $

#result[
#b[Coefficient formula.] With $c_k=h^((k))(0)$ we have
#math.equation(numbering:"(1)",block:true)[$ c_k = frac(1, (a)_k) integral_0^1 (x y)^k f^((k))(x) g^((k))(y) dif nu_a (x). $]
]
For the proof, test on exponentials $f(x)=e^(s x), g(x)=e^(t x)$. The integral then equals
$ e^((s+t)/2) Phi_(n/2) ( ((s-t)^2+4 s t u)/16 ), quad Phi_b (z) = sum_(j>=0) z^j/(j! (b)_j). $
Indeed the even moments of one spherical coordinate are $(1/2)_j \/ (n/2)_j$ by the beta integral, and odd moments vanish. Differentiating $k$ times in $u$ gives the corresponding spherical integral in dimension $n+2k$, multiplied by $(s t)^k \/ (4^k (n/2)_k)$. At $u=0$ the two poles are opposite, so the arguments have law $(x,1-x)$ with $x$ distributed as $nu_(a+k)$. Formula (1) follows since
$ (dif nu_(a+k))/(dif nu_a) = frac((2a)_(2k), (a)_k^2) (x y)^k, quad (2a)_(2k)=4^k (a)_k (n/2)_k. $

Comparing coefficients of $s,t$ proves the identity for monomials, giving
$ [u^k](u^i star_n u^j)= ((a)_i (a)_j)/(2a)_(i+j) binom(i,k) binom(j,k) k!/(a)_k. $
For entire functions with nonnegative coefficients, sum these identities by Tonelli. The resulting coefficients are nonnegative, their sum equals $h(1)$, and (1) holds coefficient by coefficient. Section 5 will show that the resulting series is entire in the case needed here.
#pagebreak()
#title[5   Why the coefficients stay ordered]
#sect[An integral lemma]
Let $p$ be a probability density, continuous on $[0,1]$, positive and differentiable inside. Let $r>0$. Suppose that both $frac(p(x), x^(r-1))$ and $frac(p(x), y^(r-1))$ are log-concave in the open interval, where $y=1-x$. Suppose $W>=0$ is continuous up to the boundary and differentiable inside, with
$ x W'(x)<= W(x), quad -y W'(x)<= W(x). $
Then with $mu=bb(E)_p W$,
#result[$ r bb(E)_p [W^2] <= (r+1) mu^2. $]

#b[Proof.] Set $S(x)=integral_0^x (mu-W(t))p(t) dif t$. Then $S(0)=S(1)=0$. We claim the pointwise bounds
$ -mu y p(x) <= r S(x) <= mu x p(x). $
For the upper bound form $L=mu x p-r S$ and for the lower one $R=mu y p+r S$. Inside the interval their derivatives satisfy
$ L'/(x p) &= mu(p'/p - (r-1)/x) + r W/x , \
  R'/(y p) &= mu(p'/p + (r-1)/y) - r W/y . $
Both right sides decrease. This follows from the log-concavity hypotheses and the derivative bounds on $W$. Consequently each of $L,R$ takes its minimum at an endpoint. Indeed if the displayed ratio at an interior point is nonnegative, the function has been increasing to its left. Otherwise it decreases to its right. The endpoint values are nonnegative, proving the claim.

When $W'>=0$ use the upper bound on $r S$ and when $W'<0$ the lower one. In both cases $r W'S<=mu W p$. Hence the function
$ (r+1) mu integral_0^x W p - r integral_0^x W^2 p - r W(x) S(x) $
has derivative $mu W p - r W'S>=0$ in the interior. Comparing endpoints proves the lemma without any regularity condition on the endpoint derivatives. #h(1fr) $square$

#cap[The proof in `formal/Variance.lean` checks this argument for real $r>0$, using the equivalent decreasing logarithmic derivatives on the open interval.]
#pagebreak()
#title[5   Series closure]
#b[Proposition.] For $n>=3$, spherical series composition preserves the class of entire functions with strictly positive ultra log-concave coefficients.

#b[Proof.] Fix $k>=0$ and write $D=f^((k))$, $E=g^((k))$, $r=a+k$. By (1), $c_k>0$. Define the probability density
$ p(x)= ((x y)^(r-1) D(x) E(y))/(integral_0^1 (t(1-t))^(r-1) D(t) E(1-t) dif t) . $
Because $r>=1$, removing either endpoint power leaves a log-concave function by Section 3. The density is continuous on the closed interval. Set
$ A(x)=frac(x D'(x), D(x)), quad B(x)=frac(y E'(y), E(y)), quad W(x)=A(x) B(x) . $
The primes on $D,E$ refer to their own arguments. Differentiation of $A,B$ below is with respect to $x$. Section 3 gives
$ 0 <= x A' <= A, quad 0 <= -y B' <= B. $
Consequently $x W'<=W$ and $-y W'<=W$. The two successive coefficient formulas are
$ r c_(k+1) &= c_k bb(E)_p W, \
 r(r+1)c_(k+2) &= c_k bb(E)_p [(x y)^2 (D''(x) E''(y))/(D(x) E(y))] <= c_k bb(E)_p [W^2]. $
Here $D'',E''>=0$ and each second derivative ratio is at most the square of the corresponding first derivative ratio. The integral lemma yields $c_k c_(k+2)<=c_(k+1)^2$. Thus $c_k$ grows at most geometrically, which also proves that $sum_k c_k u^k \/ k!$ is entire. #h(1fr) $square$

#sect[Why change bases?]
Order of the coefficient ratios is insufficient for transporting a marked observable in this same basis. Let $n=3$, $g(u)=(1+u)^11$ and $h_m=u^m star_3 g$. In the notation of Section 3 we obtain exactly
$ ([u^1]h_10)/([u^0]h_10) = 9699690/612467 > 16542119/1048576 = ([u^1]h_11)/([u^0]h_11). $
This reversed minor rules out the simplest coefficient transfer. We will instead use the harmonic degrees to propagate observations.

#cap[Theorem `series_coefficients` checks the coefficient inequality given the density, slope and integral identities above. Identifying those inputs with the spherical convolution is part of this written argument.]
#pagebreak()
#title[6   A matrix theorem for log-concave series]
Call a matrix #b[TP2] if every entry and every two-by-two minor in increasing row and column order is nonnegative. Let $M$ be a finite tridiagonal TP2 matrix. If $f_i>=0$ and $f_i f_(j+1)<=f_(i+1) f_j$ for $i<=j$, then $sum_i f_i M^i$ is TP2 whenever the entries converge.

#sect[First, fix a total degree]
Write $P_s=M^s$, and for rows $i,j$ and columns $c<d$ put
$ B_(i j)(s,t)=P_s (i,c)P_t (j,d)-P_s (i,d)P_t (j,c), $
$ D_(i j)(m,k)=sum_(s+t=m) B_(i j)(k+s,k+t). $
The array $D(m,k)$ is antisymmetric in its row indices, by exchanging $s,t$. We first show $D_(i j)(m,0)>=0$ for $i<j$. At $m=0$ these are minors of the identity. If $i!=d$, peel one step from the first row to obtain
$ D_(i j)(m+1,0)=delta_(i c) P_(m+1)(j,d)+sum_v M_(i v) D_(v j)(m,0). $
A nonzero step has $v<=i+1<=j$. The term with equal rows is zero, so induction applies. If $i=d$, then $j!=c$. Peel from the second row instead, giving
$ D_(i j)(m+1,0)=delta_(j d) P_(m+1)(i,c)+sum_v M_(j v) D_(i v)(m,0). $
Now $v>=j-1>=i$. This proves the base assertion for every $m$. It is also a walk-minor consequence of Fomin [5].

#sect[Moving both steps and summing]
Removing one step from each row gives $D(m,k+1)=M D(m,k) M^top$. Pair the terms with indices $v<w$ and $w,v$. Each resulting summand in entry $i<j$ is $D_(v w)(m,k)$ times the corresponding two-by-two minor of $M$. Thus $D_(i j)(m,k)>=0$ for every $k$.

In a minor of $f(M)$ group the terms by total degree $m$. The weights $w_s=f_s f_(m-s)$ are symmetric and increase to the middle. The sum at that degree is
$ sum_(k=0)^floor(m/2) (w_k-w_(k-1)) D_(i j)(m-2k,k) >= 0, quad w_(-1)=0. $
Both products of entries converge absolutely. Summing proves the theorem. #h(1fr) $square$
#pagebreak()
#title[7   Moving a marked observable]
Let $mu_n$ be the law of a dot product of two independent uniform spins, and let $d_i$ be the dimension of the degree-$i$ harmonics. Use $p_i=sqrt(d_i)P_i$ as an orthonormal basis in $L^2 (mu_n)$. We recall from [1, Section 2] that $d_i P_i$ is the projection kernel onto degree $i$. In particular $|P_i|<=1$, and the coefficient $v_i=integral K p_i dif mu_n$ of a zonal kernel is $sqrt(d_i)$ times its operator eigenvalue. Thus in series the coefficients combine as
$ (v,w) |-> (frac(v_i w_i, sqrt(d_i)))_(i>=0). $

#sect[An unobserved parallel branch]
Write $X$ for multiplication by $t$ in this basis. The recurrence
$ t P_i = (i+n-2)/(2i+n-2) P_(i+1) + i/(2i+n-2) P_(i-1) $
omits the last term at zero. Hence the matrix $M=(I+X)/2$ of multiplication by $u$ is symmetric, tridiagonal and entrywise nonnegative. It is positive semidefinite since $u>=0$. Every principal truncation is TP2. Indeed a negative cross term in a minor is possible only for adjacent identical row and column pairs, where positive semidefiniteness suffices.

For a kernel $f(u)$ as in Sections 3–5 the multiplication matrix $L=f(M)$ is TP2 by Section 6. For every fixed power and entry the finite truncations eventually agree. All truncations have operator norm at most one before applying $f$, so $sum f_k<infinity$ permits passage to the limit. In fact every entry of $L$ is positive by nearest-neighbor walks, and every principal two-by-two minor is strictly positive because $f(u)>0$ on the interior.

#sect[Leaf response]
At an edge, the coefficients without and with an admissible test of coefficient vector $w$ are $z_i=L_(i 0)$ and $v_i=sum_j L_(i j) w_j$. Thus $v_i/z_i$ increases by TP2. For an ordinary exponential of positive coupling and a nonconstant test it is strictly increasing. Indeed $L=e^(J X)$ has strictly positive minors of order two [6]. One direct argument is that on ordered pairs of distinct indices the generator $X ⊗ I+I ⊗ X$ on antisymmetric tensors has nonnegative off-diagonal entries and a connected nearest-neighbor graph. Its exponential has positive entries by the power series and these entries are precisely the minors.

#cap[All expansions here also apply to inserted kernels. For an entire function of $t$, truncation of its Maclaurin series gives exponentially small uniform error at every fixed geometric rate. Orthogonality and polynomial growth of $d_i$ then give absolute uniform convergence of the harmonic expansion.]
#pagebreak()
#title[8   Propagation along a terminal path]
In a network with a specified terminal path mark disjoint sets of its edges with admissible tests from groups $F$ and $G$. Use coefficient vectors $z,f,g,h$ for the four kernels with insertions $1,F,G,F G$ respectively. Start with strictly positive ultra log-concave coefficients in $u$ on each edge. At every node of the path rule in Section 2 we have
#result[
$ z_i>0, quad f_i,g_i,h_i>=0, quad R_i=f_i/z_i, quad S_i=g_i/z_i, $
$ R_i,S_i " increase with " i, quad h_i/z_i >= R_i S_i. $
]
At a leaf the unmarked group contributes one, so the last inequality is an equality. Section 7 gives the order. At a series join each vector is multiplied pointwise by its counterpart and divided by $sqrt(d_i)$. All three ratios multiply, preserving the assertion.

#sect[Parallel join]
The other child is unmarked. Its multiplication matrix $L$ is TP2 by Sections 3–7. It acts on all four vectors. In output row $i$ use the probability weights
$ pi_i (j) = frac(L_(i j) z_j, sum_k L_(i k) z_k) . $
The new responses are $bb(E)_(pi_i) R$ and $bb(E)_(pi_i) S$. For $i<i'$ the ratio $frac(pi_(i') (j), pi_i (j))$ increases with $j$ by TP2, hence both expectations increase. For the joint insertion the new ratio is at least
$ bb(E)_(pi_i) [R S] >= bb(E)_(pi_i) R dot bb(E)_(pi_i) S. $
This last step is the elementary covariance inequality for two increasing functions of one variable. Their product is integrable by the joint bound. This proves the assertion by induction.

#sect[Closing the path]
After appending the last edge, set the two outside spins equal. This evaluates each vector at $t=1$ by summing its entries against $sqrt(d_i)$. The preceding expectation argument now applies with probability weights proportional to $sqrt(d_i) z_i$. Dividing by the common partition function gives the desired covariance inequality.

#cap[The countable sums can be paired in finite squares and then passed to the limit. The formal proof in `formal/Network.lean` includes an arbitrary TP2 final kernel. Taking all rows equal to $(sqrt(d_i))_i$ realizes this closing step.]
#pagebreak()
#title[9   Strictness and the common-cycle result]
Assume first that all couplings are positive. At any active leaf its own response has a strict increase from label zero to label one, by Section 7. This persists at series joins since all responses are positive. It persists at parallel joins because the minor on rows and columns $0,1$ is strictly positive. Explicitly the difference of the new expectations in rows one and zero is
$ sum_(j<k) (pi_0 (j)pi_1 (k)-pi_0 (k)pi_1 (j)) (R_k-R_j). $
All terms are nonnegative and $j=0,k=1$ contributes positively. Thus when both products have active leaves, both responses increase strictly between zero and one at closure. The closing distribution gives positive mass to those two labels. Its covariance term is strictly positive.

#sect[Two tests of the same bond]
In a single block open at the bond and integrate the rest of the block. The resulting kernel times the weight of the bond has the form $w(u)$ of Sections 3–5. On a bridge just use its own weight. If $L=w(M)$, then for the orthonormal tests $p_i,p_j$ the unnormalized covariance numerator is
$ L_(0 0) L_(i j) - L_(i 0) L_(0 j) >= 0 . $
This extends by nonnegative combinations. For strictness at positive couplings write $L=e^(J X) L_0$ with $L_0$ the matrix of the remaining network, or the identity. In the order-two product formula, the term using columns and rows $0,j$ is strictly positive for $i,j>0$ by Section 7. Every other term is nonnegative. The formula follows by truncating the middle index and taking limits.

#sect[Combining blocks]
For the disjoint sets on a common cycle, apply Sections 2 and 8. A block used by only one product gives equality with a nonnegative moment. For raw powers this follows even without a cycle restriction, by expanding all exponentials and dot products. The surviving component monomials have even degree in each coordinate at each vertex. At positive coupling a strictly positive term is obtained by matching all inserted exponents in the exponential. For admissible factors on a single cycle, positivity follows already from the path rule.

Multiply the block inequalities. For positive couplings all the separate moments are positive, so the stated strictness criterion follows. At zero couplings use finite-volume continuity. This proves Theorem B and the Gibbs case of Theorem A without attachments.
#pagebreak()
#title[10   The kernel of an arbitrary attachment]
#result[
#b[Proposition.] Attach a finite graph at two distinct vertices with poles $v,w$. Suppose $n>=3$ and all its edge weights belong to $cal(P)$. After integrating its interior spins, the resulting function of $u=(1+v dot w)/2$ also belongs to $cal(P)$. No minor restriction is imposed here.
]

#sect[Antipodal substitution]
First take integer powers of the shifted bonds. Their integral is a polynomial in $v dot w$ on unit poles. To justify this also at complex poles, expand the products in coordinates. At an interior spin, Gaussian pairing followed by division by the radial moment expresses every even spherical moment as a sum of delta pairings, while odd ones vanish. Contracting indices leaves only the dimension and the three bilinear products $v dot v, w dot w, v dot w$. Thus the identity continues algebraically whenever the first two equal one.

Take $e_1,e_2,e_3$ orthonormal and use the symmetric bilinear extension of the dot product. With indeterminates $s,t$ set
$ v=e_1+s(e_2+upright(i) e_3), quad w=-e_1+t(e_2-upright(i) e_3). $
Both squared lengths are one and $v dot w=-1+2 s t$. In particular $u=s t$.

#sect[All surviving coefficients are nonnegative]
At an interior spin write $z_j=sigma_(j,2)+upright(i) sigma_(j,3)=rho_j e^(upright(i) theta_j)$, and write $b_j$ for the remaining real components including the first. The three types of shifted bonds, multiplied by two, are
$ 1+sigma_(j,1)+s z_j, quad 1-sigma_(j,1)+t overline(z_j), $
$ 1+b_j dot b_k + (z_j overline(z_k)+overline(z_j) z_k)/2. $
A direct bond between the poles simply contributes $s t$ in shifted units. Conditional on the remaining coordinates, the phases may be taken independent and uniform. The displayed constants are nonnegative by Cauchy–Schwarz. Expanding the products, phase integration discards all unbalanced terms. Every survivor is a nonnegative multiple of powers of $s,t$. Since the integral depends only on $s t$, every coefficient in $u$ is nonnegative.

For general weights, sum the monomial expansions by Tonelli at real poles. The sum of the shifted coefficients equals the bounded value at $u=1$. That value is positive by taking all spins sufficiently close together. This proves the proposition.
#pagebreak()
#title[11   Mixing arbitrary shifted powers]
First fix nonnegative integers $m_e$ and use edge weights $u_e^(m_e) e^(J_e t_e)$ on $H$. For $epsilon>0$ approximate them by
$ (u_e+epsilon)^(m_e) exp(J_e t_e + epsilon u_e). $
These have strictly positive ultra log-concave coefficients as functions of $u_e$. For instance approximate each linear factor $u+epsilon$ by $u+epsilon+delta sum_(j>=2) u^j \/ j!$ with $0<delta<=min(1,1/epsilon)$, use Section 3 and take $delta$ to zero. The limiting product with the exponential still has positive coefficients. Sections 8–9 therefore apply to any two tests on $H$ by opening a common cycle or treating one bond. Let $epsilon$ decrease to zero by bounded convergence. All partition functions are positive by a neighborhood of aligned spins.

#sect[One extra factor at a time]
Suppose the pair assertion holds with arbitrary background powers and a given list of extra weights. Multiply by one new factor $sum_(j>=0) b_j u_d^j$ at a bond $d$. This is a mixture of laws with $j$ extra powers there, with probabilities proportional to $b_j Z_j$, where $Z_j$ is the corresponding partition function. For either test $A$,
$ bb(E)_(j+1) A - bb(E)_j A = frac(cov_j (A,u_d), bb(E)_j u_d) >= 0 $
by the old pair assertion because $u=(P_0+P_1)/2$ is admissible. This argument includes $d=e$ or $d=f$. Conditional covariances are nonnegative, and the two conditional means are increasing in the same index. The total covariance is therefore nonnegative. The sums converge because the tests are bounded and the weights have finite sums at one.

Induct over the added factors. Apply Section 10 to collapse all attachments, discarding one-site constants. This proves Theorem A. For positive Gibbs couplings on $H$, each attachment has positive constant coefficient, by evaluating it at opposite poles. The all-zero choice therefore retains a positive share of the strict covariance from Section 9. Independence across blocks persists.

#sect[An additional consequence]
Let $Z(m)$ denote the unnormalized integral after multiplication by $product_e u_e^(m_e)$. The pair result for $u_e,u_f$ yields
$ Z(m+e+f)Z(m)>=Z(m+e)Z(m+f), $
where the edge names here denote unit vectors. Thus the positive array is log-supermodular by telescoping increments. In particular arbitrary shifted monomials, also with overlap, have nonnegative covariance.
#pagebreak()
#title[12   Verification and a worked example]
For the graph on page 1 at right, take $n=5$ and list the edges in order
$ 01,12,23,34,40,02,03. $
Use the Gibbs couplings and two lists of powers
$ J & = (1,3/2,2,1/2,5/4,7/4,2), \
 alpha &= (2,0,1,0,1,0,0), quad beta=(0,1,0,3,0,0,0). $
With $F=product_e t_e^(alpha_e)$ and $G=product_e t_e^(beta_e)$ we obtain
#result[
$ 0.00269800403852168237 <= cov(F,G) <= 0.00269800403852168238 . $
]

#sect[Two independent rational evaluations]
Replace every edge exponential by its Taylor polynomial in $J_e t_e$ of degree 32. Compute the four unnormalized integrals $Z_*,F_*,G_*,H_*$, where $H$ denotes the joint insertion. Each is positive and a lower bound by the component expansion in Section 9. All are within
$ eta=3^ceil(sum_e J_e) sum_e J_e^33 \/ 33! $
of the corresponding integrals. Indeed, use the union bound over edges with a missing term, $|t_e|<=1$ and $exp(x)-sum_(k=0)^32 x^k \/ k! <= exp(x) x^33 \/ 33!$ for $x>=0$.

The lower endpoint rounds down
$ frac(H_*, Z_*+eta) - frac((F_*+eta)(G_*+eta),Z_*^2), $
and the upper one rounds up $(H_*+eta)/Z_* - frac(F_* G_*, (Z_*+eta)^2)$. The scripts `tests/pentagon.py` and `tests/harmonic.py` respectively use the beta identity and the three-term recurrence. Each of the four integrals agrees exactly as a fraction before the error allowance.

#sect[Additional tests]
`tests/exact.py` compares 294 products of powers to direct integration by Gaussian pairings. It also checks 300 pairs of ultra log-concave inputs, 31,752 matrix minors, the reversed ratio of Section 5 and the shifted expansions of complete five-vertex networks. These are regression tests. The universal statements above do not depend on sampling.
#pagebreak()
#title[13   Scope and prior work]
#sect[What the formal checks cover]
The combined file `submission/Solution.lean` was checked locally with Lean and Mathlib 4.24.0. All seven axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The source is assembled from three modules.

#table(columns:(24%,76%),align:(left,left),
table.header(head[Module],head[Statement proved in Lean]),
[Variance],[The second-moment estimate of Section 5 and the local series inequality, given the logarithmic slopes, density and integral identities.],
[Jacobi],[The matrix theorem of Section 6 for arbitrary finite dimensions and convergent series, including the fixed-total-degree inequality.],
[Network],[The countable-label path rule and covariance from Section 8 with order-two kernels and the stated positivity and summability assumptions.])

The sphere integral identities, coefficient calculus in Section 3, graph structure, infinite Jacobi limit, strictness, attachments and mixing argument are proved in writing. No end-to-end formal verification of the Gibbs inequality is claimed.

#sect[Relation to the literature]
Tomar [1] proves the linear inequality on graphs with no wheel $W_4$ minor in dimension three, including a two-terminal attachment extension. That graph class contains graphs with a $K_4$ minor. In dimension four, [1] treats theta graphs and certain outerplanar strips and identifies a zero-preservation conjecture that would give the series-parallel application. The proof here bypasses the question about zeros. It works in odd dimensions as well, with no length restriction on any branch. Section 10 gives a dimension-independent extension, for $n>=3$, of the two-terminal positivity in [1, Proposition 5.4]. Compare also the density monotonicity of Cohen-Alloro and Peled [10].

Pirinen [7] orders arbitrary bond powers across a two-edge cut. Titov [6] uses zonal tests and disjoint groups on a cactus. We use that insertion idea with nontrivial unmarked parallel branches. Soga [8] treats other observables on trees with two-terminal replacements. Hernandez [9] handles pairs on theta graphs with short side branches. The results here leave unrestricted graphs, arbitrarily arranged marks and general overlaps of raw powers open.

#cap[The calculations were developed with OpenAI Codex (GPT-6), which performed the autonomous derivation, implementation, checks and drafting under the contributor’s direction.]
#pagebreak()
#title[References and related submissions]
#let ref(k,body) = grid(columns:(28pt,1fr), [#label[\[#k\]]], [#body])
#set text(size:12.6pt)
#set par(leading:5.2pt,spacing:9pt,justify:false)

#ref(1)[Tejasvi Singh Tomar. #link("https://hexagonmath.org/pdf/2611.01234v1")[Positive correlation of bond energies in the $O(3)$ and $O(4)$ models]. Hexagon 2611.01234. The linked PDF identifies itself as v3. See Sections 2, 4 and 5, in particular Conjecture 4.11 and Proposition 5.4.]

#ref(2)[Rémi de Joannis de Verclos and Jean-Sébastien Sereni. #link("https://arxiv.org/abs/1703.02250")[Equitable colorings of $K_4$-minor-free graphs]. Lemma 2.2.]

#ref(3)[Gordon F. Royle and Alan D. Sokal. #link("https://arxiv.org/abs/1307.1721")[Linear bound in terms of maxmaxflow for the chromatic roots of series-parallel graphs]. Theorem 3.3 and Corollary 3.4.]

#ref(4)[Adrien Saumard and Jon A. Wellner. #link("https://arxiv.org/abs/1404.5886")[Log-concavity and strong log-concavity, a review]. Theorem 4.1(b) on ordinary convolution of ultra log-concave laws.]

#ref(5)[Sergey Fomin. #link("https://arxiv.org/abs/math/0004083")[Loop-erased walks and total positivity]. Theorem 6.1 and Example 6.3, for context on the unweighted antidiagonal sum.]

#ref(6)[Denis Titov. #link(pc+"371")[Positive bond correlations on cycles of classical $O(n)$ rotors]. Physics Commons 371. #link("https://github.com/DTitovAI/physics-commons-research/blob/90a0010d0c910c260746b3001bfe190247a4e850/pc-621-cycles/proof.md")[Proof and zonal insertion argument].]

#ref(7)[Erno Pirinen. #link(pc+"259")[Covariances of bond powers across a two-edge cut in the ferromagnetic $O(n)$ model]. Physics Commons 259. #link("https://github.com/eprnn/rotor-bond-covariance/blob/1c2ef6e872c31f3769dc8e6da7e056b8db073afb/proof/paper.md")[Power ordering and harmonic coefficients].]

#ref(8)[Yohtaro Soga. #link(pc+"143")[Quantitative Griffiths bounds and exact path moments in classical rotor networks]. Physics Commons 143.]

#ref(9)[Danilo Hernandez. #link(pc+"530")[Bond-energy Griffiths inequality on theta graphs with short side branches]. Physics Commons 530, Problem 64.]

#ref(10)[Omri Cohen-Alloro and Ron Peled. #link("https://arxiv.org/abs/1711.00259")[Rarity of extremal edges in random surfaces and other theoretical applications of cluster algorithms]. Theorem 1.3.]

#sect[The underlying question]
#link("https://openrsi.foundation/openrsi-physics/#commons/p/PC-621")[Physics Commons PC-621] asks about arbitrary invariant monomials. See also Ira Herbst, #link("https://arxiv.org/abs/2209.11850")[Griffiths inequalities for non-interacting rotors], Theorem 2.1, and Abdelmalek Abdesselam, #link("https://arxiv.org/abs/2207.07603")[Non-Abelian correlation inequalities and stable determinantal polynomials], Section 1. The coefficientwise conjecture in the latter paper concerns a stronger problem.
