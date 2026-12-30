#set document(title: "Elliptic curves in the cohomology of GL₂ over a number field", author: "Dawn")
#set page(paper: "a4", margin: (x: 23mm, y: 22mm),
 header: context if counter(page).get().first()>1 [
 #set text(size: 8.5pt, fill: rgb("455566"))
 #smallcaps[Elliptic curves and adelic cohomology] #h(1fr) JSP-001038
 #v(-4pt)
 #line(length: 100%, stroke: 0.4pt + rgb("a9b4bb"))],
 footer: context [#set text(size: 8.5pt, fill: rgb("455566")); 30 December 2026 #h(1fr) #counter(page).display("1 / 1", both: true)])
#set text(font: "Libertinus Serif", size: 11.55pt, lang: "en")
#set par(justify: true, leading: 0.61em, spacing: 0.78em)
#set heading(numbering: "1.")
#show heading.where(level:1): set text(size: 15pt, fill: rgb("18354d"))
#show raw: set text(size: 8.6pt)
#show link: set text(fill: rgb("155477"))
#let GL = math.op("GL")
#let SL = math.op("SL")
#let End = math.op("End")
#let Hom = math.op("Hom")
#let rec = math.op("rec")
#let WD = math.op("WD")
#let gln = "https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/"
#let src(a,b,body) = link(gln+"Challenge.lean#L"+str(a)+"-L"+str(b),body)
#let main(a,body) = link(gln+"Results/Main.lean#L"+str(a),body)
#let AA = $bb(A)$
#let ell = $ℓ$
#let qbar = $overline(QQ_ell)$

#align(center)[
 #text(size: 20pt, weight: "bold", fill: rgb("18354d"))[Elliptic curves in the cohomology of $GL_2$ \ over a number field]
 #v(4pt)
 Dawn #h(8pt) $dot$ #h(8pt) JSP-001038
]
#v(4pt)
*Abstract.* Specializing the reciprocity and local comparison arguments of `constantterm/gln` to the Tate system of an elliptic curve, we deduce Thorne’s Conjecture 2.6. We identify the local correspondence by a rank-two converse argument and use the ordinary Grothendieck parameter itself at ramified places. A calculation at infinity gives an embedding already in degree $r_1+r_2$, with $2^(r_1)$ independent copies. No restriction on the signature of the field is needed.

= The representation and its target

Let $K$ be a number field with $r_1$ real and $r_2$ complex places. Set $G=GL_2$, $G_f=G(AA_(K,f))$, $G_infinity=G(K ⊗_QQ RR)$ and
$ U_infinity=RR_(>0)^"diag" dot (product_(v " real") "SO"(2) times product_(v " complex") "U"(2)). $
The same positive scalar acts in every factor. For each compact open subgroup $U$ of $G_f$ write
$ Y_U=G(K) backslash G(AA_K) slash (U U_infinity), quad
 A^i = op("colim",limits:#true)_U H^i_("sing") (Y_U,QQ). $
The limit uses pullback under refinement. If $L subset.eq g U g^(-1)$, the map $Y_L arrow.r Y_U$ sending $[z]$ to $[z g]$ induces the action of $g$ on classes by pullback. Applying the pullback for $h$ and then that for $g$ gives the pullback for $g h$.

Let $E slash K$ be an elliptic curve. For each finite $v$, choose $ell$ away from the residue characteristic and a field isomorphism $iota: qbar arrow.r CC$. Let $(r_v,N_v)$ be the complex Frobenius-semisimplified Weil–Deligne parameter of $H^1_("ét") (E_(overline(K)),QQ_ell)$ via $iota$. Geometric Frobenius has norm $q_v^(-1)$, with $q_v$ the residue cardinality. In Thorne’s normalization put
$ pi(E) = ⨂'_(v " finite") rec_(K_v)^(-1) (r_v abs(dot)_v^(1/2), N_v). $

*Theorem.* If $End_K (E)=ZZ$ and $b=r_1+r_2$, there is a $G_f$-equivariant injection
$ pi(E)^(⊕ 2^(r_1)) ↪ A^b ⊗_QQ CC. $
Taking a single copy and including degree $b$ in total cohomology proves Conjecture 2.6 of #link("https://www.dpmms.cam.ac.uk/~jat58/EMS.pdf#page=7")[Thorne]. The proof uses $K$-endomorphisms throughout, so it includes geometric CM when the extra endomorphisms are not defined over $K$.

*Proof strategy.* Rational good-place polynomials pin down a single cusp object for all auxiliary primes. We use absolute irreducibility to choose a single cuspidal realization, then compare each of its finite factors with the one in the displayed tensor product. At infinity, the real discrete series has two relevant rotation types, whereas the complex principal series contains one copy of the tangent representation. Finally, an actual cusp form defines compatible differential forms on the quotients. This last step produces a subrepresentation of ordinary cohomology and retains the full action at the bad primes.

#pagebreak()
= From the curve to an arithmetic system

We expand the argument for curves using the proof modules in \[G\]. This avoids the general passage through all degrees of étale cohomology. Blue links to Lean declarations distinguish definitions from the proofs used to construct the objects. The dependency boundary is recorded in Section 13.

*Coordinates.* With the given origin, $E$ is a proper geometrically integral group scheme of dimension one. For a prime $ell$, a basis of its covariant Tate module gives the map required by #src(19170,19177)[`Tate`] and #src(24488,24489)[`IsTate`],
$ p: QQ_ell^2 arrow.r E[ell^infinity](overline(K)), quad ker p=ZZ_ell^2, $
by identifying the quotient with the direct limit of the torsion groups. Conversely, for any such coordinates send $x mod ell^m$ to $p(ell^(-m)x)$. The kernel clause gives injectivity. A point killed by $ell^m$ is $p(z)$ by the range clause, and then $ell^m z$ belongs to the lattice. This proves surjectivity. Precomposition by $op("Spec")(sigma)$ is coordinatewise Galois conjugation. Equivariance makes the lattice stable, and reduction corresponds to multiplication by $ell$ on torsion. The inverse limit is therefore $T_ell E$ with its actual action. Its scalar-extended dual is
$ V_ell = H^1_("ét") (E_(overline(K)),QQ_ell) ⊗_(QQ_ell) qbar. $
Here we use the canonical Kummer identification $H^1_("ét")(E_(overline(K)),ZZ_ell)=Hom(T_ell E,ZZ_ell)$. In particular if arithmetic Frobenius acts on the covariant lattice by $F$, geometric Frobenius acts on the dual by $F^t$. No further cyclotomic twist enters.

*Irreducibility.* Write $T=T_ell E ⊗_(ZZ_ell) QQ_ell$ and $Gamma=op("Gal")(overline(K) slash K)$. Faltings’ theorem \[F\] gives semisimplicity and
$ End_Gamma (T)=End_K (E) ⊗_ZZ QQ_ell = QQ_ell. $
The image algebra of $QQ_ell[Gamma]$ in $End(T)$ is finite-dimensional and acts faithfully and semisimply. Its radical annihilates a faithful module and therefore vanishes. By the double-centralizer theorem it is the commutant of the scalars, hence the full matrix algebra. This remains true after extending scalars. Taking inverses permutes the group elements and transpose preserves the full span. Thus $V_ell$ is irreducible. Continuity in the chosen Tate basis, equality of characteristic polynomials with itself and semisimplicity give precisely #src(9635,9638)[the source’s self-semisimplification condition].

*Common polynomials.* At every good $v$ put $P_v (T)=T^2-a_v (E)T+q_v$, where $a_v (E)=q_v+1-#sym.hash E(bb(F)_(q_v))$ uses the reduction. Set $P_v=T^2$ at the finitely many remaining places. Good reduction away from $ell$ gives trivial inertia. For any prime above $v$ and lift $g$ acting on residues by the $q_v$-power map, #src(24415,24417)[`Projector.HasPolynomial`] tests $V_ell (g^(-1))$. The transpose computation above, the trace formula and the Weil pairing give precisely $P_v$. The choices of prime and lift give conjugate matrices or differ by inertia. The roots have absolute value $sqrt(q_v)$ under every complex embedding. Thus with coefficient field $QQ$ these are #link(gln+"Results/Clauses/AbelianVarieties/Modularity/Steps.lean#L17-L24")[`IsWeil`] data, and every $V_ell$ is a member of that system. Each $ell$ may have its own finite exceptional set.

Choose an embedding of $K$ into the fixed algebraic closure of $QQ$, call its image $k$, and choose an extension of $k ≃ K$ to the respective algebraic closures. This is the field model used below. Transport preserves inertia, residue sizes, Frobenius cosets and characteristic polynomials. Explicitly, pull each prime of the new closure back along the closure isomorphism. The residue congruence pulls back with it and the induced Galois isomorphism commutes with inversion, as in #link(gln+"Results/Clauses/AbelianVarieties/Modularity/WeilPolynomialFamily.lean#L34-L39")[the change of closure]. Inverse transpose commutes with precomposition. Thus the member just constructed is also a member on the model, with no change of coefficient polynomial.

#pagebreak()
= Construction of one cuspidal object

*Geometricity in the source.* Enlarge the finite exceptional set of a member to include all places over $ell$. Off it, the coefficients are integral, the characteristic polynomial is prescribed and all roots have weight one. The input to the #link(gln+"Results/Clauses/AbelianVarieties/Modularity/WeilPolynomialFamily.lean#L47-L54")[arithmeticity argument] is exactly these three conditions, continuity and semisimplicity. It invokes the geometricity theorem for arithmetic systems to obtain the de Rham clause in the source’s own convention. Continuity, irreducibility and finite ramification were proved in Section 2. In particular the #src(4362,4368)[irreducible geometric] hypothesis holds. We use the source’s de Rham result here to avoid assuming an equivalence between two constructions of period rings.

*The rank-two construction.* We spell out the relevant direction of #link(gln+"Reciprocity/AllWeights/GaloisRepresentations/AutomorphicToGalois/Main.lean#L27-L44")[`exists_form`]. Use the transfer and induction laws supplied in #link(gln+"GaussianModel/RankTwo/CombinedTheorems.lean#L24-L26")[the reciprocity assembly]. The arithmetic twist lemma chooses an integer $m>=0$ such that the trace of $V_ell ⊗ chi_ell^(-m)$ is arithmetic of weight $w$, with a finite bad set. Here $chi_ell$ is the cyclotomic character. A scalar twist leaves the invariant subspaces unchanged. At a good place its geometric Frobenius roots are $q_v^m$ times the roots of $P_v$, so $w=1+2m$ by comparing absolute values.

Normalize these roots by $q_v^(-w/2)$. They give two unit-modulus parameters. In #link(gln+"Reciprocity/AllWeights/AutomorphicForms/Descent/GaloisCuspFormOfTrace.lean#L31-L54")[the descent argument] the trace supplies a system outside a finite set. Extend over that set by unit-modulus entries. The power sums after base change of residue degree $d$ use the $d$-th powers of those entries at unramified places. The trace formula for induction supplies the induced systems, both for the original data and for the changes of field required by the descent laws. At a base change enlarge the exceptional set by the primes dividing the discriminant. The triangle inequality bounds the normalized trace by two. Irreducibility supplies the inner-product condition in the descent law via the irreducible-trace theorem of \[G\]. The cuspidal descent theorem applied to these data and the irreducible trace supplies a cusp form with this system almost everywhere. The #link(gln+"Reciprocity/AllWeights/AutomorphicForms/Descent/Main.lean#L13-L18")[passage to a unitary cusp module] preserves these spherical eigenvalues. Its rank is two by the cardinality at a single common good place. Denote it by $P^0$.

Undoing the normalizations gives the arithmetic cusp object
$ P=P^0 ⊗ abs(det)^(m-w/2)=P^0 ⊗ abs(det)^(-1/2). $
Its unramified parameters are exactly the roots of $P_v$. First do this at $ell=2$. For every other pair $(ell,iota)$ the resulting object agrees with this $P$ by strong multiplicity one, since the rational polynomials agree outside the union of two finite sets. This is the singleton case of the #link(gln+"Results/Clauses/Motives/Projectors/PureFrobeniusSystem.lean#L114-L144")[common-family construction]. Indeed both objects match $V_2$ with a fixed $iota_2$ almost everywhere. Thus #src(4393,4393)[`form_unique`] gives equality in the model’s cusp type. The ramified parameters still require local compatibility.

#pagebreak()
= Untwisting and transport to the original field

*Exact matching.* Write $B$ for the singleton isobaric datum consisting of $P$. In #link(gln+"Results/Clauses/AutomorphicForms/IsobaricReciprocity/Assembly.lean#L84-L117")[the general construction] a semisimple representation is decomposed and its irreducible summands are matched one by one. Here the decomposition has exactly one nonzero summand, by Section 2. Its dimension already accounts for both Satake roots. For each $ell$ the object constructed in Section 3 matches that summand. Equality of almost all spherical parameters identifies this object with $P$.

The exact transfer theorem for the attached twist has an away-from-$ell$ clause for the entire Weil–Deligne parameter and a clause for exponents at infinity. It is a deep input. The #link(gln+"Reciprocity/AllWeights/PadicHodgeTheory/LocalGlobalCompatibility/Main.lean#L19-L54")[untwisting argument] compares the shifts on the two sides. The exponent for passage from $P^0$ to $P$ is $m-w/2$. The unitary normalization contributes $w/2$ and undoing the Galois twist contributes $-m$. Their sum is zero. Scalar twists commute with inertia and leave the nilpotent operator unchanged. Thus for every $v$ away from $ell$ the parameter class of the transported Galois pair equals the finite parameter of $P$. The resulting #src(8477,8486)[`IsExact`] has weight $w-2m=1$. One can also read this weight from temperedness: the determinant of the two normalized good parameters has modulus $q_v^(1-(w-2m))=1$.

*The archimedean multiset.* Fix $ell=2$. For a lift $e$ to $qbar$ of an embedding $tau$ via $iota$, let $H_e$ denote the two integral weights in the exact comparison. The #link(gln+"Results/Clauses/AbelianVarieties/Modularity/WeilPolynomialFamily.lean#L57-L76")[nonnegativity argument for integral Weil systems] gives $a>=0$ for $a in H_e$. More explicitly, the integral polynomials with absolute value $q_v^(1/2)$ give arithmeticity of weight one. Induce this system to the rational base and apply completeness and the total-weights theorem of \[G\]. They supply a near-identity Tate basis with natural-number weights at the transported embedding. Pull the basis relation back by the closure identification. Uniqueness in `IsExact.weights` then identifies $H_e$ with these integers. The exponent pair at $tau$ attached to $a$ is $(1-2a,-1/2)$ in angular and radial coordinates. Repeat the comparison with $overline(iota)$ and the same $e$. The Galois weights are unchanged and the same $P$ is obtained by Section 3. At $overline(tau)$ the angular exponents change sign. At a real place this is the action of $j$ in the real Weil group. Hence $H_e$ is invariant under $a mapsto 1-a$. Both entries are integral and lie between zero and one, and reflection interchanges zero and one. Consequently $H_e=brace.l 0,1 brace.r$.

*Transport.* Along $k ≃ K$, take the family $Psi$ of $B$ as in #link(gln+"Results/Clauses/NumberFields/HasseWeilTransport/Assembly.lean#L121-L122")[the field comparison]. Its finite parameters are identified by the local frames and its infinite characters by the embedding correspondence. The model comparison for a singleton identifies it with a cuspidal module $Pi$ of rank two with #src(8810,8813)[`Rep.Rec`] for $Psi$. Indeed irreducibility is unchanged by the isomorphism of Galois groups, $B$ has cardinality one and rank two, and #src(23593,23595)[`Forms.exist` and `Forms.unique`] supply first the family and then the module. This is the step used in #link(gln+"Results/Clauses/AbelianVarieties/AbstractNumberField/FromModel.lean#L129-L162")[transport of the abelian-variety argument]. We next check the conventions of these identifications.

#pagebreak()
= Local reciprocity and constants

The model in Section 4 uses a single system $(a,epsilon,R)$ of Artin maps, local constants and correspondences. In the construction of the #link(gln+"Results/Clauses/NumberFields/ReciprocityModels/Hypotheses.lean#L12-L15")[model comparison] the weight-zero unitary Galois input supplies supercuspidal correspondence, from which #link(gln+"Functoriality/Statements/Assembly/LocalLanglands/Main.lean#L5-L5")[`llc_of_GA1`] assembles #src(8289,8292)[`LLC`]. We use existence for the whole system and uniqueness for the Artin maps and constants. We check that the resulting rank-two correspondence is the one in the theorem.

In Sections 5–6 only, write $k=K_v$ with residue size $q$. In #src(8032,8039)[the local model], degree-one lifts act by the $q$-power map on all prime-to-residue-characteristic roots of unity. They form the full arithmetic Frobenius coset. Their quotients give inertia, so the group they generate, with its degree coordinate discrete, is $W_k$. Write $nu(w)=q^(op("deg") w)$. Thus $nu(Phi)=q^(-1)$ for a geometric lift $Phi$.

*Class field theory.* The usual reciprocity map, oriented so that a geometric lift maps to a uniformizer modulo units, satisfies #src(8124,8126)[`IsArt`] by the norm-subgroup theorem. Take these maps simultaneously for all modeled local fields. Uniqueness identifies the system with $a$. The determinant clause fixes $R$ in rank one.

*Local constants.* To use #src(8232,8241)[`IsEps`], assign to a trace the ordinary Weil constant with respect to the given nontrivial character and self-dual measure. This is well defined. The open kernel gives finite inertia image. Some positive power of Frobenius centralizes this finite image and acts semisimply. On each eigenspace a scalar unramified twist makes the power act trivially, reducing semisimplicity to that of a finite group. The original Weil representation is therefore semisimple and determined by its trace.

Multiplicativity gives the sum clause. In the induction clause the indicated maps from the smaller Weil group induce a surjection from the induced representation by the spanning condition. The dimension condition makes this an isomorphism. The cross-product identity now follows by applying Deligne’s induction formula to the difference of the equal-dimensional representations. This concerns the underlying Weil representation. The monodromy correction belongs to the later definition of `WD.eps`.

*Rank-one generation.* In rank one the source’s two integrals reduce to the Tate integrals of a test function and its Fourier transform. For an unramified character use the indicator of the integers. For a ramified character use its inverse on the units, extended by zero. Dividing by the Haar volume of the units gives exactly the local $L$-factor in each case. Fourier inversion gives the dual generator. For any test function only finitely many shells contribute, except for the constant tail near zero. The tail gives a geometric series or vanishes by character orthogonality. Hence the quotients by the corresponding $L$-factors are Laurent polynomials, as #src(8217,8230)[`HasLocalFactors`] requires. Tate’s functional equation \[D\] supplies the relation between them. Extend the assignment arbitrarily outside the tested domain. Uniqueness in `LLC` now identifies $epsilon$ on all the required traces, including unramified twists.

#pagebreak()
= Rank two and the local monodromy operator

*Principal series and special representations.* The induction in #src(8164,8179)[`Ind`] contains the half modulus of the upper parabolic. For two characters in decreasing order of real exponent, `lang` gives their direct sum for the Langlands quotient. The other constituent at reducibility is a twist of Steinberg. For it `seg` with segment length two uses the quotient of the induction in increasing order. Its parameter is generated by a line of character $chi nu^(-1/2)$ and its image under $N$, of character $chi nu^(1/2)$. The spanning condition forces $N != 0$. The ascending induction has this special quotient because the descending induction has the character quotient, and dualizing interchanges submodule and quotient. These are the usual two cases of \[L\], with characters viewed on $W_k$ by reciprocity.

*Supercuspidals.* For supercuspidal $sigma$, `sc` gives an irreducible Weil representation $R(sigma)$, so $N=0$. Let $sigma'$ be its inverse image by the classical correspondence. It is supercuspidal with the same central character. For every smooth character $chi$ of $k^times$, #src(8244,8257)[`pair`] gives the Rankin–Selberg factors of $sigma times chi$ from $R(sigma) ⊗ R(chi)$. These agree with those of $sigma' times chi$ by \[L\].

More explicitly, in ranks $(2,1)$ the source’s lower-rank integral has no auxiliary matrix integration. Up to the common Haar scalar it is
$ integral_(k^times) W(op("diag")(y,1)) chi(y) abs(y)^(s-1/2) d^times y. $
Its partner uses the long Weyl inverse transpose. Inertia invariants of a character twist of the irreducible two-dimensional Weil representation vanish. They are Weil-stable and an irreducible unramified representation would be one-dimensional. The same holds for the dual, so both inverse $L$-factors are one. For the fixed nontrivial additive character the two Laurent quotients are determined by their values on a right half-plane. The Whittaker functionals are unique up to scalar, so the same pair of tests may be used in both equations. Use a Whittaker test with nonzero integral, available from the generating condition. Cancel the nonzero integral as a Laurent function. The sign $chi(-1)$ in \[J\], equation (2.2), occurs on both sides of the comparison. Thus all character-twisted gamma factors agree. The local converse theorem \[J\] gives $sigma ≃ sigma'$.

*The local Galois pair.* Fix $v$ and $ell$ away from it. The image of an embedding $j:overline(K) arrow.r overline(K_v)$ over $K$ consists of all elements algebraic over $K$, since that image is algebraically closed. Each local Galois element $s$ induces the unique $j^(-1)s j$ on $overline(K)$. Write $rho$ for the resulting restriction of $V_ell$. Choose a geometric Frobenius lift $Phi$ and a tame coordinate $t_ell$ on inertia $I_v$. Grothendieck’s theorem \[M\] gives $rho(s)=exp(t_ell (s)N)$ on an open subgroup of inertia. For any $w$ choose $s$ in that subgroup and its conjugate back by $w$, with $t_ell (s)!=0$. Using $t_ell (w s w^(-1))=nu(w)t_ell (s)$ and taking unipotent logarithms gives
$ rho(w)N rho(w)^(-1)=nu(w) N. $
Put $c(Phi^a s)=t_ell (s)$. Then $c(w w')=nu(w')^(-1)c(w)+c(w')$, so $r(w)=rho(w)exp(-c(w)N)$ is multiplicative and kills an open subgroup of inertia. Extend $t_ell$ by zero off inertia for the function required by #src(31935,31937)[`IsGrothendieck`]. The tame coordinate is continuous, additive and nonzero on inertia. The required formula is
$ rho(Phi^a s)=r(Phi^a s) exp(t_ell (s)N) quad (a in ZZ, s in I_v), $
Thus this particular pair satisfies #src(31969,31973)[`IsWeilDeligneAt`], including at bad reduction.

#pagebreak()
= Comparison at every finite place

*The change of model.* Fix the pair just constructed. Take a frame at $v$ extending the field isomorphism to completions and their algebraic closures. It identifies inertia, degree and the residue cardinality. Choose the global chart compatible with the restriction by first fixing the local embedding and then restricting the resulting map to elements algebraic over the number field. Changing a previous choice conjugates the Galois representation and leaves its parameter class unchanged.

In the #link(gln+"Results/AllFields/WeilDeligne/LocalGlobalCompatibility.lean#L64-L89")[frame construction] the pair transported to the model, say $U$, has the same operator $N$ in the transported basis. For corresponding Weil elements $w,w'$ its matrices satisfy $U.r(w')=r(w)$. This is precisely the transport called `up` there. The compatibility of the local restriction with the chart (`tie`) gives #src(9545,9547)[`IsWeilDeligne`]. Since $v$ is away from $ell$, only its attached branch is possible. Thus the universally quantified away clause of #src(8479,8481)[`IsExact`] applies to $U$ itself. It identifies the parameter class of $iota U$ with that of $P$ at the corresponding place.

*From classes to an intertwiner.* Only Frobenius semisimplification is required. Here are the steps in #link(gln+"Results/AllFields/WeilDeligne/LocalGlobalCompatibility.lean#L30-L49")[`semisimplifies`]. Let $U'$ be the Frobenius semisimplification of $iota U$. The unipotent part of Frobenius centralizes the finite inertia image and commutes with $N$: a power of Frobenius centralizes inertia, and $N$ is an eigenvector for conjugation by Frobenius. Removing that unipotent part leaves $N$ unchanged. The removed unipotent commutes with the Weil action and preserves each primitive subquotient. On a filtration by kernels of powers of its difference from the identity it acts trivially on the graded pieces. Hence removing it preserves every primitive trace. Equality with the parameter of $P$ and the model dictionary for $Psi_v$ therefore give the same class for two Frobenius-semisimple pairs. Here the finite parameter of a singleton is just that of its unique term.

*Rank-two injectivity.* The #src(1225,1232)[class] records the characters on $K_j slash K_(j+1)$ for $K_j=ker N ∩ op("im") N^j$. The index $j$ is marked, so we can undo the shift by $j/2$. The #src(1181,1182)[decomposition] exists since each irreducible Weil constituent becomes bounded after a real norm twist, by the scalar action of a power of Frobenius. Removing the commuting unipotent part preserves the traces. For $N=0$ we recover the full character at $j=0$. Otherwise $K_0=K_1$ is a line of character $lambda$ and $K_2=0$. The semisimple module splits as $lambda ⊕ lambda nu^(-1)$ and $N$ maps the second line isomorphically to the first. Rescaling identifies both operators. Pulling the matrix back through the frame gives
$ Psi_v (w) X=X r_v (w), quad N_(Psi_v) X=X N_v, quad X in GL_2 (CC). $
Both equations use the same $X$. This is why matching only traces would not suffice. The separate Frobenius semisimplicity result used in #link(gln+"Results/AllFields/WeilDeligne/LocalGlobalCompatibility.lean#L94-L100")[the stronger source proof] is unnecessary here. Global semisimplicity by itself would not imply that local statement.

*The finite factors.* Since the cuspidal module $Pi$ is an actual space of functions, #src(8654,8655)[`Loc`] gives a nonzero map from each irreducible local witness into it. Denote these witnesses by $M_v$. By #src(8810,8813)[`RecFin`] and Sections 5–6,
$ rec_(K_v)(M_v) ≃ (r_v,N_v). $
The argument works with any auxiliary $ell$ away from $v$ because the same $P$ was fixed in Section 3. We may use $ell=2$ or $3$ at every place. Every such parameter gives the same class by comparison with $Psi_v$.

#pagebreak()
= Automorphic functions and normalization

*The global module.* We first spell out why the module obtained in Section 4 is an ordinary cuspidal automorphic representation. In #src(8609,8659)[`Rep.Cuspidal`] the lower space of the irreducible subquotient is zero. Its upper space consists of actual left $G(K)$-invariant functions, smooth at infinity, finite under the full maximal compact at infinity, with open finite stabilizers and zero constant term. In rank two there is just one standard proper parabolic. The integral in the source is over a fundamental domain for $K$ in $AA_K$, hence is the usual vanishing condition.

*Arithmetic components.* Fix a compact open subgroup $U$ of $G_f$ fixing $phi$ and argument $h$. The function $x mapsto phi(x,h)$ is invariant under $G(K) ∩ h U h^(-1)$. The finite projection of an adelic Siegel set is relatively compact and meets only finitely many right $U$-cosets. The fixed-argument polynomial bounds therefore give a common bound there. The bounded factors are compact and the entries of the split factor and its inverse grow at most exponentially in the norm of its logarithm \[S\]. This applies to derivatives by stability. For the upper unipotent group $N$, additive approximation gives
$ N(AA_(K,f))=N(K)(N(AA_(K,f)) ∩ h U h^(-1)). $
Integrating first over the compact finite subgroup gives the component constant term times a positive volume. Rational conjugation handles all cusps.

The #src(4003,4011)[Capelli operator] is $(E_11+u+1/2)(E_22+u-1/2)-E_21 E_12$. Its coefficients on highest weight vectors give the elementary symmetric functions of shifted weights. By Harish-Chandra these generate the center, separately for the two embeddings at a complex place. Thus `centreFinite` suffices.

*Central action.* The simple module is countable-dimensional. One vector generates it, its compact orbit spans a finite space, its finite translates are countable by smoothness and second countability, and the enveloping algebra has a countable basis. Every commuting operator $D$ is scalar. Otherwise all $D-lambda$ are invertible and $(D-lambda)^(-1)x$ for fixed $x!=0$ are linearly independent as $lambda$ varies in $CC$, by clearing denominators and factoring the resulting nonzero polynomial. Apply this to compact and finite central translations and to split central derivatives. The equation $f'(t)=lambda f(t)$ for $f(t)=phi(g exp(t Z))$ integrates the latter action. This gives a continuous character trivial on $K^times$.

Set $L_v=M_v ⊗ abs(det)_v^(1/2)$ at finite places.
Put $pi=Pi ⊗ abs(det)^(1/2)$ with the adelic norm. The product formula preserves left invariance, and the unipotent radical has determinant one, so cuspidality is preserved. By twist compatibility of the local correspondence at each finite place,
$ rec_(K_v)(L_v) ≃ (r_v abs(dot)_v^(1/2),N_v). $
Indeed `tw` intertwines the two monodromy operators without scaling them. At a good place geometric Frobenius on $H^1$ has polynomial $T^2-a_v (E)T+q_v$ by the trace formula and the Weil pairing. The twist multiplies each root by $q_v^(-1/2)$. The resulting Satake parameters satisfy
$ sqrt(q_v)(alpha_v + beta_v)=a_v (E), quad alpha_v beta_v=1. $
The central character of $pi$ restricts to that of $L_v$ via the nonzero local map.
It is unramified and trivial on a uniformizer at every good finite place by determinant compatibility. It is trivial on the full restricted product there by continuity and density of finite-support elements. At the remaining finitely many places, including infinity, its product is trivial on the diagonal $K^times$, dense by weak approximation. Thus the global central character is trivial.
Cuspidal square integrability modulo the center \[A\] now supplies a positive invariant inner product.

#pagebreak()
= The archimedean modules

*Exponents.* For $a in brace.l 0,1 brace.r$ the angular and radial pair $(1-2a,-1/2)$ from Section 4 gives $(z slash abs(z))^(1-2a) abs(z)^(-1)=z^(-a) overline(z)^(-(1-a))$. This is the #link(gln+"Results/AllFields/WeilDeligne/HodgeTateWeights.lean#L66-L81")[weight comparison] and #link(gln+"Results/AllFields/WeilDeligne/HodgeTypes.lean#L21-L35")[character conversion] in rank two. In particular the characters on $CC^times$ before twisting are
$ z^(-p_i) overline(z)^(-q_i), quad brace.l p_1,p_2 brace.r=brace.l 0,1 brace.r, quad p_i+q_i=1. $
This uses the sign in #src(31961,31962)[`IsHodgeBasis`]. In `IsOrderedWeightBasis` the angular indices are $q_i-p_i=plus.minus 1$ and the radial exponent parameter is $-(p_i+q_i)/2=-1/2$. These follow by restriction to the circle and to positive reals. The twist adds $1/2$ to the latter, leaving zero. In particular the resulting infinitesimal character is $brace.l 1/2,-1/2 brace.r$ at each embedding, the character of the trivial coefficient system.

*Local modules.* The quaternionic normalizer in #src(8719,8722)[`W`] is $CC^times union j CC^times$ at a real place. At a complex place the centralizer condition leaves $CC^times$. In #src(8801,8813)[`RecAt`] use the corresponding identification of the completion. The #src(8657,8660)[`Receives`] map is a nonzero intertwiner for the maximal compact and the Lie algebra. Its target is the function module since the lower subspace is zero. Twisting both sides twists the inducing characters since the determinant on a triangular matrix is the product of its diagonal entries.

At a complex place, #src(8734,8765)[the normalized principal series] after twisting has characters $z slash abs(z)$ and its inverse. This unitary induction is irreducible by \[U\], so the nonzero map embeds it as a local module $L_v$ in $pi$. Both complexified Lie algebra factors have the trivial infinitesimal character, since the holomorphic and antiholomorphic exponent pairs are permutations of $(1/2,-1/2)$.

*The real factor.* The ordered real block in #src(8760,8767)[`IsRealParameterOf`] has indices $1,-1$. Its two sign exponents have the same parity. Thus, up to a common determinant sign, the twisted normalized induction has characters $abs(dot)^(1/2)$ and $abs(dot)^(-1/2)$. The sign is harmless on the identity component. The restriction of the ambient principal series to the rotation group in the compact picture has precisely the even modes $e_m (theta)=exp(i m theta)$, once each.

The block condition removes the modes $abs(m)<=1$ after every right translation. Only the constant mode needs checking. For $H=op("diag")(1,-1)$ the derived action is
$ H e_m = (2+m)/2 e_(m+2) + (2-m)/2 e_(m-2). $
Indeed use rotations with first row $(cos theta,sin theta)$. Conjugating $H$ by this rotation and separating the upper triangular and rotation parts gives the operator $2 cos(2 theta)+sin(2 theta) partial_theta$. The factor two includes the half modulus of induction. Hence the span of modes $abs(m)>=2$ is stable under $H$, its rotations, the center and reflections. Equivalently the mean on rotations is invariant under right translation by $SL_2 (RR)$, as follows also by integrating this derivative by parts on arbitrary smooth even functions. The center and a reflection preserve its kernel. This proves the condition for all translates. The nonzero coefficients connect each half of the ladder and a reflection exchanges them. Thus the block is irreducible for the full compact group and Lie algebra, and the twisted map embeds this block $L_v$ in $pi$. Its infinitesimal character is inherited from the inducing exponents $1/2,-1/2$.

#pagebreak()
= Assembly of the restricted tensor product

We give the argument behind the #link(gln+"Results/AllFields/RestrictedTensorProducts/Main.lean#L22-L31")[factorization theorem] and the #link(gln+"Results/AllFields/RestrictedTensorProducts/Factorisation.lean#L122-L140")[local occurrence step] for our module $V$ of twisted functions. At every place Sections 7–9 produced a simple module $L_v$ mapping nontrivially to $V$. At infinity we mean the Lie algebra and full compact group together. Each $L_v$ has scalar endomorphisms by the countability argument of Section 8.

*One place.* The sum of the images of all such maps for a fixed $v$ is stable under the other local actions, which commute with this one. Stability under finite-support elements implies stability under $G_f$ by smoothness. Simplicity makes the sum all of $V$. It is thus a sum of simple modules of one type. Choose a maximal direct sum of them. Each further simple copy is contained in it or has zero intersection with it, so it exhausts $V$. A homomorphism from $L_v$ lands in a finite subsum because $L_v$ is cyclic. Schur’s lemma on each summand proves that evaluation is an isomorphism
$ L_v ⊗ Hom_v (L_v,V) arrow.r V. $
This respects all remaining actions on the second factor. The argument works successively. The multiplicity space embeds, by evaluation on a generator, into $V$ for the remaining actions, hence is isotypic for each remaining place. Finite external products are simple by the density theorem. On a finite independent list in one factor one can prescribe arbitrary images, so a nonzero tensor sum generates a nonzero pure tensor, which generates the product.

*The reference vectors.* Choose a finite set $S$ containing infinity so that some nonzero vector is fixed by $product_(v in.not S) K_v^0$, where $K_v^0=GL_2 (cal(O)_v)$. For $v in.not S$ evaluation gives $L_v^(K_v^0)!=0$. This space is a line. Indeed the spherical Hecke algebra is commutative by transpose and the elementary divisor decomposition. Any nonzero fixed vector generates the fixed space under this algebra, by averaging its translates over the compact group on both sides. The space is therefore simple, and commutativity and the scalar endomorphism argument force dimension one. Choose a generator $e_v$.

Embed $⨂_(v in S) L_v$ in the nonzero tail-fixed space, using the isotypic decomposition. To adjoin $v$, the image lies in $e_v ⊗ Hom_v (L_v,V)$. Replace $e_v$ by a variable vector and evaluate. This extension is unique by cyclicity, preserves the other fixed conditions and is injective by simplicity. Uniqueness gives compatibility in either order. The union is a nonzero submodule, hence all of $V$. Thus
$ V ≃ pi_infinity ⊗ pi_f, quad pi_f=⨂'_(v " finite") L_v ≃ pi(E) $
by Section 8. Match spherical generators under the local isomorphisms. Equivariance extends from finite-support elements to $G_f$ by smoothness.

#pagebreak()
= Relative Lie algebra cohomology

*The relative complex.* First remove the full connected split center at each infinite place. For a place $v$, let $frak(g)=frak(k) ⊕ frak(p)$ be the real Cartan decomposition of the semisimple Lie algebra, with connected maximal compact $C$. The compact central directions act trivially. Write $M$ for the resulting module of compact-finite vectors. It is unitary since the global cusp representation has trivial central character. We use the complex
$ C^j = (⋀^j frak(p)_CC^* ⊗ M)^C. $
For clarity, choose orthonormal bases $X_i$ of $frak(p)$ and $A_a$ of $frak(k)$ for the Killing form and its negative respectively. Write $epsilon_i$ for exterior multiplication by the dual of $X_i$, $iota_i$ for contraction, and $D$ for the derived action. Since $[frak(p),frak(p)] subset.eq frak(k)$ the differential is $d=sum_i epsilon_i D(X_i)$ and its adjoint is $d^*=-sum_i iota_i D(X_i)$. Thus
$ d d^* + d^* d = -sum_i D(X_i)^2 - sum_(i,j) epsilon_i iota_j D([X_i,X_j])
 = -D(Omega). $
Indeed the $A_a$ coefficient of $[X_i,X_j]$ is the Killing pairing of $X_i$ with $[A_a,X_j]$. Its sum against $epsilon_i iota_j$ is the exterior action of $A_a$, equal on invariant tensors to $-D(A_a)$. This yields $Omega=sum X_i^2-sum A_a^2$. The infinitesimal character is that of the trivial representation, so the Casimir acts by zero. Taking inner products shows that every cochain is closed and orthogonal to all boundaries.

*Local multiplicities.* At a real place, for $C="SO"(2)$ the complexified tangent space has weights $2,-2$. Each occurs once in the real factor, while weight zero is absent. Thus the dimensions of $C^0$ and $C^1$ are zero and two.

At a complex place use $C="SU"(2)$. The tangent representation is the three-dimensional adjoint representation. On restriction to $C$ the compact picture is induced from the character of weight $2$ or $-2$ of its diagonal circle. Indeed the diagonal elements are $(u,u^(-1))$ with $abs(u)=1$, and the inducing characters in Section 9 restrict to $u$ and $u^(-1)$ up to order. The adjoint representation has weights $2,0,-2$, each once. Compact Frobenius reciprocity gives one copy of the adjoint representation and no copy of the trivial representation. Hence the first two cochain dimensions are zero and one. The preceding calculation identifies these cochain dimensions with cohomology dimensions.

*The diagonal center.* Put $frak(g)_infinity=op("Lie")(G_infinity)_CC$. The quotient of the separate split central Lie algebras by their diagonal has dimension $b-1$. This abelian summand acts trivially and commutes with every other summand. The relative complex for precisely $U_infinity$ is therefore the tensor product of the local complexes and the exterior algebra on the dual of this quotient, with zero central differential. The finite central intersections in passing to the derived groups act trivially. By Künneth the first nonzero degree is $b$, and
$ W = H^b (frak(g)_infinity,U_infinity;pi_infinity), quad dim_CC W=2^(r_1). $
Using the identity component at real places is essential for the factor two.

#pagebreak()
= Passage to singular cohomology

*Descent of cochains.* At a neat level $U$ use the realization in Section 10. Given an alternating tensor with values in the function module fixed by $U$, evaluate its value on a list of tangent vectors at $g$ to obtain a scalar form on their left translates at $g$. Horizontality and equivariance for $U_infinity$ give precisely descent along the right quotient. Left invariance and level invariance give descent to $Y_U$. Evaluating on all lists and all $g$ recovers the tensor. Differentiation on left-invariant fields gives the derived right action and the bracket terms of the relative differential. This constructs an injective cochain map. The resulting closed forms are cuspidal.

*Injectivity on classes.* We detail the cuspidal injection \[B\] here. Use the invariant metric of Section 11, with a Euclidean metric on the remaining central directions. Connectedness of $U_infinity$ gives a left-invariant orientation. Hodge star acts on exterior tensors and commutes with descent. Section 11 gives $d(star alpha)=0$ in this realization. Conjugating gives $d beta=0$ for $beta=star overline(alpha)$. Both forms decrease rapidly on the ends, by rapid decay of cusp forms \[R\].

Apply this theorem on the restriction of scalars of $SL_2$, of rational rank one, fixing representatives for real determinant signs. The central character is trivial. Right derivatives remain cuspidal. In each component the cusp sections are compact. The translation lattice has compact quotient, the norm-one logarithmic directions are compact modulo units, and there are finitely many sign choices. Reduction theory \[B\] gives finitely many collars $(T,infinity) times Sigma$ with multiplicative root height $t$. Changes from invariant frames to coordinate frames on bounded section charts cost at most powers of $t$, by the diagonal action on the upper unipotent. Derivatives involve right derivatives of cusp forms with polynomially bounded coefficients. Rapid decay therefore persists.

On each end write $beta=d t ∧ beta_1 (t)+beta_0 (t)$ and put
$ B(t)=-integral_t^infinity beta_1 (s) d s. $
Closedness gives $partial_t beta_0=d_"section" beta_1$, hence $d B=beta$. Subtract $d(eta B)$ on each end with $eta$ zero near its start and one far out. The resulting $beta_c$ is closed and compactly supported. By Stokes on truncations, the boundary terms vanish by rapid decay. Therefore
$ integral_(Y_U) alpha ∧ beta_c=integral_(Y_U) alpha ∧ star overline(alpha)=norm(alpha)_2^2. $
If $alpha$ were exact the left side would vanish by compact support. This proves via de Rham comparison
$ W ⊗ pi_f^U ↪ H^b_("cusp") (Y_U,CC) ↪ H^b_("sing") (Y_U,CC). $
Pullback by $[z] mapsto [z g]$ changes only the finite argument. It carries the form for $w ⊗ x$ to that for $w ⊗ pi_f (g)x$ at any neat $L subset.eq g U g^(-1)$, including refinements when $g=1$.

Neat levels are cofinal. At such levels the arithmetic quotients have finite CW type by Borel–Serre, so extension of singular cohomology from $QQ$ to $CC$ is an isomorphism, naturally for these maps. Smoothness gives $union_U pi_f^U=pi_f$. Exactness of filtered colimits and commutation with extension of scalars now yield
$ W ⊗ pi(E) ≃ W ⊗ pi_f ↪ A^b ⊗_QQ CC. $
Choose a basis of $W$. The action is on the second factor, giving exactly the asserted injection. #h(1fr) $square$

#pagebreak()
= Proof dependencies and references

*Related work.* The #link("https://hexagonmath.org/2612.11276v1")[Hexagon note by justin, 2612.11276v1 (29 December 2026)] previously deduced Thorne’s Conjecture 2.6 under the classical interpretation of the same source. We spell out the local comparisons and exhibit $2^(r_1)$ independent copies in degree $r_1+r_2$. We make no priority claim for the deduction.

*Arithmetic input.* \[G\] Anonymous authors, #link(gln+"Results/Main.lean")[`constantterm/gln`, `Results.Main`], revision
#text(size:9pt)[`9924a353b78b2920c20fdf585ae0e302d6206451`].
We have specialized arguments from \[G\] in Sections 2–7, 9 and 10. The links give the original proofs at the relevant steps. Links to `Challenge.lean` identify definitions only.

*Arithmetic dependencies.* Section 3 uses geometricity for arithmetic systems, the #link(gln+"Reciprocity/FontaineMazur/Automorphy/CMFields/Geometric.lean#L15-L25")[arithmetic twist], and the induction and descent laws. The #link(gln+"Reciprocity/AllWeights/Assembly/MainTheorems/ConditionalReciprocity.lean#L9-L17")[reciprocity construction] takes hypotheses. These are supplied in \[G\] through #link(gln+"Reciprocity/AllWeights/Assembly/MainTheorems/BaseHypothesesProof.lean#L5-L7")[the base inputs] and #link(gln+"Reciprocity/AllWeights/AutomorphicForms/Transfers/EveryField.lean#L1-L4")[exact induction and transfers]. The latter is constructed from `ArtinAllFields.EF.heads.2`. The #link(gln+"Reciprocity/AllWeights/Assembly/MainTheorems/Reciprocity.lean#L5-L7")[resulting implication] also takes an infinitesimal-character comparison, supplied by the transfers in Section 3. In particular the #link(gln+"Reciprocity/FontaineMazur/Automorphy/Parameters/Modularity.lean#L5-L7")[modularity input] concerns totally real fields. It does not assert the conclusion of Section 1 for general number fields. Section 4 uses exact transfer and the model dictionary. Section 5 uses existence and the uniqueness clauses of the local theory. These deep results remain inputs. We do not give independent proofs of all the background theory.

*Audit material.* The accompanying offline proof index displays the source lines for each step. The source selection preserves the upstream proofs verbatim with paths and license. The larger local archive contains the transitive project sources. The manifest checks source identity. This article makes no claim of a completed Lean verification. The calculations, comparison with Thorne’s formulation and manuscript were prepared with OpenAI Codex at the author’s direction.

#set text(size: 10pt)
#set par(leading: 0.49em,spacing: 0.53em)
*Classical references.*

\[T\] J. A. Thorne, #link("https://www.dpmms.cam.ac.uk/~jat58/EMS.pdf#page=7")[_Elliptic curves and modularity_], 8th European Congress of Mathematics, EMS Press, 2023, §2, especially Conjecture 2.6.

\[F\] G. Faltings, _Endlichkeitssätze für abelsche Varietäten über Zahlkörpern_, Invent. Math. 73 (1983), 349–366, erratum 75 (1984), 381. See also J. S. Milne, #link("https://www.jmilne.org/math/CourseNotes/AV110.pdf#page=82")[_Abelian Varieties_, §21].

\[D\] J. Tate, _Fourier analysis in number fields and Hecke’s zeta-functions_. P. Deligne, _Les constantes des équations fonctionnelles des fonctions L_, LNM 349 (1973). For the dimension-zero induction law see also #link("https://arxiv.org/pdf/math/0011210#page=38")[\[L\], §3.2].

\[L\] T. Wedhorn, #link("https://arxiv.org/pdf/math/0011210")[_The local Langlands correspondence for GL(n) over p-adic fields_], Theorem 1.2.2 and §§2.2, 3.2, 4.2. We use the correspondence of Harris–Taylor and Henniart, including its compatibility with pair factors and the Langlands classification.

\[J\] H. Jacquet and B. Liu, #link("https://arxiv.org/pdf/1601.03656#page=3")[_On the local converse theorem for p-adic_ $GL_n$], Theorem 1.3 and #link("https://arxiv.org/pdf/1601.03656#page=7")[equation (2.2)], with $n=2$.

\[A\] A. Borel and H. Jacquet, _Automorphic forms and automorphic representations_. D. Flath, _Decomposition of representations into tensor products_. Both in _Automorphic Forms, Representations and L-Functions_, Proc. Sympos. Pure Math. 33, Part 1 (1979), 189–207 and 179–183.

\[M\] Grothendieck’s monodromy theorem and the associated parameter, in the convention of R. Taylor, #link("https://math.berkeley.edu/~fengt/249A_2018.pdf#page=7")[lecture notes, §1.6.1], notes by T. Feng.

\[U\] I. A. Badulescu and D. Renard, #link("https://arxiv.org/pdf/0905.4143")[_Unitary dual of GL(n) at archimedean places and global Jacquet–Langlands correspondence_], §§7.2 and 12, property U(0).

\[B\] A. Borel, _Regularization theorems in Lie algebra cohomology. Applications_, Duke Math. J. 50 (1983), 605–623. For the exact adelic quotient, comparison and cuspidal decomposition see N. Darshan and A. Raghuram, #link("https://arxiv.org/pdf/2407.10859#page=3")[_Cuspidal cohomology for GL(n) over a number field_], §§2.2–2.5, (2.3)–(2.5). A. Borel and J.-P. Serre, _Corners and arithmetic groups_, Comment. Math. Helv. 48 (1973), 436–491.

\[S\] Y. Sakellaridis, #link("https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=193")[notes on automorphic forms], Definition 14.2.1 and Remark 14.2.2.

\[R\] S. D. Miller and W. Schmid, #link("https://arxiv.org/pdf/1106.2149#page=3")[_On the rapid decay of cuspidal automorphic forms_], Theorem A.
