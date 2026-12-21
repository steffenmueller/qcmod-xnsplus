// ---------------------------------------------------------
//       Local heights on X_ns^+(N)
// ---------------------------------------------------------
//
// Let N > 3 and ell != N be primes.  This file computes the three terms in
// the Betts--Dogra formula for Z = f(T_ell) on X_ns^+(N):
//
//   (1) the edge coefficients on the dual graph;
//   (2) the traces on the ordinary components;
//   (3) the traces on the supersingular components.
//
// It then returns the polynomials f of bounded degree for which all three
// terms vanish and f(T_ell) has trace zero on the full H^1.
//
// The file is self-contained.  Typical commands are
//
//   vT := ToricVector(31,11,1);
//   vO := OrdinaryVector(31,11,1);
//   vS := SupersingularVector(31,11,1);
//   vT, vO, vS := LocalHeightVectors(31,11,1);
//   fs, m := AnnihilatingPolynomials(19,13,7);
//   heights := LocalHeights(29,11,2);
//   heights := LocalHeightsPolynomial(17,2,(x+1)*(x^2+x-3));
//
// LocalHeights(N,ell,r) uses the MONIC trace-zero correspondence
//   Z_r = T_ell^r - c_r*Id,
//   c_r = Tr(T_ell^r | H^1)/(2g) = Tr(T_ell^r | H^0(Omega^1))/g.
// The returned vector already has this normalisation: DO NOT divide by 2g.
// This replaces the integral normalisation used before 14 October 2026's
// API revision. For genus zero, return zero (also the batch polynomials).
// LocalHeightsOperatorNormalization() returns "monic_trace_zero" so callers
// can assert the API convention explicitly when loading a pinned source.
// LocalHeightsPolynomial instead uses the supplied polynomial exactly and
// rejects it unless its full H^1 trace is zero.
// Both return a QQ-vector in the intrinsic maximal-ideal-class ordering,
// with the first supersingular value set to zero. For an arithmetic base
// point on component C_k, subtract entry k from EVERY entry, then multiply
// by log_p(N) and the separately established QCMod sign convention.
// The graph-potential sign here is unchanged by the normalisation revision.
// Values are on all geometric supersingular components; no assertion about
// which components contain Q_N-points or global rational points is made.
//
// Edge lengths are normalised by v_N(N)=1.  Hecke operators act on row
// vectors on the right.
//
// Theory: J. S. Balakrishnan, J. S. Mueller and J. Vonk, "Local heights on
// non-split Cartan modular curves": the Betts--Dogra formula as recalled
// there, the edge lengths in the subsection on semistable models of
// X_ns^+(N), and the N=19 example.


ZZ := Integers();
QQ := Rationals();
QQx<x> := PolynomialRing(QQ);


function LocalHeightsOperatorNormalization()
	return "monic_trace_zero";
end function;


procedure CheckInput(N,ell,n)

	assert Type(N) eq RngIntElt and Type(ell) eq RngIntElt;
	assert Type(n) eq RngIntElt;
	assert IsPrime(N) and N gt 3;
	assert IsPrime(ell) and ell ne N;
	assert n ge 0;

end procedure;


// ---------------------------------------------------------
//                    Brandt modules
// ---------------------------------------------------------

// Genus character of a locally principal ideal of the index-N order.
function GenusCharacter(I,N)

	NI := Norm(I);
	Zb := ZBasis(I);
	candidates := Zb;
	for i in [1..4] do
		for j in [i+1..4] do
			Append(~candidates,Zb[i]+Zb[j]);
			Append(~candidates,Zb[i]-Zb[j]);
		end for;
	end for;

	for y in candidates do
		m := ZZ!(Norm(y)/NI);
		if m mod N ne 0 then
			return KroneckerSymbol(m,N);
		end if;
	end for;

	// For odd N, vanishing on this list would force the reduced norm
	// form, and its polar form, to vanish identically modulo N.

	error "GenusCharacter: the ideal is not locally principal at N";

end function;


// Construct the Hecke matrices governing the graph and the supersingular
// components.  The latter is written in a basis grouped by the underlying
// supersingular elliptic curve.  The entries of sizes are the dimensions
// 2g(C_E) of these blocks.
function BrandtData(N,ell)

	CheckInput(N,ell,0);

	// Maximal order and graph action.
	R := QuaternionOrder(N,1);
	B := Algebra(R);
	idealsR := LeftIdealClasses(R);
	Mmax := BrandtModule(R);
	h := Dimension(Mmax);
	assert #idealsR eq h;
	weights := [QQ!GramMatrix(Mmax)[i,i] : i in [1..h]];
	assert &+[QQ | 1/w : w in weights] eq (N-1)/12;
	graphHecke := KroneckerSymbol(ell,N)
		*ChangeRing(HeckeOperator(Mmax,ell),QQ);

	if N mod 4 eq 1 then
		lengths := &cat[
			[4*weights[i]/(N^2-1),4*weights[i]/(N^2-1)]
			: i in [1..h]
		];
	else
		lengths := [2*weights[i]/(N^2-1) : i in [1..h]];
	end if;

	// Index-N order and its decomposition over maximal ideal classes.
	P := PrimeIdeal(R,N);
	O := QuaternionOrder([B!1] cat [B!z : z in Basis(P)]);
	idealsO := LeftIdealClasses(O);
	M := BrandtModule(O);
	d := Dimension(M);
	assert #idealsO eq d;

	blockOf := [];
	for I in idealsO do
		J := lideal< R | [B!z : z in Basis(I)] >;
		matches := [j : j in [1..#idealsR] |
			IsLeftIsomorphic(J,idealsR[j])];
		assert #matches eq 1;
		Append(~blockOf,matches[1]);
	end for;
	blocks := [[i : i in [1..d] | blockOf[i] eq j]
		: j in [1..#idealsR]];

	chi := [GenusCharacter(I,N) : I in idealsO];
	W := ChangeRing(AtkinLehnerOperator(M,N),ZZ);
	ambient := RSpace(ZZ,d);
	basis := [* *];
	sizes := [];

	for indices in blocks do
		dc := #indices;
		degPlus := [chi[indices[i]] eq 1 select 1 else 0
			: i in [1..dc]];
		degMinus := [chi[indices[i]] eq -1 select 1 else 0
			: i in [1..dc]];
		constraints := VerticalJoin(
			Matrix(ZZ,2,dc,degPlus cat degMinus),
			Submatrix(W,indices,indices)-IdentityMatrix(ZZ,dc)
		);
		S := Kernel(Transpose(constraints));

		for b in Basis(S) do
			coordinates := Eltseq(b);
			Append(~basis,&+[ambient |
				coordinates[i]*ambient.(indices[i]) : i in [1..dc]]);
		end for;
		Append(~sizes,Dimension(S));
	end for;

	r := #basis;
	if r eq 0 then
		return graphHecke,lengths,ZeroMatrix(ZZ,0,0),sizes;
	end if;

	MB := Matrix(ZZ,r,d,&cat[Eltseq(b) : b in basis]);
	T := ChangeRing(HeckeOperator(M,ell),ZZ);
	rows := [];
	for b in basis do
		coordinates := Solution(MB,b*T);
		assert coordinates*MB eq b*T;
		Append(~rows,[ZZ!a : a in Eltseq(coordinates)]);
	end for;
	specialHecke := Matrix(ZZ,r,r,&cat rows);

	return graphHecke,lengths,specialHecke,sizes;

end function;


// Modular-symbol data at level N^2.  The first output is T_ell on
// H^0(X_ns^+(N),Omega^1).  The second consists of the nonminimal
// w_{N^2}=+1 factors whose minimal twists have level N, excluding the
// quadratic twists that account for the toric part.  These are precisely
// the twists contributing to the ordinary components.
function ModularData(N,ell)

	M := ModularSymbols(N^2,2,+1);
	S := NewSubspace(CuspidalSubspace(M),N);
	V := Eigenspace(AtkinLehner(S,N^2),1);
	basis := Basis(V);
	if #basis eq 0 then
		fullHecke := ZeroMatrix(QQ,0,0);
	else
		T := HeckeOperator(S,ell);
		fullHecke := Matrix(QQ,#basis,#basis,&cat[
			Coordinates(V,V!(b*T)) : b in basis
		]);
	end if;

	ordinaryHecke := [* *];
	for D in NewformDecomposition(S) do
		W := AtkinLehner(D,N^2);
		sign := Trace(W)/Dimension(D);
		assert sign in {QQ!-1,QQ!1};
		if sign eq 1 then
			isMinimal,Mmin,tau := IsMinimalTwist(D,N);
			if not isMinimal then
				assert Level(Mmin) eq N;
				if Order(tau) ne 2 then
					Append(~ordinaryHecke,
						ChangeRing(HeckeOperator(D,ell),QQ));
				end if;
			end if;
		end if;
	end for;

	return fullHecke,ordinaryHecke;

end function;


// ---------------------------------------------------------
//                Local-height vectors
// ---------------------------------------------------------

// Traces of an endomorphism on the diagonal supersingular blocks.
function BlockTraces(A,sizes)

	assert Nrows(A) eq Ncols(A) and &+[ZZ | s : s in sizes] eq Nrows(A);
	assert forall{s : s in sizes | s ge 0};
	traces := [];
	lower := 1;
	for size in sizes do
		if size eq 0 then
			Append(~traces,0);
		else
			upper := lower+size-1;
			Append(~traces,Trace(Submatrix(A,
				[lower..upper],[lower..upper])));
			lower := upper+1;
		end if;
	end for;
	return Vector(ZZ,traces);

end function;


// Edge coefficients for a given power of the graph Hecke matrix.  When
// N=1 mod 4, lambda_i is the common length of the two edges through C_i and
// S=sum_i lambda_i^(-1).  We use the closed formula
//
// pi(e_i^+) = pi(e_i^-)
//   = sum_j (delta_ij lambda_i-S^(-1))/(2 lambda_j)(e_j^+ + e_j^-).
function ToricCoefficients(N,lengths,Z)

	if N mod 4 eq 3 then
		return Vector(QQ,[0 : i in [1..#lengths]]);
	end if;

	h := #lengths div 2;
	lambda := [lengths[2*i-1] : i in [1..h]];
	mass := &+[QQ | 1/a : a in lambda];
	answer := [];

	for i in [1..h] do
		a := Vector(QQ,[
			(((i eq j) select lambda[i] else 0)-1/mass)/(2*lambda[j])
			: j in [1..h]
		]);
		coefficient := 2*(a*Z)[i]/lambda[i];
		Append(~answer,coefficient);
		Append(~answer,coefficient);
	end for;

	return Vector(QQ,answer);

end function;


// Compute the local-height vectors for 1,T_ell,...,T_ell^n.  The returned
// lists are indexed by power+1. Outputs five and six record edge labels and
// supersingular block dimensions; output seven records metric edge lengths.
function LocalHeightPowerVectors(N,ell,n)

	CheckInput(N,ell,n);
	graphHecke,lengths,specialHecke,sizes := BrandtData(N,ell);
	fullHecke,ordinaryHecke := ModularData(N,ell);

	h := N mod 4 eq 1 select #lengths div 2 else #lengths;
	graphPower := IdentityMatrix(QQ,h);
	specialPower := Nrows(specialHecke) eq 0
		select ZeroMatrix(ZZ,0,0)
		else IdentityMatrix(ZZ,Nrows(specialHecke));
	fullPower := Nrows(fullHecke) eq 0
		select ZeroMatrix(QQ,0,0)
		else IdentityMatrix(QQ,Nrows(fullHecke));
	ordinaryPowers := [*
		IdentityMatrix(QQ,Nrows(T)) : T in ordinaryHecke
	*];

	toric := [];
	ordinary := [];
	supersingular := [];
	fullTraces := [];
	chi := KroneckerSymbol(ell,N);

	for power in [0..n] do
		Append(~toric,ToricCoefficients(N,lengths,graphPower));
		componentTraces := BlockTraces(specialPower,sizes);
		Append(~supersingular,componentTraces);

		fullTrace := 2*Trace(fullPower);
		Append(~fullTraces,fullTrace);
		ordinaryTotal := 2*&+[QQ |
			Trace(ordinaryPowers[i]) : i in [1..#ordinaryPowers]
		];
		assert Denominator(ordinaryTotal) eq 1;
		ordinaryTotal := ZZ!ordinaryTotal;

		if N mod 4 eq 1 then
			if chi^power eq -1 then
				assert ordinaryTotal eq 0;
				Append(~ordinary,Vector(ZZ,[0,0]));
			else
				assert IsEven(ordinaryTotal);
				Append(~ordinary,Vector(ZZ,[
					ordinaryTotal div 2,ordinaryTotal div 2
				]));
			end if;
		else
			Append(~ordinary,Vector(ZZ,[ordinaryTotal]));
		end if;

		graphTrace := N mod 4 eq 1
			select Trace(graphPower)-chi^power*(ell+1)^power
			else 0;
		assert &+[QQ | toric[power+1][i]*lengths[i] : i in [1..#lengths]]
			eq 2*graphTrace;
		assert fullTrace eq 2*graphTrace+ordinaryTotal
			+&+Eltseq(componentTraces);

		graphPower *:= graphHecke;
		specialPower *:= specialHecke;
		fullPower *:= fullHecke;
		for i in [1..#ordinaryPowers] do
			ordinaryPowers[i] := ordinaryPowers[i]*ordinaryHecke[i];
		end for;
	end for;

	if N mod 4 eq 1 then
		edgeLabels := &cat[[
			"e_" cat IntegerToString(i) cat "^+",
			"e_" cat IntegerToString(i) cat "^-"
		] : i in [1..h]];
	else
		edgeLabels := ["e_" cat IntegerToString(i) : i in [1..h]];
	end if;

	// The seventh output adds metric data without changing the original six.
	return toric,ordinary,supersingular,fullTraces,edgeLabels,sizes,lengths;

end function;


// The three vectors for Z=T_ell^n.
function LocalHeightVectors(N,ell,n)

	toric,ordinary,supersingular,fullTraces,edgeLabels,sizes :=
		LocalHeightPowerVectors(N,ell,n);
	return toric[n+1],ordinary[n+1],supersingular[n+1];

end function;


// Edge coefficients in the Betts--Dogra formula for Z=T_ell^n.
function ToricVector(N,ell,n)

	vT,vO,vS := LocalHeightVectors(N,ell,n);
	return vT;

end function;


// Traces on the ordinary components for Z=T_ell^n.
function OrdinaryVector(N,ell,n)

	vT,vO,vS := LocalHeightVectors(N,ell,n);
	return vO;

end function;


// Traces on the supersingular components for Z=T_ell^n.
function SupersingularVector(N,ell,n)

	vT,vO,vS := LocalHeightVectors(N,ell,n);
	return vS;

end function;


// ---------------------------------------------------------
//             Integrating the metric Laplacian
// ---------------------------------------------------------

// Vertices: O_+,O_-,C_1,...,C_h (N=1 mod 4), or O,C_1,...,C_h.
// Edges follow the ToricVector ordering, with orientations O_+ -> C_i
// and C_i -> O_- in the two-ordinary-component case, and O -> C_i otherwise.
function LocalHeightGraph(N,lengths)

	assert IsPrime(N) and N gt 3;
	assert #lengths gt 0 and forall{a : a in lengths | a gt 0};
	if N mod 4 eq 1 then
		assert IsEven(#lengths);
		h := #lengths div 2;
		assert forall{i : i in [1..h] | lengths[2*i-1] eq lengths[2*i]};
		edges := &cat[[<1,2+i,QQ!lengths[2*i-1]>,
			<2+i,2,QQ!lengths[2*i]>] : i in [1..h]];
		return edges,2,h;
	end if;
	h := #lengths;
	return [<1,1+i,QQ!lengths[i]> : i in [1..h]],1,h;

end function;


// Solve Delta F = sum_e c_e ds + sum_v m_v delta_v EXACTLY over QQ.
// Convention (fixed also by the slope in the paper's N=19 example):
//   Delta F = -F'' ds - sum_v sum_outgoing slopes(F) delta_v.
// On e=(u,v) of length L the unique quadratic with the given endpoints is
//   F_e(t) = F(u) + (F(v)-F(u))*t/L + c_e*t*(L-t)/2.
// Thus the weighted discrete Laplacian must solve
//   L_graph F = m + (1/2)*sum_{incident e} c_e*length(e).
// The edge-density correction is essential when there is toric rank.
// Return vertex values and edge polynomials (in distance from each source).
function LocalHeightPotential(vertexTraces,edges,densities : BaseVertex := 1)

	m := Vector(QQ,Eltseq(vertexTraces));
	c := Vector(QQ,Eltseq(densities));
	nv := Ncols(m);
	assert nv gt 0 and BaseVertex in [1..nv];
	assert #edges eq Ncols(c);
	L := ZeroMatrix(QQ,nv,nv);
	rhs := m;
	for i in [1..#edges] do
		u,v,len := Explode(edges[i]);
		assert u in [1..nv] and v in [1..nv] and u ne v and len gt 0;
		L[u,u] +:= 1/len; L[v,v] +:= 1/len;
		L[u,v] -:= 1/len; L[v,u] -:= 1/len;
		rhs[u] +:= c[i]*len/2;
		rhs[v] +:= c[i]*len/2;
	end for;
	if &+Eltseq(rhs) ne 0 then
		error "LocalHeightPotential: nonzero total mass; a trace-zero correspondence is required";
	end if;
	assert Rank(L) eq nv-1; // Connectedness; constants are the whole kernel.
	gauge := ZeroMatrix(QQ,nv,1);
	gauge[BaseVertex,1] := 1;
	values := Solution(HorizontalJoin(L,gauge),
		Vector(QQ,Eltseq(rhs) cat [0]));
	assert values*L eq rhs and values[BaseVertex] eq 0;

	// Check the full metric equation again using endpoint derivatives,
	// rather than just rechecking the discrete linear system.
	polynomials := [QQx | ];
	recovered := Vector(QQ,[0 : i in [1..nv]]);
	for i in [1..#edges] do
		u,v,len := Explode(edges[i]);
		q := values[u]+(values[v]-values[u])*x/len+c[i]*x*(len-x)/2;
		dq := Derivative(q);
		assert Evaluate(q,0) eq values[u] and Evaluate(q,len) eq values[v];
		assert -Derivative(dq) eq QQx!c[i];
		recovered[u] -:= Evaluate(dq,0);
		recovered[v] +:= Evaluate(dq,len);
		Append(~polynomials,q);
	end for;
	assert recovered eq m;
	return values,polynomials;

end function;


// Integrate already-computed TRACE-ZERO data. This helper also exposes all
// vertex values and edge polynomials for checking, without recomputing any
// Brandt or modular-symbol data. The first supersingular component fixes
// the additive constant; no arithmetic base point is chosen here.
function LocalHeightsFromVectors(N,lengths,toric,ordinary,supersingular)

	edges,nOrd,h := LocalHeightGraph(N,lengths);
	assert Ncols(ordinary) eq nOrd and Ncols(supersingular) eq h;
	assert Ncols(toric) eq #edges;
	vertexTraces := Vector(QQ,Eltseq(ordinary) cat Eltseq(supersingular));
	values,polynomials := LocalHeightPotential(vertexTraces,edges,toric
		: BaseVertex := nOrd+1);
	answer := Vector(QQ,[values[nOrd+i] : i in [1..h]]);
	assert answer[1] eq 0;
	return answer,values,polynomials,edges;

end function;


// Efficient batch calculation for Z_0,...,Z_n, with
//   Z_r = T_ell^r - (tr_r/D)*Id, D=dim H^1=2g, tr_r=Tr(T_ell^r | H^1).
// Return the vectors of supersingular values and their exact polynomials.
// No further division by D is needed. For D=0 the trace average is undefined;
// by convention return zero vectors and zero polynomials, without division.
function LocalHeightPowerValues(N,ell,n)

	toric,ordinary,supersingular,traces,labels,sizes,lengths :=
		LocalHeightPowerVectors(N,ell,n);
	D := traces[1];
	assert D eq (N^2-10*N+23+6*KroneckerSymbol(-1,N)
		+4*KroneckerSymbol(-3,N))/12;
	values := [];
	polynomials := [QQx | ];
	for r in [0..n] do
		if D eq 0 then
			a := QQ!0; c := QQ!0;
		else
			a := QQ!1; c := traces[r+1]/D;
		end if;
		vT := a*toric[r+1]-c*toric[1];
		vO := a*ChangeRing(ordinary[r+1],QQ)-c*ChangeRing(ordinary[1],QQ);
		vS := a*ChangeRing(supersingular[r+1],QQ)-c*ChangeRing(supersingular[1],QQ);
		v := LocalHeightsFromVectors(N,lengths,vT,vO,vS);
		Append(~values,v);
		Append(~polynomials,a*x^r-c);
	end for;
	return values,polynomials;

end function;


// Master function: rational local-height coefficients on supersingular
// components for Z_r=T_ell^r-Tr(T_ell^r|H^1)/(2g)Id. See the header for
// normalisation, ordering, base-point adjustment, and the log_p(N) factor.
function LocalHeights(N,ell,r)

	values := LocalHeightPowerValues(N,ell,r);
	return values[r+1];

end function;


// Local heights for a specified polynomial f(T_ell), with NO rescaling or
// trace adjustment. Nonzero full trace is an error, even when all the
// requested supersingular values happen to agree. Zero f is permitted.
function LocalHeightsPolynomial(N,ell,f)

	f := QQx!f;
	n := Max(0,Degree(f));
	toric,ordinary,supersingular,traces,labels,sizes,lengths :=
		LocalHeightPowerVectors(N,ell,n);
	a := [Coefficient(f,i) : i in [0..n]];
	if &+[QQ | a[i+1]*traces[i+1] : i in [0..n]] ne 0 then
		error "LocalHeightsPolynomial: f(T_ell) must have trace zero on full H^1";
	end if;
	vT := &+[RSpace(QQ,Ncols(toric[1])) |
		a[i+1]*toric[i+1] : i in [0..n]];
	vO := &+[RSpace(QQ,Ncols(ordinary[1])) |
		a[i+1]*ChangeRing(ordinary[i+1],QQ) : i in [0..n]];
	vS := &+[RSpace(QQ,Ncols(supersingular[1])) |
		a[i+1]*ChangeRing(supersingular[i+1],QQ) : i in [0..n]];
	answer := LocalHeightsFromVectors(N,lengths,vT,vO,vS);
	return answer;

end function;


// ---------------------------------------------------------
//               Annihilating polynomials
// ---------------------------------------------------------

// The columns correspond to 1,T_ell,...,T_ell^n.  The rows are the toric,
// ordinary and supersingular vectors, followed by the trace on the full H^1.
function LocalHeightConstraintMatrix(N,ell,n)

	toric,ordinary,supersingular,fullTraces,edgeLabels,sizes :=
		LocalHeightPowerVectors(N,ell,n);
	rows := [];
	labels := [];

	for j in [1..Ncols(toric[1])] do
		Append(~rows,[toric[i+1][j] : i in [0..n]]);
		Append(~labels,"toric " cat edgeLabels[j]);
	end for;

	ordinaryLabels := N mod 4 eq 1
		select ["ordinary O_+","ordinary O_-"]
		else ["ordinary O"];
	for j in [1..Ncols(ordinary[1])] do
		Append(~rows,[ordinary[i+1][j] : i in [0..n]]);
		Append(~labels,ordinaryLabels[j]);
	end for;

	for j in [1..Ncols(supersingular[1])] do
		Append(~rows,[supersingular[i+1][j] : i in [0..n]]);
		Append(~labels,"supersingular C_" cat IntegerToString(j));
	end for;

	Append(~rows,fullTraces);
	Append(~labels,"trace on full H^1");
	return Matrix(QQ,#rows,n+1,&cat rows),labels;

end function;


function IntegerKernel(M)

	denominator := LCM([Denominator(a) : a in Eltseq(M)] cat [1]);
	K := NullspaceMatrix(Transpose(ChangeRing(denominator*M,ZZ)));
	return Nrows(K) eq 0 select K else LLL(K);

end function;


// Basis of the polynomials f of degree at most n for which f(T_ell) has
// trace zero and the local height at N vanishes identically, with
// f(T_ell) ne 0 for every f.  The second return value is the minimal
// polynomial m of T_ell on H^1 (the same as on the +1 Atkin--Lehner part
// used in ModularData).  Since f(T_ell) = 0 if and only if m divides f:
//   - for n < Degree(m) no nonzero multiple of m has degree at most n, so
//     the kernel basis is returned as it is;
//   - for n >= Degree(m) the kernel contains every multiple of m of degree
//     at most n.  The four constraints depend only on f(T_ell), so f and
//     f mod m give the same correspondence; the basis is reduced modulo m
//     and an LLL-reduced integral basis of the span of the remainders is
//     returned.
// In both cases the polynomials are linearly independent as endomorphisms
// of H^1.
function AnnihilatingPolynomials(N,ell,n)

	M,labels := LocalHeightConstraintMatrix(N,ell,n);
	K := IntegerKernel(M);
	fs := [&+[QQx | b[i+1]*x^i : i in [0..n]] : b in Rows(K)];
	T := ModularData(N,ell);
	m := MinimalPolynomial(T);
	d := Degree(m);
	if n ge d and #fs gt 0 then
		R := Matrix(QQ,#fs,d,&cat[[Coefficient(f mod m,i) : i in [0..d-1]] : f in fs]);
		denominator := LCM([Denominator(a) : a in Eltseq(R)] cat [1]);
		L := LLL(ChangeRing(denominator*R,ZZ));
		fs := [&+[QQx | b[i+1]*x^i : i in [0..d-1]] : b in Rows(L) | not IsZero(b)];
	end if;
	for f in fs do
		assert f ne 0 and Evaluate(f,T) ne 0;
	end for;
	return fs,m;

end function;
