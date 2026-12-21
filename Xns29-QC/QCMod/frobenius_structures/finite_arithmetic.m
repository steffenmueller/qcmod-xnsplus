/* Exact arithmetic kernels for finite cohomological reduction (v6).

   Denominators are retained exactly. Bounded modular kernels use explicit
   denominator guard digits and require a p-integral divisor with unit leading
   coefficient. The finite reducer moves normalization only across certified
   integral carry operators. The original precision bounds remain unchanged.
*/

function efr6_integer_matrix(A)
  D:=LCM([Integers()|Denominator(a):a in Eltseq(A)]);
  return Matrix(Integers(),Nrows(A),Ncols(A),[Integers()!(D*a):a in Eltseq(A)]),D;
end function;

function efr6_integer_row_product(v,AZ,D)
  e:=LCM([Integers()|Denominator(a):a in Eltseq(v)]);
  z:=Vector(Integers(),[Integers()!(e*a):a in Eltseq(v)]);
  return ChangeRing(z*AZ,Rationals())/(e*D);
end function;

function AlternativeBoundedRowProduct(v,AZ,D,p,N : modular_operator:=0)
  // Clear the row denominator exactly. Division by p^a requires N+a
  // numerator digits. The unit part is inverted only in that larger ring.
  e:=LCM([Integers()|Denominator(c):c in Eltseq(v)]);
  a,u:=Valuation(e*D,p);modulus:=p^(N+a);O:=Integers(modulus);
  M:=modular_operator cmpeq 0 select ChangeRing(AZ,O) else modular_operator;
  assert Characteristic(BaseRing(M)) eq modulus;
  z:=(Vector(O,[O!Integers()!(e*c):c in Eltseq(v)])*M)*((O!u)^-1);
  return Vector(Rationals(),[(Rationals()!Integers()!c)/p^a:c in Eltseq(z)]);
end function;

function AlternativeQuotientContext(M,r,p,N)
  assert Valuation(LeadingCoefficient(r),p) eq 0;
  assert &and[Valuation(c,p) ge 0:c in &cat[Coefficients(f):f in Eltseq(M)]|c ne 0];
  Ox:=PolynomialRing(Integers(p^N));
  rr:=Ox!r;return <ChangeRing(M,Ox),rr,Derivative(rr)>;
end function;

function AlternativeBoundedQuotient(v,M,r,l,p,N : prepared:=[* *])
  // Structured version of the dense d*deg(r) coefficient operator.
  // Work with d by d polynomial entries, never its expanded Kronecker
  // matrix. All arithmetic is bounded; p-denominators are cleared with
  // guard digits before polynomial division by a unit-leading divisor.
  // This returns -(v*M div r) + l*(v*r' div r) - v', modulo p^N.
  e:=LCM([Integers()|Denominator(c):c in &cat[Coefficients(a):a in Eltseq(v)]]);
  a,u:=Valuation(e,p);O:=Integers(p^(N+a));Ox:=PolynomialRing(O);
  // The prepared pair must come from AlternativeQuotientContext(M,r,p,N+a).
  // The finite-reduction caller constructs it from its validated context.
  if #prepared eq 0 then prepared:=AlternativeQuotientContext(M,r,p,N+a);end if;
  MM:=prepared[1];rr:=prepared[2];Ox:=BaseRing(MM);O:=BaseRing(Ox);
  assert Characteristic(O) eq p^(N+a);
  dr:=#prepared ge 3 select prepared[3] else Derivative(rr);
  ui:=(O!u)^-1;
  d:=#Eltseq(v);assert Nrows(MM) eq d and Ncols(MM) eq d;
  vv:=Matrix(Ox,1,d,[Ox!(e*f):f in Eltseq(v)]);
  product:=vv*MM;
  Qx:=BaseRing(Parent(v));out:=[];
  for i in [1..d] do
    q,rem:=Quotrem(-product[1,i]+l*vv[1,i]*dr,rr);
    q-:=Derivative(vv[1,i]);
    Append(~out,Qx![(Rationals()!Integers()!(c*ui))/p^a:c in Coefficients(q)]);
  end for;
  return Vector(Qx,out);
end function;

function efr6_integer_polynomial_matrix(A)
  D:=LCM([Integers()|Denominator(c):c in &cat[Coefficients(a):a in Eltseq(A)]]);
  Zx:=PolynomialRing(Integers());
  return Matrix(Zx,Nrows(A),Ncols(A),[Zx!(a*D):a in Eltseq(A)]),D;
end function;

function efr6_polynomial_row_product(w,AZ,D)
  Qxloc:=BaseRing(Parent(w));
  e:=LCM([Integers()|Denominator(c):c in &cat[Coefficients(a):a in Eltseq(w)]]);
  z:=Matrix(BaseRing(AZ),1,#Eltseq(w),[BaseRing(AZ)!(e*a):a in Eltseq(w)]);
  out:=z*AZ;
  return Vector(Qxloc,[Qxloc!a/(e*D):a in Eltseq(out)]);
end function;

// For diagonal residues with at most one nonzero eigenvalue, expand the
// shifted inverse before matrix multiplication. P and Pi here are precisely
// the rounded matrices used by QCMod: Pi*P is retained, not silently replaced
// by I. Thus this is an exact identity even after coefficient rounding.
function efr6_shifted_inverse_context(J,P,Pi)
  d:=Nrows(J);K:=BaseRing(J);
  if &or[J[i,j] ne 0:i,j in [1..d]|i ne j] then return <false,J,P,Pi>;end if;
  nonzero:=[i:i in [1..d]|J[i,i] ne 0];
  if #nonzero gt 1 then return <false,J,P,Pi>;end if;
  B:=Pi*P;
  if #nonzero eq 0 then return <true,B,ZeroMatrix(K,d,d),K!0>;end if;
  k:=nonzero[1];
  C:=Matrix(K,d,1,[Pi[i,k]:i in [1..d]])*Matrix(K,1,d,[P[k,j]:j in [1..d]]);
  return <true,B,C,J[k,k]>;
end function;

function efr6_shifted_inverse(C,l)
  if not C[1] then return C[4]*(C[2]-l*IdentityMatrix(BaseRing(C[2]),Nrows(C[2])))^-1*C[3];end if;
  if IsZero(C[4]) then return -C[2]/l;end if;
  return -C[2]/l+(1/l+1/(C[4]-l))*C[3];
end function;

// Build exactly the same reduced coefficient operator as the rational code,
// using recurrence for successive x^k quotients. This branch requires every
// input coefficient to be p-integral and the divisor's leading coefficient
// to be a p-unit. Hence polynomial division commutes with reduction mod p^N.
// Return integer representatives, precisely as reduce_mod_pN_Qx would.
function efr6_quotient_operators(M,r,p,N,width)
  d:=Nrows(M);m:=Degree(r);
  cs:=Coefficients(r) cat &cat[Coefficients(a):a in Eltseq(M)];
  ok:=Valuation(LeadingCoefficient(r),p) eq 0 and
    &and[Valuation(c,p) ge 0:c in cs|c ne 0];
  if not ok then return false,ZeroMatrix(Integers(),0,0),ZeroMatrix(Integers(),0,0);end if;
  A:=Integers(p^N);Ax<x>:=PolynomialRing(A);
  rr:=Ax![A!c:c in Coefficients(r)];lc:=LeadingCoefficient(rr);
  blocks:=[* *];
  for i in [1..d] do
    columns:=[* *];
    for j in [1..d] do
      f:=Ax![A!c:c in Coefficients(M[i,j])];q,rem:=Quotrem(f,rr);
      rows:=[];
      for k in [0..m-1] do
        image:=-q;
        if i eq j and k gt 0 then image-:=k*x^(k-1);end if;
        assert Degree(image) lt width;
        Append(~rows,[Integers()!Coefficient(image,t):t in [0..width-1]]);
        c:=Coefficient(rem,m-1)/lc;
        q:=x*q+c;rem:=x*rem-c*rr;
      end for;
      Append(~columns,rows);
    end for;
    for k in [1..m] do Append(~blocks,&cat[columns[j][k]:j in [1..d]]);end for;
  end for;
  op:=Matrix(Integers(),d*m,d*width,&cat[b:b in blocks]);delete blocks;
  q,rem:=Quotrem(Derivative(rr),rr);rows:=[];
  for k in [0..m-1] do
    Append(~rows,[Integers()!Coefficient(q,t):t in [0..width-1]]);
    c:=Coefficient(rem,m-1)/lc;q:=x*q+c;rem:=x*rem-c*rr;
  end for;
  return true,op,Matrix(Integers(),m,width,&cat rows);
end function;

// Return exactly reduce_mod_pN_Qx((w*A)[j] mod r,p,N), without
// constructing the huge characteristic-zero polynomial remainder. Clearing
// a denominator p^a*unit requires modulus p^(N+a), never p^N alone.
// This is used only when the subsequent carry operators are integral, so
// changing v by O(p^N) cannot affect its normalized carry or primitive.
function efr6_bounded_product_remainder(w,AZ,D,r,p,N : prepared:=[* *])
  assert Valuation(LeadingCoefficient(r),p) eq 0;
  assert &and[Valuation(c,p) ge 0:c in Coefficients(r)|c ne 0];
  e:=LCM([Integers()|Denominator(c):c in &cat[Coefficients(a):a in Eltseq(w)]]);
  a,u:=Valuation(e*D,p);
  // The prepared operator is local to this exact pole table and guard
  // modulus. Unexpected row denominators retain the guarded conversion.
  if #prepared gt 0 and Characteristic(BaseRing(BaseRing(prepared[1]))) eq p^(N+a) then
    az:=prepared[1];rr:=prepared[2];Ax:=BaseRing(az);A:=BaseRing(Ax);
  else
    A:=Integers(p^(N+a));Ax:=PolynomialRing(A);
    rr:=Ax![A!c:c in Coefficients(r)];az:=ChangeRing(AZ,Ax);
  end if;
  wz:=Matrix(Ax,1,#Eltseq(w),[Ax![A!Integers()!(e*c):c in Coefficients(v)]:v in Eltseq(w)]);
  z:=wz*az;ui:=(A!u)^-1;
  Qxloc:=Parent(r);
  return Vector(Qxloc,[Qxloc![Integers()!c:c in Coefficients(ui*(v mod rr))]/p^a:v in Eltseq(z)]);
end function;

// Matrix form of bounded_product_remainder, used for CRT table construction.
// Every output is the same canonical rational representative as exact
// characteristic-zero multiplication/remainder followed by reduction mod p^N.
function efr6_bounded_matrix_product_remainder(W,AZ,D,r,p,N)
  assert Valuation(LeadingCoefficient(r),p) eq 0;
  assert &and[Valuation(c,p) ge 0:c in Coefficients(r)|c ne 0];
  e:=LCM([Integers()|Denominator(c):c in &cat[Coefficients(a):a in Eltseq(W)]]);
  a,u:=Valuation(e*D,p);A:=Integers(p^(N+a));Ax:=PolynomialRing(A);
  rr:=Ax![A!c:c in Coefficients(r)];
  wz:=Matrix(Ax,Nrows(W),Ncols(W),[Ax![A!Integers()!(e*c):c in Coefficients(v)]:v in Eltseq(W)]);
  z:=wz*ChangeRing(AZ,Ax);ui:=(A!u)^-1;Qxloc:=Parent(r);
  return Matrix(Qxloc,Nrows(z),Ncols(z),[Qxloc![Integers()!c:c in Coefficients(ui*(v mod rr))]/p^a:v in Eltseq(z)]);
end function;
