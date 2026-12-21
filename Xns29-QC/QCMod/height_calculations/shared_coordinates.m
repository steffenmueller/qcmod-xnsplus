// Cache only inputs equal as precision-bearing objects. In particular,
// p-adic equality alone is insufficient when absolute precisions differ.
function V8PrecisionShape(a)
  if Type(a) eq FldPadElt then return <Valuation(a),AbsolutePrecision(a)>;end if;
  if Type(Parent(a)) in {FldRat,RngInt} then return <0,Infinity()>;end if;
  return <Valuation(a),AbsolutePrecision(a),
    [Type(c) eq FldPadElt select AbsolutePrecision(c) else Infinity():c in Coefficients(a)]>;
end function;

function V8SamePreciseVector(a,b)
  return BaseRing(Parent(a)) cmpeq BaseRing(Parent(b)) and #Eltseq(a) eq #Eltseq(b) and
    a eq b and [*V8PrecisionShape(x):x in Eltseq(a)*] eq [*V8PrecisionShape(x):x in Eltseq(b)*];
end function;

V8EquivariantIsoRF:=recformat<p,N,nF,F,K,left_inverse,right_inverse,columns>;
procedure V8FrobeniusEquivariantIso(~cache,G,data,N,~out,~precision)
  n:=2*data`g;p:=data`p;F:=Submatrix(data`F,1,1,n,n);
  if cache cmpeq 0 or cache`p ne p or cache`N ne N or cache`nF ne data`N or not V8SamePreciseVector(cache`F,F) then
    t:=coho_profile_start("v8_equivariant_inverse_setup",true);
    K:=pAdicField(p,N);FK:=Matrix(K,n,n,[abs_coerce(K,x,data`N):x in Eltseq(F)]);I:=IdentityMatrix(K,n);
    cache:=rec<V8EquivariantIsoRF|p:=p,N:=N,nF:=data`N,F:=F,K:=K,
      left_inverse:=(I-FK)^-1,right_inverse:=(FK-p*I)^-1,columns:=[* *]>;
    coho_profile_end("v8_equivariant_inverse_setup",t,true);
  end if;
  K:=cache`K;
  fx:=Matrix(K,n,1,[abs_coerce(K,G[i+1,1],N):i in [1..n]]);
  gx:=Matrix(K,1,n,[abs_coerce(K,G[n+2,i+1],N):i in [1..n]]);
  hx:=Matrix(K,1,1,[abs_coerce(K,G[n+2,1],N)]);
  hits:=[i:i in [1..#cache`columns]|V8SamePreciseVector(cache`columns[i][1],fx)];
  if #hits gt 0 then left_col:=cache`columns[hits[1]][2];
  else left_col:=cache`left_inverse*fx;Append(~cache`columns,<fx,left_col>);end if;
  right_row:=gx*cache`right_inverse;
  hxprime:=1/(1-p)*(gx*left_col+hx);
  out:=IdentityMatrix(K,n+2);
  for i in [1..n] do out[i+1,1]:=left_col[i,1];out[n+2,i+1]:=right_row[1,i];end for;
  out[n+2,1]:=hxprime[1,1];
  na,nb,ng:=QC_equivariant_iso_caps(N,data`N,cache`left_inverse,cache`right_inverse,fx,gx,left_col);
  for i in [1..n] do
    out[i+1,1]:=out[i+1,1]+O((K!p)^na);out[n+2,i+1]:=out[n+2,i+1]+O((K!p)^nb);
  end for;
  out[n+2,1]:=out[n+2,1]+O((K!p)^ng);
  precision:=Min(N,minprec(out));
end procedure;

// Common first-extension coordinates and their Hodge splitting recur for
// every Z at a fixed point/disk. All Z-specific bottom rows and beta/gamma
// corrections remain in the calculation. A changed ring or precision is a miss.
procedure V8Height(~cache,key,Phi,betafil,gammafil,splitting,data,~value)
  g:=data`g;S:=BaseRing(Phi);
  alpha:=Vector(S,[Phi[i+1,1]:i in [1..2*g]]);
  hit:=false;
  if IsDefined(cache,key) then
    C:=cache[key];
    hit:=C[1] cmpeq S and V8SamePreciseVector(C[2],splitting) and V8SamePreciseVector(C[3],alpha);
  end if;
  if hit then left:=C[4];right:=C[5];
  else
    left:=Vector(S,[Phi[i+1,1]:i in [1..g]])*Transpose(ChangeRing(splitting,S));
    right:=alpha-left;cache[key]:=<S,splitting,alpha,left,right>;
  end if;
  beta:=Vector(S,[0:i in [1..g]] cat Eltseq(betafil));
  last:=Vector(S,[Phi[2*g+2,i+1]:i in [1..2*g]]);
  value:=Phi[2*g+2,1]-S!gammafil-DotProduct(left,last)-DotProduct(right,beta);
end procedure;

// v14: the splitting [I;-X] is a rational representative known only modulo
// p^splitting_precision, but V8Height uses it exactly. Since right=alpha-left,
// h depends on X only through -<left,last-beta>, and left = [a,-a*X^t] with
// a = alpha[1..g]. An error delta in X changes h by <a*delta^t,(last-beta)[g+1..2g]>,
// so h is known to absolute precision at least
//   splitting_precision + v(a) + v((last-beta)[g+1..2g]),
// with v the minimum coefficient valuation (series are handled coefficientwise).
// An inexact p-adic zero O(p^k) has valuation k, which is the right lower bound.
//
// On a residue disk the root finder uses f(z)=F(p*z) (qc_modular.m, FIND
// ZEROES), so the t^m coefficient of the error is multiplied by p^m. With
// shifted:=true a coefficient c_m*t^m counts as m+v(c_m); the resulting cap
// bounds every coefficient of f(z) and avoids charging the 1/m denominators
// of the integrated series. Points (scalars) use shift 0.
function V14MinimumValuation(c,p : shifted:=false)
  if Type(c) in {FldPadElt,RngPadElt} then return Valuation(c); end if;
  if Type(c) in {FldRatElt,RngIntElt} then
    return IsZero(c) select Infinity() else Valuation(c,p);
  end if;
  coeffs:=Coefficients(c);
  if #coeffs eq 0 then return Infinity(); end if;
  first:=0;
  if shifted and Type(c) in {RngSerPowElt,RngSerLaurElt} then
    first:=Valuation(c);
  elif shifted and Type(c) ne RngUPolElt then
    shifted:=false; // unknown layout: fall back to the unshifted bound
  end if;
  return Minimum([V14MinimumValuation(coeffs[k],p)+(shifted select first+k-1 else 0):
    k in [1..#coeffs]]);
end function;

function V14SplittingHeightCap(Phi,betafil,splitting_precision,g,p : shifted:=false)
  if splitting_precision cmpeq Infinity() then return Infinity(); end if;
  va:=Minimum([Infinity()] cat [V14MinimumValuation(Phi[i+1,1],p:shifted:=shifted):i in [1..g]]);
  vl:=Minimum([Infinity()] cat [V14MinimumValuation(Phi[2*g+2,g+j+1]-BaseRing(Phi)!betafil[j],p:
    shifted:=shifted):j in [1..g]]);
  if va cmpeq Infinity() or vl cmpeq Infinity() then return Infinity(); end if;
  return Integers()!(splitting_precision+va+vl);
end function;

// Lower the absolute precision of a point height to the splitting cap, so
// that every later use (fit rows, Nhts) sees the certified precision.
procedure V14CapSplittingHeight(~height,Phi,betafil,splitting_precision,g,p,printlevel)
  cap:=V14SplittingHeightCap(Phi,betafil,splitting_precision,g,p);
  if cap cmpeq Infinity() or cap ge AbsolutePrecision(height) then return; end if;
  if printlevel gt 0 then
    printf "V14_SPLITTING_CAP point height precision %o -> %o\n",AbsolutePrecision(height),cap;
  end if;
  height+:=O(Parent(height)!p^cap);
end procedure;
