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

V8EquivariantIsoRF:=recformat<p,N,F,K,left_inverse,right_inverse,columns>;
procedure V8FrobeniusEquivariantIso(~cache,G,data,N,~out,~precision)
  n:=2*data`g;p:=data`p;F:=Submatrix(data`F,1,1,n,n);
  if cache cmpeq 0 or cache`p ne p or cache`N ne N or not V8SamePreciseVector(cache`F,F) then
    t:=coho_profile_start("v8_equivariant_inverse_setup",true);
    K:=pAdicField(p,N);FK:=Matrix(K,n,n,[abs_coerce(K,x,data`N):x in Eltseq(F)]);I:=IdentityMatrix(K,n);
    cache:=rec<V8EquivariantIsoRF|p:=p,N:=N,F:=F,K:=K,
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
