// Reusable exact Kronecker encoding for sums of products. Encoding uses a
// single, proved non-overlapping exponent layout across an entire job. Only
// finite Laurent polynomials are eligible: no unknown tail is ever discarded.
// Caps count coefficient slots, not bytes. Native arithmetic is the fallback.
V9PackingRF:=recformat<R,S,Ox,A,U,bx,bz,ny,vleft,vright,slots>;
function V9PackingContext(left,right : max_slots:=9000000,max_input_slots:=36000000)
  if #left eq 0 or #right eq 0 then return false,0;end if;
  R:=Parent(left[1]);
  if not &and[Parent(a) cmpeq R:a in left cat right] then return false,0;end if;
  S:=BaseRing(R);Ox:=BaseRing(S);A:=BaseRing(Ox);
  bounds:=[];
  for list in [*left,right*] do
    lo:=Infinity();hi:=-Infinity();xx:=-1;yy:=-1;
    for a in list do
      yy:=Max(yy,Degree(a));
      for c in Coefficients(a) do
        if AbsolutePrecision(c) ne Infinity() then return false,0;end if;
        if IsZero(c) then continue;end if;
        lo:=Min(lo,Valuation(c));hi:=Max(hi,Valuation(c)+#Coefficients(c)-1);
        for b in Coefficients(c) do xx:=Max(xx,Degree(b));end for;
      end for;
    end for;
    if lo eq Infinity() then return false,0;end if;
    Append(~bounds,<lo,hi-lo,xx,yy>);
  end for;
  L:=bounds[1];T:=bounds[2];bx:=L[3]+T[3]+1;bz:=L[2]+T[2]+1;ny:=L[4]+T[4]+1;
  slots:=bx*bz*ny;
  input_slots:=bx*(bz*L[4]+L[2]+1)*#left+bx*(bz*T[4]+T[2]+1)*#right;
  if slots gt max_slots or input_slots gt max_input_slots then return false,0;end if;
  return true,rec<V9PackingRF|R:=R,S:=S,Ox:=Ox,A:=A,U:=PolynomialRing(A),
    bx:=bx,bz:=bz,ny:=ny,vleft:=L[1],vright:=T[1],slots:=slots>;
end function;
function V9Encode(C,f,v)
  terms:=[C`A|];cs:=Coefficients(f);
  for iy in [0..#cs-1] do
    if IsZero(cs[iy+1]) then continue;end if;
    zz:=Valuation(cs[iy+1]);xs:=Coefficients(cs[iy+1]);
    for iz in [0..#xs-1] do
      row:=Coefficients(xs[iz+1]);offset:=C`bx*(zz+iz-v+C`bz*iy);
      while #terms lt offset+#row do Append(~terms,C`A!0);end while;
      for ix in [1..#row] do terms[offset+ix]:=row[ix];end for;
    end for;
  end for;
  return C`U!terms;
end function;
function V9Decode(C,f)
  h:=Coefficients(f);answer:=[C`S|];
  for iy in [0..C`ny-1] do
    zs:=[C`Ox|];
    for iz in [0..C`bz-1] do
      offset:=C`bx*(iz+C`bz*iy);
      if offset ge #h then Append(~zs,C`Ox!0);continue;end if;
      Append(~zs,C`Ox!h[offset+1..Min(offset+C`bx,#h)]);
    end for;
    Append(~answer,(C`S!zs)*C`S.1^(C`vleft+C`vright));
  end for;
  return C`R!answer;
end function;

// Exact polynomial matrix multiplication with one encoding per entry. The
// rows are decoded independently. Shape and support caps bound retained work.
function V9LaurentMatrixProduct(A,B : profile:=false,method:="auto")
  assert Ncols(A) eq Nrows(B) and BaseRing(A) cmpeq BaseRing(B);
  S:=BaseRing(A);R:=PolynomialRing(S);
  if method eq "native" or method eq "auto" then return A*B;end if;
  left:=[R!a:a in Eltseq(A)];right:=[R!b:b in Eltseq(B)];
  ok,C:=V9PackingContext(left,right);
  if not ok then
    if profile then print "EFR9_MATRIX method=native guard=finite_support_or_slot_cap";end if;
    return A*B;
  end if;
  t:=coho_profile_start("v9_matrix_encode",profile);
  AA:=Matrix(C`U,Nrows(A),Ncols(A),[V9Encode(C,a,C`vleft):a in left]);
  BB:=Matrix(C`U,Nrows(B),Ncols(B),[V9Encode(C,b,C`vright):b in right]);
  coho_profile_end("v9_matrix_encode",t,profile);
  t:=coho_profile_start("v9_matrix_product",profile);CC:=AA*BB;
  coho_profile_end("v9_matrix_product",t,profile);
  t:=coho_profile_start("v9_matrix_decode",profile);
  out:=Matrix(S,Nrows(A),Ncols(B),[Coefficient(V9Decode(C,c),0):c in Eltseq(CC)]);
  coho_profile_end("v9_matrix_decode",t,profile);
  if profile then printf "EFR9_MATRIX method=exact_packed slots_per_entry=%o\n",C`slots;end if;
  return out;
end function;

// Build the shared linear map f(x) -> f(x^p), in canonical radix digits.
// Only the monomial map is cached; rows are applied by bounded native matrix
// multiplication over the unchanged coefficient ring Z/p^N Z.
function V9BatchSubstitution(polys,R,p,r : max_slots:=2000000,profile:=false)
  if #polys eq 0 then return true,[];end if;
  Ox:=BaseRing(BaseRing(R));A:=BaseRing(Ox);S:=BaseRing(R);
  deg:=Max([Degree(f):f in polys]);dr:=Degree(r);
  if deg lt 0 then return true,[R!0:f in polys];end if;
  width:=dr*(Floor(p*deg/dr)+1);
  if (deg+1+#polys)*width gt max_slots then return false,[];end if;
  t:=coho_profile_start("v9_substitution_operator",profile);
  rows:=[];power:=R!1;xp:=R!(Ox.1^p);
  for k in [0..deg] do
    cs:=Coefficients(Coefficient(power,0));
    row:=[A|0:j in [1..width]];
    for j in [1..#cs],i in [0..Degree(cs[j])] do row[(j-1)*dr+i+1]:=Coefficient(cs[j],i);end for;
    Append(~rows,row);
    if k lt deg then power:=radix_reduce(power*xp,r);end if;
  end for;
  op:=Matrix(A,rows);coho_profile_end("v9_substitution_operator",t,profile);
  t:=coho_profile_start("v9_substitution_apply",profile);
  coeff:=Matrix(A,[[Coefficient(f,i):i in [0..deg]]:f in polys]);
  output:=coeff*op;answer:=[R|];
  for row in RowSequence(output) do
    zs:=[Ox![row[k*dr+i]:i in [1..dr]]:k in [0..width div dr-1]];
    Append(~answer,R!(S!zs));
  end for;
  coho_profile_end("v9_substitution_apply",t,profile);
  return true,answer;
end function;
