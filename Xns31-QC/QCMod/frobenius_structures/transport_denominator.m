// Preserve the coefficient representatives of Qt!Kt!(1/f), without forming
// the usually enormous rational coefficients of 1/f.  No QC precision bound
// is changed.  This helper applies only to p-integral unit power series.
//
// If h = 1/f and h_i is nonzero modulo p^M, its valuation v is certified
// exactly whenever v < M.  When M-v >= Precision(K), coercing an integer
// representative to K gives exactly the same relative-precision element as
// coercing the exact rational h_i.  This retains the EXTRA absolute digits
// of coefficients of positive valuation, unlike inversion directly in K.
//
// Zero residues do not certify exact zero.  We prove only structural zeros
// (indices outside the gcd of the support of f), and otherwise use the
// original exact computation.  Poles, nonintegral inputs and nonunit
// constants also retain the original expression.
function efr_transport_denominator(f,Kt,Qt,p)
  K:=BaseRing(Kt);
  if Type(K) ne FldPad or Degree(K) ne 1 or Prime(K) ne p or IsZero(f) or Valuation(f) ne 0 then
    return Qt!Kt!(1/f),false;
  end if;
  n:=AbsolutePrecision(f);
  a:=[Rationals()|Coefficient(f,i):i in [0..n-1]];
  if Valuation(a[1],p) ne 0 or
      not &and[IsZero(c) or Valuation(c,p) ge 0:c in a] then
    return Qt!Kt!(1/f),false;
  end if;
  support:=[i:i in [1..n-1]|not IsZero(a[i+1])];
  stride:=IsEmpty(support) select 0 else GCD(support);
  required:=Precision(K);
  // The guard digits are only a starting modulus, never a precision claim.
  // A coefficient-wise valuation certificate below authorizes the result.
  M:=required+16;
  for attempt in [1..3] do
    modulus_ring:=Integers(p^M);
    aa:=[modulus_ring!Numerator(c)/(modulus_ring!Denominator(c)):c in a];
    b:=[modulus_ring|1/aa[1]];
    for i in [1..n-1] do
      Append(~b,-b[1]*&+[modulus_ring|aa[j+1]*b[i-j+1]:j in [1..i]]);
    end for;
    lifts:=[Integers()!c:c in b];
    certified:=true;
    for i in [0..n-1] do
      structural_zero:=i gt 0 and (stride eq 0 or i mod stride ne 0);
      if structural_zero then
        assert IsZero(lifts[i+1]);
      elif IsZero(lifts[i+1]) or M-Valuation(lifts[i+1],p) lt required then
        certified:=false;break;
      end if;
    end for;
    if certified then
      // Coerce each lift from an exact integer, restoring the original
      // relative precision independently for each coefficient.
      ans:=Kt![K!c:c in lifts]+O(Kt.1^n);
      return Qt!ans,true;
    end if;
    M*:=2;
  end for;
  return Qt!Kt!(1/f),false;
end function;
