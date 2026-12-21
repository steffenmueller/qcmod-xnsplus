// Re-certify legacy raw Frobenius structures without repeating their Z
// contraction. The legacy NG is ONLY an additional conservative ceiling.
// All actual bounds are derived anew from the corrected Section 4 and the
// source reduction algorithm. This file never modifies the input checkpoint.

function QCAuditFrobJmax(p,e0,kappa,m)
  j:=m div 2;
  // Exact version of j-p*log_p(j*e0)<=p*(m-kappa), avoiding rounding at a
  // logarithm boundary. The first crossing is beyond the increasing branch.
  repeat
    j +:= 1;
  until (Rationals()!p)^(j-p*(m-kappa)) gt (j*e0)^p;
  return j-1;
end function;

function QCAuditFrobeniusBound(data,eta,construction_N,new_N : printlevel:=0)
  p:=data`p;n:=data`Nmax;
  if Type(construction_N) ne RngIntElt or Type(new_N) ne RngIntElt or
      construction_N le 0 or new_N le 0 or construction_N gt data`N or
      new_N gt data`N or n lt 2 then
    error "PRECISION_AUDIT_FROBENIUS: invalid construction or Hodge precision";
  end if;
  kappa1:=Minimum([0,QC_min_coeff_valuation(data`finflist,p),
    QC_min_coeff_valuation(data`fendlist,p)]);
  kappa2:=Minimum(0,QC_min_coeff_valuation(eta,p));
  kappa:=Integers()!Minimum([kappa1,kappa2,-1]);
  W0inv,W:=efr_cached_order_matrices(data);
  inf_term:=flog(p,(-ord_inf_mat(W^-1)+1)*data`einf);
  g1:=-1;m:=n;argmax:=n;
  repeat
    term:=flog(p,QCAuditFrobJmax(p,data`e0,kappa,m)*data`e0)-(m-n);
    if term gt g1 then g1:=term;argmax:=m;end if;
    m+:=1;
  until term lt 0;
  f1:=g1+inf_term;
  // coho_red_inf[_prepared] returns m0. If its loop is entered, the first
  // iteration reads red_list_inf[m0]; a successful completed computation
  // therefore has m0 <= #red_list_inf. If the loop is not entered, m0 <=
  // -(ord_0_mat(W)+1). A zero differential returns m0=0. Taking the maximum
  // covers every branch without reconstructing the expensive differential.
  minf_upper:=Maximum([0,#data`red_list_inf,-(ord_0_mat(W)+1)]);
  f2:=flog(p,minf_upper*data`einf);
  cap:=Minimum(construction_N,new_N)-Maximum(f1,f2);
  if cap le 0 then
    error Sprintf("PRECISION_AUDIT_FROBENIUS: conservative restored structure has no positive digits (source=%o hodge=%o g1=%o g2_upper=%o)",
      construction_N,new_N,f1,f2);
  end if;
  evidence:=[*"section4-legacy-G-bound-v1",Integers()!construction_N,
    Integers()!new_N,Integers()!n,Integers()!kappa,Integers()!f1,
    Integers()!f2,Integers()!minf_upper,Integers()!argmax,Integers()!cap*];
  if printlevel gt 0 then
    printf "PRECISION_AUDIT_FROBENIUS construction=%o hodge=%o g1=%o g2_upper=%o minf_upper=%o certified=%o\n",
      construction_N,new_N,f1,f2,minf_upper,cap;
  end if;
  return Integers()!cap,evidence;
end function;

function QCAuditedFrobeniusRestore(saved,data,Z,eta,bpt,Nhodge,basis_digest,images : printlevel:=0)
  if Type(saved) ne Tup or #saved ne 3 or Type(saved[3]) ne Tup or
      #saved[3] ne 10 then error "PRECISION_AUDIT_FROBENIUS: legacy structure identity missing";end if;
  id:=saved[3];oldN:=id[9];
  expected:=<"v14_frobenius_identity",data`Q,data`p,data`N,data`Nmax,
    [Rationals()|c:c in bpt],Z,[Rationals()|c:c in Eltseq(eta)],oldN,basis_digest>;
  if not &and[id[i] eq expected[i]:i in [1..10]] then
    error "PRECISION_AUDIT_FROBENIUS: exact legacy identity mismatch";
  end if;
  G:=saved[1];oldNG:=saved[2];
  if Type(oldNG) ne RngIntElt or oldNG le 0 or oldNG gt oldN or
      not V8FrobeniusCompatible(G,data,Z,bpt) then
    error "PRECISION_AUDIT_FROBENIUS: malformed raw structure or precision ceiling";
  end if;
  if V8IsFactoredFrobenius(G) and G`N ne oldN then
    error "PRECISION_AUDIT_FROBENIUS: raw structure construction precision mismatch";
  end if;
  g:=data`g;p:=data`p;
  if QC_min_coeff_valuation(Submatrix(data`F,1,1,2*g,2*g),p) lt 0 then
    error "PRECISION_AUDIT_FROBENIUS: nonintegral Frobenius matrix";
  end if;
  if #images lt 2*g or #images gt #data`basis or
      not &and[#images[i] eq Degree(data`Q):i in [1..#images]] then
    error "PRECISION_AUDIT_FROBENIUS: full Frobenius image rows required";
  end if;
  for i in [1..2*g] do
    if QC_min_coeff_valuation(images[i],p) lt 0 then
      error Sprintf("PRECISION_AUDIT_FROBENIUS: nonintegral phi^*omega row %o",i);
    end if;
  end for;
  cap,evidence:=QCAuditFrobeniusBound(data,eta,oldN,Nhodge:printlevel:=printlevel);
  cap:=Minimum(cap,oldNG);
  if printlevel gt 0 then
    printf "PRECISION_AUDIT_FROBENIUS_REUSE raw_coefficients=true legacy_cap=%o certified_cap=%o full_image_rows_checked=%o\n",
      oldNG,cap,2*g;
  end if;
  return G,cap,evidence;
end function;
