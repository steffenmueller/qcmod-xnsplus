// Bases probe body: the bases W0/Winf as v15's efr_model_bases builds them
// (curve_geometry/model_precompute.m, before balancing), including its
// fallback to Magma's maximal orders; their sizes and integrality at p. Loaded after g28/params.m,
// qc_modular.m and a model wrapper that defines Q and pp.
//
// Size statistics are measurements, not a runtime forecast.
// With CheckpointPrefix set, the raw bases are written as the record that
// efr_model_bases (v15, balance_repair:=true) restores in the setup phase:
// the same bases v15 would save (nodal if certified and integral, else Magma's).

cpu0:=Cputime(); wall0:=Realtime();
procedure BenchStart(name)
  printf "EF_BENCH stage=%o event=start\n",name;
end procedure;
procedure BenchEnd(name,tcpu,twall,notes)
  printf "EF_BENCH stage=%o event=end cpu=%o wall=%o\n",name,Cputime()-tcpu,Realtime()-twall;
  printf "G28_STAGE name=%o cpu=%o wall=%o total_cpu=%o mem_now_MB=%o mem_peak_MB=%o %o\n",
    name,Cputime()-tcpu,Realtime()-twall,Cputime()-cpu0,
    GetMemoryUsage() div 2^20,GetMaximumMemoryUsage() div 2^20,notes;
end procedure;
qb:=func<q | q eq 0 select 0 else Ilog2(Abs(Numerator(q)))+1+Ilog2(Denominator(q))+1>;
matstats:=function(W)
  tot:=0; mx:=0; md:=0; mdd:=0; nz:=0;
  for c in Eltseq(W) do
    if c eq 0 then continue; end if;
    nz+:=1; nu:=Numerator(c); de:=Denominator(c);
    md:=Max(md,Degree(nu)); mdd:=Max(mdd,Degree(de));
    for q in Coefficients(nu) cat Coefficients(de) do
      b:=qb(q); tot+:=b; mx:=Max(mx,b);
    end for;
  end for;
  return Sprintf("nonzero=%o total_bits=%o max_coeff_bits=%o max_num_deg=%o max_den_deg=%o",nz,tot,mx,md,mdd);
end function;

g28_probe_done:=false;
try
  BenchStart("compact_equation"); t:=Cputime(); w:=Realtime();
  f:=efr_compact_equation(Q); L:=LeadingCoefficient(f); n:=Degree(f);
  R:=BaseRing(Parent(f)); xx:=R.1;
  qs:=&cat[Coefficients(Coefficient(f,j)) : j in [0..n]];
  BenchEnd("compact_equation",t,w,Sprintf("n=%o max_coeff_bits=%o total_coeff_bits=%o",
    n,Max([qb(c):c in qs]),&+[qb(c):c in qs]));

  // As efr_model_bases does (curve_geometry/model_precompute.m, ~line 574):
  // NodalOrder bases, inverses and the p-integrality assert inside a try,
  // and Magma's maximal-order bases (mat_W0/mat_Winf) if any of it fails.
  method:="nodal";
  print "EF_BENCH stage=bases event=start"; tbases:=Cputime(); wbases:=Realtime();
  try
    BenchStart("nodal_order_finite"); t:=Cputime(); w:=Realtime();
    Wc,disc:=NodalOrder(f); K:=BaseRing(Wc);
    W0:=Wc*DiagonalMatrix(K,[(K!L)^(-j):j in [0..n-1]]);
    BenchEnd("nodal_order_finite",t,w,"");
    printf "G28_NODAL_BASES W0: %o\n",matstats(W0);

    BenchStart("nodal_order_infinite"); t:=Cputime(); w:=Realtime();
    D:=Maximum([Degree(Coefficient(f,j))+j:j in [0..n]|Coefficient(f,j) ne 0]);
    finf:=Parent(f)![&+[R|Coefficient(Coefficient(f,j),i)*xx^(D-i-j):i in [0..Degree(Coefficient(f,j))]]:j in [0..n]];
    Wi,disci:=NodalOrder(finf);
    Winf:=Evaluate(Wi,1/K.1)*DiagonalMatrix(K,[(1/(K.1*(K!L)))^j:j in [0..n-1]]);
    BenchEnd("nodal_order_infinite",t,w,"");
    printf "G28_NODAL_BASES Winf: %o\n",matstats(Winf);

    BenchStart("inverses"); t:=Cputime(); w:=Realtime();
    W0inv:=W0^-1; Winfinv:=Winf^-1;
    BenchEnd("inverses",t,w,"");

    BenchStart("integrality_at_p"); t:=Cputime(); w:=Realtime();
    assert &and[GaussValuation(c,pp) ge 0:c in Eltseq(W0)] and &and[GaussValuation(c,pp) ge 0:c in Eltseq(W0inv)]
      and &and[GaussValuation(c,pp) ge 0:c in Eltseq(Winf)] and &and[GaussValuation(c,pp) ge 0:c in Eltseq(Winfinv)];
    BenchEnd("integrality_at_p",t,w,"integral=true");
  catch err
    // Do not echo err`Object: its "Runtime error" text would read as a failure.
    method:="Magma";
    print "G28_ORDERS method=Magma reason=nodal_certificate_unavailable";
    BenchStart("magma_maximal_orders"); t:=Cputime(); w:=Realtime();
    W0:=mat_W0(Q); Winf:=mat_Winf(Q); W0inv:=W0^-1; Winfinv:=Winf^-1;
    BenchEnd("magma_maximal_orders",t,w,"");
  end try;
  printf "EF_BENCH stage=bases event=end cpu=%o wall=%o\n",Cputime()-tbases,Realtime()-wbases;
  // The bases the setup will use (and the probe saves), on either branch.
  printf "G28_BASES W0: %o\n",matstats(W0);
  printf "G28_BASES Winf: %o\n",matstats(Winf);
  printf "G28_BASES Winf^-1: %o\n",matstats(Winfinv);
  K:=BaseRing(W0);  // set on both branches (the nodal branch sets it inside the try)
  integral:=&and[GaussValuation(c,pp) ge 0:c in Eltseq(W0)] and &and[GaussValuation(c,pp) ge 0:c in Eltseq(W0inv)]
    and &and[GaussValuation(c,pp) ge 0:c in Eltseq(Winf)] and &and[GaussValuation(c,pp) ge 0:c in Eltseq(Winfinv)];
  printf "G28_INTEGRAL_AT_P p=%o integral=%o method=%o\n",pp,integral,method;
  assert integral;

  BenchStart("balance_matrix"); t:=Cputime(); w:=Realtime();
  A:=W0*Winfinv; den:=LCM([Denominator(c):c in Eltseq(A)]); M:=Matrix(R,A*den);
  BenchEnd("balance_matrix",t,w,Sprintf("deg_den=%o",Degree(den)));
  printf "G28_BASES balance matrix M=den*W0*Winf^-1: %o\n",matstats(Matrix(K,M));

  if #CheckpointPrefix gt 0 then
    BenchStart("write_raw_bases"); t:=Cputime(); w:=Realtime();
    efr_prepare_write(CheckpointPrefix cat "_model","raw_bases",
      <"qcmod-v2-model-v2",Q,pp,true,true>,<W0,Winf>);
    raw_ok,raw_check:=efr_prepare_read(CheckpointPrefix cat "_model","raw_bases",
      <"qcmod-v2-model-v2",Q,pp,true,true>);
    assert raw_ok and #raw_check eq 2;
    assert raw_check[1] eq W0 and raw_check[2] eq Winf;
    delete raw_check;
    print "G28_RAW_CHECKPOINT_PASS";
    BenchEnd("write_raw_bases",t,w,"readback=exact");
  end if;
  printf "G28_PROBE_DONE total_cpu=%o total_wall=%o mem_peak_MB=%o\n",
    Cputime()-cpu0,Realtime()-wall0,GetMaximumMemoryUsage() div 2^20;
  g28_probe_done:=true;
catch e
  printf "G28_PROBE_ERROR total_cpu=%o total_wall=%o mem_peak_MB=%o\n%o\n",
    Cputime()-cpu0,Realtime()-wall0,GetMaximumMemoryUsage() div 2^20,e`Object;
end try;
