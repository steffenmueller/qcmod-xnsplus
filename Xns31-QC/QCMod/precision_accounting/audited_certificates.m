// Precision audit correspondence obligations, with shared exact polynomial work.
// The audit's CheckNiceZ rebuilds 2g powers and solves a wide rational system
// for every Z. Here the construction polynomials are known: evaluate them once
// and check Z*C equals the exact scalar trace-zero projection, entry by entry.
procedure QCPrecisionCorrespondences(data,T,Zs,polys,scales,Ncorr,prefix : source_prefix:="")
  g:=data`g;p:=data`p;n:=2*g;
  assert Ncorr ge 1 and BaseRing(T) cmpeq Rationals();
  F:=Submatrix(data`F,1,1,n,n);
  if minvalp(F,p) lt 0 then error "PRECISION_AUDIT: Frobenius matrix is not p-integral";end if;
  context:=[*"QCMOD_FULL_CHECK_Z_V1",data`Q,p,data`N,data`Nmax,data`basis,F,T,Zs,polys,scales,Ncorr*];
  path:=QC_checkpoint_enabled(prefix) select prefix cat "_precision_correspondences_v1.bin" else "";
  if #path gt 0 then
    saved:=QC_algebra_read(path,context);
    if not saved[1] and QC_checkpoint_enabled(source_prefix) and source_prefix ne prefix then
      saved:=QC_algebra_read(source_prefix cat "_precision_correspondences_v1.bin",context);
    end if;
    if saved[1] then
      value:=saved[2];
      assert value cmpeq [*"exact_polynomial_identity_and_frobenius_residual",#Zs,Ncorr*];
      print "PRECISION_AUDIT correspondences=restored exact_context=true";
      return;
    end if;
  end if;
  C:=StandardSymplecticMatrix(g);
  if #polys eq 0 then
    P<t>:=PolynomialRing(Rationals());usepolys:=[t^i:i in [1..#Zs]];
  else
    assert #polys ge #Zs;usepolys:=polys[1..#Zs];
  end if;
  values:=V16HeckePolynomialMatrices(T,usepolys);
  for i in [1..#Zs] do
    expected:=scales[i]*(values[i]-(Trace(values[i])/n)*IdentityMatrix(Rationals(),n));
    if Zs[i]*C ne expected then
      error Sprintf("PRECISION_AUDIT: exact polynomial membership failed for correspondence %o",i);
    end if;
    values[i]:=ZeroMatrix(Rationals(),n,n);
    okZ,report:=CheckNiceZ(Zs[i],g:p:=p,F:=F,NF:=Ncorr,verbose:=false);
    if not okZ or report["min_valuation_Z"] lt 0 or
        report["a_checked_to_precision"] lt Ncorr then
      error Sprintf("PRECISION_AUDIT: correspondence %o fails exact nice-Z or finite Frobenius/integrality checks",i);
    end if;
    printf "CHECK_Z corr=%o b_Fil1=true c_cup=true d_antisym=true ZC_in_QA=true method=exact_shared_polynomials residual=%o checked=%o\n",
      i,report["a_residual_valuation"],report["a_checked_to_precision"];
  end for;
  if #path gt 0 then
    assert QC_algebra_write(path,context,[*"exact_polynomial_identity_and_frobenius_residual",#Zs,Ncorr*]);
  end if;
end procedure;
