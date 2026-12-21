// Independent form tasks. Each task returns its cohomology row AND all
// primitives; the latter are indispensable to the later mixed extension.
alternative_form_context:=recformat<Q,p,N,Nmax,g,r,W0,Winf,G0,Ginf,lift,
  redfin,redinf,basis,integrals,quo_map,reduction,method,signature>;
alternative_form_result:=recformat<index,coefs,f0,finf,fend,image,signature>;

function AlternativeFormContext(Q,p,N,Nmax,g,r,W0,Winf,G0,Ginf,lift,
    redfin,redinf,basis,integrals,quo_map : reduction_context:=0,
    reduction_method:="prepared")
  assert N gt 0 and Nmax ge N and #basis ge 2*g;
  assert Nrows(lift) eq Degree(Q) and Ncols(lift) eq Degree(Q);
  assert reduction_method in {"prepared","legacy"};
  C:=reduction_context;
  if reduction_method eq "prepared" and C cmpeq 0 then
    C:=prepare_reduction_context(Q,p,N,Nmax,r,W0,Winf,G0,Ginf,
      redfin,redinf,basis,integrals,quo_map:prepare_finite_quotient_operator:=true);
  end if;
  if not (C cmpeq 0) then
    assert C`Q eq Q and C`p eq p and C`N eq N and C`Nmax eq Nmax;
    assert C`basis eq basis and C`integrals eq integrals;
  end if;
  return rec<alternative_form_context|Q:=Q,p:=p,N:=N,Nmax:=Nmax,g:=g,r:=r,
    W0:=W0,Winf:=Winf,G0:=G0,Ginf:=Ginf,lift:=lift,redfin:=redfin,redinf:=redinf,
    basis:=basis,integrals:=integrals,quo_map:=quo_map,reduction:=C,method:=reduction_method,signature:=<Q,p,N,Nmax,r,W0,Winf,basis>>;
end function;

procedure V8RunFormWithAction(~action,C,i,~result : timing_file:="",timing_label:="",profile:=false)
  assert i in [1..#C`basis];
  assert action`p eq C`p and action`N eq C`Nmax and action`d eq Degree(C`Q);
  timer:=Cputime();
  efr_frobenius_with_context(~action,C`basis[i],C`lift,~dif:profile:=profile);
  // Retain boundary-form images too: eta_Z is a linear combination of them.
  image:=[a:a in Eltseq(dif)];
  QCInternalRecordTiming(timing_file,timing_label,"coleman_basis_frobenius",i,
    Cputime(timer),C`p,C`N,C`g,Sprintf("form=%o/%o",i,#C`basis));
  timer:=Cputime();dif:=convert_to_Qxzzinvd(dif,C`Q);
  QCInternalRecordTiming(timing_file,timing_label,"coleman_basis_conversion",i,
    Cputime(timer),C`p,C`N,C`g,Sprintf("form=%o/%o",i,#C`basis));
  timer:=Cputime();
  if C`method eq "prepared" then
    coefs,f0,finf,fend,unused:=reduce_with_fs_prepared(dif,C`reduction:profile:=profile);
  else
    coefs,f0,finf,fend:=reduce_with_fs(dif,C`Q,C`p,C`N,C`Nmax,C`r,C`W0,C`Winf,
      C`G0,C`Ginf,C`redfin,C`redinf,C`basis,C`integrals,C`quo_map);
  end if;
  QCInternalRecordTiming(timing_file,timing_label,"coleman_basis_reduction",i,
    Cputime(timer),C`p,C`N,C`g,Sprintf("form=%o/%o",i,#C`basis));
  assert #Eltseq(coefs) eq #C`basis;
  result:=rec<alternative_form_result|index:=i,coefs:=coefs,f0:=f0,finf:=finf,fend:=fend,image:=image,signature:=C`signature>;
end procedure;

function AlternativeRunForm(C,i : timing_file:="",timing_label:="",profile:=false)
  // Independent workers own their action cache. The serial scheduler below
  // keeps one cache across its ordered jobs; no worker shares mutable state.
  t:=coho_profile_start("v8_form_action_context",profile);
  action:=efr_frobenius_action_context(C`Q,C`p,C`Nmax,C`r);
  coho_profile_end("v8_form_action_context",t,profile);
  V8RunFormWithAction(~action,C,i,~result:timing_file:=timing_file,
    timing_label:=timing_label,profile:=profile);
  return result;
end function;

function AlternativeAssembleForms(C,results)
  n:=#C`basis;
  assert #results eq n and {R`index:R in results} eq {1..n};
  assert &and[R`signature eq C`signature:R in results];
  ordered:=[* *];
  for i in [1..n] do
    selected:=[*R:R in results|R`index eq i*];assert #selected eq 1;
    Append(~ordered,selected[1]);
  end for;
  F:=Matrix(Rationals(),n,n,&cat[Eltseq(R`coefs):R in ordered]);
  return F,[R`f0:R in ordered],[R`finf:R in ordered],[R`fend:R in ordered],
    [*[Parent(ordered[i]`image[1])|a:a in ordered[i]`image]:i in [1..n]*];
end function;

frobmatrix_with_images:=function(Q,p,N,Nmax,g,r,W0,Winf,G0,Ginf,frobmatb0r,red_list_fin,red_list_inf,basis,integrals,quo_map :
    timing_file:="",timing_label:="",printlevel:=0,
    reduction_method:="prepared",reduction_context:=0,checkpoint_prefix:="",
    restore_checkpoint_prefix:="");
  profile:=printlevel gt 1 or QC_internal_timing_enabled(timing_file);
  C:=AlternativeFormContext(Q,p,N,Nmax,g,r,W0,Winf,G0,Ginf,frobmatb0r,
    red_list_fin,red_list_inf,basis,integrals,quo_map:
    reduction_context:=reduction_context,reduction_method:=reduction_method);
  results:=[* *];
  // v15: per-form records identify the basis by <#basis,Hash(basis)>, the
  // digest of the v14 Hodge identity (V14BasisDigest), not by a full copy of
  // it in every file (about 350 MB per form on X_ns^+(23) chart B). The form
  // basis[i] itself is still stored exactly. The default path only writes
  // these records; explicit recovery uses QC_read_completed_form to check
  // the stored basis identity before accepting a saved result.
  basis_digest:=0;
  ta:=coho_profile_start("v8_serial_form_action_context",profile);
  action:=efr_frobenius_action_context(Q,p,Nmax,r);
  coho_profile_end("v8_serial_form_action_context",ta,profile);
  // The default scheduler is deliberately serial. External callers can
  // distribute AlternativeRunForm tasks and use this same checked assembly.
  for i in [1..#basis] do
    stage:=Sprintf("v4_coleman_form_%o",i);timer:=coho_profile_start(stage,profile);t:=Cputime();
    restored:=false;
    path:=Sprintf("%o_coleman_form_%o.bin",restore_checkpoint_prefix,i);
    if #restore_checkpoint_prefix gt 0 and EFRRecoveryFileExists(path) then
      values:=QC_read_completed_form(path,C,N,Nmax,i);
      // Legacy boundary records without images cannot supply a complete result.
      assert #values[15] eq Degree(Q);
      R:=rec<alternative_form_result|index:=i,coefs:=values[11],
        f0:=values[12],finf:=values[13],fend:=values[14],image:=values[15],
        signature:=C`signature>;
      delete values;
      restored:=true;
      printf "C17_RECOVERY_FORM_RESTORED index=%o total=%o\n",i,#basis;
    else
      V8RunFormWithAction(~action,C,i,~R:timing_file:=timing_file,timing_label:=timing_label,profile:=profile);
    end if;
    Append(~results,R);
    if #checkpoint_prefix gt 0 and not restored then
      tc:=coho_profile_start(Sprintf("v6_checkpoint_coleman_form_%o",i),profile);
      try
        // v15: hashed once per run, inside the optional-checkpoint guard.
        if basis_digest cmpeq 0 then basis_digest:=<#basis,Hash(basis)>;end if;
        efr6_atomic_write_fields(Sprintf("%o_coleman_form_%o.bin",checkpoint_prefix,i),
          [*"qcmod-v15-completed-form",Q,p,N,Nmax,r,W0,Winf,
            i,basis[i],R`coefs,R`f0,R`finf,R`fend,R`image,
            basis_digest[1],basis_digest[2]*]);
      catch err
        printf "WARNING: optional completed-form checkpoint failed: %o\n",err`Object;
      end try;
      coho_profile_end(Sprintf("v6_checkpoint_coleman_form_%o",i),tc,profile);
    end if;
    QCInternalRecordTiming(timing_file,timing_label,"coleman_basis_form_total",i,
      Cputime(t),p,N,g,Sprintf("form=%o/%o restored=%o",i,#basis,restored));
    coho_profile_end(stage,timer,profile);
    if printlevel gt 1 then printf " Coleman Frobenius form %o/%o complete in %o seconds.\n",i,#basis,Cputime(t);end if;
  end for;
  return AlternativeAssembleForms(C,results);
end function;
