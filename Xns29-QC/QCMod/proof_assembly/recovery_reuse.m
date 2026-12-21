// C17 recovery helpers. Loaded after the v14 identity/checkpoint definitions.
// A missing file is a miss. A present unreadable/incompatible file is an error.
function QCReuseRead(prefix,old_prefix,suffix,pl)
  prefixes:=[prefix];
  if old_prefix ne prefix then Append(~prefixes,old_prefix);end if;
  for candidate in prefixes do
    if not QC_checkpoint_enabled(candidate) then continue;end if;
    path:=candidate cat "_" cat suffix cat ".bin";
    if EFRRecoveryFileExists(path) then
      found,value:=QC_read_checkpoint(candidate,suffix,pl);
      if not found then error "C17_REUSE unreadable committed checkpoint: " cat path;end if;
      return true,value,candidate;
    end if;
  end for;
  return false,0,"";
end function;

function QCReuseH1Pair(prefix,pl)
  // The two small reference records point to the same large shared bundle.
  refs:=[* *];
  for suffix in ["h1_setup","h1_ambient_basis"] do
    path:=prefix cat "_" cat suffix cat ".bin";
    F:=Open(path,"r");Append(~refs,ReadObject(F));delete F;
  end for;
  if &and[Type(v) eq Tup and #v eq 4 and
      v[1] cmpeq "qcmod-v2-h1-reference":v in refs] then
    assert refs[1][4] eq 1 and refs[2][4] eq 2;
    F:=Open(prefix cat "_h1_bundle.bin","r");bundle:=ReadObject(F);delete F;
    assert bundle[1] eq "qcmod-v2-h1-bundle";
    for v in refs do
      assert bundle[2]`Q eq v[2] and bundle[2]`p eq v[3];
    end for;
    S:=bundle[2];A:=bundle[3];S`quo_map:=bundle[4];A`quo_map:=bundle[4];
    if pl gt 0 then print "C17_REUSE h1_bundle reads=1 shared_quotient=true";end if;
    return S,A;
  end if;
  a,S:=QC_read_checkpoint(prefix,"h1_setup",pl);
  b,A:=QC_read_checkpoint(prefix,"h1_ambient_basis",pl);
  assert a and b;
  return S,A;
end function;

function QCReuseHodge(prefix,old_prefix,index,data,Z,base_xy,basis_digest,
    required_prec,require_validated,pl)
  found,saved,origin:=QCReuseRead(prefix,old_prefix,Sprintf("hodge_corr%o",index),pl);
  if not found then return false,0,"";end if;
  if Type(saved) ne Tup or #saved ne 7 then error "C17_REUSE Hodge schema";end if;
  g:=data`g;
  assert #Eltseq(saved[1]) eq #data`basis-2*g;
  assert #Eltseq(saved[2]) eq g and #Eltseq(saved[3]) eq Degree(data`Q);
  if Type(saved[5]) ne RngIntElt or saved[5] lt required_prec then
    error "C17_REUSE Hodge precision is insufficient";
  end if;
  assert Type(saved[6]) eq BoolElt;
  if require_validated and not saved[6] then error "C17_REUSE Hodge validation required";end if;
  assert V14RestoreIdentityOK(saved[7],V14HodgeIdentity(data,Z,base_xy,basis_digest),
    Sprintf("C17 saved Hodge %o",index),false);
  return true,saved,origin;
end function;

function QCReusePrecisionShape(value)
  return QC_algebra_precision_shape(value);
end function;

function QCReusePointIdentity(P)
  return [*[Rationals()!P`x],QCReusePrecisionShape(P`x),
    [Rationals()!b:b in Eltseq(P`b)],QCReusePrecisionShape(P`b),P`inf*];
end function;

function QCReuseLocalRead(path,context)
  result:=QC_algebra_read(path,context);
  if not result[1] then return false,0;end if;
  value:=result[2];assert Type(value) eq List and #value eq 3;
  assert value[1] eq "C17-local-result-v1";
  assert QCReusePrecisionShape(value[2]) eq value[3];
  return true,value[2];
end function;

procedure QCReuseLocalWrite(path,context,value)
  shape:=QCReusePrecisionShape(value);
  assert QC_algebra_write(path,context,[*"C17-local-result-v1",value,shape*]);
  // QC_algebra_write verifies values and native precision one field at a
  // time before publication; do not duplicate the complete series in RAM.
end procedure;

// The legacy v1 local-result context has exactly 51 fields. Fields 21..25
// describe only how the already-computed point observations were selected
// for fitting. Every non-base point was computed and saved before selection.
// Migration changes those five fields only; the model, basis, precision,
// correspondence family, local series and every arithmetic option stay bound.
function QCAdaptiveLegacyLocalContext(context,partition)
  assert Type(context) eq List and #context eq 51;
  assert context[1] eq "C17-local-context-v1";
  assert Type(partition) eq List and #partition eq 5;
  assert #context[21] eq 0 and #context[22] eq 0 and #context[23] eq 0;
  assert context[24] eq 0;
  for k in [1..3] do assert Type(partition[k]) eq SeqEnum;end for;
  for points in [partition[1],partition[2]] do
    assert &and[Type(P) eq SeqEnum and #P eq 2:P in points];
    assert #Seqset(points) eq #points;
  end for;
  assert #(Seqset(partition[1]) meet Seqset(partition[2])) eq 0;
  assert &and[Type(i) eq RngIntElt and i ge 1:i in partition[3]];
  assert Type(partition[4]) eq RngIntElt and partition[4] ge 0;
  assert Type(partition[5]) eq RngIntElt and partition[5] ge 0;
  previous:=context;
  for k in [1..5] do previous[20+k]:=partition[k];end for;
  return previous;
end function;

function QCReuseAdaptiveLocalRead(path,context,previous_path,previous_context,pl)
  // Validate both descriptions before looking at either file. This prevents
  // a caller from using the fitting-policy migration to waive another input.
  assert Type(context) eq List and #context eq 56;
  assert Type(previous_context) eq List and #previous_context eq 55;
  assert context[1] eq "C17-local-context-v1";
  assert previous_context[1] eq "C17-local-context-v1";
  assert context[52] eq "C17-adaptive-whole-correspondence-v1";
  assert #context[21] eq 0 and #context[22] eq 0 and #context[23] eq 0;
  assert context[24] eq 0;
  checked_previous:=QCAdaptiveLegacyLocalContext([*context[k]:k in [1..51]*],
    [*previous_context[k]:k in [21..25]*]);
  for k in [21..25] do assert checked_previous[k] cmpeq previous_context[k];end for;
  delete checked_previous;
  for k in [1..51] do
    if k in {21,22,23,24,25} then continue;end if;
    assert context[k] cmpeq previous_context[k];
    assert QCReusePrecisionShape(context[k]) eq QCReusePrecisionShape(previous_context[k]);
  end for;
  for k in [1..4] do
    assert context[52+k] cmpeq previous_context[51+k];
    assert QCReusePrecisionShape(context[52+k]) eq QCReusePrecisionShape(previous_context[51+k]);
  end for;
  assert context[56] eq true; // all processed adaptive functions cover all disks
  assert path ne previous_path and #previous_path gt 0;
  found,value:=QCReuseLocalRead(path,context);
  if found then return true,value;end if;
  found,value:=QCReuseLocalRead(previous_path,previous_context);
  if not found then return false,0;end if;
  assert Type(value) eq List and #value eq 11 and value[3] eq true;
  assert &and[row[1] eq context[54]:row in value[1]];
  assert #value[4] eq #context[12] and #value[5] eq #context[12];
  // The read above verifies the complete old context and native precision
  // shape. Publish a verified copy only in the new namespace, never in place.
  QCReuseLocalWrite(path,context,value);
  if pl gt 0 then
    printf "C17_ADAPTIVE_REUSE local_result correspondence=%o legacy_partition_verified=true source=%o\n",
      context[54],previous_path;
  end if;
  return true,value;
end function;

function QCReuseHecke(prefix,data,q,N,basis0,basis1,polys,pl : resume_prefix:="")
  context:=[*"C17-Hecke-result-v1",data`Q,data`p,q,N,data`N,data`Nmax,
    data`F,data`basis,basis0,basis1,polys*];
  prefixes:=[prefix];
  if QC_checkpoint_enabled(resume_prefix) and resume_prefix ne prefix then
    Append(~prefixes,resume_prefix);
  end if;
  for candidate in prefixes do
    result:=QC_algebra_read(candidate cat "_hecke_result_v1.bin",context);
    if result[1] then
      value:=result[2];assert Type(value) eq List and #value eq 3;
      assert #value[1] gt 0 and Nrows(value[2]) eq 2*data`g;
      printf "C17_REUSE Hecke result restored with exact input identity prefix=%o\n",candidate;
      return value[1],value[2],value[3];
    end if;
  end for;
  Zs,T,loss:=hecke_corr(data,q:N:=N,basis0:=basis0,basis1:=basis1,printlevel:=pl,polys:=polys);
  assert QC_algebra_write(prefix cat "_hecke_result_v1.bin",context,[*Zs,T,loss*]);
  return Zs,T,loss;
end function;
