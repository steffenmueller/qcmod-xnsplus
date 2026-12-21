load "native_profile.m";
// July 21: JSM/JB added precision estimates
// August 21: ND added use_polys

load "coleman.m";
load "hodge_structures/symplectic_basis.m";
load "frobenius_structures/hecke_correspondence.m";
load "frobenius_structures/hecke_algebra.m";
load "curve_geometry/modular_holomorphic.m";
load "hodge_structures/hodge.m";
load "hodge_structures/infinity_connection.m";
load "hodge_structures/hodge_hybrid.m";
load "frobenius_structures/frobenius.m"; 
load "height_calculations/heights.m";
load "disk_computations/second_patch_quartic.m";
load "height_calculations/height_pairing.m";
load "height_calculations/adaptive_holdout.m";
load "height_calculations/local_height_contract.m";
load "disk_computations/finite_splitting.m";
load "check_Z.m";
load "precision_accounting/audited_hodge.m";
load "precision_accounting/audited_frobenius_reuse.m";

frob_basis_images_checkpoint_format:=recformat<Q,p,N,Nmax,basis,images>;

// A Coleman checkpoint contains its static geometry as well as cohomology.
// Losing that geometry on resume silently selects generic place construction
// and the expensive generic Hodge path. Recover it before choosing a backend.
// Only missing legacy data may fall back: mismatched supplied data fail closed.
function QC_resume_static_geometry(data,Q,p,N,supplied : profile:=false)
  timer:=coho_profile_start("v9_resume_static_geometry",profile);
  assert data`Q eq Q and data`p eq p and data`N eq N;
  S:=supplied; origin:="supplied";
  if S cmpeq 0 then
    origin:="embedded Coleman setup";
    try
      S:=data`cohomology_setup;
    catch missing_legacy_setup
      S:=0;
    end try;
  end if;
  if S cmpeq 0 then
    coho_profile_end("v9_resume_static_geometry",timer,profile);
    return 0,"legacy record without static geometry";
  end if;
  assert S`Q eq Q and S`p eq p and S`N eq N and S`g eq data`g;
  assert S`r eq data`r and S`Delta eq data`Delta and S`s eq data`s;
  assert S`W0 eq data`W0 and S`Winf eq data`Winf;
  assert S`G0 eq data`G0 and S`Ginf eq data`Ginf;
  assert S`e0 eq data`e0 and S`einf eq data`einf and S`delta eq data`delta;
  n:=Degree(Q); I:=IdentityMatrix(BaseRing(S`W0),n);
  assert Nrows(S`W0inv) eq n and Ncols(S`W0inv) eq n;
  assert Nrows(S`Winfinv) eq n and Ncols(S`Winfinv) eq n;
  assert S`W0*S`W0inv eq I and S`Winf*S`Winfinv eq I;
  assert S`W eq S`Winf*S`W0inv;
  coho_profile_end("v9_resume_static_geometry",timer,profile);
  return S,origin;
end function;

// This fallback is deliberately lazy. The rational infinity Hodge backend
// evaluates its basis at base_xy directly and does not need a generic place.
function QC_generic_base_place(data,base_xy : profile:=false)
  timer:=coho_profile_start("v9_generic_base_function_field",profile);
  FF:=fun_field(data);
  coho_profile_end("v9_generic_base_function_field",timer,profile);
  timer:=coho_profile_start("v9_generic_base_common_zeros",profile);
  places:=CommonZeros([FF!x-base_xy[1],FF.1-base_xy[2]]);
  assert #places gt 0;
  bpt:=places[1];
  coho_profile_end("v9_generic_base_common_zeros",timer,profile);
  return bpt;
end function;

function QC_checkpoint_enabled(prefix)
  return Type(prefix) eq MonStgElt and #prefix gt 0;
end function;

// Required, fail-closed checkpoints for expensive exact height algebra.
// Only new *_height_algebra_v1_{preinverse,inverse,complete}.bin paths are used.
// Matrices are serialized and read back row by row to limit temporary copies.
function QC_algebra_precision_shape(value)
  t:=Type(value);
  if t in {List,SeqEnum,Tup} then
    return [*Sprint(t),[*QC_algebra_precision_shape(v):v in value*]*];
  elif t in {FldPadElt,RngPadElt} then
    return <Sprint(t),Prime(Parent(value)),Precision(Parent(value)),AbsolutePrecision(value)>;
  elif t in {RngSerPowElt,RngSerLaurElt} then
    return [*Sprint(t),AbsolutePrecision(value),Valuation(value),
      [*QC_algebra_precision_shape(v):v in Coefficients(value)*]*];
  elif t eq RngUPolElt then
    return [*Sprint(t),Degree(value),[*QC_algebra_precision_shape(v):v in Coefficients(value)*]*];
  elif ISA(t,Mtrx) then
    return [*Sprint(t),Nrows(value),Ncols(value),[*QC_algebra_precision_shape(v):v in Eltseq(value)*]*];
  elif t in {ModTupFldElt,ModTupRngElt} then
    return [*Sprint(t),#Eltseq(value),[*QC_algebra_precision_shape(v):v in Eltseq(value)*]*];
  end if;
  return Sprint(t);
end function;


procedure QC_algebra_write_value(F,value)
  if Type(value) in {ModTupFldElt,ModTupRngElt} and BaseRing(value) cmpeq Rationals() then
    // Magma vectors satisfy ISA(type,Mtrx), but v[i] is a scalar rather
    // than a matrix row. Preserve every coordinate and the vector type.
    WriteObject(F,"vector_Q");WriteObject(F,Eltseq(value));
  elif ISA(Type(value),Mtrx) and BaseRing(value) cmpeq Rationals() then
    assert BaseRing(value) cmpeq Rationals();
    WriteObject(F,"matrix_Q");WriteObject(F,<Nrows(value),Ncols(value)>);
    for i in [1..Nrows(value)] do WriteObject(F,Eltseq(value[i]));end for;
  elif Type(value) in {List,SeqEnum,Tup} then
    WriteObject(F,Type(value) eq List select "list" else (Type(value) eq Tup select "tuple" else "sequence"));
    WriteObject(F,#value);
    for item in value do QC_algebra_write_value(F,item);end for;
  elif value cmpeq Infinity() then
    WriteObject(F,"infinity");
  else
    WriteObject(F,"object");WriteObject(F,value);
  end if;
end procedure;

procedure QC_algebra_verify_value(F,value)
  tag:=ReadObject(F);
  if Type(value) in {ModTupFldElt,ModTupRngElt} and BaseRing(value) cmpeq Rationals() then
    assert tag eq "vector_Q" and ReadObject(F) eq Eltseq(value);
  elif ISA(Type(value),Mtrx) and BaseRing(value) cmpeq Rationals() then
    assert tag eq "matrix_Q" and ReadObject(F) eq <Nrows(value),Ncols(value)>;
    for i in [1..Nrows(value)] do
      row:=ReadObject(F);assert row eq Eltseq(value[i]);delete row;
    end for;
  elif Type(value) in {List,SeqEnum,Tup} then
    if Type(value) eq Tup and tag eq "object" then
      assert ReadObject(F) eq value;return; // legacy tuple serialization
    end if;
    assert tag eq (Type(value) eq List select "list" else (Type(value) eq Tup select "tuple" else "sequence"));
    assert ReadObject(F) eq #value;
    for item in value do QC_algebra_verify_value(F,item);end for;
  elif value cmpeq Infinity() then
    assert tag eq "infinity";
  else
    assert tag eq "object";
    observed:=ReadObject(F);
    if Type(value) in {RngMPolElt,RngUPolElt} then
      assert Type(observed) eq Type(value);
      assert Parent(value)!observed eq value;
    else
      assert observed cmpeq value;
    end if;
    assert QC_algebra_precision_shape(observed) eq QC_algebra_precision_shape(value);
    delete observed;
  end if;
end procedure;

function QC_algebra_read_value(F)
  tag:=ReadObject(F);
  if tag eq "vector_Q" then
    row:=ReadObject(F);
    assert Type(row) eq SeqEnum and #row le 4096;
    assert &and[Type(v) in {RngIntElt,FldRatElt}:v in row];
    return Vector(Rationals(),row);
  elif tag eq "matrix_Q" then
    dims:=ReadObject(F);
    assert Type(dims) eq Tup and #dims eq 2;
    assert &and[Type(d) eq RngIntElt and d ge 1 and d le 512:d in dims];
    M:=ZeroMatrix(Rationals(),dims[1],dims[2]);
    for i in [1..dims[1]] do
      row:=ReadObject(F);
      assert Type(row) eq SeqEnum and #row eq dims[2];
      assert &and[Type(v) in {FldRatElt,RngIntElt}:v in row];
      for j in [1..dims[2]] do M[i,j]:=row[j];end for;
      delete row;
    end for;
    return M;
  elif tag in {"list","sequence","tuple"} then
    count:=ReadObject(F);assert Type(count) eq RngIntElt and count ge 0 and count le 4096;
    if tag eq "tuple" then
      values:=<>;
      for i in [1..count] do Append(~values,QC_algebra_read_value(F));end for;
    elif tag eq "list" then
      values:=[* *];
      for i in [1..count] do Append(~values,QC_algebra_read_value(F));end for;
    else
      values:=[];
      for i in [1..count] do Append(~values,QC_algebra_read_value(F));end for;
    end if;
    return values;
  end if;
  if tag eq "infinity" then return Infinity();end if;
  assert tag eq "object";
  return ReadObject(F);
end function;

// Python 3 is already required by the server launcher. It hashes in 1 MiB
// chunks and returns only a status token. The footer and payload are ONE file,
// so atomic rename has no separate checksum/publication window.
function QC_algebra_file_action(path,action,destination)
  assert action in {"verify","publish","prepare"};
  code:="import hashlib,os,stat,sys\n" cat
    "p,action,dest=sys.argv[1:]\n" cat
    "if action=='prepare':\n" cat
    " if os.path.lexists(p): assert stat.S_ISREG(os.lstat(p).st_mode), 'partial must be a regular file'\n" cat
    " print('OK');sys.exit(0)\n" cat
    "magic=b'\\nQCMod-height-algebra-SHA256-v1:'\n" cat
    "if action=='verify' and not os.path.lexists(p):\n print('MISSING');sys.exit(0)\n" cat
    "assert stat.S_ISREG(os.lstat(p).st_mode), 'checkpoint must be a regular file'\n" cat
    "h=hashlib.sha256()\n" cat
    "with open(p,'rb') as f:\n" cat
    " size=os.fstat(f.fileno()).st_size\n" cat
    " if action=='verify':\n" cat
    "  length=len(magic)+65\n  assert size>=length, 'truncated checkpoint'\n" cat
    "  f.seek(size-length);footer=f.read(length)\n" cat
    "  assert footer.startswith(magic) and footer.endswith(b'\\n'), 'invalid checksum footer'\n" cat
    "  expected=footer[len(magic):-1].decode('ascii')\n" cat
    "  assert len(expected)==64 and all(c in '0123456789abcdef' for c in expected), 'invalid SHA256'\n" cat
    "  remaining=size-length;f.seek(0)\n" cat
    " else:\n  remaining=size\n" cat
    " while remaining:\n" cat
    "  block=f.read(min(1048576,remaining));assert block, 'short read'\n" cat
    "  h.update(block);remaining-=len(block)\n" cat
    "if action=='verify':\n assert h.hexdigest()==expected, 'checkpoint SHA256 mismatch'\n" cat
    "else:\n" cat
    " assert not os.path.lexists(dest), 'refusing to replace committed algebra checkpoint'\n" cat
    " with open(p,'ab') as f:\n" cat
    "  f.write(magic+h.hexdigest().encode('ascii')+b'\\n');f.flush();os.fsync(f.fileno())\n" cat
    " os.replace(p,dest)\n" cat
    " fd=os.open(os.path.dirname(os.path.abspath(dest)),os.O_RDONLY)\n" cat
    " try: os.fsync(fd)\n finally: os.close(fd)\n" cat
    "print('OK')\n";
  result:=Pipe("python3 -I -c " cat efr_shell_quote(code) cat " " cat
    efr_shell_quote(path) cat " " cat efr_shell_quote(action) cat " " cat
    efr_shell_quote(destination),"");
  if result eq "MISSING\n" and action eq "verify" then return false;end if;
  if result ne "OK\n" then
    error "Required height-algebra checkpoint integrity/publication failed: " cat path;
  end if;
  return true;
end function;

function QC_algebra_read(path,context)
  if not QC_algebra_file_action(path,"verify","") then return <false,0>;end if;
  F:=Open(path,"r");header:=ReadObject(F);
  assert header eq <"QCMod-height-algebra-row-fields-v1",#context>;
  for item in context do QC_algebra_verify_value(F,item);end for;
  value:=QC_algebra_read_value(F);delete F;
  return <true,value>;
end function;

function QC_algebra_write(path,context,value)
  // Never silently overwrite committed state; the worker owns the run lock.
  if QC_algebra_file_action(path,"verify","") then
    error "Refusing to overwrite a committed height-algebra checkpoint: " cat path;
  end if;
  partial:=path cat ".partial";
  assert QC_algebra_file_action(partial,"prepare","");
  F:=Open(partial,"w");
  WriteObject(F,<"QCMod-height-algebra-row-fields-v1",#context>);
  for item in context do QC_algebra_write_value(F,item);end for;
  QC_algebra_write_value(F,value);delete F;
  F:=Open(partial,"r");assert ReadObject(F) eq <"QCMod-height-algebra-row-fields-v1",#context>;
  for item in context do QC_algebra_verify_value(F,item);end for;
  QC_algebra_verify_value(F,value);delete F;
  assert QC_algebra_file_action(partial,"publish",path);
  assert QC_algebra_file_action(path,"verify","");
  printf "ALT2_ALGEBRA_CHECKPOINT committed=%o verified=true\n",path;
  return true;
end function;

// Audit evidence may commit before the corresponding local/Frobenius output.
// A restart recomputes the certificate; reuse only byte-valid committed state
// with exactly the same context, value and finite-precision shape. This does
// not weaken the ordinary immutable writer or trust a saved mathematical bound.
function QC_algebra_verify_or_write(path,context,value)
  if not QC_algebra_file_action(path,"verify","") then
    return QC_algebra_write(path,context,value);
  end if;
  F:=Open(path,"r");
  assert ReadObject(F) eq <"QCMod-height-algebra-row-fields-v1",#context>;
  for item in context do QC_algebra_verify_value(F,item);end for;
  QC_algebra_verify_value(F,value);delete F;
  printf "PRECISION_AUDIT_CHECKPOINT path=%o verified=true reused=true exact_value=true\n",path;
  return true;
end function;

function QC_height_algebra_checkpoints(prefix,Q,p,N,Ncorr :
    padic_precision:=0,resume_prefix:="")
  if not QC_checkpoint_enabled(prefix) then return [* *];end if;
  context:=[*"C17-v15-height-algebra-recovery-v1",Q,p,N,Ncorr*];
  finite_context:=[*"C17-v15-height-algebra-padic-v1",Q,p,N,Ncorr,padic_precision*];
  path_for:=function(base,stage)
    if stage eq "padic_complete" then
      assert IsPrime(p) and padic_precision ge 1 and padic_precision le 4096;
      return Sprintf("%o_height_algebra_padic_v1_p%o_m%o_complete.bin",base,p,padic_precision);
    end if;
    allowed:=stage in {"preinverse","inverse","complete","setup_minpoly_v2","setup_cyclic_v2"};
    if not allowed and #stage gt 16 and stage[1..16] eq "setup_tensor_v2_" then
      k:=StringToInteger(stage[17..#stage]);allowed:=k ge 1 and k le 4096;
    end if;
    assert allowed;
    return base cat "_height_algebra_v1_" cat stage cat ".bin";
  end function;
  reader:=function(stage)
    ctx:=stage eq "padic_complete" select finite_context else context;
    result:=QC_algebra_read(path_for(prefix,stage),ctx);
    if result[1] then return result;end if;
    if stage in {"preinverse","inverse","complete","padic_complete"} and
        QC_checkpoint_enabled(resume_prefix) and resume_prefix ne prefix then
      return QC_algebra_read(path_for(resume_prefix,stage),ctx);
    end if;
    return result;
  end function;
  writer:=function(stage,value)
    return QC_algebra_write(path_for(prefix,stage),
      stage eq "padic_complete" select finite_context else context,value);
  end function;
  identity:=function(stage)
    path:=path_for(prefix,stage);
    assert QC_algebra_file_action(path,"verify","");
    code:="import sys\np=sys.argv[1]\nwith open(p,'rb') as f:\n f.seek(-65,2);s=f.read(64).decode('ascii')\nassert len(s)==64 and all(c in '0123456789abcdef' for c in s)\nprint(s)\n";
    value:=Pipe("python3 -I -c " cat efr_shell_quote(code) cat " " cat efr_shell_quote(path),"");
    assert #value eq 65;return value[1..64];
  end function;
  return [*reader,writer,identity*];
end function;

// The later Frobenius call uses the same exact operator/correspondences.
// Preserve its independent mode and amortization guard, then share the already
// certified record instead of loading another copy of the large basis/inverse.
function QC_can_reuse_height_algebra(C,old_operator,T,Zs,mode,count)
  if mode eq "scalar" then return false;end if;
  assert mode in {"auto","algebra"};
  reuse_count:=count eq 0 select #Zs else Min(#Zs,count);
  if mode eq "auto" and C`estimated_products ge 2*C`degree*reuse_count then
    return false;
  end if;
  return C`certificate and old_operator eq T and C`Zs eq Zs;
end function;


procedure QC_write_checkpoint(prefix, suffix, obj, pl)
  if QC_checkpoint_enabled(prefix) then
    path := prefix cat "_" cat suffix cat ".bin";
    try
      timer:=coho_profile_start("checkpoint_" cat suffix,pl gt 0);
      if suffix eq "frob_basis_images" then
        fields:=[*"qcmod-v8-basis-images",<obj`Q,obj`p,obj`N,obj`Nmax,obj`basis>*];
        for row in obj`images do Append(~fields,row);end for;
        efr6_atomic_write_fields(path,fields);
      elif #suffix ge 10 and suffix[1..10] eq "hodge_corr" and Type(obj) eq Tup and #obj eq 6 then
        efr6_atomic_write_fields(path,[*"qcmod-v8-hodge-fields"*] cat [*obj[i]:i in [1..6]*]);
      elif #suffix ge 10 and suffix[1..10] eq "hodge_corr" and Type(obj) eq Tup and #obj eq 7 then
        // v14: the identity tuple is written component by component; Magma
        // cannot reliably read back tuples mixing Q-based parents.
        efr6_atomic_write_fields(path,[*"qcmod-v14-hodge-fields"*] cat
          [*obj[i]:i in [1..6]*] cat [*obj[7][i]:i in [1..#obj[7]]*]);
      elif Type(obj) eq Tup and #obj eq 3 and V8IsFactoredFrobenius(obj[1]) then
        G:=obj[1];meta:=<G`Q,G`p,G`N,G`Nmax,G`bpt,G`basis,G`F,G`Z,G`c,G`radical>;
        fields:=[*"qcmod-v14-factored-G-fields",meta,obj[2],G`h,#obj[3]*];
        for i in [1..#obj[3]] do Append(~fields,obj[3][i]);end for;
        if assigned G`stream then
          // Retain the existing v14 file format and field order.
          partial:=path cat ".partial";file:=Open(partial,"w");
          WriteObject(file,<"QCMod-independent-fields-v1",#fields+Nrows(G`F)>);
          for field in fields do WriteObject(file,field);end for;
          for i in [1..Nrows(G`F)] do
            WriteObject(file,StreamRow(G`stream,"f",i,Parent(G`h)));
          end for;
          delete file;
          System("mv -f -- " cat efr_shell_quote(partial) cat " " cat efr_shell_quote(path));
        else
          for v in G`f do Append(~fields,v);end for;
          efr6_atomic_write_fields(path,fields);
        end if;
      elif #suffix ge 19 and suffix[1..19] eq "frob_structure_corr" and Type(obj) eq Tup and #obj eq 3 then
        efr6_atomic_write_fields(path,[*"qcmod-v14-plain-G-fields",obj[1],obj[2]*] cat
          [*obj[3][i]:i in [1..#obj[3]]*]);
      elif Type(obj) eq Tup and #obj eq 2 and V8IsFactoredFrobenius(obj[1]) then
        G:=obj[1];meta:=<G`Q,G`p,G`N,G`Nmax,G`bpt,G`basis,G`F,G`Z,G`c,G`radical>;
        fields:=[*"qcmod-v8-factored-G-fields",meta,obj[2],G`h*];
        for v in G`f do Append(~fields,v);end for;
        efr6_atomic_write_fields(path,fields);
      elif suffix eq "used_correspondences" and Type(obj) eq List then
        // v15: already a list of independent fields (see QC_read_checkpoint).
        efr6_atomic_write_fields(path,obj);
      else
        efr_atomic_write(path,obj);
      end if;
      coho_profile_end("checkpoint_" cat suffix,timer,pl gt 0);
      if pl gt 0 then printf " Wrote checkpoint %o.\n", path; end if;
    catch checkpoint_error
      if assigned F then delete F; end if;
      // Checkpoints are an optional recovery aid.  In particular, ambient
      // Hodge records can contain Magma maps that WriteObject cannot
      // serialize; this must not turn a successful computation into a
      // numerical Hodge failure.
      if pl gt 0 then
        printf " WARNING: unable to serialize optional checkpoint %o: %o\n",
          path, checkpoint_error`Object;
      end if;
    end try;
  end if;
end procedure;

function QC_read_checkpoint(prefix, suffix, pl)
  if not QC_checkpoint_enabled(prefix) then
    return false,0;
  end if;
  path:=prefix cat "_" cat suffix cat ".bin";
  try
    F:=Open(path,"r");
    obj:=ReadObject(F);
    if Type(obj) eq Tup and #obj eq 2 and obj[1] cmpeq "QCMod-independent-fields-v1" then
      fields:=[*ReadObject(F):i in [1..obj[2]]*];
      assert #fields ge 2;
      if fields[1] eq "qcmod-v8-basis-images" then
        m:=fields[2];images:=[*fields[i]:i in [3..#fields]*];
        assert #m eq 5 and #images le #m[5];
        assert &and[#row eq Degree(m[1]):row in images];
        obj:=rec<frob_basis_images_checkpoint_format|Q:=m[1],p:=m[2],N:=m[3],Nmax:=m[4],basis:=m[5],images:=images>;
      elif fields[1] eq "qcmod-v8-hodge-fields" then
        assert #fields eq 7;
        obj:=<fields[2],fields[3],fields[4],fields[5],fields[6],fields[7]>;
      elif fields[1] eq "qcmod-v14-hodge-fields" then
        assert #fields ge 8;
        identity:=<>;for i in [8..#fields] do Append(~identity,fields[i]);end for;
        obj:=<fields[2],fields[3],fields[4],fields[5],fields[6],fields[7],identity>;
      elif fields[1] eq "qcmod-v14-factored-G-fields" then
        m:=fields[2];idlen:=fields[5];assert #m eq 10 and #fields eq 5+idlen+Nrows(m[7]);
        identity:=<>;for i in [6..5+idlen] do Append(~identity,fields[i]);end for;
        R:=Parent(fields[4]);fs:=[R!fields[i]:i in [6+idlen..#fields]];
        G:=rec<V8FactoredFrobeniusRF|version:="qcmod-v8-factored-G",
          Q:=m[1],p:=m[2],N:=m[3],Nmax:=m[4],bpt:=m[5],basis:=m[6],F:=m[7],
          Z:=m[8],c:=m[9],radical:=m[10],h:=fields[4],f:=fs>;
        assert Characteristic(BaseRing(BaseRing(BaseRing(R)))) eq G`p^G`Nmax;
        obj:=<G,fields[3],identity>;
      elif fields[1] eq "qcmod-v14-plain-G-fields" then
        assert #fields ge 4;
        identity:=<>;for i in [4..#fields] do Append(~identity,fields[i]);end for;
        obj:=<fields[2],fields[3],identity>;
      elif fields[1] eq "qcmod-v8-factored-G-fields" then
        m:=fields[2];assert #m eq 10 and #fields eq 4+Nrows(m[7]);
        R:=Parent(fields[4]);fs:=[R!fields[i]:i in [5..#fields]];
        G:=rec<V8FactoredFrobeniusRF|version:="qcmod-v8-factored-G",
          Q:=m[1],p:=m[2],N:=m[3],Nmax:=m[4],bpt:=m[5],basis:=m[6],F:=m[7],
          Z:=m[8],c:=m[9],radical:=m[10],h:=fields[4],f:=fs>;
        assert Characteristic(BaseRing(BaseRing(BaseRing(R)))) eq G`p^G`Nmax;
        obj:=<G,fields[3]>;
      elif fields[1] eq "QCMod-v15-used-correspondences" then
        // v15: [* tag, v15_corr_index, EFR7 scales of the used Z, final
        // count, height limit, Ncorr, V15_Z_REDUCTION applied, reason,
        // Z_1, ..., Z_L *] (scaled Z as used; Z_l is requested number
        // v15_corr_index[l], and only l <= height limit may be processed),
        // returned as this list.
        assert #fields eq 8+#fields[2];
        obj:=fields;
      else error "Unknown independent-field QC checkpoint schema";end if;
    end if;
    delete F;
    // References keep the quotient map in one shared H1 bundle. Legacy plain
    // checkpoints are still readable. A missing/incomplete bundle is a miss.
    if Type(obj) eq Tup and #obj eq 4 and obj[1] cmpeq "qcmod-v2-h1-reference" then
      F:=Open(prefix cat "_h1_bundle.bin","r");bundle:=ReadObject(F);delete F;
      assert bundle[1] eq "qcmod-v2-h1-bundle";
      assert bundle[2]`Q eq obj[2] and bundle[2]`p eq obj[3];
      restored:=obj[4] eq 1 select bundle[2] else bundle[3];
      restored`quo_map:=bundle[4];obj:=restored;
    end if;
    if pl gt 0 then printf " Restored checkpoint %o.\n",path; end if;
    return true,obj;
  catch checkpoint_error
    if assigned F then delete F; end if;
    return false,0;
  end try;
end function;

procedure QC_write_h1_bundle(prefix,setup,ambient,pl)
  if not QC_checkpoint_enabled(prefix) then return;end if;
  assert setup`quo_map eq ambient`quo_map;
  quot:=setup`quo_map;S:=setup;A:=ambient;S`quo_map:=0;A`quo_map:=0;
  QC_write_checkpoint(prefix,"h1_bundle",<"qcmod-v2-h1-bundle",S,A,quot>,pl);
  QC_write_checkpoint(prefix,"h1_setup",<"qcmod-v2-h1-reference",setup`Q,setup`p,1>,pl);
  QC_write_checkpoint(prefix,"h1_ambient_basis",<"qcmod-v2-h1-reference",setup`Q,setup`p,2>,pl);
end procedure;

function QC_timing_enabled(path)
  return Type(path) eq MonStgElt and #path gt 0;
end function;

function QC_cohomology_checkpoints(prefix,phase,method,pl)
  // The cohomology routine validates equation, prime, integral bases, chosen
  // forms and method before restoring a pre-inverse state. Separate phases
  // avoid collisions between H1(X) and a separately recomputed H1(Y).
  if not QC_checkpoint_enabled(prefix) or method notin
      {"deferred","crt_inverse","crt_fast","crt_lifts","crt_tuned"} then
    return [* *];
  end if;
  path:=prefix cat "_" cat phase;
  // Probe files before entering routines with enormous matrices as arguments.
  // Constructing an Open exception deep inside such a call can itself be
  // expensive in Magma. A cache miss in the reader below is just a lookup.
  saved:=AssociativeArray();
  for stage in ["preinverse","inverse","inverse_selected","inverse_core",
                "inverse_topmiddle","inverse_topunits"] do
    found,value:=QC_read_checkpoint(path,stage,pl);
    saved[stage]:=<found,value>;
  end for;
  reader:=function(stage)
    return saved[stage];
  end function;
  writer:=function(stage,value)
    QC_write_checkpoint(path,stage,value,pl);
    return true;
  end function;
  return [*reader,writer*];
end function;

procedure QCInitTimingFile(path)
  if QC_timing_enabled(path) then
    F := Open(path, "w");
    fprintf F, "label\tstage\tcorrespondence\tseconds\tp\tN\tgenus\tnotes\n";
    delete F;
  end if;
end procedure;

procedure QCRecordTiming(path, label, stage, correspondence, seconds, p, N, g, notes)
  // Export cumulative per-routine timings at major completed phases.
  if stage in {"cohomology_static","h1_basis_setup","cup_product_matrix",
      "symplectic_basis","coleman_data","rational_point_search","qp_point_lifts",
      "hecke_operator","height_pairing_basis","hodge_filtration","frobenius",
      "heights_and_local_series","height_coefficients","root_finding","total"} then
    QCNativeSnapshot(stage cat "_" cat IntegerToString(correspondence));
  end if;
  if QC_timing_enabled(path) then
    // Mirror the TSV in the launcher log so an uploaded log remains useful.
    printf "EF_TIMING stage=%o correspondence=%o cpu=%o p=%o N=%o\n",
      stage,correspondence,seconds,p,N;
    F := Open(path, "a");
    fprintf F, "%o\t%o\t%o\t%o\t%o\t%o\t%o\t%o\n",
      label, stage, correspondence, seconds, p, N, g, notes;
    delete F;
  end if;
end procedure;




function QC_frob_basis_images_checkpoint(data,images)
  C:=rec<frob_basis_images_checkpoint_format | >;
  C`Q:=data`Q; C`p:=data`p; C`N:=data`N; C`Nmax:=data`Nmax;
  C`basis:=data`basis; C`images:=images;
  return C;
end function;

function QC_frob_basis_images_from_checkpoint(obj,data,g : allow_legacy:=false)
  // New checkpoints carry enough metadata to reject a reused prefix for a
  // different curve, precision, or basis.  v14: raw image lists written by the
  // first implementation carry no metadata, so they are accepted only with
  // allow_legacy (allow_unverified_restores); otherwise they are rejected and
  // the images are recomputed.
  try
    if obj`Q eq data`Q and obj`p eq data`p and obj`N eq data`N and
        obj`Nmax eq data`Nmax and obj`basis eq data`basis and
        #obj`images ge 2*g and #obj`images le #data`basis and
        &and[#row eq Degree(data`Q):row in obj`images] then
      return true,obj`images;
    end if;
    return false,[* *];
  catch checkpoint_type_error
    if allow_legacy and #obj ge 2*g then
      print "WARNING: V14_UNVERIFIED_RESTORE legacy Frobenius basis images without metadata accepted (allow_unverified_restores)";
      return true,obj;
    end if;
    return false,[* *];
  end try;
end function;

// v14 checkpoint identity. A restored per-correspondence record must come
// from the same curve, prime, basis, base point and Z (and, for Frobenius
// structures, the same N, Nmax, eta and Nhodge, since NG is derived from
// Nhodge). Dimension checks alone accepted stale records, e.g. after the
// correspondence polynomials were reordered.
function V14BasisDigest(basis)
  return <#basis,Hash(basis)>;
end function;

// Base points and eta are stored as plain sequences of rationals so that a
// copy read back from disk compares with eq against the current values.
function V14HodgeIdentity(data,Z,base_point_xy,basis_digest)
  return <"v14_hodge_identity",data`Q,data`p,
    [Rationals()|c:c in base_point_xy],Z,basis_digest>;
end function;

function V14FrobeniusIdentity(data,Z,eta,frobenius_base_point,Nhodge,basis_digest)
  return <"v14_frobenius_identity",data`Q,data`p,data`N,data`Nmax,
    [Rationals()|c:c in frobenius_base_point],Z,[Rationals()|c:c in Eltseq(eta)],
    Nhodge,basis_digest>;
end function;

// Records without identity data (written before v14, or supplied by a driver)
// are accepted only with allow_unverified, with a warning.
// v15: hint is appended to the mismatch error (e.g. how Z was chosen).
function V14RestoreIdentityOK(saved_identity,expected,what,allow_unverified : hint:="")
  if saved_identity cmpeq 0 then
    if allow_unverified then
      printf "WARNING: V14_UNVERIFIED_RESTORE %o has no identity data; accepted because allow_unverified_restores is true\n",what;
      return true;
    end if;
    error Sprintf("V14_RESTORE_IDENTITY: %o has no identity data. Recompute it, or pass allow_unverified_restores:=true to accept it unchecked.",what);
  end if;
  ok:=false;
  try
    // eq rather than cmpeq: a record read back from disk may live in a
    // different but compatible parent; incompatible parents raise and fail.
    ok:=#saved_identity eq #expected and
      &and[saved_identity[i] eq expected[i]:i in [1..#expected]];
  catch identity_error
    ok:=false;
  end try;
  if not ok then
    error Sprintf("V14_RESTORE_IDENTITY: %o was computed for different inputs (curve, prime, basis, base point, Z, eta or precision)%o",what,hint);
  end if;
  return true;
end function;

procedure V14CheckSuppliedStatic(S,Q,p,N,what,allow_unverified)
  ok:=false;
  try ok:=S`Q eq Q and S`p eq p; catch identity_error ok:=false; end try;
  if not ok then
    error Sprintf("V14_RESTORE_IDENTITY: supplied %o is for a different curve or prime",what);
  end if;
  // The static and setup stages are exact and do not depend on N (Coleman
  // data is rebuilt at the run's N), so a different N is only reported.
  sameN:=false;
  try sameN:=S`N eq N; catch identity_error sameN:=false; end try;
  if not sameN then
    printf "V14_NOTE supplied %o was built at a different N; reusing its N-independent data\n",what;
  end if;
end procedure;

// v15: dependent correspondences. Everything after Z is linear in Z (Hodge
// eta/beta/gamma, the Frobenius bottom row, transports, local heights, the
// height-pairing rows). So if Z_l = sum_{i<l} c_i Z_i modulo p^M with
// p-integral c_i, then F_l and the height rows of Z_l are the same
// combination of earlier ones within the certified precision: Z_l adds no
// root constraint and no independent pairing check. Dropping a QC function
// is always sound (the common zero set can only grow); this test says when
// nothing is lost. A Q_p-relation with a non-integral c_i does NOT count:
// F_l then carries digits that the earlier functions lack.
V15CorrespondenceSpanRF:=recformat<precision,count,rank,rank_mod_p,exponents,
  in_span,coefficients,kept>;

function V15PadicValuation(x,p,M)
  return IsZero(x) select M else Valuation(Integers()!x,p);
end function;

// A p-integral rational 2g x 2g matrix as a vector over Z/p^M. Denominators
// prime to p are p-adic units, so no scaling is needed beyond p-integrality.
function V15FlattenCorrespondence(Z,p,R)
  entries:=[Rationals()!c:c in Eltseq(Z)];
  if exists{c:c in entries|c ne 0 and Valuation(c,p) lt 0} then
    error "V15_CORRESPONDENCE_RANK: correspondence is not p-integral";
  end if;
  return Vector(R,[R!c:c in entries]);
end function;

// Echelon form of the rows over R=Z/p^M with minimal-valuation pivoting:
// rows b_1..b_s, pivot columns c_j, b_k[c_j]=0 for j<k, and
// v(b_j[c_j]) = min v(b_j) = e_j < M. Hence p^(M-e_j)*b_j = 0, the row
// module is the direct sum of the R*b_j = Z/p^(M-e_j), the e_j are the
// exponents of its elementary divisors, and T expresses b_j in the rows.
function V15PadicEchelon(rows,p,M)
  R:=Integers(p^M); m:=#rows;
  if m eq 0 then return [* *]; end if;
  X:=Matrix(R,[Eltseq(v):v in rows]); T:=IdentityMatrix(R,m);
  basis:=[* *];
  for k in [1..m] do
    found:=false; e:=0; c:=0; r:=0;
    while not found and e lt M do
      // All remaining entries are 0 mod p^e, so the first entry that is
      // nonzero mod p^(e+1) has valuation exactly e: a global minimum.
      Y:=ChangeRing(RowSubmatrix(X,k,m-k+1),Integers(p^(e+1)));
      for i in [1..m-k+1] do
        c:=Depth(Y[i]);
        if c gt 0 then found:=true; r:=k+i-1; break; end if;
      end for;
      if not found then e+:=1; end if;
    end while;
    if not found then break; end if;  // the remaining rows are 0 mod p^M
    SwapRows(~X,k,r); SwapRows(~T,k,r);
    assert V15PadicValuation(X[k,c],p,M) eq e;
    uinv:=(R!((Integers()!X[k,c]) div p^e))^-1;
    for i in [k+1..m] do
      if not IsZero(X[i,c]) then
        f:=R!((Integers()!X[i,c]) div p^e)*uinv;
        AddRow(~X,-f,k,i); AddRow(~T,-f,k,i);
        assert IsZero(X[i,c]);
      end if;
    end for;
    Append(~basis,<c,e,X[k],T[k],uinv>);
  end for;
  return basis;
end function;

// Decides w in span(basis) exactly: at c_j only b_j among b_j..b_s is
// nonzero, so its coefficient is forced modulo p^(M-e_j), which is all
// that matters since p^(M-e_j)*b_j = 0. Returns the coefficients of w in
// the rows that produced the basis (m of them).
function V15PadicReduce(basis,w,m,p,M)
  R:=Integers(p^M); w:=Vector(R,Eltseq(w));
  coefficients:=[R|0:i in [1..m]];
  for b in basis do
    c:=b[1]; e:=b[2];
    if IsZero(w[c]) then continue; end if;
    if V15PadicValuation(w[c],p,M) lt e then return false,coefficients; end if;
    f:=R!((Integers()!w[c]) div p^e)*b[5];
    w-:=f*b[3];
    coefficients:=[coefficients[i]+f*b[4][i]:i in [1..m]];
    assert IsZero(w[c]);
  end for;
  return IsZero(w),coefficients;
end function;

function V15BalancedResidue(x,p,M)
  n:=Integers()!x;
  return n gt p^M div 2 select n-p^M else n;
end function;

// For each l, is Z_l in the Z_p-span of Z_1..Z_{l-1} modulo p^M? That span
// equals the span of the earlier KEPT ones (those not in the span of their
// predecessors), so the basis is rebuilt only when one is kept. Every
// positive verdict carries coefficients that are re-checked exactly.
function V15CorrespondenceSpan(Zs,p,M)
  assert IsPrime(p) and M ge 1;
  R:=Integers(p^M);
  vectors:=[V15FlattenCorrespondence(Z,p,R):Z in Zs];
  in_span:=[Booleans()|]; coefficients:=[* *]; kept:=[Integers()|];
  basis:=[* *];
  for l in [1..#vectors] do
    ok,c:=V15PadicReduce(basis,vectors[l],#kept,p,M);
    if ok then
      full:=[R|0:i in [1..l-1]];
      for t in [1..#kept] do full[kept[t]]:=c[t]; end for;
      combination:=Parent(vectors[l])!0;
      for i in [1..l-1] do combination+:=full[i]*vectors[i]; end for;
      assert combination eq vectors[l];
      Append(~in_span,true);
      Append(~coefficients,[V15BalancedResidue(a,p,M):a in full]);
    else
      Append(~in_span,false); Append(~coefficients,[Integers()|]);
      Append(~kept,l);
      basis:=V15PadicEchelon([vectors[i]:i in kept],p,M);
    end if;
  end for;
  exponents:=[Integers()|b[2]:b in basis];
  return rec<V15CorrespondenceSpanRF|precision:=M,count:=#Zs,rank:=#basis,
    rank_mod_p:=#[e:e in exponents|e eq 0],exponents:=exponents,
    in_span:=in_span,coefficients:=coefficients,kept:=kept>;
end function;

// Generic height-pairing rows come in blocks of nks (one per non-base known
// point) per processed correspondence. Renumber 1-based rows after dropping
// correspondences; a row of a dropped correspondence is an error.
function V15RemapHoldoutRows(rows,dropped,nks)
  assert nks gt 0;
  out:=[Integers()|];
  for r in rows do
    l:=(r-1) div nks+1;
    if l in dropped then
      error Sprintf("V15_CORRESPONDENCE_RANK: height_pairing_holdout_rows entry %o belongs to correspondence %o, which skip_dependent_correspondences drops; choose rows of a kept correspondence or a whole-point holdout",r,l);
    end if;
    Append(~out,r-nks*#[d:d in dropped|d lt l]);
  end for;
  return out;
end function;

procedure V15PrintCorrespondenceSpan(S,p,skip)
  printf "V15_CORRESPONDENCE_RANK rank=%o count=%o precision=%o rank_mod_p=%o exponents=%o in_earlier_span=%o skip_dependent=%o\n",
    S`rank,S`count,S`precision,S`rank_mod_p,S`exponents,S`in_span,skip;
  for l in [1..S`count] do
    if S`in_span[l] then
      printf "V15_CORRESPONDENCE_RANK correspondence=%o in_span_of_earlier=true coefficients=%o modulo=%o^%o\n",
        l,S`coefficients[l],p,S`precision;
    end if;
  end for;
end procedure;


function QC_exact_basis_block_matches(data_basis,saved_basis,first_index)
  // A Coleman-data basis is a typed sequence of RSpace elements, whereas the
  // separately checkpointed basis0/basis1 objects are sequences of coefficient
  // sequences.  Comparing the outer sequences directly raises "Incompatible
  // sequences" in Magma even when every polynomial coefficient is identical.
  // Compare coefficient-by-coefficient after coercion to the exact parent used
  // by the Coleman-data basis.
  if first_index lt 1 or #data_basis lt first_index+#saved_basis-1 then
    return false;
  end if;
  for i:=1 to #saved_basis do
    data_vector:=Eltseq(data_basis[first_index+i-1]);
    saved_vector:=saved_basis[i];
    if #data_vector ne #saved_vector then
      return false;
    end if;
    for j:=1 to #data_vector do
      try
        saved_entry:=Parent(data_vector[j])!saved_vector[j];
      catch coercion_error
        return false;
      end try;
      if data_vector[j] ne saved_entry then
        return false;
      end if;
    end for;
  end for;
  return true;
end function;


function QC_explicit_base_point_supplied(base_point)
  // The public sentinel is the scalar 0.  A coordinate pair such as [0,0]
  // is an explicit point, even though Magma's IsZero([0,0]) returns true.
  return Type(base_point) eq SeqEnum and #base_point eq 2;
end function;


function QC_local_points_equal(P1,P2)
  // Magma records do not support equality, even when they have the same
  // recformat.  Check the intrinsic point coordinates instead.  Keeping this
  // comparison here also lets old serialized transport checkpoints be reused
  // after the QC driver record itself has been reloaded.
  try
    return P1`inf eq P2`inf and P1`x eq P2`x and P1`b eq P2`b;
  catch point_comparison_error
    return false;
  end try;
end function;


function QC_hodge_hybrid_ambient_matches(H,data,base_point_xy,N)
  // Lean hybrid-Hodge checkpoints do not retain the function-field place,
  // but they do retain its exact x and W0-basis evaluations.  Checking those
  // values prevents a costly ambient normalized at one rational base point
  // from being reused at another.
  try
    if H`Q ne data`Q or H`g ne data`g or H`basis ne data`basis or
        H`prec lt N or H`x_bpt ne base_point_xy[1] then
      return false;
    end if;
    d:=Degree(data`Q);
    if #H`b0_bpt ne d then return false; end if;
    for i:=1 to d do
      expected:=RationalField()!0;
      for j:=1 to d do
        expected +:= Evaluate(data`W0[i,j],base_point_xy[1])*
          base_point_xy[2]^(j-1);
      end for;
      if H`b0_bpt[i] ne expected then return false; end if;
    end for;
    return true;
  catch checkpoint_type_error
    return false;
  end try;
end function;


function QC_cyclic_basis_from_vectors(E1_vectors,Tq_small,Ncurrent:
    coefficient_bound:=0,printlevel:=0)
  // A single rational-point logarithm need not be a cyclic vector for Tq.
  // Search the projective lines generated by the available logarithms, plus
  // a deterministic Vandermonde family.  This preserves the original basis
  // convention while avoiding a false failure when a small combination is
  // cyclic.  Candidate determinants are compared at one common precision.
  if #E1_vectors eq 0 then
    return false,0,[],Ncurrent,[],Ncurrent;
  end if;
  g:=Ncols(Tq_small);
  K0:=BaseRing(Parent(E1_vectors[1]));
  p:=Prime(K0);
  common_precision:=Minimum([Ncurrent] cat
    [minprec(v):v in E1_vectors]);
  if common_precision le 0 then
    return false,0,[],common_precision,[],common_precision;
  end if;
  K:=pAdicField(p,common_precision);
  V:=VectorSpace(K,g);
  vectors:=[V![K!c:c in Eltseq(v)]:v in E1_vectors];
  T:=ChangeRing(Tq_small,K);
  n:=#vectors;
  bound:=IsZero(coefficient_bound) select p-1 else coefficient_bound;
  coefficient_values:=[];
  for c:=1 to bound do
    Append(~coefficient_values,c);
    Append(~coefficient_values,-c);
  end for;
  candidates:=[];

  for i:=1 to n do
    coeffs:=[Integers()|0:j in [1..n]];
    coeffs[i]:=1;
    Append(~candidates,coeffs);
  end for;
  for i:=1 to n do
    for j:=i+1 to n do
      for c in coefficient_values do
        coeffs:=[Integers()|0:k in [1..n]];
        coeffs[i]:=1; coeffs[j]:=c;
        if coeffs notin candidates then Append(~candidates,coeffs); end if;
      end for;
    end for;
  end for;
  if n gt 2 then
    for c in [0] cat coefficient_values do
      coeffs:=[Integers()|c^(j-1):j in [1..n]];
      if coeffs notin candidates then Append(~candidates,coeffs); end if;
    end for;
  end if;

  found:=false;
  best_vector:=V!0;
  best_basis:=[];
  best_val:=common_precision;
  best_coeffs:=[Integers()|];
  for coeffs in candidates do
    v:=V!0;
    for j:=1 to n do v +:= (K!coeffs[j])*vectors[j]; end for;
    rows:=[Eltseq(v*(T^i)):i in [0..g-1]];
    basis_i:=Matrix(K,rows);
    det_i:=Determinant(basis_i);
    val_i:=IsZero(det_i) select common_precision
      else Integers()!Valuation(det_i);
    if printlevel gt 1 then
      printf " Cyclic-basis candidate coefficients=%o determinant_valuation=%o precision=%o.\n",
        coeffs,val_i,common_precision;
    end if;
    if val_i lt best_val then
      found:=true;
      best_vector:=v;
      best_basis:=[Eltseq(basis_i[i]):i in [1..g]];
      best_val:=val_i;
      best_coeffs:=coeffs;
      // Tq and the tested vectors are integral in the QC applications, so a
      // unit determinant is optimal and no later candidate can improve it.
      if best_val eq 0 then break; end if;
    end if;
  end for;
  if printlevel gt 0 then
    if found then
      printf " Cyclic-basis search accepted coefficients=%o determinant_valuation=%o precision=%o candidates=%o.\n",
        best_coeffs,best_val,common_precision,#candidates;
    else
      printf " Cyclic-basis search found no determinant known below precision %o after %o candidates.\n",
        common_precision,#candidates;
    end if;
  end if;
  return found,best_vector,best_basis,best_val,best_coeffs,
    common_precision;
end function;


function QC_exact_ambient_cyclic_conditioning(Tq_small,p:
    coefficient_bound:=0,search_precision:=100,printlevel:=0)
  // Tq_small is an exact rational matrix.  Search for a rational cyclic
  // generator, using high-precision Q_p arithmetic only to rank candidates by
  // conditioning.  The winning determinant and inverse are then recomputed
  // exactly over Q.  This distinguishes "determinant invisible at the current
  // working precision" from "non-cyclic" and quantifies the real loss caused
  // by the inverse power-basis matrix.
  QQ:=RationalField();
  T:=ChangeRing(Tq_small,QQ);
  g:=Ncols(T);
  bound:=IsZero(coefficient_bound) select p-1 else coefficient_bound;
  coefficient_values:=[];
  for c:=1 to bound do
    Append(~coefficient_values,c);
    Append(~coefficient_values,-c);
  end for;
  candidates:=[];
  for i:=1 to g do
    coeffs:=[Integers()|0:j in [1..g]]; coeffs[i]:=1;
    Append(~candidates,coeffs);
  end for;
  for i:=1 to g do
    for j:=i+1 to g do
      for c in coefficient_values do
        coeffs:=[Integers()|0:k in [1..g]];
        coeffs[i]:=1; coeffs[j]:=c;
        Append(~candidates,coeffs);
      end for;
    end for;
  end for;
  if g gt 2 then
    for c in [0] cat coefficient_values do
      Append(~candidates,[Integers()|c^(j-1):j in [1..g]]);
    end for;
  end if;

  K:=pAdicField(p,search_precision);
  TK:=ChangeRing(T,K);
  VK:=VectorSpace(K,g);
  orbit_matrices:=[* *];
  for j:=1 to g do
    ej:=Basis(VK)[j];
    Append(~orbit_matrices,
      Matrix(K,[Eltseq(ej*(TK^i)):i in [0..g-1]]));
  end for;

  found:=false;
  best_coeffs:=[Integers()|];
  best_det_val:=search_precision;
  best_inverse_min_val:=-search_precision;
  tested:=0;
  for coeffs in candidates do
    tested +:= 1;
    C:=ZeroMatrix(K,g,g);
    for j:=1 to g do
      if coeffs[j] ne 0 then C +:= (K!coeffs[j])*orbit_matrices[j]; end if;
    end for;
    detC:=Determinant(C);
    if not IsZero(detC) then
      det_val:=Integers()!Valuation(detC);
      inverse_min_val:=Integers()!minval(C^(-1));
      if not found or inverse_min_val gt best_inverse_min_val or
          (inverse_min_val eq best_inverse_min_val and
           det_val lt best_det_val) then
        found:=true;
        best_coeffs:=coeffs;
        best_det_val:=det_val;
        best_inverse_min_val:=inverse_min_val;
        if printlevel gt 0 then
          printf " Exact cyclic diagnostic improved: candidate=%o determinant_valuation=%o inverse_minimum_valuation=%o tested=%o.\n",
            coeffs,det_val,inverse_min_val,tested;
        end if;
      end if;
      if best_inverse_min_val ge 0 then break; end if;
    end if;
    if printlevel gt 0 and tested mod 250 eq 0 then
      printf " Exact cyclic diagnostic progress: tested=%o/%o best_det=%o best_inverse_min=%o.\n",
        tested,#candidates,best_det_val,best_inverse_min_val;
    end if;
  end for;
  if not found then
    return false,0,[],search_precision,-search_precision,[],tested;
  end if;

  VQ:=VectorSpace(QQ,g);
  vQ:=VQ!best_coeffs;
  CQ:=Matrix(QQ,[Eltseq(vQ*(T^i)):i in [0..g-1]]);
  detQ:=Determinant(CQ);
  assert not IsZero(detQ);
  exact_det_val:=Integers()!Valuation(detQ,p);
  exact_inverse_min_val:=Integers()!minvalp(CQ^(-1),p);
  assert exact_det_val eq best_det_val;
  assert exact_inverse_min_val eq best_inverse_min_val;
  return true,vQ,[Eltseq(CQ[i]):i in [1..g]],exact_det_val,
    exact_inverse_min_val,best_coeffs,tested;
end function;


function QC_saturated_equivariant_bilinear_basis(Tq_small,p:
    printlevel:=0)
  // Construct the integral lattice of symmetric bilinear forms B satisfying
  //       T B = B T^t.
  // For a regular Hecke action this space has dimension g.  Working with its
  // p-saturated lattice avoids the discriminant/index loss of a cyclic power
  // basis.  Its flattened reductions remain independent modulo p.
  QQ:=RationalField(); ZZ:=IntegerRing();
  T:=ChangeRing(Tq_small,QQ);
  g:=Nrows(T);
  assert Ncols(T) eq g;
  pair_index:=ZeroMatrix(ZZ,g,g);
  pairs:=[];
  count:=0;
  for i:=1 to g do
    for j:=i to g do
      count +:= 1;
      pair_index[i,j]:=count; pair_index[j,i]:=count;
      Append(~pairs,<i,j>);
    end for;
  end for;
  m:=count;
  equations:=[];
  for i:=1 to g do
    for j:=1 to g do
      row:=[QQ|0:k in [1..m]];
      for k:=1 to g do
        row[pair_index[k,j]] +:= T[i,k];
        row[pair_index[i,k]] -:= T[j,k];
      end for;
      Append(~equations,row);
    end for;
  end for;
  equation_matrix:=Matrix(QQ,equations);
  solution_space:=Nullspace(Transpose(equation_matrix));
  if Dimension(solution_space) ne g then
    error Sprintf(
      "Expected %o symmetric T-equivariant bilinear forms, found %o",
      g,Dimension(solution_space));
  end if;
  // Start with primitive integral representatives of the rational nullspace.
  // Saturate only at p: whenever a nonzero F_p-combination of the current
  // rows vanishes modulo p, divide that integral combination by p and replace
  // a participating row.  This enlarges the lattice by index p.  Iteration
  // stops exactly when its reduction has full row rank, i.e. when the lattice
  // is p-saturated.  It is substantially faster than a global Smith form on
  // the large rational coefficients produced by X_ns^+(23).
  integer_row_sequences:=[];
  for v in Basis(solution_space) do
    entries:=Eltseq(v);
    denominator:=LCM([Denominator(c):c in entries]);
    integer_entries:=[ZZ!(denominator*c):c in entries];
    row_val:=Minimum([Valuation(c,p):c in integer_entries | c ne 0]);
    if row_val gt 0 then
      integer_entries:=[c div p^row_val:c in integer_entries];
    end if;
    Append(~integer_row_sequences,integer_entries);
  end for;
  saturated_rows:=Matrix(ZZ,integer_row_sequences);
  saturation_steps:=0;
  Fp:=FiniteField(p);
  repeat
    reduced_rows:=ChangeRing(saturated_rows,Fp);
    reduced_rank:=Rank(reduced_rows);
    if reduced_rank eq g then break; end if;
    dependencies:=Nullspace(reduced_rows);
    assert Dimension(dependencies) gt 0;
    dependency:=Basis(dependencies)[1];
    coefficients:=[ZZ!(Integers()!dependency[i]):i in [1..g]];
    replacement_index:=Index([c ne 0:c in coefficients],true);
    assert replacement_index gt 0;
    new_row:=[ZZ|0:j in [1..m]];
    for i:=1 to g do
      if coefficients[i] ne 0 then
        for j:=1 to m do
          new_row[j] +:= coefficients[i]*saturated_rows[i,j];
        end for;
      end if;
    end for;
    assert &and[IsDivisibleBy(c,p):c in new_row];
    for j:=1 to m do
      saturated_rows[replacement_index,j]:=new_row[j] div p;
    end for;
    saturation_steps +:= 1;
    if saturation_steps gt 10000 then
      error "p-saturation of the equivariant bilinear lattice exceeded 10000 steps";
    end if;
    if printlevel gt 0 and saturation_steps mod 10 eq 0 then
      printf " Equivariant bilinear p-saturation: steps=%o current_mod_%o_rank=%o/%o.\n",
        saturation_steps,p,reduced_rank,g;
    end if;
  until false;
  assert IsZero(equation_matrix*
    Transpose(ChangeRing(saturated_rows,QQ)));
  assert Rank(ChangeRing(saturated_rows,FiniteField(p))) eq g;

  bilinear_basis:=[* *];
  for r:=1 to g do
    B:=ZeroMatrix(ZZ,g,g);
    for index:=1 to m do
      i:=pairs[index,1]; j:=pairs[index,2];
      B[i,j]:=saturated_rows[r,index];
      B[j,i]:=saturated_rows[r,index];
    end for;
    assert ChangeRing(T,QQ)*ChangeRing(B,QQ) eq
      ChangeRing(B,QQ)*Transpose(ChangeRing(T,QQ));
    Append(~bilinear_basis,B);
  end for;
  if printlevel gt 0 then
    max_bits:=Maximum([0] cat
      [#IntegerToString(Abs(c)):c in Eltseq(saturated_rows) | c ne 0]);
    printf " Saturated equivariant bilinear basis: dimension=%o coordinates=%o mod_%o_rank=%o saturation_steps=%o max_decimal_digits=%o.\n",
      g,m,p,Rank(ChangeRing(saturated_rows,FiniteField(p))),
      saturation_steps,max_bits;
  end if;
  return bilinear_basis,saturated_rows;
end function;


function QC_E1_tensor_E2_equivariant(Phi,betafil,bilinear_basis,data)
  S:=BaseRing(Phi); g:=data`g;
  E1:=Vector(S,[Phi[i,1]:i in [2..g+1]]);
  E2:=Vector(S,[Phi[2*g+2,g+1+j]-betafil[j]:j in [1..g]]);
  return Vector(S,#bilinear_basis,
    [DotProduct(E1*ChangeRing(B,S),E2):B in bilinear_basis]);
end function;


load "proof_assembly/recovery_reuse.m";
load "precision_accounting/audited_certificates.m";

function QC_admissible_Z_basis(g)
  // Z-basis (hence Z_p-basis, with p-integral entries) of the saturated lattice
  // of integer matrices satisfying (b)-(d) of [BDM+19, 4.4] for the standard
  // symplectic cup product: antisymmetric, zero non-holomorphic block, and
  // sum_i Z[i,g+i] = 0.
  B := [];
  for i in [1..2*g] do
    for j in [i+1..2*g] do
      if (i gt g and j gt g) or j eq g+i then continue; end if;
      E := ZeroMatrix(Rationals(),2*g,2*g); E[i,j] := 1; E[j,i] := -1; Append(~B,E);
    end for;
  end for;
  for i in [2..g] do
    E := ZeroMatrix(Rationals(),2*g,2*g);
    E[1,g+1] := 1; E[g+1,1] := -1; E[i,g+i] := -1; E[g+i,i] := 1; Append(~B,E);
  end for;
  return B;
end function;

function QCModAffine(Q, p : N := 15, prec := 2*N, basis0 := [], basis1 := [], basis2 := [], 
    number_of_correspondences := 0, printlevel := 0, debug := false, base_point := 0, 
    frobenius_backend := "auto", hecke_prime := 0, hecke_holomorphic_operators := [], hecke_holomorphic_provider := 0,
    hecke_minimal_polynomial := 0,
    unit_root_splitting := false, eqsplit := 0,
    splitting_kernel_dimension := -1, splitting_exact_first := true, allow_unverified_restores := false,
    skip_dependent_correspondences := false, recovery_reuse := false,
  height_coeffs := [], rho := 0, use_log_basis := false, polys:=[],
    reduce_correspondences := true,
    number_of_height_correspondences := 0,
    height_pairing_basis_method := "auto",
    height_pairing_operators := [* *], height_pairing_min_precision := 3,
    height_pairing_min_heldout := 0, height_pairing_holdout_rows := [],
    height_pairing_holdout_points := [], height_pairing_training_points := [],
    height_pairing_adaptive_holdout := false,
    recovery_legacy_height_partition := [* *],
    away_height_function := 0, height_pairing_max_points := 2,
    target_values_list := [* *], rational_points := [],
    qp_skip_disk_indices := [], qp_skip_affine_residues := [],
    qp_only_good_disks := false,
    qp_allow_expensive_minpoly_lift := true,
    qp_max_lift_attempts := 4,
    hodge_method := "hybrid", hodge_split := false, hodge_fallback_split := true,
    hodge_validate := false, hodge_guard_digits := 5,
    hodge_reuse_ambient := true,
    precomputed_hodge_ambient := 0, precomputed_hodge_hybrid_ambient := 0,
    precomputed_hodge_correspondences := [* *],
    cup_product_split := 0, share_cup_hodge_local_expansions := true,
    precomputed_cpm := 0, precomputed_cohomology_static := 0,
    precomputed_cohomology_setup := 0, precomputed_h1_ambient_basis := 0,
    precomputed_data := 0, precomputed_frob_basis_images := 0,
    precomputed_frob_ambient := 0,
    precomputed_frobenius_structures := [* *],
    automatic_bases := true, balance_bases := true, reduce_basis_heights := true,
    balance_repair := true, balance_multimodular_kernel := true,
    cohomology_linear_algebra_method := "deferred",
    cohomology_prepared_residues := true, cohomology_profile := false,
    validate_cohomology_linear_algebra := false,
    cohomology_finite_validation_method := "local",
    cohomology_lattice_saturation := "p_local",
    cohomology_shortening_digits := 192,
    upgrade_legacy_h1_setup := true,
    reuse_h1y_setup := true, validate_h1y_setup_reuse := true,
    coleman_reduction_method := "prepared",
    frobenius_zf_method := "packed",
    frobenius_reduction_method := "prepared",
    frob_transport_method := "cached", frob_validate := false,
    transport_contraction_method := "batched",
    transport_basis_evaluation := "modular",
    height_algebra_method := "auto", height_algebra_validate := false,
    height_algebra_inverse_method := "", height_algebra_inverse_digits := 0,
    frobenius_algebra_method := "auto", frobenius_fused_method := "auto",
    frobenius_factored := true, frobenius_reuse_boundary := true,
    frob_reuse_ambient := true,
    hodge_max_prec := 30, checkpoint_prefix := "", resume_checkpoint_prefix := "",
    algebra_resume_checkpoint_prefix := "",
    hecke_resume_checkpoint_prefix := "", mixed_work_N := 0, mixed_min_Ncurrent := 0, v2_prefix:="",
    stop_at_precision_switch := false,
    timing_file := "", timing_label := "",
    qc_series_sample_file := "", qc_series_sample_correspondence := 0,
    qc_series_sample_disk := 0, qc_series_sample_precision := 8,
    qc_zeroes_output_file := "", qc_zeroes_text_file := "");
//nice_correspondences := [], away_contributions := [0], 

// INPUT
//  * Q is a bivariate polynomial with integer coefficients, defining a smooth affine plane curve
//    such that its smooth projective model X and J = Jac(X) satisfy
//    * rk(J/Q) = g(X) 
//    * J has RM over Q
//    These conditions are not checked!
//  * p is a prime of good reduction, satisfying some additional Tuitman conditions (these
//    are checked).
//
//  OPIONAL PARAMETERS
//  * N is the p-adic precision used in the computations
//  * prec is the t-adic precision used for power series computations
//  * basis0 is a basis of the holomorphic differentials
//  * basis1 is a set of g independent meromorphic differentials s.t. basis0 and basis1
//     generate H^1_dR(X).
//  * Together with basis0, basis1, the sequence basis2 forms a basis of H^1_dR(U), where 
//    U is the affine patch we work on (bad disks removed).
//  * number_of_correspondences is the number of quadratic Chabauty functions used for
//    finding the rational points. The default is Min(2,rho-1); increase this
//    if the returned affine result still contains unresolved candidates. 
//  * printlevel determines how much information is printed during the computation. 
//  * debug is a boolean determining whether some additional checks should be performed.
//  * if debug is true, some additional checks and included and additional information is
//    printed 
//  * base_point is a pair [x,y] specifying a rational point on X to be used as a base
//    point for Abel Jacobi. If base_point = 0, the first good affine rational point found
//    is used.
//  * hecke_prime is a prime number q such that the Hecke operator Tq is used to construct
//    nice correspondences and (if use_log_basis is false) a basis of the bilinear pairings.
//    If hecke_prime is 0, we use q=p. The automatic height fit does not require
//    powers of Tq to generate the full Hecke algebra. Constructing enough nice
//    correspondences is a separate requirement.
//  * hecke_minimal_polynomial (v16, default 0): a polynomial over Q, for example
//    the minimal polynomial of T_q computed from modular symbols. When supplied,
//    the recognised Tq must satisfy it modulo p^Ncorr (up to the loss forced by
//    denominators of Tq); see QCHeckeMinimalPolynomialCertificate. The line
//    HECKE_MINPOLY_CERTIFICATE records the check and a failure stops the run.
//    This ties the Frobenius-derived operator to the operator whose
//    away-from-p local heights the polys were chosen to annihilate.
//  * reduce_correspondences (v15, default true): when q = p, the recognised
//    Tq is provably not the true Hecke operator (non-integral trace, or a
//    minimal polynomial of degree > g) and neither ALT2_HEIGHT_ALGEBRA nor
//    EFR8_GLOBAL_ALGEBRA certified the v14 Z, each nice correspondence Z is
//    replaced by its balanced residue modulo p^Ncorr with trace zero restored
//    exactly (V15_Z_REDUCTION line). Z is only certified to O(p^Ncorr), so
//    certified precisions are unchanged; exact entry sizes shrink. Hodge and
//    Frobenius checkpoints carry Z in their identity, so records written with
//    the v14 Z are refused; pass false to reproduce it (e.g. to reuse them).
//    v15: whether Z is reduced also depends, through the ALT2/EFR8 decisions,
//    on height_algebra_method, frobenius_algebra_method, the amortization
//    counts (number_of_correspondences, number_of_height_correspondences,
//    skip_dependent_correspondences, height_pairing_max_points and
//    height_pairing_training_points); changing any of them can change Z, and
//    hence refuse records from another run.
//  * balance_repair (v15, default true). The balancing of the integral bases
//    at p (balance_bases) tracks e = v_p(det) of its transformation. Where
//    v14 ended with e <> 0 although W0 is p-unimodular, its p-integrality
//    certificate failed and it fell back to the unbalanced bases. v15 then
//    repairs e (a p-saturated height reduction, else one rerun preferring
//    p-unit pivots) and certifies the result exactly as before; if that
//    fails it falls back as v14 did. So charts which fell back in v14 now
//    get different (balanced) bases when the repair succeeds, and possibly
//    different intermediate precision. Their v14 checkpoints from the
//    cohomology stage on depend on the bases: a v14 prefix stops the run
//    with V15_CHECKPOINT_CONTEXT at the H1 stage (use a fresh
//    checkpoint_prefix, or balance_repair:=false). Only a supplied v14
//    static, setup or data cache keeps the v14 bases. Charts on which v14 balanced
//    get identical bases and reuse their checkpoints.
//    false reproduces the v14 bases; it has its own model checkpoint context.
//    balance_multimodular_kernel (v15, default true) computes each balancing
//    kernel modulo primes with an exact certificate; false uses Magma's
//    Nullspace. The kernels, hence the bases, are identical either way.
//  * if use_log_basis is false, we determine a basis of bilinear pairings as the dual
//    basis of the E1\otimes E2-basis for sufficiently many rational points on X. Otherwise we
//    use a basis given by products of logs (i.e. single integrals of holomorphic forms). 
//    The latter is necessary if there are not enough rational points on X.
//  * height_coeffs specifies the coefficient of the height pairing in terms of a basis of
//    bilinear pairings as in use_log_basis.
//  * height_pairing_basis_method selects "auto", "cyclic", or "equivariant"
//    when use_log_basis is false. "auto" and "equivariant" construct the full
//    finite-precision space of symmetric B satisfying T B = B T^t. Its inferred
//    dimension, not the genus, determines how many height equations are needed.
//    "cyclic" explicitly requests the old power-basis path.
//  * height_pairing_operators optionally adds Hecke matrices in THE SAME de Rham
//    holomorphic basis as Tq_small, certified at least to Ncorr. Modular-symbol
//    matrices in an unidentified basis must not be supplied here.
//  * height_pairing_min_precision is the required basis/check precision (default 3).
//    height_pairing_min_heldout requests a minimum count of unused equations.
//    height_pairing_holdout_rows reserves 1-based observation indices before
//    rank selection; the default is no prescribed holdout. Every unused equation
//    is checked, even after full rank is reached.
//  * height_pairing_holdout_points reserves every height observation at each
//    listed affine rational point, and requires these points to be observed.
//  * height_pairing_training_points is an optional strict whitelist of non-base
//    training points. All observations elsewhere are held out, across every Z.
//  * height_pairing_max_points (default 2) bounds the number of non-base points
//    whose rows may be used to fit the pairing; the others are whole-point
//    checks. v14: 0 removes the bound and selects independent rows at any
//    points, as the earlier generic fit did. Needed when
//    (number of independent nice correspondences) * 2 < pairing dimension,
//    e.g. X_ns^+(17) at p=31: dimension 6, only 2 independent correspondences.
//  * height_pairing_adaptive_holdout freezes the first full-rank, sufficiently
//    precise fit using all observed non-base points, then reserves the next
//    whole independent correspondence. Its observations never enter the fit.
//    Both requested correspondence counts remain unchanged until the holdout
//    passes, preserving the algebra/cache family; root finding then uses the
//    processed prefix. Requires max_points=0 and empty explicit partitions.
//    recovery_legacy_height_partition is a checked migration contract for
//    complete local results from the previous point partition, not a waiver
//    of mathematical input or precision identity checks.
//  * hecke_resume_checkpoint_prefix optionally locates the saved Hecke result
//    independently of the height algebra (a restored result need not have
//    been copied into the algebra's newer namespace). The empty default
//    preserves the previous algebra_resume_checkpoint_prefix behavior.
//  * away_height_function(l,P) supplies the SUM of local heights away from p
//    for correspondence l and rational point P, normalized to zero at the base.
//    The height-fit right hand side is h_p(P)+away_height_function(l,P).
//    Its own p-adic precision is propagated. target_values_list must separately
//    contain a justified superset of these values for the root search.
//    Only the certified generic fitting path accepts these options.
//  * qp_only_good_disks omits all finite r(x)=0 disks before point lifting
//    and retains every good affine disk. Infinite disks are already omitted.
//    For a covering computation, certify that another patch covers omissions.
//    This bundle-only option defaults to false.
//  * qp_skip_affine_residues identifies omitted finite bad disks by (x,y)
//    modulo p. Every requested residue is checked; disc-good disks cannot be
//    skipped through this option. Omitted disks still need another patch.
//  * target_values_list optionally gives one sequence of allowed away-height
//    target values per correspondence.  The root stage solves F_k = target
//    for every supplied target.  The default empty list preserves the usual
//    behavior F_k = 0 for every correspondence.
//  * qp_skip_disk_indices passes a documented list of F_p disk indices to
//    Qp_points.  This is useful when a complementary affine patch is intended
//    to cover disks that are deliberately excluded from the current patch.
//  * qp_allow_expensive_minpoly_lift controls the legacy unbounded exact
//    minpoly fallback when x is not a local coordinate.  A bounded
//    two-variable Newton lift is always attempted first.
//  * qp_max_lift_attempts bounds the precision-retry loop around Qp_points.
//    Persistent errors are reported instead of being silently retried forever.
//  * eqsplit is a 2g x g matrix representing an equivariant splitting of the Hodge
//    filtration wrt the given basis.
//  * splitting_kernel_dimension (v14): if >= 0, the finite-precision splitting
//    asserts that its Sylvester system has exactly this kernel dimension, the
//    sum of mu(mu+1)/2 over the multiplicities mu of the T_p eigenvalues on
//    H^0 (15 for X_ns^+(23) at 19, 27 for X_ns^+(29) at 13). Default -1 prints
//    the observed dimension without checking it.
//  * allow_unverified_restores (v14): restored Hodge and Frobenius-structure
//    records must carry identity data (Q, p, basis digest, base point, Z, and
//    for Frobenius also N, Nmax, eta, Nhodge) that is checked on restore; a
//    supplied precomputed_frob_ambient must match Q, p, N, Nmax, basis and
//    base point; legacy Frobenius basis images without metadata are ignored
//    (recomputed). Set this to true only to accept legacy records without
//    identity data; a warning is printed for each one. Supplied static/setup
//    caches must match Q and p; a different N is only reported, since those
//    stages do not depend on N.
//  * skip_dependent_correspondences (v15, default false). Every run prints
//    V15_CORRESPONDENCE_RANK: the rank modulo p^Ncorr of the correspondences
//    it may use (the scaled, p-integral Z_1..Z_L, L = the height limit),
//    the elementary-divisor exponents, and for each l whether Z_l lies in
//    the Z_p-span of Z_1..Z_{l-1} modulo p^Ncorr (with the coefficients).
//    If true, each such Z_l, final or auxiliary, is dropped before any
//    Hodge, Frobenius or height work: its QC function and height rows are
//    the same p-integral combination of kept ones within precision, so no
//    root or independent check is lost. v15: a dependent FINAL Z_l is kept
//    (only dependent auxiliary ones are dropped, with a
//    V15_CORRESPONDENCE_RANK keeping_dependent_finals line) when some final
//    correspondence has more than one root target in target_values_list,
//    or away_height_function is nonzero: then F_i(x)=t_i in T_i for the
//    kept ones does not force sum c_i t_i into T_l, so F_l still constrains
//    the roots. Counts, target_values_list,
//    polys, away_height_function and height_pairing_holdout_rows are
//    renumbered (a holdout row of a dropped correspondence is an error).
//    Log lines and timing rows count the kept ones 1,2,...; files and
//    records keep the original numbering: per-correspondence checkpoint
//    files, the precomputed_hodge/frobenius lists and restore errors, the
//    correspondence field of the height_rows checkpoint (hence also
//    _height_checks.tsv and the HEIGHT_PAIRING_CHECK corr= lines),
//    _away_height_observations.tsv, the qc_series_sample_file, and the
//    CORRESPONDENCE lines of qc_zeroes_text_file. The qc_zeroes_output_file
//    lists stay in kept order; its last entry gives their original numbers.
//    Height-fit ROW numbers in all outputs (HEIGHT_PAIRING_CHECK row=, the
//    row column of _height_checks.tsv, Selected/ReservedRows, the
//    holdout_rows= log entry) are in the kept numbering, while
//    height_pairing_holdout_rows is given in the original numbering; do not
//    copy an output row number back into that option in skip mode.
//    Rows of a dependent Z_l only
//    re-check linearity, so after dropping, fewer held-out equations remain
//    and height_pairing_min_heldout may need lowering.
//  * unit_root_splitting is true if we need to use the unit root splitting, else false.
//  * hodge_method selects "hybrid" (default), "placewise", or "split".
//    The hybrid method uses optimized residue fields, one explicit completion
//    per infinite place, and a Z-independent ambient cache.
//  * hodge_split is the backward-compatible boolean override for
//    hodge_method := "split".
//  * hodge_fallback_split allows a fallback to the original splitting-field Hodge
//    computation if the selected local computation fails after several precision attempts.
//  * hodge_validate enables the exact hybrid residue, principal-part, and
//    base-point checks.  They are also enabled automatically in debug mode and
//    after a failed attempt forces a precision increase.
//  * hodge_guard_digits is the extra local-series precision used by the hybrid
//    completion maps.
//  * hodge_reuse_ambient controls whether correspondence-independent Hodge
//    ambient data are reused.  The default true is the production path; false
//    is intended for controlled legacy-path timing comparisons.
//  * precomputed_hodge_ambient can be set to the output of hodge_ambient_data(data,bpt)
//    to resume or share the legacy placewise expansions.
//  * precomputed_hodge_hybrid_ambient can be set to the output of
//    hodge_hybrid_ambient_data(data,bpt) to resume or share hybrid expansions.
//  * cup_product_split controls the cup-product strategy: 0 means auto, true forces
//    the split-place method, and false forces the cached placewise method.
//    share_cup_hodge_local_expansions asks the hybrid cup-product calculation
//    to work at Hodge precision and passes its local geometry, differentials,
//    and primitives through the exact symplectic basis change to Hodge.
//  * precomputed_cpm, precomputed_cohomology_static, precomputed_cohomology_setup,
//    precomputed_data, precomputed_frob_basis_images, and
//    precomputed_frob_ambient allow checkpointing and reuse of the expensive
//    stages across runs.
//    With precomputed_data, matching static geometry is recovered automatically
//    from its embedded setup. Inconsistent metadata or inverse certificates
//    are errors; old records without a setup retain the generic fallback.
//  * precomputed_h1_ambient_basis accepts the full rational ambient-basis
//    cache written by this version.  It reconstructs an H^1(X) setup using
//    row normalization and inverse-column scaling, without repeating the
//    rational subspace construction or full inverse.
//  * The engine defaults to "deferred": exact constraints in raw-generator
//    coordinates, certified modular solves, delayed ambient lifts.
//    The inherited "incremental" method uses cached
//    residue kernels plus echelon-pivot complements. The "joined" and "legacy"
//    methods are also retained for timing controls.
//    Experimental "ambient" avoids nested subspace membership solves;
//    "restricted" also applies remaining constraints inside the finite kernel.
//    "coordinates" additionally selects complement rows using pivot coordinates
//    without reconstructing their known echelon subspaces.
//    "infinity_first" computes finite residues only inside E0 intersect Einf,
//    with the same pivot-coordinate complements.
//    "crt" constructs the finite kernel factorwise by exact CRT and restricts
//    it to the infinity-regular space before canonical ambient row reduction.
//    "crt_canonical" replaces just the finite kernel by its canonical CRT basis.
//    "crt_constraints" also shares infinity constraints in finite-kernel coordinates.
//    "crt_inverse" uses the structured full inverse with the EF-03 constraints.
//    "crt_fast" combines shared constraints and the structured full inverse.
//    "crt_lifts" additionally selects canonical rows before lifting to the ambient space.
//    "crt_tuned" also reuses Jordan bases for CRT lifts and uses the native log kernel.
//    These retain the full exact quotient map and are opt-in.
//    validate_cohomology_linear_algebra enables expensive direct complement
//    checks.
//  * upgrade_legacy_h1_setup reconstructs a full rational ambient-basis
//    cache when an old H^1 checkpoint has no H^1(Y)/H^1(X) rows.  This costs
//    one exact inverse, then enables promotion and future ambient reuse.
//  * reuse_h1y_setup promotes the first H^1(X) setup to H^1(Y) after
//    symplectic normalization instead of repeating basis_coho.  The first
//    setup caches the H^1(Y)/H^1(X) logarithmic rows required for this exact
//    block change of basis.  validate_h1y_setup_reuse checks the transformed
//    quotient-map block.  If promotion is unavailable or fails, QCModAffine
//    reports the reason and falls back to the original full recomputation.
//  * coleman_reduction_method is "prepared" (default) or "legacy".  The
//    prepared path replaces the hot finite-pole polynomial products by an
//    exact coefficient-level quotient operator built once per run.
//  * frobenius_zf_method is "packed" (default), "batched" or "legacy".  The batched
//    path accumulates all products before one exact reduction modulo Q.
//    frobenius_reduction_method selects the prepared or legacy reducer for
//    each correspondence Frobenius structure.
//  * frob_transport_method selects "legacy" or "cached" disk-local transport
//    evaluation. The cached method reuses correspondence-independent local
//    series. frob_validate compares cached and legacy outputs exactly.
//  * transport_contraction_method is "batched" (default) or "legacy".
//    The batched path forms each inner matrix-vector sum before multiplying
//    local series, reducing 4g^2 expensive products to 4g.
//  * transport_basis_evaluation is "modular" (default) or "exact".  v15: the
//    modular path evaluates the basis forms at finite good points modulo p^M
//    with a per-coefficient certificate, and gives the same series
//    representatives as the exact rational path ("exact", the v14 code).
//    v15: "exact" also passes infpoints:=0 to every transport, so each one
//    recounts the places at infinity as v14 did; "modular" passes the count
//    from V10InfinityCount, computed once per run.
//  * frob_reuse_ambient controls reuse of the correspondence-independent
//    Frobenius-structure ambient.  The default true is the production path.
//  * checkpoint_prefix writes reusable checkpoints for expensive intermediate
//    stages.  Hodge and transport use lean ambient formats; Frobenius stores
//    the raw basis-image seed and rebuilds its native modular-ring ambient.
//    v15: "requested_correspondences" holds the requested (unscaled,
//    unreduced, undropped) representatives with their EFR7 scales;
//    "used_correspondences" holds the scaled Z actually used, after
//    skip_dependent_correspondences and reduce_correspondences, field by
//    field (see QC_read_checkpoint): their original numbers v15_corr_index,
//    the final and height counts, Ncorr and the V15_Z_REDUCTION decision.
//  * timing_file appends tab-separated timing rows for major stages of the
//    algorithm. Call QCInitTimingFile(timing_file) before the first run if you
//    want a fresh file with a header.
//  * timing_label identifies this affine run in the timing file.
//  * qc_series_sample_* optionally writes one truncated QC power-series
//    expansion.  A disk value of 0 selects the first nonzero good disk.
//  * qc_zeroes_output_file optionally serializes all roots found by the QC
//    root stage.  The certificate is indexed by correspondence, allowed
//    target, and processed residue disk, and includes both the local parameter
//    and the resulting affine p-adic point.  qc_zeroes_text_file writes the
//    same information in a readable, line-oriented form.  Each processed
//    disk is also labelled by the internal [x,b_2] residue used by Qp_points.
//    v15: the certificate's last entry is the original number of each of
//    its correspondences (they differ only with skip_dependent_correspondences).
//
//  OUTPUT:
//  ** good_affine_rat_pts_xy, bool, bad_affine_rat_pts_xy, data, fake_rat_pts, bad_Qppoints **
//  where
//  * good_affine_rat_pts_xy is a list of rational points (x,y) such that Q(x,y)=0 living
//    in good residue disks (terminology as in Balakrishnan-Tuitman, Explicit Coleman integration for curves 
//  * bool is true iff the computation proves that good_affine_rat_pts_xy is the complete
//    list of affine rational points in good residue disks
//  * bad_affine_rat_pts_xy is a list of bad rational points (x,y) such that Q(x,y)=0. 
//  * data is the Coleman data at p used in the algorithm.
//  * fake_rat_pts is a list of solutions to the quadratic Chabauty equations which appear
//    to be non-rational. This should be empty iff bool is true.
//  * bad_Qppoints is a list of Qppoints representing bad residue disks.
//  
//  EXAMPLE
//  f67  := x^6 + 2*x^5 +   x^4 - 2*x^3 + 2*x^2 - 4*x + 1; 
//  good_pts, bool, bad_pts, data, fake_rat_pts, bad_disks := QCModAffine(y^2-f67, 7);
//


  assert IsPrime(p);

  hodge_method_eff := hodge_split select "split" else hodge_method;
  if not hodge_method_eff in {"hybrid","placewise","split"} then
    error "hodge_method must be one of \"hybrid\", \"placewise\", or \"split\".";
  end if;
  if not frob_transport_method in {"legacy","cached"} then
    error "frob_transport_method must be \"legacy\" or \"cached\".";
  end if;
  if not transport_basis_evaluation in {"modular","exact"} then
    error "transport_basis_evaluation must be \"modular\" or \"exact\".";
  end if;
  if not height_pairing_basis_method in {"auto","cyclic","equivariant"} then
    error "height_pairing_basis_method must be auto, cyclic, or equivariant.";
  end if;
  assert height_pairing_min_precision ge 1 and height_pairing_min_heldout ge 0;
  if height_pairing_adaptive_holdout then
    if use_log_basis or #height_coeffs gt 0 or
        height_pairing_basis_method notin {"auto","equivariant"} or
        height_pairing_max_points ne 0 or #height_pairing_training_points gt 0 or
        #height_pairing_holdout_points gt 0 or #height_pairing_holdout_rows gt 0 or
        not (away_height_function cmpeq 0) or skip_dependent_correspondences then
      error "ADAPTIVE_HEIGHT_POLICY: require generic all-point fitting, empty explicit partitions, zero away heights, and unskipped correspondences";
    end if;
  end if;
  if #recovery_legacy_height_partition gt 0 then
    if not height_pairing_adaptive_holdout or not recovery_reuse or
        not QC_checkpoint_enabled(resume_checkpoint_prefix) or
        resume_checkpoint_prefix eq checkpoint_prefix then
      error "ADAPTIVE_HEIGHT_MIGRATION: require adaptive recovery and a distinct previous checkpoint prefix";
    end if;
  end if;
  // v14: 0 lifts the one/two-point policy (the earlier generic fit).
  assert height_pairing_max_points in {0,1,2};
  if height_pairing_max_points eq 0 then
    // Fitting at every known point uses h_p alone there, i.e. assumes zero
    // away-from-p heights at all of them. Away-height runs keep the explicit
    // two-point training policy.
    if not (away_height_function cmpeq 0) then
      error "height_pairing_max_points:=0 is not available with away_height_function; away-height runs require exactly two explicit training points";
    end if;
    if exists{t:t in target_values_list|exists{v:v in t|v ne 0}} then
      error "height_pairing_max_points:=0 assumes zero away heights at every fitting point, but target_values_list contains nonzero targets";
    end if;
  end if;
  if height_pairing_max_points gt 0 and
      #height_pairing_training_points gt height_pairing_max_points then
    error "Training whitelist exceeds the one/two non-base point limit";
  end if;
  QC_check_two_point_away_policy(away_height_function,height_pairing_training_points);
  assert &and[i ge 1:i in height_pairing_holdout_rows];
  if use_log_basis and #height_coeffs eq 0 then
    error "use_log_basis requires supplied height coefficients; use auto to fit the pairing from points";
  end if;
  if #height_coeffs gt 0 and not use_log_basis and height_pairing_basis_method ne "cyclic" then
    error "External non-log height coefficients need an explicit basis contract; select cyclic for legacy coefficients, or let auto fit the pairing";
  end if;
  if #height_pairing_operators gt 0 and (height_pairing_basis_method eq "cyclic" or use_log_basis) then
    error "Extra height operators require the auto/equivariant fitting method";
  end if;
  if (#height_pairing_holdout_rows gt 0 or #height_pairing_holdout_points gt 0 or #height_pairing_training_points gt 0 or not (away_height_function cmpeq 0) or height_pairing_min_heldout gt 0) and
      (height_pairing_basis_method eq "cyclic" or use_log_basis) then
    error "Held-out checks require the auto/equivariant fitting method";
  end if;

  timing_label_eff := timing_label;
  if #timing_label_eff eq 0 then
    timing_label_eff := Sprintf("QCModAffine_p%o_N%o", p, N);
  end if;
  qc_total_time := Cputime();
  v7total:=V7PhaseBegin("proof_assembly","QCModAffine");
  v7phase:=V7PhaseBegin("precision_accounting","initial_precision");

  // ==========================================================
  // ===                  INITIALIZATION                    ===
  // ==========================================================

  // Increase precision if it's too small compared to p-adic precision
  while  prec - 2*Log(p, prec) le N+5 do  // Needed for root finding.
                                          // 5 is a rough estimate, we
                                          // check this again carefully below.
    prec +:= 1; 
  end while;
    
  QQ := Rationals();
  Qp := pAdicField(p,N);
  tstage := Cputime();
  V7PhaseSwitch(~v7phase,"curve_geometry","static_and_cohomology");
  r,Delta,s := auxpolys(Q);

  pl := printlevel;
  if debug then pl := 3; end if;
  QCRecordTiming(timing_file, timing_label_eff, "auxpolys", 0, Cputime()-tstage, p, N, 0, "");

  // ==========================================================
  // ===          COHOMOLOGY SETUP / SYMPLECTIC BASIS          ===
  // ==========================================================

  if pl gt 1 then print " Computing shared cohomology setup"; end if;

  cohomology_static_cache := precomputed_cohomology_static;
  cohomology_setup_cache := precomputed_cohomology_setup;
  // v14: a supplied static or setup cache must be for this curve, prime and N.
  if not (precomputed_cohomology_static cmpeq 0) then
    V14CheckSuppliedStatic(precomputed_cohomology_static,Q,p,N,
      "cohomology static cache",allow_unverified_restores);
  end if;
  if not (precomputed_cohomology_setup cmpeq 0) then
    V14CheckSuppliedStatic(precomputed_cohomology_setup,Q,p,N,
      "cohomology setup cache",allow_unverified_restores);
  end if;
  h1_ambient_basis_cache := precomputed_h1_ambient_basis;
  h1_setup_for_promotion := 0;

  if not (precomputed_data cmpeq 0) then
    data := precomputed_data;
    trecover:=Cputime();
    cohomology_static_cache,static_origin:=QC_resume_static_geometry(
      data,Q,p,N,cohomology_static_cache:profile:=cohomology_profile);
    QCRecordTiming(timing_file,timing_label_eff,"resume_static_geometry",0,
      Cputime()-trecover,p,N,data`g,static_origin);
    if pl gt 0 then printf "EFR9_RESUME_GEOMETRY source=%o available=%o\n",
      static_origin,not (cohomology_static_cache cmpeq 0);end if;
    g := data`g;
    r := data`r;
    W0 := data`W0;
    h1basis := [data`basis[i] : i in [1..2*g]];
    if pl gt 1 then print " Using precomputed Coleman data."; end if;
  else
    if cohomology_static_cache cmpeq 0 then
      if not (cohomology_setup_cache cmpeq 0) then
        // A cohomology setup contains all static fields as well.
        cohomology_static_cache := cohomology_setup_cache;
      else
        tstage := Cputime();
        cohomology_static_cache := cohomology_static_data(Q,p,N : printlevel := pl,
          automatic_bases:=automatic_bases,balance_bases:=balance_bases,
          reduce_basis_heights:=reduce_basis_heights,
          balance_repair:=balance_repair,balance_multimodular_kernel:=balance_multimodular_kernel,
          preparation_checkpoint_prefix:=QC_checkpoint_enabled(checkpoint_prefix) select checkpoint_prefix cat "_model" else "");
        QC_write_checkpoint(checkpoint_prefix, "cohomology_static", cohomology_static_cache, pl);
        QCRecordTiming(timing_file, timing_label_eff, "cohomology_static", 0, Cputime()-tstage, p, N, cohomology_static_cache`g, "");
      end if;
    end if;
    g := cohomology_static_cache`g;
    r := cohomology_static_cache`r;
    W0 := cohomology_static_cache`W0;

    if not (cohomology_setup_cache cmpeq 0) and
        not cohomology_setup_cache`useU and not cohomology_setup_cache`useY then
      h1_setup_for_promotion := cohomology_setup_cache;
      expected_h1y_extra:=cohomology_h1y_extra_dimension(
        h1_setup_for_promotion);
      if reuse_h1y_setup and upgrade_legacy_h1_setup and
          #h1_setup_for_promotion`basis2 ne expected_h1y_extra then
        tlegacy_upgrade:=Cputime();
        if h1_ambient_basis_cache cmpeq 0 then
          h1_setup_for_promotion,h1_ambient_basis_cache:=
            cohomology_upgrade_legacy_h1_setup(h1_setup_for_promotion :
              printlevel:=pl,validate:=validate_h1y_setup_reuse);
          legacy_upgrade_note:="inverted legacy quotient map";
        else
          h1_setup_for_promotion,h1_ambient_basis_cache:=
            cohomology_setup_and_ambient_from_cache(
              cohomology_static_cache,h1_ambient_basis_cache :
              printlevel:=pl,validate:=validate_h1y_setup_reuse);
          legacy_upgrade_note:="used supplied ambient cache";
        end if;
        QC_write_checkpoint(checkpoint_prefix,"h1_setup_upgraded",
          h1_setup_for_promotion,pl);
        QC_write_checkpoint(checkpoint_prefix,"h1_ambient_basis",
          h1_ambient_basis_cache,pl);
        QCRecordTiming(timing_file,timing_label_eff,
          "h1_legacy_ambient_upgrade",0,Cputime()-tlegacy_upgrade,p,N,g,
          Sprintf("ambient=%o,extra=%o,%o",
            Nrows(h1_ambient_basis_cache`basis_matrix),expected_h1y_extra,
            legacy_upgrade_note));
      end if;
    end if;

    if #basis0*#basis1 gt 0 then
      h1basis := basis0 cat basis1;
    else
      // Only compute the H^1 basis if it was not supplied.  This avoids the old
      // h1_basis call followed by immediately replacing its result.
      if h1_setup_for_promotion cmpeq 0 then
        tstage := Cputime();
        if h1_ambient_basis_cache cmpeq 0 then
          h1_setup_for_promotion,h1_ambient_basis_cache:=
            cohomology_setup_and_ambient_from_static(
              cohomology_static_cache : useU:=false,useY:=false,
              basis0:=[],basis1:=[],basis2:=[],printlevel:=pl,
              linear_algebra_method:=cohomology_linear_algebra_method,
              validate_linear_algebra:=validate_cohomology_linear_algebra,
              prepared_residues:=cohomology_prepared_residues,
              finite_validation_method:=cohomology_finite_validation_method,
              lattice_saturation:=cohomology_lattice_saturation,
              differential_shortening_digits:=cohomology_shortening_digits,
              profile:=cohomology_profile,
              checkpoint:=QC_cohomology_checkpoints(checkpoint_prefix,"h1_internal",
                cohomology_linear_algebra_method,pl));
          h1_stage_name:="h1_basis_setup";
          h1_stage_notes:=Sprintf("linear_algebra=%o",
            cohomology_linear_algebra_method);
        else
          h1_ambient_source_p:=h1_ambient_basis_cache`source_p;
          h1_setup_for_promotion,h1_ambient_basis_cache:=
            cohomology_setup_and_ambient_from_cache(
              cohomology_static_cache,h1_ambient_basis_cache :
              printlevel:=pl,validate:=validate_h1y_setup_reuse);
          h1_stage_name:="h1_basis_ambient_reuse";
          h1_stage_notes:=Sprintf("source_p=%o,ambient=%o",
            h1_ambient_source_p,
            Nrows(h1_ambient_basis_cache`basis_matrix));
        end if;
        QC_write_h1_bundle(checkpoint_prefix,h1_setup_for_promotion,
          h1_ambient_basis_cache,pl);
        QCRecordTiming(timing_file,timing_label_eff,h1_stage_name,0,
          Cputime()-tstage,p,N,g,h1_stage_notes);
      elif pl gt 1 then
        print " Using precomputed H^1(X) setup.";
      end if;
      h1_setup := h1_setup_for_promotion;
      h1basis := h1_setup`basis;
    end if;
  end if;
  QC_write_checkpoint(checkpoint_prefix, "h1basis", h1basis, pl);
  QC_write_checkpoint(checkpoint_prefix, "g", g, pl);
  QC_write_checkpoint(checkpoint_prefix, "r", r, pl);
  QC_write_checkpoint(checkpoint_prefix, "W0", W0, pl);

  if pl gt 2 then printf " genus = %o.\n", g; end if;
  if IsZero(rho) then
    rho := g;       //If not given, we assume that the Picard number is equal to the genus.
  end if;

  if number_of_correspondences eq 0 then
    number_of_correspondences := Min(2,rho-1);
  end if;

  // h1basis is a basis of H^1 such that the first g elements span the regular
  // differentials. Construct a symplectic basis by changing the last g elements of h1basis.
  standard_sympl_mat := ZeroMatrix(Rationals(),2*g,2*g);
  for i in [1..g] do
    standard_sympl_mat[i,g+i] := 1; standard_sympl_mat[g+i,i] := -1;
  end for;

  V7PhaseSwitch(~v7phase,"hodge_structures","cup_and_symplectic");
  if pl gt 2 then print " Computing the cup product matrix"; end if;
  cpm_prec := 2*g;
  cpm_method := "precomputed";
  cpm_notes := "";
  cpm_hybrid_diag := 0;
  cpm_shared_local_cache := 0;
  infinity_context := 0;
  if cup_product_split cmpeq 0 and not (cohomology_static_cache cmpeq 0) then
    try
      infinity_context:=efr_infinity_context(cohomology_static_cache:profile:=cohomology_profile);
    catch infinity_error;
      if pl gt 0 then printf " Rational infinity path unavailable; retaining generic method: %o\n",infinity_error`Object;end if;
    end try;
  end if;
  if pl gt 0 then printf "EFR9_HODGE_GEOMETRY rational_infinity=%o method=%o\n",
    not (infinity_context cmpeq 0),hodge_method_eff;end if;
  tstage := Cputime();
  if not (precomputed_cpm cmpeq 0) then
    cpm := precomputed_cpm;
    if pl gt 1 then print " Using precomputed cup product matrix."; end if;
  else
    repeat
      try
        if not (infinity_context cmpeq 0) then
          cpm,infinity_context:=efr_rational_trace_cup(infinity_context,h1basis:profile:=cohomology_profile);
          cpm_method:="rational-trace";
          cpm_notes:=Sprintf("infinity_degrees=%o",infinity_context`degrees);
        elif cup_product_split cmpeq 0 then
          cpm_shared_local_cache:=0;
          cpm,cpm_xexp,cpm_method,cpm_notes,cpm_hybrid_diag :=
            cup_product_matrix_auto_diagnostic(
            h1basis, Q, g, r, W0 : prec := cpm_prec,
            shared_prec := share_cup_hodge_local_expansions select N else 0,
            printlevel := pl);
          if share_cup_hodge_local_expansions and cpm_method eq "hybrid" then
            cpm_shared_local_cache:=cpm_hybrid_diag`local_expansion_cache;
          end if;
        elif cup_product_split cmpeq true then
          if pl gt 0 then print "trying cup product with split = true"; end if;
          cpm := cup_product_matrix(h1basis, Q, g, r, W0 : prec := cpm_prec, split := true, printlevel := pl);
          cpm_method := "split";
        else
          if pl gt 0 then print "trying cup product with cached split = false"; end if;
          cpm := cup_product_matrix(h1basis, Q, g, r, W0 : prec := cpm_prec, split := false, printlevel := pl);
          cpm_method := "placewise";
        end if;
      catch e;
        if not (infinity_context cmpeq 0) then error e`Object;end if;
        cpm_prec +:= g;
        if pl gt 3 then print "try again"; end if;
      end try;
    until assigned cpm;
    QC_write_checkpoint(checkpoint_prefix, "cpm", cpm, pl);
  end if;
  QCRecordTiming(timing_file, timing_label_eff, "cup_product_matrix", 0,
    Cputime()-tstage, p, N, g,
    Sprintf("method=%o,final_prec=%o,%o",cpm_method,cpm_prec,cpm_notes));

  if pl gt 2 then print " Cup product matrix", cpm; end if;
  sympl_basis_change:=IdentityMatrix(Rationals(),2*g);
  cup_is_standard := cpm eq standard_sympl_mat;
  if cpm ne standard_sympl_mat then
    tstage := Cputime();
    if not (precomputed_data cmpeq 0) then
      error "precomputed_data uses a non-standard cup-product basis; please supply matching precomputed_cpm/eqsplit or recompute data after symplectic normalization";
    end if;
    coefficients := symplectic_basis(cpm); // Create coefficients of a symplectic basis in terms of h1basis
    // Retain the exact change for H1(Y) promotion instead of recovering it
    // by rational row reduction of the wide ambient differential matrix.
    for i in [1..g],j in [1..2*g] do
      sympl_basis_change[g+i,j]:=coefficients[i,j];
    end for;
    new_complementary_basis := [&+[coefficients[i,j]*h1basis[j] : j in [1..2*g]] : i in [1..g]];
    sympl_basis := [h1basis[i] : i in [1..g]] cat new_complementary_basis;
    assert sympl_basis_change*cpm*Transpose(sympl_basis_change) eq standard_sympl_mat;
    cup_is_standard := true;
    if not (cpm_shared_local_cache cmpeq 0) then
      cpm_basis_change:=ZeroMatrix(RationalField(),2*g,2*g);
      for i:=1 to g do cpm_basis_change[i,i]:=1; end for;
      for i:=1 to g do
        for j:=1 to 2*g do
          cpm_basis_change[g+i,j]:=coefficients[i,j];
        end for;
      end for;
      cpm_shared_local_cache:=cup_product_hybrid_local_cache_change_basis(
        cpm_shared_local_cache,sympl_basis,cpm_basis_change);
    end if;
    if not &and[&and[Valuation(c, p) ge 0 : c in Coefficients(w[1])] : w in sympl_basis] then
      error "The computed symplectic basis is not integral. Please try a different prime or a different basis.";
    end if;
    if pl gt 2 then print " Symplectic basis of H^1", sympl_basis; end if;
    basis0 := [[sympl_basis[i,j] : j in [1..Degree(Q)]] : i in [1..g]]; // basis of regular differentials
    basis1 := [[sympl_basis[i,j] : j in [1..Degree(Q)]] : i in [g+1..2*g]];  // basis of complementary subspace
    QC_write_checkpoint(checkpoint_prefix, "basis0", basis0, pl);
    QC_write_checkpoint(checkpoint_prefix, "basis1", basis1, pl);
    QCRecordTiming(timing_file, timing_label_eff, "symplectic_basis", 0, Cputime()-tstage, p, N, g, "");
  end if;

  V7PhaseSwitch(~v7phase,"curve_geometry","cohomology_promotion");
  frob_basis_images_cache := [* *];
  s38_images_own := false; s38_images_released := false; s38_image_count := 0;
  if precomputed_data cmpeq 0 then
    t1:=Cputime();
    if not (cohomology_setup_cache cmpeq 0) and cohomology_setup_cache`useY then
      data_setup := cohomology_setup_cache;
    else
      data_setup := 0;
      if reuse_h1y_setup and not (h1_setup_for_promotion cmpeq 0) then
        tpromote:=Cputime();
        try
          data_setup:=cohomology_setup_Y_from_h1_setup(
            h1_setup_for_promotion : basis0:=basis0,basis1:=basis1,
            basis2:=basis2,printlevel:=pl,
            validate:=validate_h1y_setup_reuse,
            h1_basis_change:=sympl_basis_change,profile:=cohomology_profile);
          QCRecordTiming(timing_file,timing_label_eff,
            "h1y_basis_promotion",0,Cputime()-tpromote,p,N,g,
            "reused H1(X) ambient basis and quotient map");
        catch promotion_error
          if pl gt 0 then
            printf " WARNING: H1(X)-to-H1(Y) promotion failed; recomputing basis_coho: %o\n",
              promotion_error`Object;
          end if;
          data_setup:=0;
        end try;
      end if;
      if data_setup cmpeq 0 then
        trecompute:=Cputime();
        data_setup := cohomology_setup_from_static(cohomology_static_cache :
          useU:=false,useY:=true,basis0:=basis0,basis1:=basis1,
          basis2:=basis2,printlevel:=pl,
          linear_algebra_method:=cohomology_linear_algebra_method,
          validate_linear_algebra:=validate_cohomology_linear_algebra,
          prepared_residues:=cohomology_prepared_residues,
          finite_validation_method:=cohomology_finite_validation_method,
          lattice_saturation:=cohomology_lattice_saturation,
          differential_shortening_digits:=cohomology_shortening_digits,
          profile:=cohomology_profile,
          checkpoint:=QC_cohomology_checkpoints(checkpoint_prefix,"h1y_internal",
            cohomology_linear_algebra_method,pl));
        QCRecordTiming(timing_file,timing_label_eff,
          "h1y_basis_recompute",0,Cputime()-trecompute,p,N,g,
          reuse_h1y_setup select "promotion unavailable or failed" else
            "reuse disabled");
      end if;
      QC_write_checkpoint(checkpoint_prefix, "data_setup", data_setup, pl);
    end if;
    V7PhaseSwitch(~v7phase,"frobenius_structures","coleman_data");
    data,frob_basis_images_cache :=
      coleman_data_with_frob_images_from_setup(data_setup : N:=N,
      printlevel:=pl,timing_file:=timing_file,
      timing_label:=timing_label_eff,
      reduction_method:=coleman_reduction_method,frobenius_backend:=frobenius_backend,
      checkpoint_prefix:=checkpoint_prefix,
        frobenius_checkpoint_path:=QC_checkpoint_enabled(checkpoint_prefix)
        select checkpoint_prefix cat "_coleman_frobenius_lift.bin" else "");
    QC_write_checkpoint(checkpoint_prefix,"frob_basis_images",
      QC_frob_basis_images_checkpoint(data,frob_basis_images_cache),pl);
    QC_write_checkpoint(checkpoint_prefix, "data", data, pl);
    QC_write_checkpoint(checkpoint_prefix, "basis2", data_setup`basis2, pl);
    t2:=Cputime();
    if pl gt 1 then printf " Computed Coleman data at p=%o to precision %o.\n", p,N; end if;
    print "time for Coleman data: ", t2-t1;
    QCRecordTiming(timing_file, timing_label_eff, "coleman_data", 0, t2-t1, p, N, g, "");
  else
    if pl gt 1 then printf " Reusing Coleman data at p=%o to precision %o.\n", p,data`N; end if;
    QCRecordTiming(timing_file, timing_label_eff, "coleman_data", 0, 0, p, N, g, "precomputed");
    accepted_images:=false;
    if not (precomputed_frob_basis_images cmpeq 0) then
      accepted_images,frob_basis_images_cache:=
        QC_frob_basis_images_from_checkpoint(
          precomputed_frob_basis_images,data,g:
          allow_legacy:=allow_unverified_restores);
      if not accepted_images then
        error "Supplied precomputed Frobenius basis images do not match the precomputed Coleman data";
      end if;
    else
      restored_images,restored_frob_images:=QC_read_checkpoint(
        resume_checkpoint_prefix,"frob_basis_images",pl);
      if restored_images then
        accepted_images,frob_basis_images_cache:=
          QC_frob_basis_images_from_checkpoint(restored_frob_images,data,g:
            allow_legacy:=allow_unverified_restores);
        // Memory-cut patch: this function now holds the only reference to the
        // images, and they are on disk under checkpoint_prefix.
        s38_images_own := accepted_images;
      end if;
      restored_frob_images := 0;
      error if not accepted_images or #frob_basis_images_cache ne #data`basis
        or #data`basis le 2*g,"STREAM: complete matching Frobenius images required";
    end if;
    if accepted_images then
      QCRecordTiming(timing_file,timing_label_eff,
        "frobenius_image_checkpoint_restore",0,0,p,N,g,
        Sprintf("images=%o",#frob_basis_images_cache));
    end if;
  end if;

  audit_W0inv,audit_W:=efr_cached_order_matrices(data);
  audited_required_Nmax:=max_prec(Q,p,N,g,data`W0,data`Winf,data`e0,data`einf:transition_matrix:=audit_W);
  if data`Nmax lt audited_required_Nmax then
    error "PRECISION_AUDIT: saved Coleman data do not meet corrected Nmax bound";
  end if;
  audited_delta:=flog(p,-(ord_0_mat(audit_W)+1)*data`einf)
    +flog(p,(Floor((2*g-2)/Degree(Q))+1)*data`einf);
  if data`delta lt audited_delta then
    error "PRECISION_AUDIT: saved Coleman delta understates the corrected precision loss";
  end if;
  if not (precomputed_data cmpeq 0) then
    audit_floor_inputs:=[p*data`e0*(data`Nmax-1),
      -(ord_inf_mat(audit_W^-1)+1)*data`einf];
    for arg in audit_floor_inputs do
      if Floor(log(p,arg)) lt flog(p,arg) then
        error "PRECISION_AUDIT: legacy reduction precision rounded down at a logarithm boundary";
      end if;
    end for;
  end if;
  printf "PRECISION_AUDIT Coleman_required_Nmax=%o saved_Nmax=%o required_delta=%o saved_delta=%o pass=true\n",audited_required_Nmax,data`Nmax,audited_delta,data`delta;
  V7PhaseSwitch(~v7phase,"precision_accounting","point_series_bound");
  point_tadic_timer:=coho_profile_start("point_series_precision",true);
  // 23 Oct 2026: floor 2*N instead of the former hard-coded 100 (the loop
  // above and tadicprec still enforce the N-dependent minimum).
  // This floor relies on the truncation checks being active: the tail check of
  // Lemma 4.7 in the root isolation (applications.m) and tiny_integral_prec
  // (coleman_integrals.m), which certify what a truncated series loses. If those
  // checks are ever disabled, raise the floor again (the old value was 100).
  prec := Max([prec, 100, 2*N, tadicprec(data, 1)]);
  coho_profile_end("point_series_precision",point_tadic_timer,true);
  S    := LaurentSeriesRing(Qp,prec);
  

  // ==========================================================
  // ===                    POINTS                       ===
  // ==========================================================
  V7PhaseSwitch(~v7phase,"disk_computations","points_and_disks");
  search_bound := 1000;
  tstage := Cputime();
  point_search_timer:=coho_profile_start("rational_point_search_total",true);
  Qpoints  := Q_points(data,search_bound:known_points:=rational_points); // small Q-rational points
  QCRecordTiming(timing_file, timing_label_eff, "rational_point_search", 0, Cputime()-tstage, p, N, g, Sprintf("bound=%o", search_bound));
  coho_profile_end("rational_point_search_total",point_search_timer,true);
  Nfactor := 1.5; // Additional precision for root finding in Qp_points
  computed_Qp_points := false;
  qp_lift_attempts := 0;
  qp_last_error := "";
  tstage := Cputime();
  while not computed_Qp_points and
        qp_lift_attempts lt qp_max_lift_attempts do
    qp_lift_attempts +:= 1;
    try
      Qppoints,data := Qp_points(data : points:=Qpoints, W0_inverse:=data`cohomology_setup`W0inv, Nfactor := Nfactor, printlevel := pl,
        skip_disk_indices := qp_skip_disk_indices,
        skip_affine_residues := qp_skip_affine_residues,
        only_good_disks := qp_only_good_disks,
        allow_expensive_minpoly_lift :=
          qp_allow_expensive_minpoly_lift); // One Q_p-point for every retained residue disk.
      computed_Qp_points := true;
    catch e;
      qp_last_error := Sprint(e`Object);
      printf "WARNING: Qp_points attempt %o/%o failed at Nfactor=%o: %o\n",
        qp_lift_attempts,qp_max_lift_attempts,Nfactor,qp_last_error;
      Nfactor +:= 0.5;
    end try;
  end while;
  if not computed_Qp_points then
    error Sprintf(
      "Qp_points failed after %o attempts; last error: %o",
      qp_lift_attempts,qp_last_error);
  end if;
  QCRecordTiming(timing_file, timing_label_eff, "qp_point_lifts", 0,
    Cputime()-tstage, p, N, g,
    Sprintf("Nfactor=%o,attempts=%o,skip_disk_indices=%o,allow_expensive_minpoly_lift=%o",
      Nfactor,qp_lift_attempts,qp_skip_disk_indices,
      qp_allow_expensive_minpoly_lift));
  tstage := Cputime();

  Fp := FiniteField(p);

  // Affine points where Frobenius lift isn't defined:
  bad_Qppoints := [P : P in Qppoints | is_bad(P, data) and not P`inf];
  bad_Qpoints := [P : P in Qpoints | is_bad(P, data) and not P`inf];
  bad_Qpindices := [i : i in [1..#Qppoints] | is_bad(Qppoints[i], data) 
                                            and not Qppoints[i]`inf];

  // Affine points where Frobenius lift is defined:
  good_Qpoints := [P : P in Qpoints | not is_bad(P, data) and not P`inf];
  good_Q_Qp_indices := [FindQpointQp(P,Qppoints) : P in good_Qpoints];
  numberofpoints := #Qppoints;

  // Find xy-coordinates of the small affine rational points as rational numbers.
  // Use LLL for this.
  point_timer:=coho_profile_start("v9_rational_coordinate_recovery",cohomology_profile);
  good_coordinates := [xy_coordinates(P,data:profile:=cohomology_profile) : P in good_Qpoints];
  good_affine_rat_pts_xy := [[lindepQp(P[1]), lindepQp(P[2])] : P in good_coordinates]; 
  bad_coordinates := [xy_coordinates(P,data:profile:=cohomology_profile) : P in bad_Qpoints];
  // TODO: This might not always work for very bad points
  bad_affine_rat_pts_xy := [[lindepQp(P[1]), lindepQp(P[2])] : P in bad_coordinates]; 
  coho_profile_end("v9_rational_coordinate_recovery",point_timer,cohomology_profile);

  if pl gt 1 then 
    print "\n Good affine rational points:", good_affine_rat_pts_xy;  
    print "\n Bad affine rational points:", bad_affine_rat_pts_xy;  
  end if;

  base_timer:=coho_profile_start("v9_base_point_record",cohomology_profile);
  if not QC_explicit_base_point_supplied(base_point) then
    // No coordinate pair was given, so take the first possible point.  Do
    // not use IsZero here: Magma regards the valid point [0,0] as zero.
    if not IsZero(base_point) then
      error "base_point must be the scalar 0 or a coordinate pair [x,y]";
    end if;
    global_base_point_index := 1;
    bQ := good_Qpoints[global_base_point_index]; // base point as Qpoint
    bQ_xy := good_affine_rat_pts_xy[global_base_point_index];  // xy-coordinates of base point
  else 
    bQ := set_point(base_point[1], base_point[2], data); // base point given
    bQ_xy := base_point;
    global_base_point_index := Index(good_affine_rat_pts_xy, base_point);
    if IsZero(global_base_point_index) then
      error Sprintf("The requested base point %o is not a good affine rational point on this patch.",base_point);
    end if;
  end if;
  coho_profile_end("v9_base_point_record",base_timer,cohomology_profile);
  base_timer:=coho_profile_start("v9_base_disk_lookup",cohomology_profile);
  local_base_point_index := FindQpointQp(bQ,Qppoints);       // Index of global base point in list of local points.
  coho_profile_end("v9_base_disk_lookup",base_timer,cohomology_profile);

  bpt:=0; // Construct a function-field place lazily, only for generic Hodge paths.
  if infinity_context cmpeq 0 or hodge_method_eff ne "hybrid" then
    bpt:=QC_generic_base_place(data,bQ_xy:profile:=cohomology_profile);
  end if;
  if pl gt 1 then printf "\n Using the base point %o.\n", bQ_xy; end if;
  good_affine_rat_pts_xy_no_bpt := Remove(good_affine_rat_pts_xy, global_base_point_index);
  QC_check_height_point_contract(height_pairing_training_points,
    height_pairing_holdout_points,bQ_xy,good_affine_rat_pts_xy_no_bpt); 

  ks := Exclude(good_Q_Qp_indices, local_base_point_index);  // indices in Qppoints of good affine 
                                                             // rational points with base point removed
  

  // compute Teichmueller representatives of good points
  point_timer:=coho_profile_start("v9_teichmueller_representatives",cohomology_profile);
  teichpoints := [**]; 
  for i := 1 to numberofpoints do
    disk_timer:=coho_profile_start(Sprintf("v9_teichmueller_disk_%o",i),cohomology_profile);
    teichpoints[i] := is_bad(Qppoints[i],data) select 0  else teichmueller_pt(Qppoints[i],data); // No precision loss
    coho_profile_end(Sprintf("v9_teichmueller_disk_%o",i),disk_timer,cohomology_profile);
  end for;
  coho_profile_end("v9_teichmueller_representatives",point_timer,cohomology_profile);

  // Base-point Frobenius ambient data.  frob_struc_ambient is independent of
  // the correspondence Z and is reused in the correspondence loop below.
  point_timer:=coho_profile_start("v9_base_teichmueller",cohomology_profile);
  b0 := teichmueller_pt(bQ,data); 
  b0pt := [QQ!c : c in xy_coordinates(b0, data:profile:=cohomology_profile)];
  coho_profile_end("v9_base_teichmueller",point_timer,cohomology_profile);
  frob_ambient_cache := precomputed_frob_ambient;
  if not (precomputed_frob_ambient cmpeq 0) then
    // v14: G is built from the ambient's own data and base point, and is then
    // stamped with this run's identity, so the ambient itself must match.
    ambient_ok:=false;
    try
      ambient_ok:=precomputed_frob_ambient`Q eq data`Q and
        precomputed_frob_ambient`p eq data`p and
        precomputed_frob_ambient`Nmax eq data`Nmax and
        precomputed_frob_ambient`basis eq data`basis and
        [Rationals()|c:c in precomputed_frob_ambient`bpt] eq b0pt and
        precomputed_frob_ambient`data`N eq data`N;
    catch identity_error
      ambient_ok:=false;
    end try;
    if not ambient_ok then
      if not allow_unverified_restores then
        error "V14_RESTORE_IDENTITY: precomputed_frob_ambient does not match this curve, prime, precision, basis or base point";
      end if;
      print "WARNING: V14_UNVERIFIED_RESTORE precomputed_frob_ambient could not be matched; accepted because allow_unverified_restores is true";
    end if;
  end if;
  v7_G_evaluation_cache:=0;
  v8_equiv_cache:=0;v8_height_cache:=AssociativeArray();
  frob_base_transport_cache := 0;
  frob_point_transport_cache := [* 0 : i in [1..numberofpoints] *];
  frob_to_z_transport_cache := [* 0 : i in [1..numberofpoints] *];
  height_point_transport_cache := [* 0 : i in [1..#ks] *];
  // v15: correspondence-independent transport inputs, computed once per run:
  // the infinity count (a curve invariant, as in frob_struc_ambient) and the
  // basis reduced modulo p^M for the certified modular evaluation.
  // v15: "exact" keeps both at 0, the v14 transport code path.
  v15_transport_infpoints:=0;
  v15_transport_basis:=0;
  if transport_basis_evaluation eq "modular" then
    v15_transport_infpoints:=V10InfinityCount(data);
    tv15_context:=Cputime();
    v15_transport_basis:=V15TransportBasisContext(data,Maximum([data`N] cat
      [Precision(Parent(P`x)) : P in Qppoints | Type(Parent(P`x)) eq FldPad]));
    printf "V15_TRANSPORT_BASIS_CONTEXT available=%o cpu=%o\n",
      not (v15_transport_basis cmpeq 0),Cputime(tv15_context);
  end if;
  transport_ambient_restored:=false;
  restored_transport:=false;
  if QC_checkpoint_enabled(checkpoint_prefix) then
    restored_transport,restored_base_transport,
      restored_point_transport,restored_to_z_transport:=
        transport_ambient_read_checkpoint(
          checkpoint_prefix cat "_transport_ambient_lean",data,pl);
  end if;
  // v2_prefix optionally names a read-only namespace of an earlier mixed run.
  error if QC_checkpoint_enabled(v2_prefix) and
    (v2_prefix eq checkpoint_prefix or v2_prefix eq resume_checkpoint_prefix),
    "V3_TRANSPORT: mixed input and output prefixes must be distinct";
  if not restored_transport and QC_checkpoint_enabled(v2_prefix) then
    restored_transport,restored_base_transport,restored_point_transport,restored_to_z_transport:=
      transport_ambient_read_checkpoint(v2_prefix cat "_transport_ambient_lean",data,pl);
  end if;
  // Transport and all local results below are mixed-namespace only.
  if restored_transport and #restored_point_transport eq numberofpoints and
      #restored_to_z_transport eq numberofpoints and
      QC_local_points_equal(restored_base_transport`P1,bQ) and
      QC_local_points_equal(restored_base_transport`P2,b0) then
    frob_base_transport_cache:=restored_base_transport;
    frob_point_transport_cache:=restored_point_transport;
    frob_to_z_transport_cache:=restored_to_z_transport;
    transport_ambient_restored:=true;
    QCRecordTiming(timing_file,timing_label_eff,"transport_ambient_restore",0,
      0,p,N,g,Sprintf("points=%o,base_point=%o",numberofpoints,bQ_xy));
  elif restored_transport and pl gt 0 then
    print " WARNING: rejected transport checkpoint with incompatible point counts or base point.";
  end if;
  QCRecordTiming(timing_file, timing_label_eff, "point_bookkeeping", 0, Cputime()-tstage, p, N, g, Sprintf("Qpoints=%o,Qppoints=%o", #Qpoints, #Qppoints));

  // ==========================================================
  // ===                  CORRESPONDENCES                 ===
  // ==========================================================

  V7PhaseSwitch(~v7phase,"frobenius_structures","hecke_correspondences");
  if pl gt 1 then printf "\n Computing correspondences";  end if;

  t1 := Cputime();
  // Want rho-1 independent `nice` correspondences.
  // Construct them using powers of Hecke operator
  q := IsZero(hecke_prime) select p else hecke_prime;
  if not (hecke_holomorphic_provider cmpeq 0) then
    if #hecke_holomorphic_operators gt 0 then error "Supply a Hecke provider or matrices, not both";end if;
    hecke_holomorphic_operators:=hecke_holomorphic_provider(data);
  end if;
  if #hecke_holomorphic_operators gt 0 then
    // These exact column-action matrices MUST be in the current holomorphic
    // basis. Their provenance is modular forms/symbols, not guessed spectra.
    if #polys gt 0 then error "Explicit Tp polynomials cannot be silently applied to a different Hecke-algebra generator";end if;
    correspondences,Tq,corr_loss:=AlternativeHeckeCorrespondences(
      Transpose(Submatrix(data`F,1,1,2*g,2*g)),hecke_holomorphic_operators,p,N);
    corr_loss:=-corr_loss;
    if pl gt 0 then printf " Alternative Hecke algebra: %o supplied operators, %o trace-zero correspondences.\n",#hecke_holomorphic_operators,#correspondences;end if;
  else
    if recovery_reuse and QC_checkpoint_enabled(checkpoint_prefix) then
      correspondences,Tq,corr_loss:=QCReuseHecke(checkpoint_prefix,data,q,N,basis0,basis1,polys,pl:
        resume_prefix:=QC_checkpoint_enabled(hecke_resume_checkpoint_prefix)
          select hecke_resume_checkpoint_prefix else algebra_resume_checkpoint_prefix);
    else
      correspondences, Tq, corr_loss := hecke_corr(data,q : N := N, basis0:=basis0,basis1:=basis1,printlevel:=pl,polys:=polys);
    end if;
  end if;
  t2 := Cputime();

  // Preserve the requested rational correspondences, but integral kernels
  // cannot coerce 1/p into Z/p^N. Use a documented homogeneous representative.
  // Heights, corrections and root targets are scaled together; the existing
  // conservative correspondence precision loss is retained, never reset.
  requested_correspondences:=correspondences;
  correspondence_scales:=[p^Maximum(0,-Minimum([0] cat
    [Valuation(c,p):c in Eltseq(Z)|c ne 0])):Z in correspondences];
  correspondences:=[correspondence_scales[i]*correspondences[i]:i in [1..#correspondences]];
  print "EFR7_CORRESPONDENCE_SCALES",correspondence_scales;
  QC_write_checkpoint(checkpoint_prefix,"requested_correspondences",
    <requested_correspondences,correspondence_scales>,pl);
  if not (away_height_function cmpeq 0) then
    original_away:=away_height_function;
    away_height_function:=func<l,P|correspondence_scales[l]*original_away(l,P)>;
  end if;
  if #target_values_list gt 0 then
    target_values_list:=[*[correspondence_scales[i]*v:v in target_values_list[i]]:
      i in [1..#target_values_list]*];
  end if;

  height_correspondence_limit:=IsZero(number_of_height_correspondences)
    select #correspondences else number_of_height_correspondences;
  // Supplied height coefficients need no auxiliary correspondence loop.
  if #height_coeffs gt 0 then
    height_correspondence_limit:=number_of_correspondences;
  end if;
  if height_correspondence_limit lt number_of_correspondences then
    error "number_of_height_correspondences must be at least number_of_correspondences";
  end if;
  if height_correspondence_limit gt #correspondences then
    error Sprintf(
      "Requested up to %o height correspondences, but only %o were constructed.",
      height_correspondence_limit,#correspondences);
  end if;
  if height_pairing_adaptive_holdout and
      (height_correspondence_limit ne number_of_correspondences or
       height_correspondence_limit lt 2) then
    error "ADAPTIVE_HEIGHT_POLICY: keep equal requested final/height caps of at least two";
  end if;

  // v15: Ncorr is assigned here, before the height-algebra setup (which does
  // not read it), so that the span test below runs at the certified precision.
  Ncorr := N + Min(corr_loss, 0);
  // v16: tie the recognised operator to an independently computed minimal
  // polynomial of T_q at the certified precision, before anything uses Tq.
  if not (hecke_minimal_polynomial cmpeq 0) then
    assert QCHeckeMinimalPolynomialCertificate(Tq,hecke_minimal_polynomial,p,Ncorr:
      label:=Sprintf("T%o",q));
  end if;
  QCPrecisionCorrespondences(data,Tq,correspondences[1..height_correspondence_limit],
    polys,correspondence_scales[1..height_correspondence_limit],Ncorr,checkpoint_prefix:
      source_prefix:=resume_checkpoint_prefix);
  // correspondences and Tq are provably correct to O(p^Ncorr), at least if q = p. We
  // represent them via rational approximations.
  //
  // v15: p-adic span of the correspondences this run may use, modulo p^Ncorr.
  // The default only reports it; the analysis reads the matrices and changes
  // nothing else, so v14 output is unchanged apart from these lines.
  // v15_corr_index[l] is the original number of the l-th used correspondence.
  v15_corr_index:=[1..#correspondences];
  v15_span_ok:=false;
  try
    v15_span:=V15CorrespondenceSpan(
      correspondences[1..height_correspondence_limit],p,Ncorr);
    v15_span_ok:=true;
  catch v15_error
    if skip_dependent_correspondences then error v15_error`Object; end if;
    printf "V15_CORRESPONDENCE_RANK unavailable count=%o precision=%o reason=%o\n",
      height_correspondence_limit,Ncorr,v15_error`Object;
  end try;
  if v15_span_ok then
    V15PrintCorrespondenceSpan(v15_span,p,skip_dependent_correspondences);
  end if;
  if height_pairing_adaptive_holdout and not v15_span_ok then
    error "ADAPTIVE_HEIGHT_POLICY: certified correspondence-span information is required";
  end if;
  if skip_dependent_correspondences then
    v15_dropped:=[l:l in [1..height_correspondence_limit]|v15_span`in_span[l]];
    // v15: with several root targets for a final correspondence, or away
    // heights, F_i(x)=t_i in T_i for the kept i need not put sum c_i t_i in
    // T_l, so a dependent final still constrains the roots: keep it, and
    // drop only dependent auxiliary (height-only) correspondences.
    v15_multiple_targets:=exists{k:k in
      [1..Minimum(#target_values_list,number_of_correspondences)]|
        #target_values_list[k] gt 1};
    if v15_multiple_targets or not (away_height_function cmpeq 0) then
      v15_kept_finals:=[l:l in v15_dropped|l le number_of_correspondences];
      if #v15_kept_finals gt 0 then
        printf "V15_CORRESPONDENCE_RANK keeping_dependent_finals=%o reason=%o (only dependent auxiliary correspondences are dropped)\n",
          v15_kept_finals,v15_multiple_targets select
            "multiple_root_targets" else "away_height_function";
      end if;
      v15_dropped:=[l:l in v15_dropped|l gt number_of_correspondences];
    end if;
    if #v15_dropped gt 0 then
      // Drop only inside the used prefix; an unused tail stays as it was.
      v15_kept:=[l:l in [1..height_correspondence_limit]|l notin v15_dropped];
      v15_corr_index:=v15_kept cat [height_correspondence_limit+1..#correspondences];
      if #polys gt 0 then
        assert #polys eq #correspondences;
        polys:=[polys[i]:i in v15_corr_index];
      end if;
      correspondences:=[correspondences[i]:i in v15_corr_index];
      // The finals stay a prefix: they are the kept indices <= the old count.
      v15_final_before:=number_of_correspondences;
      number_of_correspondences:=#[l:l in v15_kept|l le number_of_correspondences];
      height_correspondence_limit:=#v15_kept;
      if number_of_correspondences eq 0 then
        error "V15_CORRESPONDENCE_RANK: every final correspondence is zero modulo p^Ncorr";
      end if;
      if #target_values_list gt 0 then
        target_values_list:=[*target_values_list[i]:i in v15_corr_index|
          i le #target_values_list*];
      end if;
      if not (away_height_function cmpeq 0) then
        v15_away_before:=away_height_function;
        v15_away_index:=v15_corr_index;
        away_height_function:=func<l,P|v15_away_before(v15_away_index[l],P)>;
      end if;
      if #height_pairing_holdout_rows gt 0 and #ks gt 0 then
        height_pairing_holdout_rows:=V15RemapHoldoutRows(
          height_pairing_holdout_rows,v15_dropped,#ks);
      end if;
      if qc_series_sample_correspondence in v15_dropped then
        error Sprintf("V15_CORRESPONDENCE_RANK: qc_series_sample_correspondence %o is dropped as dependent",
          qc_series_sample_correspondence);
      elif qc_series_sample_correspondence gt 0 then
        qc_series_sample_correspondence:=
          Position(v15_corr_index,qc_series_sample_correspondence);
      end if;
      printf "V15_CORRESPONDENCE_RANK dropped=%o kept=%o final=%o->%o height_limit=%o holdout_rows=%o\n",
        v15_dropped,v15_kept,v15_final_before,number_of_correspondences,
        height_correspondence_limit,height_pairing_holdout_rows;
    end if;
  end if;

  if pl gt 0 and height_correspondence_limit gt number_of_correspondences then
    printf " Using %o final QC correspondences and up to %o correspondences for adaptive height fitting.\n",
      number_of_correspondences,height_correspondence_limit;
  end if;

  // Exact tensor certification precedes any shared series arithmetic.
  if not height_algebra_method in {"auto","algebra","scalar"} then
    error "height_algebra_method must be auto, algebra or scalar";
  end if;
  valgebra:=V7PhaseBegin("height_calculations","height_algebra_setup");
  theightalgebra:=Cputime();
  height_algebra_operator:=Tq;
  inverse_method:=height_algebra_inverse_method eq "" select
    AlternativeHeightInverseMethod() else height_algebra_inverse_method;
  assert inverse_method in {"structured","padic","native"};
  inverse_precision:=AlternativeHeightInversePrecision(Max(data`Nmax,2*N)+16:
    requested_precision:=height_algebra_inverse_digits);
  algebra_resume_prefix:=QC_checkpoint_enabled(algebra_resume_checkpoint_prefix)
    select algebra_resume_checkpoint_prefix else resume_checkpoint_prefix;
  inverse_callbacks:=QC_height_algebra_checkpoints(checkpoint_prefix,Q,p,N,Ncorr:
    padic_precision:=inverse_precision,resume_prefix:=algebra_resume_prefix);
  printf "ALT3_INVERSE_CONFIG method=%o prime=%o finite_target=%o\n",inverse_method,p,inverse_precision;
  algebra_ok,height_algebra,algebra_reason:=AlternativeHeightAlgebra(
    Tq,correspondences[1..height_correspondence_limit]:mode:=height_algebra_method,
    amortized_count:=number_of_correspondences,
    checkpoints:=inverse_callbacks,inverse_method:=inverse_method,
    inverse_prime:=p,inverse_precision:=inverse_precision);
  if not algebra_ok then height_algebra:=0;end if;
  printf "ALT2_HEIGHT_ALGEBRA enabled=%o reason=%o\n",algebra_ok,algebra_reason;
  QCRecordTiming(timing_file,timing_label_eff,"height_algebra_setup",0,
    Cputime()-theightalgebra,p,N,g,Sprintf("enabled=%o,reason=%o",algebra_ok,algebra_reason));

  V7PhaseEnd(valgebra);
  Qpcorr := pAdicField(p, Ncorr);
  mat_space := KMatrixSpace(Qpcorr, 2*g, 2*g);
  if #hecke_holomorphic_operators gt 0 then
    if pl gt 1 then printf "\nSeparating element of the supplied Hecke algebra acting on H^1:\n%o\n",Tq;end if;
    hecke_note:=Sprintf("supplied_operators=%o,separating_element=true",#hecke_holomorphic_operators);
  else
    if pl gt 1 then printf "\nHecke operator at %o acting on H^1:\n%o\n",q,Tq;end if;
    hecke_note:=Sprintf("q=%o",q);
  end if;
  print "time for Hecke operator calculation: ", t2-t1;
  QCRecordTiming(timing_file,timing_label_eff,"hecke_operator",0,t2-t1,p,N,g,hecke_note);
  // Diagonality and characteristic-polynomial degree do not test generation.
  // The generic height kernel below needs no cyclic-generator hypothesis.
  if q ne p and #hecke_holomorphic_operators eq 0 then
    printf "\n WARNING: Using Hecke operator T_%o, but %o isn't our working prime %o. The result will not be provably correct.\n", q, q, p; 
  end if;  
  
  t1 := Cputime();
  if #polys eq 0 then
    // Check if Hecke operator generates. Need to do this using p-adic arithmetic.
    if Dimension(sub<mat_space | ChangeUniverse(correspondences, mat_space)>) lt rho-1 then
      error "The supplied Hecke algebra does not yet span the requested correspondence space";
    end if;
  end if;
  t2 := Cputime();
  //end if;
    
  if pl gt 1 then printf "\n Nice correspondences:\n%o\n\n", correspondences; end if;
  print "Time for nice correspondences: ", t2-t1;
  QCRecordTiming(timing_file, timing_label_eff, "nice_correspondences", 0,
    t2-t1, p, N, g, Sprintf("final_count=%o,height_limit=%o,available=%o",
      number_of_correspondences,height_correspondence_limit,#correspondences));

  if #target_values_list gt 0 then
    if #target_values_list lt number_of_correspondences then
      error Sprintf(
        "target_values_list has %o entries but %o correspondences were requested.",
        #target_values_list, number_of_correspondences);
    end if;
    if exists{k:k in [1..number_of_correspondences] |
        #target_values_list[k] eq 0} then
      error "Every target_values_list entry must contain at least one target.";
    end if;
  end if;

  Tq_small := ExtractBlock(Tq,1,1,g,g);                // Hecke operator at q on H^0(X,Omega^1)
  char_poly_Tq := CharacteristicPolynomial(Tq_small);  
  Qp_ext := quo<PolynomialRing(Qp) | char_poly_Tq>;
  Salpha := quo<PolynomialRing(S) | char_poly_Tq>;

  V7PhaseSwitch(~v7phase,"hodge_structures","equivariant_splitting");
  // Compute an End0(J)-equivariant splitting of the Hodge filtration.
  t1:=Cputime();
  
  eqsplit_precision := Infinity(); // certified precision of eqsplit (a supplied eqsplit is exact)
  if IsZero(eqsplit) then
    if unit_root_splitting then 
      // Compute the unit root splitting 
      FQp := Matrix(Qp, 2*g, 2*g, [abs_coerce(Qp, x, data`N) : x in Eltseq(Submatrix(data`F,1,1,2*g,2*g))]); // Frobenius over Qp
      char_poly_frob := CharacteristicPolynomial(FQp);
      fact := Factorisation(char_poly_frob);
      assert #fact ge 2;
      non_unit_root_char_poly := &*[t[1]^t[2] : t in fact | &and[Valuation(Coefficient(t[1],i)) gt 0 : i in [0..Degree(t[1])-1]]];
      assert Degree(non_unit_root_char_poly) eq g;
      Mp := EchelonForm(ChangeRing(Evaluate(non_unit_root_char_poly, FQp), pAdicField(p, N-2))); 
      assert Rank(Mp) eq g;
      // basis of the unit root subspace wrt symplectic basis
      W_wrt_simpl := Transpose(Submatrix(ChangeRing(Mp, Rationals()), 1,1,g,2*g));
      // the splitting matrix is the unique matrix leaving the holomorphic
      // differentials invariant and vanishing along the unit root subspace.
      W_lower := ExtractBlock(W_wrt_simpl, g+1, 1, g, g);
      W_upper_minus := [-Vector(RowSequence(W_wrt_simpl)[i]) : i in [1..g]];
      split := Transpose(Matrix(Solution(W_lower, W_upper_minus)));
      eqsplit := BlockMatrix(2, 1, [IdentityMatrix(Rationals(),g), split]);
      // Certified precision of split: the unit-root basis is known to nW
      // digits (tracked through EchelonForm); then (I') for the g x g solve.
      nW := Integers()!Min([N-2] cat [AbsolutePrecision(Mp[i,j]) : i in [1..g], j in [1..2*g]]);
      vWl := minvalp(W_lower^-1, p);
      eqsplit_precision := Min(nW + vWl, nW + 2*vWl + Min([nW] cat [Valuation(c,p) : c in Eltseq(W_wrt_simpl) | c ne 0]));
      // Certify the computed unit-root subspace W (Section 4.4, splitting
      // paragraph; Remark 3.15) by its Frobenius-invariance residual. Frobenius
      // acts on coordinate vectors by Phi = F^T (as in hecke_corr). In the basis
      // [W | W'] with W' = (e_1..e_g) (holomorphic directions), Phi has the block
      // form [[A, B], [E', C]]; if [W | W'] is unimodular, A is invertible mod p
      // and C = 0 mod p (slopes 0 on W, 1 on its complement), then the true
      // unit-root subspace is the graph of an X with ord_p(X) >= ord_p(E').
      Phi_ur := Transpose(Submatrix(data`F,1,1,2*g,2*g));
      // A saturated Z-basis of the Q-span of the columns of W (the subspace is
      // unchanged), so that W is p-integral and primitive mod p; then extend it
      // by standard basis vectors to a basis of F_p^{2g}, which gives a
      // unimodular [W | W'].
      Wcols := [Eltseq(Transpose(W_wrt_simpl)[i]) : i in [1..g]];
      den := LCM([Denominator(c) : c in &cat Wcols]);
      Wsat := Saturation(Matrix(Integers(), g, 2*g, [Integers()!(den*c) : c in &cat Wcols]));
      Wur := ChangeRing(Transpose(Wsat), Rationals());
      assert minvalp(Wur,p) ge 0;
      Wp := ChangeRing(Wsat, GF(p)); cols_c := [];
      for j in [1..2*g] do
        test := VerticalJoin(Wp, Matrix(GF(p), [[k eq j select 1 else 0 : k in [1..2*g]] : k in [1]]));
        if Rank(VerticalJoin(Wp, Matrix(GF(p), #cols_c+1, 2*g, &cat[[k eq jj select 1 else 0 : k in [1..2*g]] : jj in cols_c cat [j]]))) eq g+#cols_c+1 then
          Append(~cols_c, j);
        end if;
        if #cols_c eq g then break; end if;
      end for;
      if #cols_c ne g then error "NOT_CERTIFIED: the unit-root subspace is not of full rank mod p"; end if;
      Wcomp := Matrix(Rationals(), 2*g, g, [[k eq cols_c[j] select 1 else 0 : j in [1..g]] : k in [1..2*g]]);
      Bfull_ur := HorizontalJoin(Wur, Wcomp);
      assert Valuation(Determinant(Bfull_ur),p) eq 0;
      Fb_ur := Bfull_ur^-1*Phi_ur*Bfull_ur;
      A_ur := Submatrix(Fb_ur,1,1,g,g); C_ur := Submatrix(Fb_ur,g+1,g+1,g,g); E_ur := Submatrix(Fb_ur,g+1,1,g,g);
      Fb_alt := Bfull_ur^-1*Transpose(Phi_ur)*Bfull_ur;  // the other convention, for the record
      R_ur := Min([data`N] cat [Valuation(c,p) : c in Eltseq(E_ur) | c ne 0]);
      printf "UNIT_ROOT_CERTIFICATE residual(F^T)=%o residual(F)=%o det(A)_val=%o minval(C)=%o eqsplit_precision_before=%o\n",
        R_ur, Min([data`N] cat [Valuation(c,p) : c in Eltseq(Submatrix(Fb_alt,g+1,1,g,g)) | c ne 0]),
        Valuation(Determinant(A_ur),p), minvalp(C_ur,p), eqsplit_precision;
      if Valuation(Determinant(A_ur),p) ne 0 or minvalp(C_ur,p) lt 1 then
        error "NOT_CERTIFIED: unit-root block structure fails (A must be invertible mod p and C = 0 mod p)";
      end if;
      eqsplit_precision := Min(eqsplit_precision, R_ur);
    else 
      //eqsplit := eq_split(Tq); // Bug with X0*(303)
      if q eq p and #hecke_holomorphic_operators eq 0 then
        certified_T_precision:=QC_hecke_precision_from_frobenius(
          Transpose(Submatrix(data`F,1,1,2*g,2*g)),Tq,p,data`N);
        // The fixed requirement N-3 is a legacy heuristic; the certified precision
        // eqsplit_precision is propagated into Nend (Section 4.4, splitting paragraph), so any
        // positive certified precision is acceptable here.
        eqsplit,eqsplit_precision:=QC_equivariant_splitting_finite(Tq,p,
          certified_T_precision,1:
          exact_first:=splitting_exact_first,expected_kernel_dimension:=splitting_kernel_dimension);
      else
        eqsplit:=equivariant_splitting(Tq);
      end if;
    end if; // unit_root_splitting
  else
    // A supplied splitting is verified exactly: equivariant under Tq,
    // isotropic (symmetric lower block) and complementary to H^0.
    big_split0 := BlockMatrix(1,2,[ChangeRing(eqsplit,Rationals()),ZeroMatrix(Rationals(),2*g,g)]);
    res0 := big_split0*Transpose(Tq) - Transpose(Tq)*big_split0;
    split0 := Submatrix(ChangeRing(eqsplit,Rationals()),g+1,1,g,g);
    if IsZero(res0) and split0 eq Transpose(split0) and Submatrix(ChangeRing(eqsplit,Rationals()),1,1,g,g) eq IdentityMatrix(Rationals(),g) then
      eqsplit_precision := Infinity();
    else
      error "NOT_CERTIFIED: supplied splitting must be exactly equivariant, isotropic and complementary";
    end if;
  end if; // IsZero(eqsplit)

  // Test equivariance of splitting 
  big_split := BlockMatrix(1,2,[eqsplit,ZeroMatrix(Rationals(),2*g,g)]);
  check_equiv := ChangeRing((big_split*Transpose(Tq) - Transpose(Tq)*big_split), pAdicField(p, N-2));     
  min_val_check_equiv := Min([Min([Valuation(check_equiv[i,j]) : j in [1..g]]): i in [1..2*g]]);
  // The splitting is used to its certified precision eqsplit_precision (propagated into
  // Nend, Section 4.4 splitting paragraph), so equivariance is required only
  // to min(N-3, eqsplit_precision) digits; N-3 alone was a fixed heuristic.
  if min_val_check_equiv lt Min(N-3, eqsplit_precision) then
    error Sprintf("NOT_CERTIFIED: splitting equivariance residual %o below min(N-3, eqsplit_precision) = %o", min_val_check_equiv, Min(N-3, eqsplit_precision));
  end if;

  t2 := Cputime();
  //assert IsZero(big_split*Transpose(Tq) - Transpose(Tq)*big_split);     // Test equivariance
  if pl gt 1 then printf "\n equivariant splitting:\n%o\n", eqsplit; end if;
  minvaleqsplit := minvalp(eqsplit, p);
  print "SPLITTING_CERTIFIED_PRECISION", eqsplit_precision;
  print "Time for equivariant splitting: ", t2-t1;
  QCRecordTiming(timing_file, timing_label_eff, "equivariant_splitting", 0, t2-t1, p, N, g, "");

  F_lists := [* *]; // functions vanishing in rational points, one for each corresp
  zeroes_lists := [* *]; // zeroes of functions in F_lists; these are centered at 0, i.e. shifted 
  zero_points_lists := [* *]; // the corresponding affine p-adic points, retaining target and disk indices
  sols_lists := [* *]; // p-adic points corresponding to zeroes. 
  root_unresolved_masks := [* *]; // true if a QC series is zero modulo the available precision on a disk
  local_height_lists := [* *]; // local height as power series 
  E1_E2_lists := [* *]; // E1 tensor E2 as power series
  E1_lists := [* *]; 
  E2_lists := [* *]; 
  final_good_disk_masks := [* *];
  NE1E2Ps := Ncorr;  // Precision of E1 tensor E2 of auxiliary points
  Nhts := Ncorr; // Precision of local heights of auxiliary points
  Nexpansions := []; // Precision of power series expansion of local heights 
  c1s := [];
  valetas := [];
  valbetafils := [];
  maxdeggammafils := [];
  minvalgammafils := []; 
  if #height_coeffs eq 0 or not use_log_basis then 
    heights := [* *];    // heights of auxiliary points. Different correspondences allowed (might cut down the # of necessary rational pts).
    E1P := 0;
    height_pairing_basis_mode := "";
    equivariant_bilinear_basis := [* *];
    changebasis := IdentityMatrix(QQ,g);
    super_space := VectorSpace(Qp, g);
    E1_E2_subspace := sub<super_space | [Zero(super_space)]>;
    E1_E2_Ps := [* *]; // E1 tensor E2 of auxiliary points
  end if;

  // Cached Z-independent Hodge data.  The selected ambient and, for the
  // hybrid method, geometry-side gamma-system matrices are reused for every
  // correspondence.
  hodge_placewise_ambient_cache := precomputed_hodge_ambient;
  hodge_placewise_ambient_prec := hodge_placewise_ambient_cache cmpeq 0
    select 0 else hodge_placewise_ambient_cache`prec;
  hodge_hybrid_ambient_cache := precomputed_hodge_hybrid_ambient;
  if not (hodge_hybrid_ambient_cache cmpeq 0) and
      not QC_hodge_hybrid_ambient_matches(
        hodge_hybrid_ambient_cache,data,bQ_xy,N) then
    error "The supplied hybrid-Hodge ambient checkpoint does not match the curve, basis, precision, or base point";
  end if;
  if hodge_hybrid_ambient_cache cmpeq 0 then
    restored_hodge,restored_hodge_ambient:=QC_read_checkpoint(
      checkpoint_prefix,Sprintf("hodge_hybrid_ambient_lean_prec%o",N),pl);
    if not restored_hodge and
        QC_checkpoint_enabled(resume_checkpoint_prefix) and
        resume_checkpoint_prefix ne checkpoint_prefix then
      restored_hodge,restored_hodge_ambient:=QC_read_checkpoint(
        resume_checkpoint_prefix,
        Sprintf("hodge_hybrid_ambient_lean_prec%o",N),pl);
    end if;
    if restored_hodge and QC_hodge_hybrid_ambient_matches(
        restored_hodge_ambient,data,bQ_xy,N) then
      hodge_hybrid_ambient_cache:=restored_hodge_ambient;
      QCRecordTiming(timing_file,timing_label_eff,"hodge_ambient_restore",0,
        0,p,N,g,Sprintf("prec=%o,base_point=%o",
          restored_hodge_ambient`prec,bQ_xy));
    elif restored_hodge and pl gt 0 then
      print " WARNING: rejected hybrid-Hodge ambient checkpoint with incompatible base point or metadata.";
    end if;
  end if;
  hodge_hybrid_ambient_prec := hodge_hybrid_ambient_cache cmpeq 0
    select 0 else hodge_hybrid_ambient_cache`prec;
  hodge_hybrid_solver_cache := hodge_hybrid_new_solver_cache();
  

  V7PhaseSwitch(~v7phase,"height_calculations","pairing_basis");
  generic_pairing:=not use_log_basis and #height_coeffs eq 0 and
    height_pairing_basis_method in {"auto","equivariant"};
  height_dimension:=g;
  if generic_pairing then
    if #ks eq 0 then error "HEIGHT_PAIRING_UNDERDETERMINED: no non-base known points available"; end if;
    tbasis:=Cputime();
    pairing_input_precision:=Integers()!Minimum(Ncorr,N-3);
    pairing_space:=QC_height_pairing_basis([*Tq_small*] cat height_pairing_operators,
      p,pairing_input_precision:min_precision:=height_pairing_min_precision,printlevel:=pl);
    pairing_basis_precision:=pairing_space`precision;
    equivariant_bilinear_basis:=pairing_space`basis;
    equivariant_flat_rows:=pairing_space`flat;
    height_dimension:=pairing_space`dimension;
    height_pairing_basis_mode:="equivariant";
    E1P:=1;
    pairing_rows:=[* *];
    if QC_checkpoint_enabled(checkpoint_prefix) then
      Flinear:=Open(checkpoint_prefix cat "_pairing_linear_data.m","w");
      fprintf Flinear,"DiagnosticP:=%o; DiagnosticN:=%o; DiagnosticBasisPrecision:=%o;\n",p,N,pairing_basis_precision;
      fprintf Flinear,"DiagnosticT:=Matrix(Rationals(),%o,%o,%o);\n",g,g,Eltseq(Tq_small);
      fprintf Flinear,"DiagnosticSplitting:=Matrix(Rationals(),%o,%o,%o);\n",2*g,g,Eltseq(eqsplit);
      fprintf Flinear,"DiagnosticFlatBasis:=Matrix(Integers(),%o,%o,%o);\n",height_dimension,g*(g+1) div 2,Eltseq(equivariant_flat_rows);
      delete Flinear;
    end if;
    QCRecordTiming(timing_file,timing_label_eff,"height_pairing_basis",0,
      Cputime()-tbasis,p,N,g,Sprintf("dimension=%o,precision=%o",height_dimension,pairing_basis_precision));
  end if;
  // Final all-disk functions and auxiliary height observations have different
  // costs. The dimension and point limit give a LOWER bound on the number of
  // global structures needed; no unknown future rank gain is assumed.
  vfglobal:=V7PhaseBegin("frobenius_structures","global_hecke_family_setup");
  tg:=Cputime();global_count:=number_of_correspondences;
  if generic_pairing then
    fit_points:=#height_pairing_training_points gt 0 select #height_pairing_training_points else height_pairing_max_points;
    if fit_points gt 0 then global_count:=Max(global_count,Ceiling(height_dimension/fit_points));end if;
  end if;
  global_count:=Min(global_count,height_correspondence_limit);
  reuse_global_algebra:=false;
  if algebra_ok then
    reuse_global_algebra:=QC_can_reuse_height_algebra(height_algebra,
      height_algebra_operator,Tq,correspondences[1..height_correspondence_limit],
      frobenius_algebra_method,global_count);
  end if;
  if reuse_global_algebra then
    ok_global:=true;global_frobenius_algebra:=height_algebra;global_reason:="certified";
    print "ALT2_ALGEBRA_REUSE source=height_algebra target=global_frobenius exact_inputs=true";
  else
    ok_global,global_frobenius_algebra,global_reason:=AlternativeHeightAlgebra(Tq,
      correspondences[1..height_correspondence_limit]:mode:=frobenius_algebra_method,
      amortized_count:=global_count,
      checkpoints:=inverse_callbacks,inverse_method:=inverse_method,
    inverse_prime:=p,inverse_precision:=inverse_precision);
  end if;
  delete height_algebra_operator;
  if not ok_global then global_frobenius_algebra:=0;end if;
  QCRecordTiming(timing_file,timing_label_eff,"v8_global_hecke_family_setup",0,Cputime()-tg,p,N,g,
    Sprintf("enabled=%o,minimum_structures=%o,reason=%o",ok_global,global_count,global_reason));
  printf "EFR8_GLOBAL_ALGEBRA enabled=%o minimum_structures=%o reason=%o\n",ok_global,global_count,global_reason;
  V7PhaseEnd(vfglobal);
  // v15: once, before any Z-dependent stage, so Hodge, Frobenius, transports,
  // heights and checkpoint identities all see the same Z. Both algebra
  // decisions above were made on the v14 Z; if either certified it, Z is
  // kept so that path is unchanged. Reduction acts on the requested
  // (unscaled) Z at its certified absolute precision Ncorr; it keeps every
  // valuation below Ncorr, hence the EFR7 scales, which are reapplied.
  // v15: only the correspondences kept by skip_dependent_correspondences
  // are reduced; correspondences[i] is requested number v15_corr_index[i].
  assert #correspondences eq #v15_corr_index;
  v15_applied:=false;
  v15_reason:="not_applicable(q_ne_p_or_supplied_operators)";
  if q eq p and #hecke_holomorphic_operators eq 0 then
    v15_applied:=false;v15_before:=[];v15_after:=[];
    if not reduce_correspondences then
      v15_reason:="disabled";
    elif algebra_ok or ok_global then
      v15_reason:="algebra_certified";
    else
      v15_reduced,v15_applied,v15_reason,v15_before,v15_after:=
        V15ReduceCorrespondences([requested_correspondences[i]:
          i in v15_corr_index],Tq,p,g,Ncorr);
    end if;
    if v15_applied then
      assert #v15_reduced eq #v15_corr_index;
      assert [p^Maximum(0,-V15MinimalValuation(Z,p)):Z in v15_reduced] eq
        [correspondence_scales[i]:i in v15_corr_index];
      correspondences:=[correspondence_scales[v15_corr_index[i]]*v15_reduced[i]:
        i in [1..#v15_reduced]];
    end if;
    printf "V15_Z_REDUCTION applied=%o reason=%o cap=%o max_digits_before=%o max_digits_after=%o\n",
      v15_applied,v15_reason,Ncorr,v15_before,v15_after;
  end if;
  assert #correspondences eq #v15_corr_index;
  // v15: the Z actually used, field by field (see QC_read_checkpoint).
  QC_write_checkpoint(checkpoint_prefix,"used_correspondences",
    [*"QCMod-v15-used-correspondences",v15_corr_index,
      [correspondence_scales[i]:i in v15_corr_index],
      number_of_correspondences,height_correspondence_limit,Ncorr,
      v15_applied,v15_reason*] cat [*Z:Z in correspondences*],pl);
  // Stage 1 of a fresh run stops here, at the precision switch. Everything
  // before this point has been computed at N and committed under
  // checkpoint_prefix; stage 2 restores it with exact identity checks.
  if stop_at_precision_switch then
    error if mixed_work_N ne 0 or not recovery_reuse or
      not QC_checkpoint_enabled(checkpoint_prefix) or QC_checkpoint_enabled(resume_checkpoint_prefix),
      "G28_STAGE1: the precision-switch stop needs its own checkpoint namespace";
    printf "G28_PRECISION_SWITCH_STOP N=%o Nmax=%o Ncorr=%o correspondences=%o\n",
      N,data`Nmax,Ncorr,#correspondences;
    return [],false,[],data,[],[];
  end if;
  // Upstream identities (including exact Hodge) continue to use data at 40.
  // Keep the original point and series guard precision for transport and tails.
  // Only this work record may build a new mixed-extension reduction context.
  source_N:=N; source_Ncorr:=Ncorr;
  error if not recovery_reuse or allow_unverified_restores or
    source_N ne 40 or data`N ne source_N or mixed_work_N ne 15 or
    not QC_checkpoint_enabled(resume_checkpoint_prefix) or
    checkpoint_prefix eq resume_checkpoint_prefix or not s38_images_own or
    not (precomputed_frob_ambient cmpeq 0) or #precomputed_frobenius_structures ne 0,
    "MIXED15: invalid source, policy or input ownership";
  N:=mixed_work_N;
  Ncorr:=Min(source_Ncorr,N);
  // These were initialized from the source Ncorr above. They only decrease.
  NE1E2Ps:=Min(NE1E2Ps,Ncorr); Nhts:=Min(Nhts,Ncorr);
  mixed_W0inv,mixed_W:=efr_cached_order_matrices(data);
  mixed_max:=max_prec(Q,p,N,g,data`W0,data`Winf,data`e0,data`einf:transition_matrix:=mixed_W);
  error if mixed_max lt N or mixed_max gt data`Nmax or
    (p eq 13 and (g ne 28 or data`Nmax ne 42 or mixed_max ne 17)),
    "MIXED15: incompatible precision bound";
  mixed_data:=data;
  mixed_data`N:=N; mixed_data`Nmax:=mixed_max;
  assert data`N eq source_N and mixed_data`Nmax lt data`Nmax;
  printf "MIXED15_BOUND source_N=%o source_Nmax=%o working_N=%o working_Nmax=%o source_Ncorr=%o effective_Ncorr=%o series_length=%o\n",
    source_N,data`Nmax,N,mixed_max,source_Ncorr,Ncorr,prec;
  // v15: printed with any Hodge/Frobenius identity mismatch below.
  v15_identity_hint:=Sprintf("; the Z used depends on reduce_correspondences and, through the ALT2/EFR8 algebra decisions, on height_algebra_method, frobenius_algebra_method and the correspondence counts (number_of_correspondences, number_of_height_correspondences, skip_dependent_correspondences, height fit points); this run: V15_Z_REDUCTION applied=%o reason=%o, original correspondence numbers %o",
    v15_applied,v15_reason,v15_corr_index);
  audited_betafils:=[* *];
  processed_height_correspondences:=0;
  v14_basis_digest:=V14BasisDigest(data`basis);
  reuse_local:=recovery_reuse and generic_pairing and not use_log_basis and
    #height_coeffs eq 0 and away_height_function cmpeq 0 and QC_checkpoint_enabled(checkpoint_prefix);
  if reuse_local then
    base_local_context:=[*<"U35-mixed15-context-v1",source_N,source_Ncorr,data`Nmax>,Q,p,N,prec,Ncorr,mixed_max,data`basis,data`F,
      bQ_xy,b0pt,[*QCReusePointIdentity(P):P in Qppoints*],
      [*QCReusePointIdentity(P):P in good_Qpoints*],ks,global_base_point_index,
      height_dimension,ChangeRing(equivariant_flat_rows,Rationals()),pairing_basis_precision,
      eqsplit,eqsplit_precision,height_pairing_training_points,height_pairing_holdout_points,
      height_pairing_holdout_rows,height_pairing_max_points,height_pairing_min_heldout,
      height_pairing_min_precision,target_values_list,v15_corr_index,
      correspondence_scales,number_of_correspondences,height_correspondence_limit,
      hodge_method_eff,hodge_validate,debug,hodge_guard_digits,hodge_max_prec,hodge_fallback_split,
      frobenius_zf_method,frobenius_reduction_method,frob_transport_method,frob_validate,
      transport_contraction_method,transport_basis_evaluation,height_algebra_method,
      frobenius_algebra_method,height_algebra_validate,inverse_method,inverse_precision,
      frobenius_factored,frobenius_reuse_boundary,frobenius_fused_method*];
    local_context:=base_local_context cat [*"QCMOD_FULL_PRECISION_V1"*];
    if height_pairing_adaptive_holdout then
      local_context cat:=[*"C17-adaptive-whole-correspondence-v1"*];
    end if;
  end if;
  if height_pairing_adaptive_holdout then
    assert generic_pairing;
    adaptive_requested_count:=number_of_correspondences;
    adaptive_state:=QCAdaptiveHeightNew(height_dimension,p,
      height_pairing_min_precision,good_affine_rat_pts_xy_no_bpt,
      height_correspondence_limit);
    // Independence only visible beyond the height-check precision is not a
    // useful holdout. Require the chosen fresh Z to be independent modulo p,
    // a conservative condition satisfied by the certified C17 family.
    adaptive_correspondence_span:=V15CorrespondenceSpan(
      correspondences[1..height_correspondence_limit],p,1);
    mixed_short_fits:=0;
    printf "ADAPTIVE_HEIGHT policy=all_points_then_whole_correspondence cap=%o points=%o dimension=%o minimum_precision=%o holdout_independence=mod_p\n",
      height_correspondence_limit,#good_affine_rat_pts_xy_no_bpt,
      height_dimension,height_pairing_min_precision;
  end if;
  for l := 1 to height_correspondence_limit do
    Z := correspondences[l];
    // v15: checkpoint files and precomputed lists use the original number.
    v15_l := v15_corr_index[l];
    is_final_correspondence:=l le number_of_correspondences;
    local_restored:=false;
    if reuse_local then
      local_identity:=local_context cat [*l,v15_l,Z,is_final_correspondence*];
      local_path:=Sprintf("%o_local_result_v1_corr%o.bin",checkpoint_prefix,v15_l);
      local_restored,saved_local:=QCReuseLocalRead(local_path,local_identity);
      if not local_restored and QC_checkpoint_enabled(v2_prefix) then
        prior_local:=Sprintf("%o_local_result_v1_corr%o.bin",v2_prefix,v15_l);
        local_restored,saved_local:=QCReuseLocalRead(prior_local,local_identity);
        if local_restored then
          printf "V3_RESTORE stage=local_result correspondence=%o source=v2\n",v15_l;
        end if;
      end if;
    end if;
    if local_restored then
      assert #saved_local eq 12 and saved_local[3] eq is_final_correspondence;
      Append(~audited_betafils,saved_local[12]);
      assert &and[row[1] eq v15_l:row in saved_local[1]];
      pairing_rows cat:=saved_local[1];
      Append(~valetas,saved_local[2][1]);Append(~valbetafils,saved_local[2][2]);
      Append(~maxdeggammafils,saved_local[2][3]);Append(~minvalgammafils,saved_local[2][4]);
      if is_final_correspondence then
        assert #saved_local[4] eq numberofpoints and #saved_local[5] eq numberofpoints;
        assert saved_local[8] eq [not is_bad(P,data):P in Qppoints];
        Append(~local_height_lists,saved_local[4]);Append(~E1_E2_lists,saved_local[5]);
        Append(~E1_lists,saved_local[6]);Append(~E2_lists,saved_local[7]);
        Append(~final_good_disk_masks,saved_local[8]);Append(~Nexpansions,saved_local[9]);
        Append(~c1s,saved_local[10]);
      end if;
      Ncurrent:=saved_local[11];minvalchangebasis:=0;
      assert Ncurrent ge Max(1,mixed_min_Ncurrent) and Ncurrent le N;
      delete saved_local;
      printf "C17_REUSE local_result correspondence=%o restored=true
",v15_l;
    else
    if not hodge_reuse_ambient then
      if hodge_method_eff eq "hybrid" then
        hodge_hybrid_ambient_cache := 0;
        hodge_hybrid_ambient_prec := 0;
        hodge_hybrid_solver_cache := hodge_hybrid_new_solver_cache();
      elif hodge_method_eff eq "placewise" then
        hodge_placewise_ambient_cache := 0;
        hodge_placewise_ambient_prec := 0;
      end if;
    end if;

    // ==========================================================
    // ===                     HODGE                       ===
    // ==========================================================
    
    V7PhaseSwitch(~v7phase,"hodge_structures",Sprintf("hodge_%o",l));
    QC_check_away_height_contract(away_height_function,target_values_list,bQ_xy,l,p);
    t1 := Cputime();
    if pl gt 0 then printf  " Computing Hodge filtration for correspondence %o.\n", l; end if;
    if pl gt 0 then
      printf " Hodge method: %o.\n",hodge_method_eff;
    end if;

    if assigned betafil then delete betafil; end if;
    if assigned hodge_diag then delete hodge_diag; end if;
    hodge_validate_this := false;
    hodge_prec := source_N; 
    hodge_attempts := 0;
    hodge_using_split_fallback := false;
    hodge_ambient_seconds := 0;
    hodge_restored:=v15_l le #precomputed_hodge_correspondences and
      not (precomputed_hodge_correspondences[v15_l] cmpeq 0);
    if hodge_restored then
      saved_hodge:=precomputed_hodge_correspondences[v15_l];
    elif recovery_reuse then
      hodge_restored,saved_hodge,hodge_origin:=QCReuseHodge(checkpoint_prefix,
        v2_prefix,v15_l,data,Z,bQ_xy,v14_basis_digest,source_N,hodge_validate or debug,pl);
      if not hodge_restored then
        hodge_restored,saved_hodge,hodge_origin:=QCReuseHodge(resume_checkpoint_prefix,
          resume_checkpoint_prefix,v15_l,data,Z,bQ_xy,v14_basis_digest,source_N,hodge_validate or debug,pl);
      end if;
    end if;
    if hodge_restored then
      if #saved_hodge lt 5 then
        // v15: restore messages name the original (list) number v15_l.
        error Sprintf("Precomputed Hodge correspondence %o is malformed",v15_l);
      end if;
      eta:=saved_hodge[1]; betafil:=saved_hodge[2];
      gammafil:=saved_hodge[3]; hodge_loss:=saved_hodge[4];
      hodge_prec:=saved_hodge[5];
      hodge_validate_this:=#saved_hodge ge 6 select saved_hodge[6] else false;
      if recovery_reuse then
        assert hodge_prec ge source_N;
        assert not (hodge_validate or debug) or hodge_validate_this;
      end if;
      // v14: # is undefined on vectors (betafil, gammafil and eta are
      // vectors), so v13 raised "Bad argument types" here on every restore.
      if #Eltseq(betafil) ne g or #Eltseq(gammafil) ne Degree(Q) or
          #Eltseq(eta) ne #data`basis-2*g then
        error Sprintf(
          "Precomputed Hodge correspondence %o has incompatible dimensions",v15_l);
      end if;
      v14_identity_ok:=V14RestoreIdentityOK(#saved_hodge ge 7 select saved_hodge[7] else 0,
        V14HodgeIdentity(data,Z,bQ_xy,v14_basis_digest),
        Sprintf("Hodge record for correspondence %o",v15_l),allow_unverified_restores:
        hint:=v15_identity_hint);
      if pl gt 0 then
        printf " Restored validated Hodge correspondence %o from the supplied checkpoint.\n",l;
      end if;
      QCRecordTiming(timing_file,timing_label_eff,"hodge_correspondence_restore",
        l,0,p,N,g,Sprintf("prec=%o,validated=%o",hodge_prec,
          hodge_validate_this));
    else
    repeat
      try
        if hodge_method_eff eq "split" or hodge_using_split_fallback then
          if bpt cmpeq 0 then
            bpt:=QC_generic_base_place(data,bQ_xy:profile:=cohomology_profile);
          end if;
          eta,betafil,gammafil,hodge_loss := hodge_data_split(data,Z,bpt: prec := hodge_prec);
        elif hodge_method_eff eq "hybrid" then
          if hodge_hybrid_ambient_cache cmpeq 0 or hodge_hybrid_ambient_prec lt hodge_prec then
            if pl gt 0 then printf " Computing cached hybrid Hodge ambient data to precision %o.\n", hodge_prec; end if;
            thodgeamb := Cputime();
            hodge_hybrid_ambient_cache := hodge_hybrid_ambient_data(data,bpt:
              prec := hodge_prec, guard_digits := hodge_guard_digits,
              optimize_fields := true,
              preferred_fields := cpm_hybrid_diag cmpeq 0 select [* *]
                else cpm_hybrid_diag`optimized_fields,
              shared_local_cache := cpm_shared_local_cache,
              infinity_context := infinity_context, base_point_xy := bQ_xy,
              // v15: on the efr path only hodge_prec-N (the retry
              // increment) lengthens the exact t-adic series.
              initial_prec := source_N,
              printlevel := pl);
            hodge_hybrid_ambient_prec := hodge_prec;
            hodge_hybrid_solver_cache := hodge_hybrid_new_solver_cache();
            QC_write_checkpoint(checkpoint_prefix,
              Sprintf("hodge_hybrid_ambient_lean_prec%o", hodge_prec),
              hodge_hybrid_checkpoint(hodge_hybrid_ambient_cache), pl);
            hodge_ambient_elapsed := Cputime()-thodgeamb;
            hodge_ambient_seconds +:= hodge_ambient_elapsed;
            if pl gt 0 then print "Time for cached hybrid Hodge ambient data: ", hodge_ambient_elapsed; end if;
            QCRecordTiming(timing_file, timing_label_eff, "hodge_ambient", l,
              hodge_ambient_elapsed, p, N, g,
              Sprintf("method=hybrid,prec=%o,shared_cup_local=%o,field_optimization_failed=%o,field_presentation_reused=%o,conorm_fallback=%o",
                hodge_prec,hodge_hybrid_ambient_cache`shared_local_expansions,
                true in hodge_hybrid_ambient_cache`field_optimization_failed,
                true in hodge_hybrid_ambient_cache`field_presentation_reused,
                true in hodge_hybrid_ambient_cache`conorm_fallback_used));
          end if;
          hodge_validate_this := hodge_validate or debug or hodge_attempts gt 0;
          eta,betafil,gammafil,hodge_loss,hodge_diag,hodge_hybrid_solver_cache :=
            hodge_hybrid_data_from_ambient_cached_diagnostic(
              hodge_hybrid_ambient_cache,Z,hodge_hybrid_solver_cache:
              validate := hodge_validate_this, printlevel := pl);
        else
          if hodge_placewise_ambient_cache cmpeq 0 or
              hodge_placewise_ambient_prec lt hodge_prec then
            if pl gt 0 then printf " Computing cached placewise Hodge ambient data to precision %o.\n", hodge_prec; end if;
            thodgeamb := Cputime();
            hodge_placewise_ambient_cache := hodge_ambient_data(data,bpt:
              prec := hodge_prec, printlevel := pl);
            hodge_placewise_ambient_prec := hodge_prec;
            QC_write_checkpoint(checkpoint_prefix,
              Sprintf("hodge_placewise_ambient_prec%o", hodge_prec),
              hodge_placewise_ambient_cache, pl);
            hodge_ambient_elapsed := Cputime()-thodgeamb;
            hodge_ambient_seconds +:= hodge_ambient_elapsed;
            if pl gt 0 then print "Time for cached placewise Hodge ambient data: ", hodge_ambient_elapsed; end if;
            QCRecordTiming(timing_file, timing_label_eff, "hodge_ambient", l,
              hodge_ambient_elapsed, p, N, g,
              Sprintf("method=placewise,prec=%o", hodge_prec));
          end if;
          eta,betafil,gammafil,hodge_loss :=
            hodge_data_from_ambient(hodge_placewise_ambient_cache,Z);
        end if;
      catch e;
        // v14: an exact-check failure is deterministic (wrong b0_1, eta
        // rank, inconsistent ambient), not a precision problem; retrying or
        // falling back to split Hodge would hide it.
        if Type(e`Object) eq MonStgElt and
            Position(e`Object,"Hybrid Hodge exact check failed") gt 0 then
          error e`Object;
        end if;
        hodge_attempts +:= 1;
        if pl gt 0 then
          printf " Hodge attempt %o failed at precision %o: %o\n", hodge_attempts, hodge_prec, e`Object;
        end if;
        if hodge_method_eff eq "split" or hodge_using_split_fallback then
          if hodge_prec ge hodge_max_prec then
            error Sprintf("Splitting-field Hodge failed up to relative precision %o.", hodge_prec);
          end if;
          hodge_prec +:= 5;
          if pl gt 0 then printf " Retrying splitting-field Hodge at precision %o.\n", hodge_prec; end if;
        elif hodge_method_eff ne "split" and hodge_fallback_split and
            (hodge_attempts ge 3 or hodge_prec ge hodge_max_prec) then
          if pl gt 0 then
            printf " %o Hodge failed after %o attempts up to precision %o; falling back to splitting-field Hodge.\n",
                   hodge_method_eff,hodge_attempts,hodge_prec;
          end if;
          hodge_using_split_fallback := true;
        elif hodge_prec ge hodge_max_prec then
          error Sprintf("Hodge computation failed up to relative precision %o. Rerun with hodge_split := true or hodge_fallback_split := true.", hodge_prec);
        else
          if pl gt 0 then printf " Hodge computation failed at relative precision %o; increasing precision.\n", hodge_prec; end if;
          hodge_prec +:= 5;
          if hodge_method_eff eq "hybrid" then
            hodge_hybrid_ambient_cache := precomputed_hodge_hybrid_ambient;
            hodge_hybrid_ambient_prec := hodge_hybrid_ambient_cache cmpeq 0
              select 0 else hodge_hybrid_ambient_cache`prec;
            hodge_hybrid_solver_cache := hodge_hybrid_new_solver_cache();
          elif hodge_method_eff eq "placewise" then
            hodge_placewise_ambient_cache := precomputed_hodge_ambient;
            hodge_placewise_ambient_prec := hodge_placewise_ambient_cache cmpeq 0
              select 0 else hodge_placewise_ambient_cache`prec;
          end if;
        end if;
      end try;
    until assigned betafil;
    end if;

    // The pole-order statistic is not a p-adic sensitivity certificate.
    // Recompute the lambda bound even when exact Hodge values were restored.
    if not assigned hodge_lambda then
      if not cup_is_standard or not &and[sympl_basis_change[i,j] eq
          (i eq j select 1 else 0):i in [1..g],j in [1..2*g]] then
        error "PRECISION_AUDIT: Hodge lambda requires standard cup and holomorphic-first basis";
      end if;
      if hodge_method_eff eq "hybrid" and not hodge_using_split_fallback then
        if hodge_hybrid_ambient_cache cmpeq 0 then
          hodge_hybrid_ambient_cache:=hodge_hybrid_ambient_data(data,bpt:
            prec:=hodge_prec,guard_digits:=hodge_guard_digits,optimize_fields:=true,
            shared_local_cache:=cpm_shared_local_cache,infinity_context:=infinity_context,
            base_point_xy:=bQ_xy,initial_prec:=source_N,printlevel:=pl);
          hodge_hybrid_ambient_prec:=hodge_prec;
        end if;
        hodge_lambda,hodge_lambda_evidence:=QCAuditedHodgeLambda(hodge_hybrid_ambient_cache,p:printlevel:=pl);
      else
        // Reference audit route for the other Hodge implementations.
        // Large unramified C17 runs use the certified operator bound above.
        hodge_lambda:=Infinity();
        for E in QC_admissible_Z_basis(g) do
          assert CheckNiceZ(E,g:verbose:=false);
          if hodge_method_eff eq "split" or hodge_using_split_fallback then
            etaE,betaE,gammaE:=hodge_data_split(data,E,bpt:prec:=hodge_prec);
          else
            etaE,betaE,gammaE:=hodge_data_from_ambient(hodge_placewise_ambient_cache,E);
          end if;
          hodge_lambda:=Min([hodge_lambda,minvalp(etaE,p),minvalp(betaE,p)] cat
            [Valuation(c,p):c in &cat[Coefficients(a):a in Eltseq(gammaE)]|c ne 0]);
        end for;
        hodge_lambda_evidence:=[*"reference_lattice",hodge_lambda*];
      end if;
      if QC_checkpoint_enabled(checkpoint_prefix) then
        assert QC_algebra_verify_or_write(checkpoint_prefix cat "_precision_hodge_lambda_v1.bin",
          [*"QCMOD_FULL_HODGE_LAMBDA_V1",Q,p,source_N,source_Ncorr,data`basis,bQ_xy,hodge_prec,hodge_method_eff*],
          hodge_lambda_evidence);
      end if;
    end if;
    Nhodge := Ncorr + Min(0,hodge_lambda);
    if Nhodge lt 1 then error "PRECISION_AUDIT: Hodge operator bound leaves no positive precision";end if;
    printf "QCI_CORRESPONDENCE_PRECISION correspondence=%o Ncorr=%o lambda=%o Nhodge=%o restored_exact_values=%o\n",
      v15_l,Ncorr,hodge_lambda,Nhodge,hodge_restored;

    hodge_was_validated := hodge_restored and hodge_validate_this;
    if not hodge_restored and hodge_method_eff eq "hybrid" and
        assigned hodge_diag and not hodge_using_split_fallback then
      hodge_was_validated := hodge_validate_this;
    end if;
    if not hodge_restored then
      QC_write_checkpoint(checkpoint_prefix, Sprintf("hodge_corr%o", v15_l),
        <eta,betafil,gammafil,hodge_loss,hodge_prec,hodge_was_validated,
          V14HodgeIdentity(data,Z,bQ_xy,v14_basis_digest)>,pl);
    end if;
    if assigned saved_hodge then delete saved_hodge;end if;

    if pl gt 1 then 
      printf  " eta =  %o.\n", eta; 
      printf  " beta_fil  =  %o.\n", betafil; 
      printf  " gamma_fil =  %o.\n\n", gammafil; 
    end if;

    Append(~audited_betafils,betafil);
    Append(~valetas, minvalp(eta, p));
    Append(~valbetafils, minvalp(betafil, p));
    Append(~maxdeggammafils, Max([Degree(a) : a in Eltseq(gammafil)]));
    Append(~minvalgammafils, 
        Min([Min([0] cat [Valuation(c, p) : c in Coefficients(a)]) : a in Eltseq(gammafil)]));

    t2:= Cputime();
    print "Time for Hodge filtration for this correspondence: ", t2-t1;
    hodge_timing_notes := Sprintf(
      "method=%o,prec=%o,loss=%o,attempts=%o,validated=%o,restored=%o,split_fallback=%o,reuse_ambient=%o",
      hodge_method_eff,hodge_prec,hodge_loss,hodge_attempts,
      hodge_was_validated,hodge_restored,hodge_using_split_fallback,
      hodge_reuse_ambient);
    if hodge_method_eff eq "hybrid" and assigned hodge_diag and not hodge_using_split_fallback then
      hodge_timing_notes cat:= Sprintf(
        ",degx=%o,poleorder=%o,matrix_build=%o,cache_hits=%o,cache_misses=%o",
        hodge_diag`degx,hodge_diag`poleorder,hodge_diag`matrix_build_seconds,
        hodge_diag`solver_cache_hits,hodge_diag`solver_cache_misses);
    end if;
    QCRecordTiming(timing_file, timing_label_eff, "hodge_filtration", l,
      t2-t1-hodge_ambient_seconds, p, N, g, hodge_timing_notes);

    V7PhaseSwitch(~v7phase,"frobenius_structures",Sprintf("mixed_extension_%o",l));
    // ==========================================================
    // ===                  FROBENIUS                      ===
    // ==========================================================
    
    t1 := Cputime();
    if pl gt 0 then printf  " Computing Frobenius structure for correspondence %o.\n", l; end if;
    frob_ambient_seconds := 0;
    frob_legacy_recertified:=false;
    frob_legacy_raw:=false;
    frob_restored:=v15_l le #precomputed_frobenius_structures and
      not (precomputed_frobenius_structures[v15_l] cmpeq 0);
    if frob_restored then
      error "PRECISION_AUDIT: unversioned supplied Frobenius structures have unaudited precision";
      saved_frob:=precomputed_frobenius_structures[v15_l];
    elif recovery_reuse then
      frob_restored,saved_frob,frob_origin:=QCReuseRead(checkpoint_prefix,
        v2_prefix,Sprintf("frob_structure_corr%o_audited_v1",v15_l),pl);
    end if;
    if not frob_reuse_ambient then
      frob_ambient_cache := 0;
    end if;
    if not frob_restored and frob_ambient_cache cmpeq 0 then
      if pl gt 0 then print " Computing cached Frobenius ambient data."; end if;
      tfrobamb := Cputime();
      s38_image_count := #frob_basis_images_cache;
      if s38_images_released then
        error "MEMCUT: the Frobenius basis images were released; resume the run to rebuild the ambient";
      end if;
      if s38_images_own and QC_checkpoint_enabled(checkpoint_prefix) and
          s38_image_count eq #data`basis and s38_image_count gt 2*g then
        // Memory-cut patch: pass the images in a store and keep no reference, so
        // frob_struc_ambient can free the first 2g after its phi^*omega loop. The
        // checkpoint they were just read from is not rewritten.
        s38_store := NewStore(); StoreSet(s38_store,"images",frob_basis_images_cache);
        frob_basis_images_cache := [* *]; s38_images_released := true;
        error if not (frobenius_factored and frobenius_fused_method eq "auto" and
          frobenius_zf_method eq "packed" and frob_reuse_ambient and not height_algebra_validate),
          "STREAM: incompatible Frobenius options";
        frob_ambient_cache := frob_struc_ambient(mixed_data,b0pt : image_store:=s38_store,
          stream_prefix:=checkpoint_prefix,stream_source:=resume_checkpoint_prefix,
          image_exponent:=data`Nmax);
      else
        frob_ambient_cache := frob_struc_ambient(data,b0pt :
          frob_basis_images:=frob_basis_images_cache);
        if QC_checkpoint_enabled(checkpoint_prefix) then
          QC_write_checkpoint(checkpoint_prefix,"frob_basis_images",
            QC_frob_basis_images_checkpoint(data,
              frob_ambient_cache`frob_basis_images),pl);
        end if;
      end if;
      frob_ambient_elapsed := Cputime()-tfrobamb;
      frob_ambient_seconds +:= frob_ambient_elapsed;
      if pl gt 0 then print "Time for cached Frobenius ambient data: ", frob_ambient_elapsed; end if;
      QCRecordTiming(timing_file, timing_label_eff, "frobenius_ambient", l,
        frob_ambient_elapsed, p, N, g,
        Sprintf("coleman_images_reused=%o",s38_image_count ge 2*g));
    end if;
    if frob_restored then
      if #saved_frob lt 2 then
        error Sprintf("Precomputed Frobenius structure %o is malformed",v15_l);
      end if;
      if frob_legacy_raw then
        if s38_images_released then
          error "MEMCUT: a legacy Frobenius record needs the released basis images; resume the run";
        end if;
        G,NG,frob_recert_evidence:=QCAuditedFrobeniusRestore(saved_frob,data,Z,eta,
          b0pt,Nhodge,v14_basis_digest,frob_basis_images_cache:printlevel:=pl);
        frob_legacy_recertified:=true;
        assert QC_algebra_verify_or_write(Sprintf("%o_precision_frobenius_reuse_corr%o.bin",checkpoint_prefix,v15_l),
          [*"QCMOD_FULL_RAW_G_RECERTIFICATION_V1",data`Q,p,N,data`Nmax,data`basis,Z,eta,b0pt,Nhodge*],
          frob_recert_evidence);
      else
        G:=saved_frob[1]; NG:=saved_frob[2];
      end if;
      if not V8FrobeniusCompatible(G,mixed_data,Z,b0pt) then
        error Sprintf(
          "Precomputed Frobenius structure %o does not match this run (dimensions, or for factored G: curve, prime, basis, base point, Frobenius matrix or Z)%o",v15_l,v15_identity_hint);
      end if;
      if not frob_legacy_recertified then
      v14_identity_ok:=V14RestoreIdentityOK(#saved_frob ge 3 select saved_frob[3] else 0,
        V14FrobeniusIdentity(mixed_data,Z,eta,b0pt,Nhodge,v14_basis_digest),
        Sprintf("Frobenius structure for correspondence %o",v15_l),allow_unverified_restores:
        hint:=v15_identity_hint);
      end if;
      printf "V3_RESTORE stage=frobenius correspondence=%o source=%o identity_checked=true\n",v15_l,frob_origin;
      frob_structure_seconds:=0;
      if pl gt 0 then
        printf " Restored Frobenius structure for correspondence %o from the supplied checkpoint.\n",l;
      end if;
      QCRecordTiming(timing_file,timing_label_eff,
        "frobenius_structure_restore",l,0,p,N,g,Sprintf("NG=%o",NG));
    else
      tfrob_structure := Cputime();
      V8AttachFrobeniusFamily(~frob_ambient_cache,global_frobenius_algebra,height_algebra_validate:
        checkpoint_prefix:=QC_checkpoint_enabled(checkpoint_prefix) select checkpoint_prefix cat "_family_input" else "",
        checkpoint_io:=recovery_reuse select [*QC_algebra_read,QC_algebra_write,
          QC_algebra_file_action,QC_algebra_write_value,QC_algebra_verify_value*] else [* *]);
      V8ProjectFrobeniusFamily(~frob_ambient_cache,Z,~family_found,~family_value);
      if not family_found and frobenius_zf_method eq "packed" and frobenius_fused_method eq "auto"
        and not assigned frob_ambient_cache`stream then
        V11PrepareScalarContraction(~frob_ambient_cache);
      end if;
      G, NG := frob_struc_from_ambient(frob_ambient_cache,Z,eta : N:=Nhodge,
        timing_file:=timing_file,timing_label:=timing_label_eff,
        timing_index:=l,printlevel:=pl,zf_method:=frobenius_zf_method,
        reduction_method:=frobenius_reduction_method,
        fused_method:=frobenius_fused_method,factored:=frobenius_factored,
        reuse_boundary:=frobenius_reuse_boundary);
      frob_structure_seconds := Cputime()-tfrob_structure;
      QCRecordTiming(timing_file,timing_label_eff,"frobenius_structure",l,
        frob_structure_seconds,p,N,g,Sprintf("Nhodge=%o",Nhodge));
    end if;
    if not frob_restored or frob_legacy_recertified then
      QC_write_checkpoint(checkpoint_prefix, Sprintf("frob_structure_corr%o_audited_v1", v15_l),
        <G, NG, V14FrobeniusIdentity(mixed_data,Z,eta,b0pt,Nhodge,v14_basis_digest)>, pl);
    end if;
    if assigned saved_frob then delete saved_frob;end if;
    // Local scope prevents reusing a matrix belonging to another Z.
    v3_zcache:=V3TransportNew(Z,v15_l);
    v3_zk:=0; v3_gamma_hits:=0;
    active_point_indices:=is_final_correspondence select
      [1..numberofpoints] else Setseq(Seqset(ks));
    if pl gt 0 and not is_final_correspondence then
      printf " Auxiliary height correspondence %o: restricting Frobenius transport to %o rational-point disks.\n",
        l,#active_point_indices;
    end if;
    G_list := [*0:i in [1..numberofpoints]*];
      // evaluations of G at required Teichmueller points (0 elsewhere)
    tfrob_eval := Cputime();
    if V8IsFactoredFrobenius(G) and assigned G`stream then
      stream_points:=[[IntegerRing()!c:c in xy_coordinates(teichpoints[i],data)]:
        i in active_point_indices|not is_bad(Qppoints[i],data)];
      v7_G_evaluation_cache:=StreamGEvaluation(G,r,v7_G_evaluation_cache,stream_points);
    else
      v7_G_evaluation_cache:=V8PrepareGEvaluation(G,r,v7_G_evaluation_cache);
    end if;
    for i in active_point_indices do
      if is_bad(Qppoints[i],data) then
        G_list[i]:=0;
      else
        P  := teichpoints[i]; // P is the Teichmueller point in this disk
        pt := [IntegerRing()!c : c in xy_coordinates(P, data)]; // xy-coordinates of P
        V8EvaluateG(~v7_G_evaluation_cache,G,pt,~valueG);
        G_list[i]:=valueG; // P is finite good, so no precision loss. 
      end if;
    end for;
    frob_eval_seconds := Cputime()-tfrob_eval;
    printf "EFR7_G_EVALUATION hits=%o misses=%o cumulative=true\n",v7_G_evaluation_cache`hits,v7_G_evaluation_cache`misses;
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_G_evaluation",l,
      frob_eval_seconds,p,N,g,Sprintf("points=%o,auxiliary=%o",
        #active_point_indices,not is_final_correspondence));
    // A legacy restored G can retain the entire primitive list through its top block.
    if frob_restored then v7_G_evaluation_cache:=0;end if;
    delete G;
    error if Nhodge gt N or Min(Nhodge,NG) lt 1, "MIXED15: invalid mixed-extension precision";
    Ncurrent := Min(Nhodge, NG);

    frob_transport_ambient_seconds := 0;
    frob_validation_seconds := 0;
    frob_base_ambient_seconds := 0;
    frob_base_validation_seconds := 0;
    tfrob_base_transport := Cputime();
    if frob_transport_method eq "cached" then
      if frob_base_transport_cache cmpeq 0 then
        tambient_local:=Cputime();
        frob_base_transport_cache:=parallel_transport_pair_ambient(
          bQ,b0,data:prec:=prec,N:=Nhodge,
          infpoints:=v15_transport_infpoints,
          basis_context:=v15_transport_basis);
        frob_base_ambient_seconds:=Cputime()-tambient_local;
        frob_transport_ambient_seconds +:= frob_base_ambient_seconds;
      end if;
      V3TransportMatrix(~v3_zcache,frob_base_transport_cache,true,~v3_zk);
      PhiAZb_to_b0,Nptb0:=parallel_transport_from_ambient(
        frob_base_transport_cache,v3_zk,eta:v3_direct:=true,N:=Nhodge,
        contraction_method:=transport_contraction_method);
      if frob_validate then
        tvalidate_local:=Cputime();
        PhiAZb_to_b0_legacy,Nptb0_legacy:=parallel_transport(
          bQ,b0,Z,eta,data:prec:=prec,N:=Nhodge,
          contraction_method:="legacy",
          infpoints:=v15_transport_infpoints);
        assert PhiAZb_to_b0 eq PhiAZb_to_b0_legacy;
        assert Nptb0 eq Nptb0_legacy;
        frob_base_validation_seconds:=Cputime()-tvalidate_local;
        frob_validation_seconds +:= frob_base_validation_seconds;
      end if;
    else
      PhiAZb_to_b0,Nptb0:=parallel_transport(
        bQ,b0,Z,eta,data:prec:=prec,N:=Nhodge,
        contraction_method:=transport_contraction_method,
        infpoints:=v15_transport_infpoints);
    end if;
    frob_base_transport_seconds := Cputime()-tfrob_base_transport;
    if frob_transport_method eq "cached" then
      frob_base_transport_seconds -:= frob_base_ambient_seconds;
      frob_base_transport_seconds -:= frob_base_validation_seconds;
    end if;
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_base_transport",l,
      frob_base_transport_seconds,p,N,g,
      Sprintf("method=%o",frob_transport_method));
    for i := 1 to 2*g do
      PhiAZb_to_b0[2*g+2,i+1] := -PhiAZb_to_b0[2*g+2,i+1];
    end for;

    PhiAZb := [* 0 : i in [1..numberofpoints] *];
      // Frobenius on A_Z(b,P), with zero placeholders for disks not needed
      // by an auxiliary height-only correspondence.

    Ncurrent := Min(Ncurrent, Nptb0);
    Nfrob_equiv_iso := Ncurrent;
    minvalPhiAZbs := [0 : i in [1..numberofpoints]];
    frob_point_transport_seconds := 0;
    frob_equiv_iso_seconds := 0;
    frob_point_compose_seconds := 0;
    for i in active_point_indices do

      if G_list[i] eq 0 then
        PhiAZb[i] := 0;
      else 
        tlocal := Cputime();
        local_ambient_seconds:=0;
        if frob_transport_method eq "cached" then
          if frob_point_transport_cache[i] cmpeq 0 then
            tambient_local:=Cputime();
            frob_point_transport_cache[i]:=parallel_transport_pair_ambient(
              teichpoints[i],Qppoints[i],data:prec:=prec,N:=Nhodge,
              infpoints:=v15_transport_infpoints,
              basis_context:=v15_transport_basis);
            local_ambient_seconds:=Cputime()-tambient_local;
            frob_transport_ambient_seconds +:= local_ambient_seconds;
          end if;
          V3TransportMatrix(~v3_zcache,frob_point_transport_cache[i],true,~v3_zk);
          pti,Npti:=parallel_transport_from_ambient(
            frob_point_transport_cache[i],v3_zk,eta:v3_direct:=true,N:=Nhodge,
            contraction_method:=transport_contraction_method);
        else
          pti,Npti:=parallel_transport(teichpoints[i],Qppoints[i],Z,eta,data:
            prec:=prec,N:=Nhodge,
            contraction_method:=transport_contraction_method,
            infpoints:=v15_transport_infpoints);
        end if;
        frob_point_transport_seconds +:= Cputime()-tlocal;
        frob_point_transport_seconds -:= local_ambient_seconds;
        if frob_validate and frob_transport_method eq "cached" then
          tvalidate_local:=Cputime();
          pti_legacy,Npti_legacy:=parallel_transport(
            teichpoints[i],Qppoints[i],Z,eta,data:prec:=prec,N:=Nhodge,
            contraction_method:="legacy",
            infpoints:=v15_transport_infpoints);
          assert pti eq pti_legacy;
          assert Npti eq Npti_legacy;
          frob_validation_seconds +:= Cputime()-tvalidate_local;
        end if;
        tlocal := Cputime();
        V8FrobeniusEquivariantIso(~v8_equiv_cache,G_list[i],data,Ncurrent,~isoi,~Nisoi);
        frob_equiv_iso_seconds +:= Cputime()-tlocal;
        if frob_validate then
          tvalidate_local:=Cputime();
          isoi_legacy,Nisoi_legacy:=frob_equiv_iso_legacy(
            G_list[i],data,Ncurrent);
          assert isoi eq isoi_legacy;
          assert Nisoi eq Nisoi_legacy;
          frob_validation_seconds +:= Cputime()-tvalidate_local;
        end if;
        tlocal := Cputime();
        MNi := Npti lt Nisoi select Parent(pti) else Parent(isoi);
        PhiAZb[i] := MNi!(pti*PhiAZb_to_b0*isoi);
        Nfrob_equiv_iso := Min(Nfrob_equiv_iso, minprec(PhiAZb[i]));
        minvalPhiAZbs[i] := minval(PhiAZb[i]);
        frob_point_compose_seconds +:= Cputime()-tlocal;
      end if;
    end for;
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_point_transport",l,
      frob_point_transport_seconds,p,N,g,
      Sprintf("method=%o,points=%o",frob_transport_method,
        #active_point_indices));
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_equiv_iso",l,
      frob_equiv_iso_seconds,p,N,g,Sprintf("points=%o",
        #active_point_indices));
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_point_compose",l,
      frob_point_compose_seconds,p,N,g,Sprintf("points=%o",
        #active_point_indices));
    Ncurrent := Min(Ncurrent,Nfrob_equiv_iso);
    error if Ncurrent lt 1 or Ncurrent gt N,"MIXED15: insufficient transport precision";
    // MIXED15 resource guard. It stops the run, and changes no certificate,
    // when too few digits remain after the Frobenius structure and transport.
    printf "MIXED15_PRECISION correspondence=%o Ncurrent=%o floor=%o\n",l,Ncurrent,mixed_min_Ncurrent;
    error if Ncurrent lt mixed_min_Ncurrent,Sprintf(
      "MIXED15_PRECISION_STOP: Ncurrent=%o is below the floor %o after correspondence %o. Roll back and use the 25-digit release.",
      Ncurrent,mixed_min_Ncurrent,l);
    if is_final_correspondence then
      Append(~c1s,Min([minvalPhiAZbs[i]:i in active_point_indices]));
    end if;

    PhiAZb_to_z := [* 0 : i in [1..numberofpoints] *];
      // Only final QC correspondences need local power-series transports.
    tfrob_to_z := Cputime();
    frob_to_z_ambient_seconds:=0;
    frob_to_z_validation_seconds:=0;
    for i in (is_final_correspondence select active_point_indices else []) do
      if G_list[i] eq 0 then
        PhiAZb_to_z[i]:=0;
      elif frob_transport_method eq "cached" then
        if frob_to_z_transport_cache[i] cmpeq 0 then
          tambient_local:=Cputime();
          frob_to_z_transport_cache[i]:=transport_series_ambient(
            Qppoints[i],data:prec:=prec,N:=Nhodge,
            infpoints:=v15_transport_infpoints,
            basis_context:=v15_transport_basis);
          local_to_z_ambient_seconds:=Cputime()-tambient_local;
          frob_to_z_ambient_seconds +:= local_to_z_ambient_seconds;
          frob_transport_ambient_seconds +:= local_to_z_ambient_seconds;
        end if;
        V3TransportMatrix(~v3_zcache,frob_to_z_transport_cache[i],false,~v3_zk);
        PhiAZb_to_z_local,xt_cached,bt_cached:=
          parallel_transport_to_z_from_ambient(
            frob_to_z_transport_cache[i],v3_zk,eta:v3_direct:=true,
            contraction_method:=transport_contraction_method);
        PhiAZb_to_z[i]:=PhiAZb_to_z_local*PhiAZb[i];
        if frob_validate then
          tvalidate_local:=Cputime();
          PhiAZb_to_z_legacy,xt_legacy,bt_legacy:=parallel_transport_to_z(
            Qppoints[i],Z,eta,data:prec:=prec,N:=Nhodge,
            contraction_method:="legacy",
            infpoints:=v15_transport_infpoints);
          assert PhiAZb_to_z_local eq PhiAZb_to_z_legacy;
          assert xt_cached eq xt_legacy;
          assert bt_cached eq bt_legacy;
          local_to_z_validation_seconds:=Cputime()-tvalidate_local;
          frob_to_z_validation_seconds +:= local_to_z_validation_seconds;
          frob_validation_seconds +:= local_to_z_validation_seconds;
        end if;
      else
        PhiAZb_to_z[i]:=parallel_transport_to_z(
          Qppoints[i],Z,eta,data:prec:=prec,N:=Nhodge,
          contraction_method:=transport_contraction_method,
          infpoints:=v15_transport_infpoints)*PhiAZb[i];
      end if;
    end for;
    frob_to_z_seconds := Cputime()-tfrob_to_z;
    if frob_transport_method eq "cached" then
      frob_to_z_seconds -:= frob_to_z_ambient_seconds;
      frob_to_z_seconds -:= frob_to_z_validation_seconds;
    end if;
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_transport_to_z",l,
      frob_to_z_seconds,p,N,g,
      Sprintf("method=%o,points=%o",frob_transport_method,
        is_final_correspondence select #active_point_indices else 0));
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_transport_ambient",l,
      frob_transport_ambient_seconds,p,N,g,
      Sprintf("method=%o",frob_transport_method));
    QCRecordTiming(timing_file,timing_label_eff,"frobenius_transport_validation",l,
      frob_validation_seconds,p,N,g,
      Sprintf("enabled=%o",frob_validate));
    if l eq 1 and not transport_ambient_restored then
      if QC_checkpoint_enabled(checkpoint_prefix) then
        transport_ambient_write_checkpoint(
          checkpoint_prefix cat "_transport_ambient_lean",
          frob_base_transport_cache,frob_point_transport_cache,
          frob_to_z_transport_cache,pl);
      end if;
    end if;
    if frob_validate and frob_transport_method eq "cached" then
      QCRecordTiming(timing_file,timing_label_eff,
        "frobenius_exact_comparison",l,0,p,N,g,
        "cached_vs_legacy=passed,transport=true,equiv_iso=true");
    end if;
    t2 := Cputime();
    print "Time for Frobenius: ", t2-t1;
    QCRecordTiming(timing_file, timing_label_eff, "frobenius", l,
      t2-t1-frob_ambient_seconds-frob_validation_seconds, p, N, g,
      Sprintf("Nhodge=%o,Ncurrent=%o,transport_method=%o,reuse_ambient=%o",
        Nhodge,Ncurrent,frob_transport_method,frob_reuse_ambient));

    t1 := Cputime();
    gammafil_listb_to_z := [* 0 : k in [1..numberofpoints] *]; // evaluations of gammafil at local coordinates for all points 
    if is_final_correspondence then
      if pl gt 2 then printf  "Computing expansions of the filtration-respecting function gamma_fil.\n"; end if;
      for i in active_point_indices do
        if G_list[i] ne 0 then
          // Only reuse coordinates at this point, with the same precision.
          // expand_algebraic_function still performs its original evaluation.
          exp_pt:=Qppoints[i];
          if frob_transport_method eq "cached" and not (frob_to_z_transport_cache[i] cmpeq 0) then
            v3_A:=frob_to_z_transport_cache[i];
            assert QC_local_points_equal(v3_A`P,exp_pt) and v3_A`prec eq prec;
            assert v3_A`p eq p and v3_A`g eq g and #v3_A`btold eq Degree(Q);
            assert v3_A`index eq 0 and not exp_pt`inf and not is_bad(exp_pt,data);
            assert Precision(Parent(v3_A`xtold)) ge prec;
            // A p-adic constant computed in an expansion can have fewer
            // positive-valuation digits than the point. Compare to the full
            // common absolute precision, requiring at least Nhodge digits.
            v3_origin:=[Coefficient(v3_A`xtold,0)] cat
              [Coefficient(v3_A`btold[j],0):j in [1..Degree(Q)]];
            v3_point:=[exp_pt`x] cat Eltseq(Vector(exp_pt`b));
            v3_exact_origin:=true;
            for jj in [1..#v3_origin] do
              aa:=v3_origin[jj]; bb:=v3_point[jj];
              common:=Min(AbsolutePrecision(aa),AbsolutePrecision(bb));
              error if Valuation(aa-bb) lt common, "V3_TRANSPORT: wrong series origin";
              if common lt Nhodge then v3_exact_origin:=false;end if;
            end for;
            if v3_exact_origin then
              exp_pt`xt:=v3_A`xtold; exp_pt`bt:=v3_A`btold; exp_pt`index:=v3_A`index;
              v3_gamma_hits+:=1;
            end if;
          end if;
          gammafil_listb_to_z[i] := expand_algebraic_function(
            exp_pt,gammafil,data,Nhodge,prec);
        end if;
      end for;
    end if;
    // ord_p(gamma_Fil) must bound the coefficients of the expansions on the
    // disks; take the minimum with the expansions actually computed.
    if is_final_correspondence then
      gamma_expansion_val := Min([Infinity()] cat [QC_min_coeff_valuation(gammafil_listb_to_z[i],p) :
        i in active_point_indices | G_list[i] ne 0]);
      if gamma_expansion_val lt minvalgammafils[l] then
        printf " ord_p(gamma_Fil) from expansions (%o) is below the rational-function bound (%o); using the expansions.\n", gamma_expansion_val, minvalgammafils[l];
        minvalgammafils[l] := gamma_expansion_val;
      end if;
    end if;
    t2:= Cputime();

    print "time for expansions: ", t2-t1;
    QCRecordTiming(timing_file,timing_label_eff,"gamma_expansions",l,
      t2-t1,p,N,g,Sprintf("auxiliary=%o",not is_final_correspondence));

    // ==========================================================
    // ===                  HEIGHTS                        ===
    // ==========================================================

    V7PhaseSwitch(~v7phase,"height_calculations",Sprintf("heights_%o",l));
    theights := Cputime();
    height_transport_seconds:=0;
    height_transport_ambient_seconds:=0;
    height_transport_validation_seconds:=0;
    height_transport_shared_series:=0;

    minvalchangebasis := 0;
    print "Ncurrent = ", Ncurrent;
    if #height_coeffs eq 0 or not use_log_basis then // Compute heights of auxiliary points.

      if IsZero(E1P) then
        E1_candidates:=[];
        cyclic_found:=false;
        if height_pairing_basis_method ne "equivariant" then
          // Collect every available point logarithm, then search individual
          // vectors and deterministic small combinations for a cyclic Tq
          // generator.  A valid combination defines the same Lie-algebra
          // basis without requiring one rational point to be cyclic itself.
          for i := 1 to #good_affine_rat_pts_xy_no_bpt do
            Qpti := i lt global_base_point_index select good_Qpoints[i]
                                else good_Qpoints[i+1];
            theight_transport_local:=Cputime();
            local_height_ambient_seconds:=0;
            if frob_transport_method eq "cached" then
              if height_point_transport_cache[i] cmpeq 0 then
                tambient_local:=Cputime();
                if not (frob_to_z_transport_cache[ks[i]] cmpeq 0) then
                  height_point_transport_cache[i]:=
                    parallel_transport_pair_from_series(
                      frob_to_z_transport_cache[ks[i]],Qpti,data);
                  height_transport_shared_series +:= 1;
                else
                  height_point_transport_cache[i]:=parallel_transport_pair_ambient(
                    Qppoints[ks[i]],Qpti,data:prec:=prec,N:=Nhodge,
                    infpoints:=v15_transport_infpoints,
                    basis_context:=v15_transport_basis);
                end if;
                local_height_ambient_seconds:=Cputime()-tambient_local;
                height_transport_ambient_seconds +:= local_height_ambient_seconds;
              end if;
              V3TransportMatrix(~v3_zcache,height_point_transport_cache[i],true,~v3_zk);
              pti,Npti:=parallel_transport_from_ambient(
                height_point_transport_cache[i],v3_zk,eta:v3_direct:=true,N:=Nhodge,
                contraction_method:=transport_contraction_method);
            else
              pti,Npti:=parallel_transport(
                Qppoints[ks[i]],Qpti,Z,eta,data:prec:=prec,N:=Nhodge,
                contraction_method:=transport_contraction_method,
                infpoints:=v15_transport_infpoints);
            end if;
            height_transport_seconds +:= Cputime()-theight_transport_local-
              local_height_ambient_seconds;
            if frob_validate and frob_transport_method eq "cached" then
              tvalidate_local:=Cputime();
              pti_legacy,Npti_legacy:=parallel_transport(
                Qppoints[ks[i]],Qpti,Z,eta,data:prec:=prec,N:=Nhodge,
                contraction_method:="legacy",
                infpoints:=v15_transport_infpoints);
              assert pti eq pti_legacy;
              assert Npti eq Npti_legacy;
              height_transport_validation_seconds +:=Cputime()-tvalidate_local;
            end if;
            MNi:=Npti lt Precision(BaseRing(PhiAZb[ks[i]]))
              select Parent(pti) else Parent(PhiAZb[ks[i]]);
            PhiP:=MNi!(pti*PhiAZb[ks[i]]);
            E1Pi:=Vector(BaseRing(PhiP),g,
              [PhiP[j+1,1]:j in [1..g]]);
            Append(~E1_candidates,E1Pi);
          end for;
          cyclic_source:="point_logarithms";
          cyclic_found,E1P,basisH0star,min_val_det_i,cyclic_coeffs,
            cyclic_precision:=QC_cyclic_basis_from_vectors(
              E1_candidates,Tq_small,Minimum(Ncurrent,Ncorr):printlevel:=pl);
          if not cyclic_found then
            // A point logarithm is convenient, not essential.  Try the
            // coordinate vectors of the ambient Hecke module next.
            if pl gt 0 then
              printf " Point-logarithm cyclic search failed at precision %o; trying an ambient Hecke-module generator.\n",
                cyclic_precision;
            end if;
            ambient_space:=VectorSpace(pAdicField(p,Ncurrent),g);
            ambient_candidates:=Basis(ambient_space);
            cyclic_source:="ambient_coordinates";
            cyclic_found,E1P,basisH0star,min_val_det_i,cyclic_coeffs,
              cyclic_precision:=QC_cyclic_basis_from_vectors(
                ambient_candidates,Tq_small,Minimum(Ncurrent,Ncorr):
                coefficient_bound:=2,printlevel:=pl);
          end if;
          print "Best cyclic-basis determinant valuation = ",min_val_det_i;
        end if;

        if cyclic_found then
          height_pairing_basis_mode:="cyclic";
        elif height_pairing_basis_method eq "cyclic" then
          error Sprintf(
            "No cyclic basis for H^0(Omega^1)^* was known below precision %o from either %o rational-point logarithms or the tested ambient Hecke-module generators",
            cyclic_precision,#E1_candidates);
        else
          // The cyclic power basis can have a large p-adic index even when
          // the underlying equivariant pairing space is perfectly integral.
          // Construct that space directly and p-saturate its exact lattice.
          tsaturated_basis:=Cputime();
          equivariant_bilinear_basis,equivariant_flat_rows:=
            QC_saturated_equivariant_bilinear_basis(
              Tq_small,p:printlevel:=pl);
          height_pairing_basis_mode:="equivariant";
          E1P:=1; // marks the correspondence-independent basis as initialized
          QC_write_checkpoint(checkpoint_prefix,
            "equivariant_bilinear_basis",
            <equivariant_bilinear_basis,equivariant_flat_rows>,pl);
          QCRecordTiming(timing_file,timing_label_eff,
            "height_pairing_equivariant_basis",l,
            Cputime()-tsaturated_basis,p,N,g,
            Sprintf("mod_%o_rank=%o",p,
              Rank(ChangeRing(equivariant_flat_rows,FiniteField(p)))));
        end if;
      end if; // IsZero(E1P)

      if height_pairing_basis_mode eq "cyclic" then
        changebasis:=Matrix(basisH0star)^(-1);
        // Inversion bound (I): cap the entries at nB+2*vB.
        if Type(BaseRing(changebasis)) eq FldPad then
          nB:=minprec(Matrix(basisH0star)); vB:=minval(changebasis);
          if nB+vB le 0 then error "CHANGEBASIS_PRECISION: inverse not certified"; end if;
          changebasis:=Matrix(BaseRing(changebasis),g,g,[c+O((BaseRing(changebasis)!p)^(Integers()!(nB+2*vB))):c in Eltseq(changebasis)]);
        end if;
        minvalchangebasis:=minval(changebasis);
        if pl gt 0 then
          if cyclic_source eq "point_logarithms" then
            printf " Using cyclic logarithm coefficients %o on non-base points %o; change-basis minimum valuation=%o.\n",
              cyclic_coeffs,good_affine_rat_pts_xy_no_bpt,minvalchangebasis;
          else
            printf " Using cyclic ambient-coordinate coefficients %o; change-basis minimum valuation=%o.\n",
              cyclic_coeffs,minvalchangebasis;
          end if;
        end if;
      else
        // Full rank modulo p certifies that this integral basis introduces
        // no p-adic precision loss in the global bilinear pairings.
        minvalchangebasis:=0;
        if pl gt 0 then
          printf " Using integral equivariant pairings; dimension=%o minimum_valuation=%o finite_precision_kernel=%o.\n",
            height_dimension,minvalchangebasis,generic_pairing;
        end if;
      end if;

    end if; //#height_coeffs eq 0 or not use_log_basis then 

    // heights contains the list of heights of auxiliary points
    if #height_coeffs eq 0 then // Compute heights of auxiliary points.
      if generic_pairing or #heights lt g then
        correspondence_pairing_rows:=[* *];
        i := 1;
        repeat 
          Qpti := i lt global_base_point_index select good_Qpoints[i]
                      else good_Qpoints[i+1];

          theight_transport_local:=Cputime();
          local_height_ambient_seconds:=0;
          if frob_transport_method eq "cached" then
            if height_point_transport_cache[i] cmpeq 0 then
              tambient_local:=Cputime();
              if not (frob_to_z_transport_cache[ks[i]] cmpeq 0) then
                height_point_transport_cache[i]:=
                  parallel_transport_pair_from_series(
                    frob_to_z_transport_cache[ks[i]],Qpti,data);
                height_transport_shared_series +:= 1;
              else
                height_point_transport_cache[i]:=parallel_transport_pair_ambient(
                  Qppoints[ks[i]],Qpti,data:prec:=prec,N:=Nhodge,
                  infpoints:=v15_transport_infpoints,
                  basis_context:=v15_transport_basis);
              end if;
              local_height_ambient_seconds:=Cputime()-tambient_local;
              height_transport_ambient_seconds +:= local_height_ambient_seconds;
            end if;
            V3TransportMatrix(~v3_zcache,height_point_transport_cache[i],true,~v3_zk);
            pti,Npti:=parallel_transport_from_ambient(
              height_point_transport_cache[i],v3_zk,eta:v3_direct:=true,N:=Nhodge,
              contraction_method:=transport_contraction_method);
          else
            pti,Npti:=parallel_transport(
              Qppoints[ks[i]],Qpti,Z,eta,data:prec:=prec,N:=Nhodge,
              contraction_method:=transport_contraction_method,
              infpoints:=v15_transport_infpoints);
          end if;
          height_transport_seconds +:= Cputime()-theight_transport_local-
            local_height_ambient_seconds;
          if frob_validate and frob_transport_method eq "cached" then
            tvalidate_local:=Cputime();
            pti_legacy,Npti_legacy:=parallel_transport(
              Qppoints[ks[i]],Qpti,Z,eta,data:prec:=prec,N:=Nhodge,
              contraction_method:="legacy",
              infpoints:=v15_transport_infpoints);
            assert pti eq pti_legacy;
            assert Npti eq Npti_legacy;
            height_transport_validation_seconds +:= Cputime()-tvalidate_local;
          end if;
          MNi := Npti lt Precision(BaseRing(PhiAZb[ks[i]])) select Parent(pti) else Parent(PhiAZb[ks[i]]);
          PhiP := MNi!(pti*PhiAZb[ks[i]]);
          E1Pi := Vector(BaseRing(PhiP),g,[PhiP[j+1,1] : j in [1..g]]);
          Phii := PhiP;
          Ni := Min([Ncurrent, Precision(BaseRing(Phii)), minprec(Phii)]);
          if generic_pairing then
            e1,e2:=QC_height_pairing_raw(Phii,betafil,g);
            E1_E2_P,Ni:=QC_height_pairing_tensor(e1,e2,pairing_space,Ni);
          elif height_pairing_basis_mode eq "equivariant" then
            E1_E2_P:=QC_E1_tensor_E2_equivariant(
              Phii,betafil,equivariant_bilinear_basis,data);
          else
            Qpi := pAdicField(p, Ni);
            Qpix := PolynomialRing(Qpi);
            Qp_ext := quo< Qpix | Qpix!char_poly_Tq>;
            E1_E2_P:=E1_tensor_E2(
              Phii,betafil,changebasis,data,Qp_ext);
          end if;
          NE1E2P := Min(Ni,minprec(E1_E2_P));
          if generic_pairing then
            gammafilP:=evalf0(ChangeRing(gammafil,LaurentSeriesRing(BaseRing(gammafil))),Qpti,data);
            V8Height(~v8_height_cache,<"point",i>,Phii,betafil,gammafilP,eqsplit,data,~height_P);
            V14CapSplittingHeight(~height_P,Phii,betafil,eqsplit_precision,g,p,pl);
            // Preserve the uncorrected observation for independent normalization
            // audits; never infer this correction by forcing holdouts to vanish.
            raw_local_height:=height_P;
            away_height:=Parent(height_P)!0;
            if not (away_height_function cmpeq 0) then
              away_height:=away_height_function(l,good_affine_rat_pts_xy_no_bpt[i]);
              assert Type(away_height) eq FldPadElt and Prime(Parent(away_height)) eq p;
              height_P+:=away_height;
            end if;
            if QC_checkpoint_enabled(checkpoint_prefix) then
              af:=Open(checkpoint_prefix cat "_away_height_observations.tsv","a");
              // v15: files and pairing rows carry the original number v15_l.
              fprintf af,"%o\t%o\t%o\t%o\t%o\t%o\t%o\n",v15_l,
                good_affine_rat_pts_xy_no_bpt[i,1],good_affine_rat_pts_xy_no_bpt[i,2],
                Rationals()!raw_local_height,AbsolutePrecision(raw_local_height),
                Rationals()!away_height,AbsolutePrecision(away_height);
              delete af;
            end if;
            Append(~correspondence_pairing_rows,<v15_l,good_affine_rat_pts_xy_no_bpt[i],
              e1,e2,height_P,Integers()!Minimum(Ni,AbsolutePrecision(height_P)),E1_E2_P>);
          else
          NLA := Integers()!Min(Precision(BaseRing(E1_E2_subspace)), NE1E2P);
          // p^NLA is the precision for the linear algebra computation.
          new_super_space := VectorSpace(pAdicField(p, NLA), g);
          old_basis := ChangeUniverse(Basis(E1_E2_subspace), new_super_space); 
          new_E1_E2_subspace := sub<new_super_space | old_basis cat [new_super_space!Eltseq(E1_E2_P)]>;
          if Dimension(new_E1_E2_subspace) gt Dimension(E1_E2_subspace) then
            E1_E2_subspace := new_E1_E2_subspace; 
            if pl gt 1 then printf " Using point %o at correspondence %o to fit the height pairing.\n", good_affine_rat_pts_xy_no_bpt[i],l; end if;

            gammafilP := evalf0(ChangeRing(gammafil,LaurentSeriesRing(BaseRing(gammafil))),Qpti,data);
            V8Height(~v8_height_cache,<"point",i>,Phii,betafil,gammafilP,eqsplit,data,~height_P);
            V14CapSplittingHeight(~height_P,Phii,betafil,eqsplit_precision,g,p,pl);
            NhtP := AbsolutePrecision(height_P); 
            Append(~heights, height_P); // height of A_Z(b, P)
            Append(~E1_E2_Ps, E1_E2_P);
            Nhts := Min(Nhts, NhtP);
            NE1E2Ps := Min(NE1E2Ps, NE1E2P);
          end if;
          end if; // legacy rank selection
          i +:= 1;
        until (not generic_pairing and #heights eq g) or i gt #ks;
        if generic_pairing then
          pairing_rows cat:=correspondence_pairing_rows;
          if QC_checkpoint_enabled(checkpoint_prefix) then
            QC_height_pairing_export_points(checkpoint_prefix,v15_l,correspondence_pairing_rows);
          end if;
        end if;
      end if; // #heights lt g 
    end if; // #height_coeffs eq 0
    if is_final_correspondence then
      final_series_cap:=Ncurrent;
      local_height_list := [*0 : k in [1..numberofpoints]*];
      E1_E2_list := [*0 : k in [1..numberofpoints]*];
      E1_list := [*0 : k in [1..numberofpoints]*];
      E2_list := [*0 : k in [1..numberofpoints]*];
      for k in active_point_indices do
        if G_list[k] ne 0 then

          v4_height_disk:=coho_profile_start(Sprintf("v4_height_correspondence_%o_disk_%o",l,k),pl gt 0);
          V8Height(~v8_height_cache,<"disk",k>,PhiAZb_to_z[k],betafil,
            gammafil_listb_to_z[k],eqsplit,data,~height_value);
          split_cap:=V14SplittingHeightCap(PhiAZb_to_z[k],betafil,eqsplit_precision,g,p:
            shifted:=true);
          if not (split_cap cmpeq Infinity()) and split_cap lt final_series_cap then
            if pl gt 0 then
              printf "V14_SPLITTING_CAP correspondence=%o disk=%o series_cap %o -> %o\n",
                l,k,final_series_cap,split_cap;
            end if;
            final_series_cap:=split_cap;
          end if;
          local_height_list[k]:=height_value;
          if use_log_basis then 
            E1_list[k] := [PhiAZb_to_z[k,j,1] : j in [2..g+1]];
            E2_list[k] := [PhiAZb_to_z[k,2*g+2,g+1+j] - betafil[j] : j in [1..g]]; 
          elif generic_pairing then
            ea,eb:=QC_height_pairing_raw(PhiAZb_to_z[k],betafil,g);
            capped_tensor,jetcap:=QC_height_pairing_tensor(ea,eb,pairing_space,Ncurrent);
            E1_E2_list[k]:=capped_tensor;
            final_series_cap:=Minimum(final_series_cap,jetcap);
          elif height_pairing_basis_mode eq "equivariant" then
            E1_E2_list[k]:=QC_E1_tensor_E2_equivariant(
              PhiAZb_to_z[k],betafil,equivariant_bilinear_basis,data);
          else 
            E1_E2_list[k] := E1_tensor_E2(PhiAZb_to_z[k],betafil,
              changebasis,data,Salpha);
          end if;
          coho_profile_end(Sprintf("v4_height_correspondence_%o_disk_%o",l,k),v4_height_disk,pl gt 0);
        end if;
      end for;

      Append(~local_height_lists, local_height_list);
      Append(~E1_E2_lists, E1_E2_list);
      Append(~E1_lists, E1_list);
      Append(~E2_lists, E2_list);
      Append(~final_good_disk_masks,
        [G_list[k] ne 0 : k in [1..numberofpoints]]);
      Append(~Nexpansions, final_series_cap);
    end if;
    QCRecordTiming(timing_file,timing_label_eff,"height_point_transport",l,
      height_transport_seconds,p,N,g,Sprintf("method=%o",frob_transport_method));
    QCRecordTiming(timing_file,timing_label_eff,"height_transport_ambient",l,
      height_transport_ambient_seconds,p,N,g,
      Sprintf("method=%o,shared_frobenius_series=%o",
        frob_transport_method,height_transport_shared_series));
    QCRecordTiming(timing_file,timing_label_eff,"height_transport_validation",l,
      height_transport_validation_seconds,p,N,g,Sprintf("enabled=%o",frob_validate));
    if frob_validate and frob_transport_method eq "cached" then
      QCRecordTiming(timing_file,timing_label_eff,
        "height_transport_exact_comparison",l,0,p,N,g,
        "cached_vs_legacy=passed");
    end if;
    QCRecordTiming(timing_file, timing_label_eff, "heights_and_local_series", l,
      Cputime()-theights-height_transport_validation_seconds, p, N, g,
      Sprintf("Ncurrent=%o,transport_method=%o,auxiliary=%o,%o=%o",
        Ncurrent,frob_transport_method,not is_final_correspondence,
        generic_pairing select "height_equations" else "height_rank",
        generic_pairing select #pairing_rows else (#height_coeffs eq 0 select #heights else g)));

    assert v3_zcache`hits+#v3_zcache`matrices eq v3_zcache`uses;
    printf "V3_TRANSPORT_DONE correspondence=%o conversions=%o cache_hits=%o contractions=%o gamma_reuses=%o conversion_cpu=%o\n",
      v15_l,#v3_zcache`matrices,v3_zcache`hits,v3_zcache`uses,v3_gamma_hits,v3_zcache`seconds;
    delete v3_zcache; delete v3_zk;
    if reuse_local then
      local_value:=[*correspondence_pairing_rows,
        [*valetas[#valetas],valbetafils[#valbetafils],maxdeggammafils[#maxdeggammafils],minvalgammafils[#minvalgammafils]*],
        is_final_correspondence,
        is_final_correspondence select local_height_list else [* *],
        is_final_correspondence select E1_E2_list else [* *],
        is_final_correspondence select E1_list else [* *],
        is_final_correspondence select E2_list else [* *],
        is_final_correspondence select final_good_disk_masks[#final_good_disk_masks] else [],
        is_final_correspondence select final_series_cap else 0,
        is_final_correspondence select c1s[#c1s] else 0,Ncurrent,betafil*];
      QCReuseLocalWrite(local_path,local_identity,local_value);delete local_value;
    end if;
    end if; // computed or restored complete local result
    processed_height_correspondences:=l;
    if generic_pairing then
      // Reserve complete rational points across every correspondence. The
      // existing exact rank and p-adic precision certificates are unchanged.
      reserved_point_rows:=[i:i in [1..#pairing_rows]|
        pairing_rows[i][2] in height_pairing_holdout_points or
        (#height_pairing_training_points gt 0 and
         pairing_rows[i][2] notin height_pairing_training_points)];
      reserved_fit_rows:=Sort(Setseq(Seqset(height_pairing_holdout_rows cat reserved_point_rows)));
      QC_write_checkpoint(checkpoint_prefix,"height_rows",pairing_rows,pl);
      if height_pairing_adaptive_holdout then
        QCAdaptiveHeightObserve(~adaptive_state,pairing_rows,l,
          not adaptive_correspondence_span`in_span[l]:printlevel:=pl);
        // MIXED15 resource guard. A full-rank fit that is still in the fitting
        // phase lacks the required precision. One more correspondence may
        // improve it; a second such fit stops the run. No certificate changes.
        if adaptive_state`phase eq "fitting" and adaptive_state`fit`rank eq height_dimension then
          mixed_short_fits+:=1;
          printf "MIXED15_FIT_SHORT correspondence=%o minimum_precision=%o required=%o count=%o\n",
            l,adaptive_state`minimum_check_precision,height_pairing_min_precision,mixed_short_fits;
          error if mixed_short_fits ge 2,Sprintf(
            "MIXED15_PRECISION_STOP: full-rank fit has %o digits, %o required, after correspondence %o. Roll back and use the 25-digit release.",
            adaptive_state`minimum_check_precision,height_pairing_min_precision,l);
        end if;
        current_height_fit:=adaptive_state`fit;
        chosen_training_points:=good_affine_rat_pts_xy_no_bpt;
      elif #height_pairing_training_points eq 0 and height_pairing_max_points eq 0 then
        // Rank selection over every non-reserved row, at any number of points.
        current_height_fit:=QC_height_pairing_fit(pairing_rows,height_dimension,p:
          reserved_rows:=reserved_fit_rows);
        chosen_training_points:=Setseq(Seqset([pairing_rows[i][2]:i in current_height_fit`selected]));
      elif #height_pairing_training_points eq 0 then
        current_height_fit,chosen_training_points:=QC_height_minimal_point_fit(
          pairing_rows,height_dimension,p,height_pairing_max_points,reserved_fit_rows);
      else
        current_height_fit:=QC_height_pairing_fit(pairing_rows,height_dimension,p:
          reserved_rows:=reserved_fit_rows);
        chosen_training_points:=height_pairing_training_points;
      end if;
      print "EFR7_TRAINING_POINTS",chosen_training_points;
      if pl gt 0 then
        printf " Height fitting: certified rank %o of %o, observations=%o, after correspondence %o.\n",
          current_height_fit`rank,height_dimension,#pairing_rows,l;
      end if;
      if height_pairing_adaptive_holdout then
        if adaptive_state`phase eq "passed" then break;end if;
      else
        if l ge number_of_correspondences and QC_height_pairing_ready(
            current_height_fit,#pairing_rows,height_pairing_min_heldout) then
          break;
        end if;
      end if;
    end if;
    if not generic_pairing and #height_coeffs eq 0 and #heights eq g and
        l ge number_of_correspondences then
      if pl gt 0 then
        printf " Height fitting reached rank %o after %o correspondences; skipping the remaining auxiliary correspondences.\n",
          g,l;
      end if;
      break;
    end if;

  end for; // l := 1 to height_correspondence_limit

  if height_pairing_adaptive_holdout then
    current_height_fit,effective_correspondences:=QCAdaptiveHeightFinish(adaptive_state);
    assert effective_correspondences eq processed_height_correspondences;
    assert #local_height_lists eq effective_correspondences and
      #Nexpansions eq effective_correspondences;
    // Only the root/output scope uses the shorter prefix. Algebra and local
    // checkpoint identities above retain their original requested family.
    number_of_correspondences:=effective_correspondences;
    if #target_values_list gt 0 then
      target_values_list:=target_values_list[1..effective_correspondences];
    end if;
  end if;

  // Only the local series/precision arrays and fit observations are needed
  // from here on. Do not retain large construction caches through root finding.
  if recovery_reuse then
    height_algebra:=0;global_frobenius_algebra:=0;frob_ambient_cache:=0;
    hodge_hybrid_ambient_cache:=0;hodge_placewise_ambient_cache:=0;
    hodge_hybrid_solver_cache:=0;v7_G_evaluation_cache:=0;
    v8_equiv_cache:=0;v8_height_cache:=AssociativeArray();
    frob_base_transport_cache:=0;frob_point_transport_cache:=[* *];
    frob_to_z_transport_cache:=[* *];height_point_transport_cache:=[* *];
    precomputed_frobenius_structures:=[* *];precomputed_hodge_correspondences:=[* *];
    print "C17_REUSE construction_caches_released=true";
  end if;

  if not generic_pairing and #height_coeffs eq 0 and #heights lt g then
    error Sprintf(
      "Height fitting reached rank %o of %o after %o correspondences (limit %o); supply more auxiliary correspondences or independent height data",
      #heights,g,processed_height_correspondences,
      height_correspondence_limit);
  end if;

  theightcoeffs := Cputime();
  if generic_pairing then
    // A requested whole-point check must actually have observations; missing
    // points must never silently count as successful independent checks.
    for P in height_pairing_training_points cat height_pairing_holdout_points do
      assert exists{row:row in pairing_rows|row[2] eq P};
    end for;
    used_points:=Seqset([pairing_rows[i][2]:i in current_height_fit`selected]);
    unused_points:=Seqset([row[2]:row in pairing_rows]) diff used_points;
    assert height_pairing_max_points eq 0 or #used_points le height_pairing_max_points;
    printf "EFR7_FITTING_SUMMARY points=%o reserved_points=%o rank=%o correspondences=%o\n",
      #used_points,#unused_points,current_height_fit`rank,processed_height_correspondences;
    QC_write_checkpoint(checkpoint_prefix,"height_point_partition",
      <Setseq(used_points),Setseq(unused_points),current_height_fit`selected>,pl);
    print "HEIGHT_WHOLE_POINT_HOLDOUTS",height_pairing_holdout_points;
    if current_height_fit`rank lt height_dimension and height_pairing_max_points gt 0 and
        #height_pairing_training_points eq 0 then
      printf "V14_HINT fit rank %o < %o with at most %o fitting point(s): if the independent nice correspondences times %o cannot reach %o, pass height_pairing_max_points:=0 (the earlier behaviour)\n",
        current_height_fit`rank,height_dimension,height_pairing_max_points,
        height_pairing_max_points,height_dimension;
    end if;
    if current_height_fit`rank lt height_dimension and height_pairing_max_points eq 0 then
      printf "V14_HINT fit rank %o < %o using every allowed point: the remaining points and independent correspondences do not span the pairing (whole-point holdouts and reserved rows reduce the available rows)\n",
        current_height_fit`rank,height_dimension;
    end if;
    height_coeffs:=QC_height_pairing_finish(pairing_rows,current_height_fit:
      min_precision:=height_pairing_min_precision,min_heldout:=height_pairing_min_heldout,
      prefix:=checkpoint_prefix,printlevel:=pl);
    if height_pairing_adaptive_holdout then
      adaptive_decision:=[*"C17-adaptive-height-decision-v1",Q,p,N,Ncorr,
        adaptive_requested_count,number_of_correspondences,
        adaptive_state`training_correspondences,adaptive_state`holdout_correspondence,
        adaptive_state`expected_points,height_dimension,current_height_fit`rank,
        adaptive_state`minimum_check_precision,current_height_fit`selected,
        current_height_fit`reserved,adaptive_state`independent_holdout*];
      QC_write_checkpoint(checkpoint_prefix,"adaptive_height_decision",adaptive_decision,pl);
      printf "ADAPTIVE_HEIGHT phase=certified training_correspondences=%o holdout_correspondence=%o effective_root_count=%o requested_cap=%o rank=%o dimension=%o minimum_precision=%o\n",
        adaptive_state`training_correspondences,adaptive_state`holdout_correspondence,
        number_of_correspondences,adaptive_requested_count,current_height_fit`rank,
        height_dimension,adaptive_state`minimum_check_precision;
    end if;
    // v14: say plainly when nothing independent checks the fitted pairing.
    // (Rows from correspondences that are combinations of fitted ones at the
    // same point also agree automatically; they are not independent checks.)
    if height_pairing_adaptive_holdout then
      print "ADAPTIVE_HEIGHT validation=whole_correspondence all_points_used_for_training=true heldout_values_used_for_refit=false";
    elif #pairing_rows eq current_height_fit`rank then
      printf "WARNING: V14_HEIGHT_PAIRING_NO_CHECK the fit is exactly determined (%o equations, rank %o); no held-out equation checks the pairing\n",
        #pairing_rows,current_height_fit`rank;
    elif #unused_points eq 0 then
      printf "NOTE: V14_HEIGHT_PAIRING_ROW_CHECKS_ONLY every point was used in the fit; the %o held-out equation(s) are at fitted points (use height_pairing_holdout_points for a whole-point check)\n",
        #pairing_rows-current_height_fit`rank;
    end if;
  elif #height_coeffs eq 0 then
    // Write the height pairing as a linear combination of the basis of symmetric bilinear
    // pairings dual to the E1_E2-basis of the auxiliary points. 
    E1_E2_Ps_matrix := Matrix(pAdicField(p, NE1E2Ps), [[abs_coerce(pAdicField(p, NE1E2Ps), x, NE1E2Ps) : x in Eltseq(E1_E2)] : E1_E2 in E1_E2_Ps]);
    mat := E1_E2_Ps_matrix^(-1) ;
    matprec := minprec(mat);
    Qpht := pAdicField(p, Min([matprec, NE1E2Ps, Nhts]));
    heights_vector := Matrix(Qpht, g,1, [ht : ht in heights]);
    height_coeffs := ChangeRing(mat, Qpht)*heights_vector;
    // Inversion bound (I'): the matrix is known to NE1E2Ps digits, the heights to Nhts.
    vmat := minval(mat);
    if NE1E2Ps+vmat le 0 then error "HEIGHT_COEFFICIENT_PRECISION: inverse not certified"; end if;
    capht := Integers()!Min(Nhts+vmat, NE1E2Ps+2*vmat+minval(heights_vector));
    for i in [1..g] do height_coeffs[i,1] := height_coeffs[i,1]+O((Qpht!p)^capht); end for;
    // so the global height is of the form sum_i height_coeff[i]*Psi[i], where 
    // Psi[1],...,Psi[g] is the dual basis to E1_E2(P1),...,E1_E2(Pg)
  end if;
  Nhtcoeffs := minprec(height_coeffs); // Precision of height_coeffs
  c3 := minval(height_coeffs);
  min_root_prec := N;  // smallest precision of roots of QC function
  QCRecordTiming(timing_file, timing_label_eff, "height_coefficients", 0, Cputime()-theightcoeffs, p, N, g, Sprintf("Nhtcoeffs=%o", Nhtcoeffs));


  // V4: final correspondences share the same local coordinates and basis.
  // Cache only in this scope, after all earlier precision/data adjustments.
  root_coordinate_cache:=AssociativeArray();
  root_W0inv,root_transition_unused:=efr_cached_order_matrices(data);
  // Find expansion of the quadratic Chabauty function

  for k := 1 to number_of_correspondences do

    V7PhaseSwitch(~v7phase,"disk_computations",Sprintf("qc_roots_%o",k));
    tqcfunc := Cputime();
    F_list := [**];
    for l := 1 to numberofpoints do
      if not final_good_disk_masks[k,l] then
        F_list[l] := 0;
      else
        if use_log_basis then
          global_height := 0;
          E1 := E1_lists[k,l]; E2 := E2_lists[k,l];
          for i := 1 to g do
            for j := i to g do
              global_height +:= -1/2*height_coeffs[i,j]*(E1[i]*E2[j] + E1[j]*E2[i]);
            end for;        
          end for;        

        else
          global_height := &+[height_coeffs[j,1]*Eltseq(E1_E2_lists[k,l])[j] : j in [1..height_dimension]];
        end if;
        F_list[l] := global_height - local_height_lists[k,l];
      end if;

    end for; // l := 1 to numberofpoints 
    if pl gt 2 then
      printf " Power series expansions of the quadratic Chabauty functions at correspondence %o in all good affine disks, capped at precision %o\n", k, 3;  
      for i := 1 to #F_list do
        if F_list[i] ne 0 then 
        printf " disk %o\n expansion: %o \n\n", [Fp!(Qppoints[i]`x), Fp!(Qppoints[i]`b[2])], ChangePrecision(F_list[i], 3);
        end if;
      end for;
    end if; 
	 
    Append(~F_lists, F_list);

    if k eq qc_series_sample_correspondence then
      sample_disk_index := qc_series_sample_disk;
      if sample_disk_index eq 0 then
        sample_candidates := [i : i in [1..#F_list] | F_list[i] ne 0];
        if #sample_candidates gt 0 then
          sample_disk_index := sample_candidates[1];
        end if;
      end if;
      if sample_disk_index ge 1 and sample_disk_index le #F_list and
          F_list[sample_disk_index] ne 0 then
        sample_series := ChangePrecision(F_list[sample_disk_index],
          qc_series_sample_precision);
        sample_residue := [Fp!(Qppoints[sample_disk_index]`x),
          Fp!(Qppoints[sample_disk_index]`b[2])];
        sample_xt,sample_bt,sample_local_index := local_coord(
          Qppoints[sample_disk_index],prec,data);
        printf "\nQC SERIES SAMPLE: correspondence=%o disk=%o residue=%o local_coordinate_index=%o precision=%o\n%o\n",
          k,sample_disk_index,sample_residue,sample_local_index,
          qc_series_sample_precision,sample_series;
        if Type(qc_series_sample_file) eq MonStgElt and
            #qc_series_sample_file gt 0 then
          Fsample := Open(qc_series_sample_file,"w");
          fprintf Fsample,"correspondence\t%o\n",v15_corr_index[k]; // v15: original number
          fprintf Fsample,"disk_index\t%o\n",sample_disk_index;
          fprintf Fsample,"residue\t%o\n",sample_residue;
          fprintf Fsample,"local_coordinate_index\t%o\n",sample_local_index;
          fprintf Fsample,"precision\t%o\n",qc_series_sample_precision;
          fprintf Fsample,"series\t%o\n",sample_series;
          delete Fsample;
        end if;
      elif pl gt 0 then
        printf " WARNING: requested QC-series sample has no nonzero disk to print.\n";
      end if;
    end if;
    QCRecordTiming(timing_file, timing_label_eff, "qc_function_series", k, Cputime()-tqcfunc, p, N, g, "");

    c2 := Min([0, valbetafils[k], minvaleqsplit, valbetafils[k]+ minvaleqsplit]); 
     
    i0 := 0;
    i0_threshold := Min([valetas[k], valbetafils[k]/2, (minvalgammafils[k]-c2)/2]);
    repeat 
      i0 +:= 1;
    until -flog(p,i0) le i0_threshold;

    // The global height is h = E1*Q*E2^T with E1 = alpha_phi, E2 = beta_phi - beta_Fil.
    // On a disk E1 = A(t)+a0, E2 = B(t)+b0-beta_Fil with t^i-coefficients of
    // A, B of valuation >= -floor(log_p i) and a0, b0 of valuation >= c1, so
    // ord(h_i) >= -2 floor(log_p i) + min(c1+v_Q, v_Qbeta) for i >= 1, where
    // v_Qbeta = minval(Q*beta_Fil^T): the beta_Fil term is not covered by c1.
    betafil_k := audited_betafils[k];
    Qh := 0;
    // Splitting paragraph of Section 4.4: the pairings Psi_i must have p-integral coordinates.
    if generic_pairing then
      if Min([Infinity()] cat [minvalp(B,p) : B in pairing_space`basis]) lt 0 then error "NOT_CERTIFIED: height pairing basis is not p-integral"; end if;
    elif (not use_log_basis) and height_pairing_basis_mode eq "equivariant" then
      if Min([Infinity()] cat [minvalp(B,p) : B in equivariant_bilinear_basis]) lt 0 then error "NOT_CERTIFIED: equivariant pairing basis is not p-integral"; end if;
    end if;
    if use_log_basis and #height_coeffs gt 0 then
      Kh := Parent(height_coeffs[1,1]);
      Qh := ZeroMatrix(Kh,g,g);
      for ii := 1 to g do
        for jj := ii to g do
          if ii eq jj then Qh[ii,ii] := -height_coeffs[ii,ii];
          else Qh[ii,jj] := -height_coeffs[ii,jj]/2; Qh[jj,ii] := Qh[ii,jj]; end if;
        end for;
      end for;
    elif generic_pairing then
      Qh := &+[height_coeffs[jj,1]*ChangeRing(pairing_space`basis[jj],Parent(height_coeffs[jj,1])) : jj in [1..#pairing_space`basis]];
    elif height_pairing_basis_mode eq "equivariant" then
      Qh := &+[height_coeffs[jj,1]*ChangeRing(equivariant_bilinear_basis[jj],Parent(height_coeffs[jj,1])) : jj in [1..#equivariant_bilinear_basis]];
    end if;
    if Qh cmpne 0 then
      vQ := minval(Qh);
      vQbeta := minval(Qh*Matrix(BaseRing(Qh),g,1,[BaseRing(Qh)!b : b in Eltseq(betafil_k)]));
      valF_const := Min([c1s[k]+c2, c1s[k]+vQ, vQbeta]);
      printf "VALF_CONSTANT corr=%o old=%o new=%o (c1=%o c2=%o c3=%o vQ=%o vQbeta=%o)\n", k,
        c1s[k]+Min(c2, c1s[k]+c3+2*minvalchangebasis), valF_const, c1s[k], c2, c3, vQ, vQbeta;
    else
      // cyclic mode: the corrected c3 (with beta_Fil, Section 4.4) is not implemented for
      // Q = C*(sum theta_i S_i)*C^T; refuse rather than use the old constant.
      error "NOT_CERTIFIED: cyclic height basis mode is not covered by the corrected c3 bound";
    end if;

    function valF(i) 
      // Lower bound on the valuations of the coefficients of the QC function:
      // Prop. 4.6 / Lemma 4.5 of the corrected Section 4 (with c_1, and with
      // beta_Fil in c_3), i.e. -2*floor(log_p i) + c_1 + min{c_2, c_3}.
      assert i ge i0;
      return -2*flog(p,i) + valF_const;
    end function;

    zero_list := [* *];
    zero_point_list := [* *];
    sol_list  := [* *];
    root_unresolved_mask := [false : i in [1..numberofpoints]];
   
    Nend := Integers()!Min(Nexpansions[k], Nhtcoeffs); // Precision used for root finding 
    if eqsplit_precision lt Infinity() then
      // Section 4.4, splitting paragraph of the corrected Section 4.
      // eqsplit is a rational approximation of the splitting, correct to
      // Nsplit digits. Its error changes h_p by -(beta_phi-beta_Fil)^T ds_1(alpha_phi),
      // with t^i-coefficients of valuation >= Nsplit+2m-2*floor(log_p i),
      // m = min(0,c1,ord beta_Fil); the fitted height coefficients absorb this
      // through the inverse of the fit (valuation >= vfit) and the quadratic
      // pairings (another 2m). Root finding uses f(t) = F(p*t), whose t^i-
      // coefficient gains i >= 2*floor(log_p i) (p odd), so the cap on f is
      // Nsplit+4m+vfit.
      // The fitted coefficients also depend on the other training
      // correspondences. Bound their splitting errors with the same global
      // minimum; the current correspondence alone need not be worst.
      m_split := Min([0] cat c1s cat valbetafils);
      vfit := 0;
      // Cinv inverts the scaled training matrix; undo that scale when
      // bounding perturbations in the unscaled observations.
      if generic_pairing then
        vfit := Min(0, minval(current_height_fit`Cinv)-current_height_fit`scale);
      elif assigned mat then vfit := Min(0, minval(mat)); end if;
      Nend_split := Integers()!(eqsplit_precision + 4*m_split + vfit);
      if Nend_split lt Nend then
        printf " Splitting precision caps the QC function precision: %o -> %o\n", Nend, Nend_split;
        Nend := Nend_split;
      end if;
    end if;

    if pl gt 0 then
      printf " The quadratic Chabauty function for correspondence %o is correct to precision %o^%o.\n",  k, p, Nend;
    end if;
    if Nend lt 1 then error "PRECISION_AUDIT: no positive certified root precision remains";end if;
    Qp_small   := pAdicField(p,Nend); 
    Qptt := PowerSeriesRing(Qp_small,prec);
    Zp_small   := pAdicRing(p,Nend);
    Zpt  := PolynomialRing(Zp_small);
    Qpt  := PolynomialRing(Qp_small);
    //
    // ==========================================================
    // ===                 FIND ZEROES                     ===
    // ==========================================================

    targets_k := #target_values_list eq 0 select [Qp_small | 0]
      else target_values_list[k];
    if pl gt 0 and #target_values_list gt 0 then
      printf " Allowed target values for correspondence %o: %o.\n", k, targets_k;
    end if;

    troot := Cputime();
    for i := 1 to numberofpoints do
      sol_list[i] := []; 
      zero_list[i] := [* *];
      zero_point_list[i] := [* *];
      if final_good_disk_masks[k,i] then
        Pp := Qppoints[i];
        disk_stage:=Sprintf("v4_roots_correspondence_%o_disk_%o",k,i);
        disk_timer:=coho_profile_start(disk_stage,pl gt 0);
        coord_timer:=coho_profile_start("v4_roots_coordinates",pl gt 0);
        if IsDefined(root_coordinate_cache,i) then
          xt:=root_coordinate_cache[i][1];yt:=root_coordinate_cache[i][2];
        else
          xt,bt:=local_coord(Pp,prec,data);
          W0invxt:=Evaluate(root_W0inv,xt);
          b_vector:=Matrix(Parent(xt),Degree(Q),1,bt);
          yt:=&+[W0invxt[2,j]*b_vector[j,1]:j in [1..Degree(Q)]];
          root_coordinate_cache[i]:=<xt,yt>;
        end if;
        coho_profile_end("v4_roots_coordinates",coord_timer,pl gt 0);

        if not &and[Valuation(Coefficient(F_list[i],j)) - valF(j) 
                      ge 0 : j in [i0..Degree(F_list[i])]] then
          error "Valuations of coefficients violate lower bound,
              so the quadratic Chabauty function cannot be correct. 
                This is a bug -- please report!"; 
        end if;
        for target in targets_k do
          target_zero_points := [* *];
          target_F := BaseRing(Parent(F_list[i])) ! target;
          f := Evaluate(Qptt!(F_list[i]-target_F),p*Qptt.1);
          precf := Precision(f)[1];
          // The target changes only the constant coefficient, so the same
          // coefficient lower bound applies to every F_k-target.
          // Hypothesis of Lemma 4.7 (corrected Section 4): max{i : ord_p(F_i)+i < n} < m,
          // i.e. valF(i)+i >= n for all i >= precf, with valF the lower bound of
          // Prop. 4.6 for ord_p(F_i). i - 2*floor(log_p(i)) drops at powers of p,
          // so the minimum over i >= precf is attained at precf or at the next power(s) of p.
          qf := 1; while qf lt precf do qf *:= p; end while;
          bound_val_coeffs_f := Min([valF(i) + i : i in [precf, qf, p*qf]]);
          if bound_val_coeffs_f lt N then  // Lemma 4.7
            error "TODO: Lower p-adic precision if t-adic prec is too small";
          end if;
          roots, root_prec, f := roots_with_prec(f, Nend);
          Append(~zero_list[i], <target, roots>);

          if root_prec eq 0 then
            // The series is unresolved at the available precision,
            // so this correspondence imposes no certified condition on this
            // disk.  Preserve the whole disk as a wildcard and let another
            // final correspondence constrain it during common-root recovery.
            root_unresolved_mask[i]:=true;
            if pl gt 0 then
              printf " WARNING: correspondence %o target %o is identically zero modulo %o^%o on disk %o; deferring this disk to the other final correspondences.\n",
                k,target,p,Nend,i;
            end if;
          elif not IsEmpty(roots) then
            roots_precs := [root_prec];
            recentered_cluster_unresolved:=false;
            if #roots gt 1 then
              // Recenter and rescale so that there is precisely one root
              // in the unit ball.
              sep_ints := separate([rt[1] : rt in roots]);
              for j := 1 to #roots do
                r := roots[j,1];
                f_shifted := Evaluate(f, Qptt.1+r);
                new_f := Evaluate(f_shifted, p^(1+sep_ints[j])*Qptt.1);
                precnewf := Precision(new_f)[1];
                qnewf := 1; while qnewf lt precnewf do qnewf *:= p; end while;
                bound_val_coeffs_new_f :=
                  Min([i*(sep_ints[j]+1) + valF(i) : i in [precnewf, qnewf, p*qnewf]]);
                if bound_val_coeffs_new_f lt N then  // Lemma 4.7
                  error "TODO: Lower p-adic precision if t-adic prec is too small";
                end if;
                new_roots, new_root_prec := roots_with_prec(new_f, Nend);
                if new_root_prec eq 0 then
                  // We cannot certify the individual roots in this smaller
                  // cluster.  Conservatively forget this correspondence's
                  // condition on the containing residue disk and let another
                  // final correspondence constrain it.  This loses only
                  // pruning power; it never discards a possible point.
                  root_unresolved_mask[i]:=true;
                  recentered_cluster_unresolved:=true;
                  if pl gt 0 then
                    printf " WARNING: a recentered root cluster for correspondence %o target %o is identically zero modulo %o^%o on disk %o; deferring the containing disk to the other final correspondences.\n",
                      k,target,p,Nend,i;
                  end if;
                  break;
                end if;
                assert #new_roots eq 1;
                new_root_prec := Min(new_root_prec, Valuation(new_roots[1,1]));
                roots_precs[j] := Max(new_root_prec+sep_ints[j]+1, root_prec);
                min_root_prec := Min(min_root_prec, roots_precs[j]);
              end for;
            else
              min_root_prec := Min(min_root_prec, root_prec);
            end if;

            for j := 1 to (recentered_cluster_unresolved select 0 else #roots) do
              known := false;
              r := roots[j,1];
              ChangePrecision(~roots[j,1], roots_precs[j]);
              Qproot := pAdicField(p, roots_precs[j] + 1);
              pt := [Qproot!Evaluate(c, p*r) : c in [xt, yt]];
              Append(~target_zero_points,
                <roots[j,1], roots[j,2], pt>);
              for disk_index := 1 to #sol_list do
                if #sol_list[disk_index] gt 0 then
                  for sol_index := 1 to #sol_list[disk_index] do
                    sol := sol_list[disk_index,sol_index,1];
                    if are_congruent(pt, sol) then
                      sol_list[disk_index,sol_index,2] := true;
                      known := true;
                    end if;
                  end for;
                end if;
              end for;
              if not known then
                if roots[j][2] le 0 then
                  Append(~sol_list[i], <pt, true>);
                else
                  Append(~sol_list[i], <pt, false>);
                end if;
              end if;
            end for;
          end if;
          Append(~zero_point_list[i], <target, target_zero_points>);
        end for;
        coho_profile_end(disk_stage,disk_timer,pl gt 0);
      end if; // final_good_disk_masks[k,i]
    end for;  // i:=1 to numberofpoints 

    Append(~zeroes_lists, zero_list);
    Append(~zero_points_lists, zero_point_list);
    Append(~sols_lists, sol_list);
    Append(~root_unresolved_masks, root_unresolved_mask);
    QCRecordTiming(timing_file, timing_label_eff, "root_finding", k,
      Cputime()-troot, p, N, g,
      Sprintf("Nend=%o,targets=%o", Nend, #targets_k));
  end for;  // k := 1 to number_of_correspondences do
  unresolved_root_series_count:=&+[#[i:i in [1..numberofpoints] |
    root_unresolved_masks[k,i]]:k in [1..number_of_correspondences]];
  if pl gt 0 then
    printf " All isolated roots of the quadratic Chabauty function(s) are correct to precision at least %o^%o.\n",
      p,min_root_prec;
    if unresolved_root_series_count gt 0 then
      printf " %o correspondence/disk series were unresolved at the available precision and will be treated as unconstrained in the common-root intersection.\n",
        unresolved_root_series_count;
    end if;
  end if;

  qc_zeroes_enabled :=
    Type(qc_zeroes_output_file) eq MonStgElt and
    #qc_zeroes_output_file gt 0;
  qc_zeroes_text_enabled :=
    Type(qc_zeroes_text_file) eq MonStgElt and
    #qc_zeroes_text_file gt 0;
  if qc_zeroes_enabled or qc_zeroes_text_enabled then
    zero_disk_metadata := [*
      <i,
       [Integers()!(Fp!(Qppoints[i]`x)),
        Integers()!(Fp!(Qppoints[i]`b[2]))]>
      : i in [1..#Qppoints]
    *];
    zeroes_certificate :=
      <"QCMod_zeroes_v2",Q,p,N,prec,min_root_prec,
       number_of_correspondences,target_values_list,
       zero_disk_metadata,zeroes_lists,zero_points_lists,
       root_unresolved_masks,
       // v15: original number of each correspondence above (kept order).
       v15_corr_index[1..number_of_correspondences]>;

    if qc_zeroes_enabled then
      Fzeroes := Open(qc_zeroes_output_file,"w");
      WriteObject(Fzeroes,zeroes_certificate);
      delete Fzeroes;
      if pl gt 0 then
        printf " Serialized indexed QC zeroes to %o.\n",
          qc_zeroes_output_file;
      end if;
    end if;

    if qc_zeroes_text_enabled then
      Fzeroes_text := Open(qc_zeroes_text_file,"w");
      fprintf Fzeroes_text,"format\tQCMod_zeroes_v2\n";
      fprintf Fzeroes_text,"prime\t%o\n",p;
      fprintf Fzeroes_text,"working_precision\t%o\n",N;
      fprintf Fzeroes_text,"minimum_root_precision\t%o^%o\n",
        p,min_root_prec;
      fprintf Fzeroes_text,"correspondence_count\t%o\n",
        number_of_correspondences;
      fprintf Fzeroes_text,"processed_residue_disk_count\t%o\n",
        #Qppoints;
      for k := 1 to number_of_correspondences do
        fprintf Fzeroes_text,"\nCORRESPONDENCE\t%o\n",v15_corr_index[k]; // v15: original number
        for i := 1 to #Qppoints do
          residue := zero_disk_metadata[i,2];
          fprintf Fzeroes_text,"DISK\t%o\tRESIDUE\t%o\n",i,residue;
          if root_unresolved_masks[k,i] then
            fprintf Fzeroes_text,
              "TARGET\tNA\tZERO_COUNT\tNA\tSTATUS\tIDENTICALLY_ZERO_AT_AVAILABLE_PRECISION\n";
          elif #zero_points_lists[k,i] eq 0 then
            fprintf Fzeroes_text,
              "TARGET\tNA\tZERO_COUNT\t0\tSTATUS\tQC_FUNCTION_UNAVAILABLE\n";
          else
            for target_index := 1 to #zero_points_lists[k,i] do
              target := zero_points_lists[k,i,target_index,1];
              indexed_zeroes := zero_points_lists[k,i,target_index,2];
              fprintf Fzeroes_text,
                "TARGET\t%o\tTARGET_INDEX\t%o\tZERO_COUNT\t%o\n",
                target,target_index,#indexed_zeroes;
              for root_index := 1 to #indexed_zeroes do
                fprintf Fzeroes_text,
                  "ZERO\t%o\tLOCAL_PARAMETER\t%o\tROOT_METADATA\t%o\tPOINT\t%o\n",
                  root_index,indexed_zeroes[root_index,1],
                  indexed_zeroes[root_index,2],
                  indexed_zeroes[root_index,3];
              end for;
            end for;
          end if;
        end for;
      end for;
      delete Fzeroes_text;
      if pl gt 0 then
        printf " Wrote readable indexed QC zeroes to %o.\n",
          qc_zeroes_text_file;
      end if;
    end if;
  end if;


  
  // ==========================================================
  // ===                 SANITY CHECK                       ===
  // ==========================================================

  /*
   * Commented out, since we now check that all known rational points are recovered below.
   * This check was not entirely stable due to a missing precision analysis for the
   * evaluation of the QC function.
   *
  for i := 1 to number_of_correspondences do
    if pl gt 0 then printf "\n Sanity check at rational points for correspondence %o.  ", i; end if;
    // TODO: bound precision loss in evaluation
    F_list := F_lists[i]; 
    for j in [1..#good_Qpoints] do
      P := good_Qpoints[j]; 
      ind := FindQpointQp(P,Qppoints); 
      Pp := Qppoints[ind];
      //vals := [];
      if ind gt 0 and (is_bad(Qppoints[ind],data) eq false) and (P`inf eq false) then		
//      for contrib in away_contributions do
//        Append(~vals,  Valuation(Qp_small!Evaluate(F_list[ind]-contrib,P`x - Pp`x))); 
//      end for;
        val := Valuation(Qp_small!Evaluate(F_list[ind], P`x - Pp`x)); 
        // F_list[ind] = contrib for some away contribution contrib
        if pl gt 1 then  printf "\nValuation of the quadratic Chabauty function evaluated at (x,y) = %o is \n%o\n", good_affine_rat_pts_xy[j], p,  val; end if;

        assert val ge Nend-1;  // possible precision loss in evaluating F
        //assert exists(v){ val : val in vals | val ge Nend-1}; // possible precision loss in evaluating F

      end if;
    end for;
  end for; //  i := 1 to number_of_correspondences 
  if pl gt 0 then  printf "\nSanity checks passed.\n"; end if;
  */
  

  // ==========================================================
  // ===               COMMON SOLUTIONS                     ===
  // ==========================================================

  V7PhaseSwitch(~v7phase,"proof_assembly","solution_recovery");
  tsolutions := Cputime();
  if pl gt 2 then for l := 1 to number_of_correspondences do 
      printf "\n The list of solutions constructed from correspondence %o is \n %o \n\n", l, sols_lists[l]; 
    end for; end if;
  solutions := sols_lists[1];
  fully_unresolved_disk_indices:=[];
  for i in [1..#Qppoints] do // residue disks
    informative_correspondences:=[l:l in [1..number_of_correspondences] |
      not root_unresolved_masks[l,i]];
    if #informative_correspondences eq 0 then
      // No final QC function is known nonzero on this disk, so a finite root
      // list cannot represent the surviving set.  Record it and fail with a
      // rigorous precision diagnostic after examining every disk.
      solutions[i]:=[];
      Append(~fully_unresolved_disk_indices,i);
      continue;
    end if;
    anchor:=informative_correspondences[1];
    solutions[i]:=sols_lists[anchor,i];
    if not IsEmpty(solutions[i]) then
      len := #solutions[i];
      include := [1..len];
      for j := 1 to len do // solutions for first correspondence
        //"i,j", i,j; solutions[i];
        pt1 := solutions[i,j,1];  
        for l in informative_correspondences do // correspondences
          if l eq anchor then continue; end if;
          matched := false;
          for k := 1 to #sols_lists[l][i] do // solutions for lth correspondence
            pt2 := sols_lists[l,i,k,1];
            if are_congruent(pt1, pt2) then
              matched := true;
              solutions[i,j,2] and:= sols_lists[l,i,k,2]; 
              // A point is a multiple solution if it's a multiple solution for all correspondences.
            end if;
          end for;
          if not matched then
            Exclude(~include, j);
          end if;
        end for;
      end for;
      //"include", include;
      solutions[i] := [solutions[i,j] : j in include];
    end if; // not IsEmpty(solutions[i]) then
  end for; // i in [1..#Qppoints] 

  if #fully_unresolved_disk_indices gt 0 then
    error Sprintf(
      "Every final QC correspondence is unresolved at the available precision on disk indices %o; increase N or add an independent final correspondence",
      fully_unresolved_disk_indices);
  end if;


  // solutions[i] contains the common solutions in the ith residue disk
  sols := &cat[L : L in solutions | #L gt 0];
  if pl gt 0 then printf "\n The common roots of the quadratic Chabauty function(s) in this affine patch are \n %o \n\n", [t[1] : t in sols]; end if; 
  if pl gt 1 then printf " The lists of zeroes are \n %o \n", zeroes_lists; end if; 
  K := pAdicField(p, min_root_prec);
  fake_rat_pts := [* *]; 
  recovered_rat_pts_count := 0;
  number_of_known_rat_pts := #good_affine_rat_pts_xy;
  for i := 1 to #sols do
//    P := [lindepQp(sols[i,1]), lindepQp(sols[i,2])];
    known_rational := false;
    sol := sols[i,1];
    multiple := sols[i,2];
    for pt in good_affine_rat_pts_xy do
      // Check if sols is congruent to a known rational point
      if are_congruent(sols[i,1], pt) then
      //if IsZero(K!sols[i,1] - K!pt[1]) and IsZero (K!sols[i,2] - K!pt[2]) then
        if pl gt 1 then " Recovered known rational point", pt; end if;
        if multiple then 
          error "Multiple root at rational point. Try increasing p-adic precision (parameter N).";
        end if;
        known_rational := true;
        recovered_rat_pts_count +:= 1;
        break;
      end if;
    end for;
    if not known_rational then
      P := [lindepQp(K!sols[i,1,1]), lindepQp(K!sols[i,1,2])];
      //if pl gt 0 then printf "Rational reconstruction of point %o is \%o ", i,P; end if;
      if IsZero(eval_Q(Q, P[1], P[2])) then
        if pl gt 1 then " Found unknown rational point P", P; end if;
        if multiple then 
          error "Multiple root at rational point. Try increasing p-adic precision (parameter N).";
        end if;
        Append(~good_affine_rat_pts_xy, P); 
      else 
        Append(~fake_rat_pts, sols[i,1]); 
        if pl gt 1 then 
          printf " Solution %o does not seem to be rational.\n", sols[i,1]; 
        end if;
        // Here multiple roots are fine.
      end if;
    end if;
  end for;
  if number_of_known_rat_pts gt recovered_rat_pts_count then
    error "Not all known rational points in good disks were recovered.";
  end if;
  QCRecordTiming(timing_file, timing_label_eff, "solution_recovery", 0, Cputime()-tsolutions, p, N, g, Sprintf("known=%o,recovered=%o,fake=%o", number_of_known_rat_pts, recovered_rat_pts_count, #fake_rat_pts));
  QCRecordTiming(timing_file, timing_label_eff, "total", 0, Cputime()-qc_total_time, p, N, g, "");

  V7PhaseEnd(v7phase);V7PhaseEnd(v7total);
  if #fake_rat_pts gt 0 then
    return good_affine_rat_pts_xy, false, bad_affine_rat_pts_xy, data, fake_rat_pts, bad_Qppoints;
  else
    return good_affine_rat_pts_xy, true, bad_affine_rat_pts_xy, data, fake_rat_pts, bad_Qppoints;
  end if;

end function;



function hecke_operator_generates(S, p)
  // S is a space of cusp forms
  // Check that the Hecke operator Tp generates the Hecke algebra
  Tp := HeckeOperator(S, p);
  return not IsDiagonal(Tp) and Degree(MinimalPolynomial(Tp)) eq Dimension(S) div 2;
end function;



function QCModQuartic(Q, S : p := 3, bound := 100, number_of_correspondences := 2, 
                printlevel := 0, known_pts := [], height_bd := 10^4, debug := false, base_point := 0,
                N := 15, prec := 2*N, max_inf_deg := 6 )


  // S is a space of cusp forms
  // Q is a polynomial in (QQ[x])[y] of total degree 4
  if LeadingCoefficient(Q) ne 1 then 
    error "Need a monic model in y"; 
    // TODO: 
    // - Automatically compute a Tuitman model that contains enough rational points 
  end if;
  C, Qxy := curve(Q);
  assert Degree(Qxy) eq 4;
  P2 := Ambient(C);
  X := P2.1; Y := P2.2; Z := P2.3;
  pl := printlevel;
  
  p -:= 1;
  while p lt bound do
    p := NextPrime(p);
    bool := false;
    if (not IsDivisibleBy(Level(S), p)) and hecke_operator_generates(S, p) then
      // Find a good second affine patch so that
      // - every residue disk is good (i.e. is affine and the Frobenius lift is defined
      //   there) on at least one affine patch
      // - every affine patch contains enough rational points to fit the height pairing.

      if pl gt 1 then 
        printf "\n Find a good second affine patch\n"; // so that the lift of Frobenius is defined for every point on at least one affine patch.";
      end if;
      try
        Q_inf, A := second_affine_patch(Q, p : printlevel := printlevel, bd := 4, max_inf_deg := max_inf_deg);
      catch e
        if pl gt 0 then 
        printf "\n Error at p = %o: %o\n", p, e; end if;
        continue;
      end try;

      if pl gt 0 then 
        printf "\n Starting quadratic Chabauty computation for the affine patch \n %o = 0\n at the prime p = %o\n\n", Q, p;
      end if;
      try 
        good_pts1, bool1, bad_pts1, data1, fake_pts1, bad_disks1 := QCModAffine(Q, p : number_of_correspondences := number_of_correspondences, printlevel := printlevel, debug := debug, base_point := base_point, N:=N, prec:=prec);
        if not bool1 then  "non-rational common roots (remove this message)"; continue; end if;
      catch e
        if pl gt 1 then printf "\n Error in qc computation at p = %o:\n %o \n",p, e; end if;
        continue;
      end try;
      try
        if pl gt 0 then 
          printf "\n Starting quadratic Chabauty computation for the affine patch \n %o = 0\n at the prime p = %o\n\n", Q_inf, p;
        end if;
        good_pts2, bool2, bad_pts2, data2, fake_pts2, bad_disks2 := QCModAffine(Q_inf, p : number_of_correspondences := number_of_correspondences, printlevel := printlevel, debug := debug, N:=N, prec:=prec);
        if not bool2 then "non-rational common roots"; continue; end if;
      catch e
        if pl gt 0 then printf "\n Error in qc computation at p = %o\n", p; end if;
        if pl gt 1 then e; end if;
        continue;
      end try;

      C_inf := curve(Q_inf);
      a,b,c,d := Explode(A);
      C1 := Curve(P2, Evaluate(Equation(C), [a*X+Z+b*Y, Y, c*Z+X+d*Y]));
      pi1 := map<C1 -> C | [a*X+Z+b*Y, Y, c*Z+X+d*Y]>;
      lc := Rationals()!Coefficient(Equation(C1), Y, 4); 
      pi2 := map<C_inf -> C1 | [X, Y/lc, Z]>;
      pi := pi2*pi1;

      Cpts := [C!P : P in good_pts1];
      good_pts3 := [pi(C_inf!P) : P in good_pts2];
      for P in good_pts3 do
        Include(~Cpts, P);
      end for; 
      small_pts := Points(C : Bound := height_bd); // check we're not missing any small points
      for P in small_pts do Include(~known_pts, P); end for;
      if #known_pts gt #Cpts then
        error "Not all known rational points were recovered.";
      end if;

      return true, Cpts, p, Q_inf;  
    end if; // (not IsDivisibleBy(Level(S), p)) and hecke_operator_generates(S, p) 
  end while;
  return false, _, _, _; 
end function;
