// Native, finite Laurent rows. Work one row at a time even on restart.
// Each payload is committed only after a native read-back. The SHA256 covers
// its full header, including the exact inputs or the digest of the job.
function StreamIO(action,path : extra:="")
  cmd:="python3 -I ../support/stream_io.py " cat action cat " " cat efr_shell_quote(path);
  if extra ne "" then cmd cat:=" " cat efr_shell_quote(extra);end if;
  reply:=Pipe(cmd,"");
  if action eq "worker" and reply eq "OK\n" then return "OK";end if;
  if action eq "verify" and reply eq "MISSING\n" then return "";end if;
  error if #reply ne 65 or not &and[reply[i] in "0123456789abcdef":i in [1..64]]
    or reply[65] ne "\n","STREAM: " cat action cat " failed for " cat path;
  return reply[1..64];
end function;

// Project one exact Laurent polynomial into the target coefficient ring.
// An unknown tail, a changed prime, or a mismatched input exponent is fatal.
function MixedImage(a,S,p,source_exponent)
  error if AbsolutePrecision(a) ne Infinity() or
    Characteristic(Parent(a)) ne p^source_exponent or
    p^source_exponent mod Characteristic(S) ne 0,
    "MIXED15: incompatible or truncated Frobenius image";
  if IsZero(a) then return S!0;end if;
  X:=BaseRing(S);
  terms:=[X | X![Integers()!c:c in Coefficients(b)] : b in Coefficients(a)];
  value:=(S!terms)*S.1^Valuation(a);
  error if AbsolutePrecision(value) ne Infinity(),"MIXED15: inexact projection";
  return value;
end function;

function StreamContext(prefix,data,bpt,source)
  parts:=Split(prefix,"/");base:="../work/stream/" cat parts[#parts];
  assert source ne "" and source ne prefix;
  fingerprint:=StreamIO("context",base:extra:=source);
  v1,v2,v3:=GetVersion();
  return <"U35-stream-v1",base,fingerprint,data`p,data`Nmax,Degree(data`Q),
          2*data`g,data`N,bpt,<v1,v2,v3>>;
end function;

function StreamExact(x)
  return &and[AbsolutePrecision(a) eq Infinity():a in Coefficients(x)];
end function;

function StreamNative(x,R)
  error if Type(x) ne Type(R!0) or not StreamExact(x)
    or Characteristic(Parent(x)) ne Characteristic(R),"STREAM: invalid native Laurent row";
  y:=R!x;
  error if not StreamExact(y) or y ne x,"STREAM: native coercion changed value";
  return y;
end function;

function StreamPath(ctx,kind,i)
  return Sprintf("%o_%o_%o.bin",ctx[2],kind,i);
end function;

function StreamRead(path,key,R : partial:=false)
  if not partial and StreamIO("verify",path) eq "" then return false,0,0;end if;
  F:=Open(path,"r");
  error if ReadObject(F) ne key,"STREAM: wrong context/row in " cat path;
  done:=ReadObject(F);
  value:=StreamNative(ReadObject(F),R);
  error if ReadObject(F) ne "end","STREAM: incomplete " cat path;
  delete F;
  return true,value,done;
end function;

procedure StreamSave(path,key,value,done)
  assert StreamExact(value);
  tmp:=Sprintf("%o.partial.%o",path,Getpid());
  F:=Open(tmp,"w");
  WriteObject(F,key);WriteObject(F,done);WriteObject(F,value);WriteObject(F,"end");
  delete F;
  ok,check,count:=StreamRead(tmp,key,Parent(value):partial:=true);
  error if not ok or check ne value or count ne done,"STREAM: read-back failed for " cat path;
  delete check;
  hash:=StreamIO("publish",path:extra:=tmp);
end procedure;

function StreamHasRow(ctx,kind,i,R)
  ok,value,count:=StreamRead(StreamPath(ctx,kind,i),<ctx,kind,i>,R);
  if ok then
    assert count eq i and Degree(value) lt ctx[6];
    printf "STREAM_ROW kind=%o index=%o event=restored mem_MiB=%o\n",kind,i,GetMemoryUsage() div 2^20;
  end if;
  return ok;
end function;

function StreamRow(ctx,kind,i,R)
  ok,value,count:=StreamRead(StreamPath(ctx,kind,i),<ctx,kind,i>,R);
  error if not ok or count ne i or Degree(value) ge ctx[6],"STREAM: missing or invalid " cat kind cat " row";
  return value;
end function;

procedure StreamCommitRow(ctx,kind,i,value)
  assert Degree(value) lt ctx[6];
  StreamSave(StreamPath(ctx,kind,i),<ctx,kind,i>,value,i);
  printf "STREAM_ROW kind=%o index=%o event=saved mem_MiB=%o\n",kind,i,GetMemoryUsage() div 2^20;
end procedure;

function StreamZKey(Z)
  assert BaseRing(Z) cmpeq Rationals() or BaseRing(Z) cmpeq Integers();
  return <Sprint(Type(BaseRing(Z))),Nrows(Z),Ncols(Z),Eltseq(Z)>;
end function;

// Read metadata one field at a time, since Magma can attach different
// native parents to the fields of a heterogeneous tuple.
function StreamJobRead(path)
  F:=Open(path,"r");
  ctx:=ReadObject(F);k:=ReadObject(F);key:=ReadObject(F);
  assert ctx[1] eq "U35-stream-v1" and key[2] eq ctx[7] and key[3] eq ctx[7];
  O,Ox,S,R:=getrings(ctx[4],ctx[5]);d:=ctx[6];
  Z:=Matrix(key[1] eq "FldRat" select Rationals() else Integers(),key[2],key[3],key[4]);
  assert StreamZKey(Z) eq key;
  zR:=Ox!ReadObject(F);QR:=StreamNative(ReadObject(F),R);
  assert Degree(QR) eq d and IsMonic(QR) and IsMonic(zR);
  entries:=[S|];
  for i in [1..d*d] do
    x:=ReadObject(F);y:=S!x;
    assert AbsolutePrecision(x) eq Infinity() and AbsolutePrecision(y) eq Infinity() and y eq x;
    Append(~entries,y);
  end for;
  assert ReadObject(F) eq "end";delete F;
  return ctx,k,Z,zR,QR,Matrix(S,d,d,entries);
end function;

function StreamJob(Amb,Z,k)
  ctx:=Amb`stream;path:=StreamPath(ctx,"job",k);
  digest:=StreamIO("verify",path);
  source:=path;
  if digest eq "" then
    source:=Sprintf("%o.partial.%o",path,Getpid());
    F:=Open(source,"w");
    WriteObject(F,ctx);WriteObject(F,k);WriteObject(F,StreamZKey(Z));
    WriteObject(F,Amb`zR);WriteObject(F,Amb`QR);
    for x in Eltseq(Amb`W0invS) do WriteObject(F,x);end for;
    WriteObject(F,"end");delete F;
  end if;
  check,j,T,z,Q,W:=StreamJobRead(source);
  error if check ne ctx or j ne k or StreamZKey(T) ne StreamZKey(Z)
    or z ne Amb`zR or Q ne Amb`QR or W ne Amb`W0invS,"STREAM: contraction inputs disagree";
  if digest eq "" then digest:=StreamIO("publish",path:extra:=source);end if;
  return path,digest;
end function;

function StreamObtain(Amb,Z,k)
  job,digest:=StreamJob(Amb,Z,k);
  ctx:=Amb`stream;out:=StreamPath(ctx,"result",k);key:=<"result",digest,k>;
  ok,value,done:=StreamRead(out,key,Amb`R);
  if not ok then
    printf "STREAM_CONTRACTION index=%o event=start log=%o_job_%o.log mem_MiB=%o\n",
        k,ctx[2],k,GetMemoryUsage() div 2^20;
    reply:=StreamIO("worker",job:extra:=digest);
    assert reply eq "OK";
    ok,value,done:=StreamRead(out,key,Amb`R);
    event:="computed";
  else
    event:="restored";
  end if;
  error if not ok or done ne ctx[7] or Degree(value) ge ctx[6],"STREAM: invalid contraction result";
  printf "STREAM_CONTRACTION index=%o event=%o verified=true mem_MiB=%o\n",k,event,GetMemoryUsage() div 2^20;
  return Vector([Coefficient(value,i):i in [0..ctx[6]-1]]);
end function;
