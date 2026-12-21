// One correspondence per process. The only full input list is f.
// The main driver holds the run lock and waits for the explicit success marker.
load "../QCMod/g28/initialize.m";

function StreamProduct(u,v,RC : cap:=9000000)
  R:=Parent(u);
  if IsZero(u) or IsZero(v) then return R!0;end if;
  if V10Slots(u,v) le cap then
    return efr_packed_product(u,v:max_encoded_length:=cap);
  end if;
  // Keep each dense encoding below the limit, even if the full product
  // would cause efr_packed_product to switch to native multiplication.
  if Degree(v) gt Degree(u) then return StreamProduct(v,u,RC:cap:=cap);end if;
  if Degree(u) eq 0 then
    value,tiles,peak:=V10RadixProduct(u,v,RC:max_slots:=cap);
    return value;
  end if;
  h:=(Degree(u)+1) div 2;
  lo:=R![Coefficient(u,j):j in [0..h-1]];
  hi:=R![Coefficient(u,j):j in [h..Degree(u)]];
  a:=StreamProduct(lo,v,RC:cap:=cap);
  b:=StreamProduct(hi,v,RC:cap:=cap);
  return a+R.1^h*b;
end function;

procedure StreamRun(job,sha)
  assert StreamIO("verify",job) eq sha;
  ctx,k,Z,zR,QR,W:=StreamJobRead(job);
  assert StreamPath(ctx,"job",k) eq job;
  v1,v2,v3:=GetVersion();assert ctx[10] eq <v1,v2,v3>;
  R:=Parent(QR);n:=ctx[7];d:=ctx[6];RC:=efr_radix_context(R,QR,zR);
  result:=StreamPath(ctx,"result",k);
  progress:=ctx[2] cat Sprintf("_%o_progress.bin",k);
  ok,total,done:=StreamRead(progress,<"sum",sha,k>,R);
  if not ok then total:=R!0;done:=0;end if;
  assert 0 le done and done le n;
  printf "STREAM_WORKER index=%o rows_done=%o total=%o p=%o Nmax=%o\n",k,done,n,ctx[4],ctx[5];
  if done lt n then
    f:=[R|StreamRow(ctx,"f",i,R):i in [1..n]];
    ZR:=ChangeRing(Z,R);
    for i in [done+1..n] do
      t:=Cputime();
      u:=StreamRow(ctx,"u",i,R);
      right:=R!0;
      for j in [1..n] do
        if not IsZero(ZR[i,j]) and not IsZero(f[j]) then right+:=ZR[i,j]*f[j];end if;
      end for;
      assert StreamExact(right);
      total+:=StreamProduct(u,right,RC);
      delete right;delete u;
      printf "STREAM_PRODUCT index=%o row=%o total=%o cpu=%o mem_MiB=%o\n",k,i,n,Cputime(t),GetMemoryUsage() div 2^20;
      if i mod 8 eq 0 or i eq n then
        StreamSave(progress,<"sum",sha,k>,total,i);
        printf "STREAM_PROGRESS committed=%o index=%o\n",i,k;
      end if;
    end for;
    delete f;delete ZR;
  end if;
  // Same reduction and return to the integral basis as frob_Zf_contraction.
  value:=reduce_mod_Q(total,QR,zR);delete total;
  row:=Vector([Coefficient(value,j):j in [0..d-1]])*W;
  answer:=radix_reduce(R!Eltseq(row),zR);
  StreamSave(result,<"result",sha,k>,answer,n);
  printf "STREAM_WORKER_PEAK index=%o cpu=%o peak_MiB=%o\n",k,Cputime(),GetMaximumMemoryUsage() div 2^20;
  print "STREAM_WORKER_DONE sha256=" cat sha;
end procedure;

StreamRun(Job,Digest);
quit;
