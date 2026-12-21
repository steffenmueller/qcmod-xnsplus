function are_equal_records(P, Q)
  return &and[IsWeaklyEqual(P`x, Q`x), P`inf eq Q`inf,
            &and[IsWeaklyEqual(P`b[i], Q`b[i]) : i in [1..#P`b]]];
end function;

function is_teichmueller(P, data)
  Q := teichmueller_pt(P, data);
  return are_equal_records(P, Q);
end function;

function pos_prec(f)
  return &and[Precision(c) gt 0 : c in Coefficients(f)];
end function;

function FastSimpleHenselLift(f, y0)
  K := BaseRing(Parent(f));
  y := K!y0;
  df := Derivative(f);
  target_prec := Precision(K);

  if Valuation(Evaluate(df, y)) ne 0 then
    return false, y;
  end if;

  for step in [1..target_prec + 5] do
    fy := Evaluate(f, y);
    if Valuation(fy) ge target_prec then
      return true, y;
    end if;

    dfy := Evaluate(df, y);
    if Valuation(dfy) ne 0 then
      return false, y;
    end if;
    y -:= fy/dfy;
  end for;

  return Valuation(Evaluate(f, y)) ge target_prec, y;
end function;

function FastLocalCoordinateNewtonLift(Q, W, index, x0, y0, btarget)
  // Lift a finite normalization point when x is not a local coordinate.
  // Instead of constructing exact minimal polynomials, solve the two local
  // equations
  //
  //   Q(x,y) = 0,  b_index(x,y) = btarget
  //
  // by bounded two-variable Newton iteration.  The Jacobian is a unit
  // precisely in the ordinary situation where b_index is a valid local
  // coordinate on the selected plane branch.
  K := Parent(x0);
  x := K!x0;
  y := K!y0;
  btargetK := K!btarget;
  d := Degree(Q);
  target_prec := Precision(K);

  for step in [1..target_prec + 5] do
    qval := K!0;
    qxval := K!0;
    qyval := K!0;
    for iy:=0 to d do
      c := Coefficient(Q,iy);
      cx := Evaluate(c,x);
      qval +:= cx*y^iy;
      qxval +:= Evaluate(Derivative(c),x)*y^iy;
      if iy gt 0 then
        qyval +:= iy*cx*y^(iy-1);
      end if;
    end for;

    bval := K!0;
    bxval := K!0;
    byval := K!0;
    for j:=1 to d do
      w := W[index,j];
      wx := Evaluate(w,x);
      bval +:= wx*y^(j-1);
      bxval +:= Evaluate(Derivative(w),x)*y^(j-1);
      if j gt 1 then
        byval +:= (j-1)*wx*y^(j-2);
      end if;
    end for;
    bval -:= btargetK;

    qdone := qval eq 0 or Valuation(qval) ge target_prec;
    bdone := bval eq 0 or Valuation(bval) ge target_prec;
    if qdone and bdone then
      return true,x,y;
    end if;

    det := qxval*byval - qyval*bxval;
    if det eq 0 or Valuation(det) ne 0 then
      return false,x,y;
    end if;

    dx := (-qval*byval + qyval*bval)/det;
    dy := ( bxval*qval - qxval*bval)/det;
    x +:= dx;
    y +:= dy;
  end for;

  qval := K!0;
  bval := -btargetK;
  for iy:=0 to d do
    qval +:= Evaluate(Coefficient(Q,iy),x)*y^iy;
  end for;
  for j:=1 to d do
    bval +:= Evaluate(W[index,j],x)*y^(j-1);
  end for;
  return (qval eq 0 or Valuation(qval) ge target_prec) and
         (bval eq 0 or Valuation(bval) ge target_prec),x,y;
end function;


load "disk_computations/normalized_fibre.m";

Fp_points:=function(data);

  // Finds all points on the reduction mod p of the curve given by data

  Q:=data`Q; p:=data`p; d:=Degree(Q);  W0:=data`W0; Winf:=data`Winf; 

  Fp:=FiniteField(p); Fpx:=RationalFunctionField(Fp); Fpxy:=PolynomialRing(Fpx);
  f:=Fpxy!0;
  for i:=0 to d do
    for j:=0 to Degree(Coefficient(Q,i)) do
      f:=f+(Fp!Coefficient(Coefficient(Q,i),j))*Fpxy.1^i*Fpx.1^j;
    end for;
  end for;  
  FFp:=FunctionField(f); // function field of curve mod p

  places:=Places(FFp,1);

  b0modp:=[]; // elements of b^0 mod p
  for i:=1 to d do
    f:=FFp!0;
    for j:=1 to d do
      f:=f+(Fpx!W0[i,j])*FFp.1^(j-1);
    end for;
    b0modp[i]:=f;
  end for;

  binfmodp:=[]; // elements of b^inf mod p
  for i:=1 to d do
    f:=FFp!0;
    for j:=1 to d do
      f:=f+(Fpx!Winf[i,j])*FFp.1^(j-1);
    end for;
    binfmodp[i]:=f;
  end for;

  Fppts:=[];
  for i:=1 to #places do
    if Valuation(FFp!Fpx.1,places[i]) ge 0 then
      if Valuation(FFp!Fpx.1-Evaluate(FFp!Fpx.1,places[i]),places[i]) eq 1 then
        index:=0;
      else
        j:=1;
        done:=false;
        while not done and j le d do
          if Valuation(b0modp[j]-Evaluate(b0modp[j],places[i]),places[i]) eq 1 then
            done:=true;
            index:=j;
          end if;
          j:=j+1;
        end while;
      end if;
      Fppts:=Append(Fppts,[*
        Evaluate(FFp!Fpx.1,places[i]),
        [Fp!Evaluate(b0modp[j],places[i]): j in [1..d]],
        false,index,Fp!Evaluate(FFp.1,places[i])
      *]);
    else
      if Valuation(FFp!(1/Fpx.1)-Evaluate(FFp!(1/Fpx.1),places[i]),places[i]) eq 1 then
        index:=0;
      else
        j:=1;
        done:=false;
        while not done and j le d do
          if Valuation(binfmodp[j]-Evaluate(binfmodp[j],places[i]),places[i]) eq 1 then
            done:=true;
            index:=j;
          end if;
          j:=j+1;
        end while;
      end if;
      Fppts:=Append(Fppts,[*
        Evaluate(FFp!(1/Fpx.1),places[i]),
        [Fp!Evaluate(binfmodp[j],places[i]): j in [1..d]],
        true,index,Fp!0
      *]);
    end if;
  end for;

  return Fppts;

end function;


Qp_points:=function(data:points:=[], Nfactor:=1.5, printlevel:=0,
                    skip_disk_indices:=[], skip_affine_residues:=[],
                    only_good_disks:=false,
                    allow_expensive_minpoly_lift:=true,W0_inverse:=0);

  // For every point on the reduction mod p of the curve given by data,
  // a Qp point on the curve is returned that reduces to it. Optionally,
  // an (incomplete) list of points can be specified by the user which will
  // then be completed.
  
  Q:=data`Q; p:=data`p; N:=data`N; r:=data`r; W0:=data`W0; Winf:=data`Winf; 
  d:=Degree(Q); Fp:=FiniteField(p); 
  Qx:=RationalFunctionField(RationalField()); Qxy:=PolynomialRing(Qx);

  Nwork:=Ceiling(N*Nfactor); // Look at this again, how much precision loss in Roots()?
  Qp:=pAdicField(p,Nwork); Qpy:=PolynomialRing(Qp); Zp:=pAdicRing(p,Nwork); Zpy:=PolynomialRing(Zp);
  
  tm_fp:=coho_profile_start("qp_normalized_residue_points",true);
  Fppts:=Fp_points(data);
  coho_profile_end("qp_normalized_residue_points",tm_fp,true);
  for residue in skip_affine_residues do
    assert #residue eq 2;
    aa:=Fp!residue[1];bb:=Fp!residue[2];
    assert Evaluate(PolynomialRing(Fp)!r,aa) eq 0;
    matches:=[i:i in [1..#Fppts]|not Fppts[i][3] and
      Fppts[i][1] eq aa and Fppts[i][5] eq bb];
    assert #matches eq 1;
    skip_disk_indices:=Sort(Setseq(Seqset(skip_disk_indices cat matches)));
    printf "QP_GEOMETRIC_SKIP residue=(%o,%o) index=%o verified_bad=true\n",aa,bb,matches[1];
  end for;
  // Bundle-only covering option: classify the actual normalized F_p list.
  // Do not use external disk indices or ambiguous singular (x,y) residues.
  good_disk_indices:=only_good_disks select
    [i:i in [1..#Fppts]|not Fppts[i][3] and
      Evaluate(PolynomialRing(Fp)!r,Fppts[i][1]) ne 0] else [];
  if only_good_disks then
    assert &and[i notin skip_disk_indices:i in good_disk_indices];
  end if;
  Qppts:=[];
  normalized_fibres:=AssociativeArray();
  normalized_jets:=AssociativeArray();
  ti:=coho_profile_start("v9_qp_basis_inverse",printlevel gt 0);
  W0inverse:=W0_inverse cmpeq 0 select W0^-1 else W0_inverse;
  assert W0*W0inverse eq IdentityMatrix(BaseRing(W0),Nrows(W0));
  coho_profile_end("v9_qp_basis_inverse",ti,printlevel gt 0);
  skipped_infinite_count := 0;
  skipped_requested_count := 0;
  skipped_bad_affine_count := 0;

  if printlevel gt 0 then
    printf "Qp_points: %o F_%o-residue disks to lift; target precision N=%o, Nfactor=%o, working precision=%o.\n", #Fppts, p, N, Nfactor, Nwork;
    if #points gt 0 then
      printf "Qp_points: %o supplied points will be used as seeds when they match residue disks; all remaining disks will still be completed.\n", #points;
    end if;
  end if;

  // Basis functions are constructed on demand by update_minpolys. The old
  // eager function-field/basis construction here was never otherwise used.
  for i:=1 to #Fppts do

    Fppoint:=Fppts[i];
    tdisk := Cputime();
    // Check before seed matching: even a supplied point cannot reintroduce
    // an omitted bad disk. Infinite disks use the existing skip below.
    if only_good_disks and not Fppoint[3] and
       Evaluate(PolynomialRing(Fp)!r,Fppoint[1]) eq 0 then
      skipped_bad_affine_count +:= 1;
      printf "QP_GOOD_AFFINE_ONLY_SKIP index=%o residue_x=%o finite_bad=true\n",
             i,Fppoint[1];
      continue;
    end if;
    if printlevel gt 0 then
      printf "Qp_points: starting disk %o/%o; inf=%o; local-index=%o; residue x=%o; residue b=%o.\n", i, #Fppts, Fppoint[3], Fppoint[4], Fppoint[1], Fppoint[2];
    end if;
    j:=1;
    done:=false;
    while not done and j le #points do
      if (Fppoint[3] eq points[j]`inf) and (Fp!(points[j]`x)-Fppoint[1] eq 0) and ([Fp!(points[j]`b)[k]:k in [1..d]] eq Fppoint[2]) then
        done:=true;
        P:=points[j];
      end if;
      j:=j+1; 
    end while;
    
    if done then
      if printlevel gt 0 then
        printf "Qp_points: disk %o/%o matched a supplied point; using it as the representative.\n", i, #Fppts;
      end if;
    end if;

    if i in skip_disk_indices then
      skipped_requested_count +:= 1;
      printf "WARNING: Qp_points: skipping requested residue disk %o/%o; inf=%o; local-index=%o; residue x=%o; residue b=%o.\n",
             i, #Fppts, Fppoint[3], Fppoint[4], Fppoint[1], Fppoint[2];
      continue;
    end if;

    // This height-zero affine computation never uses infinite disks.
    // If an infinite residue disk is difficult to lift, skip it rather than
    // spending a long time trying to construct an explicit Q_p point there.
    if Fppoint[3] then
      skipped_infinite_count +:= 1;
      printf "WARNING: Qp_points: skipping infinite residue disk %o/%o; local-index=%o; residue x=%o; residue b=%o.\n",
             i, #Fppts, Fppoint[4], Fppoint[1], Fppoint[2];
      continue;
    end if;

    if not done then
      b:=[]; // Each disk owns its coordinates, including the first bad disk.
      if printlevel gt 0 then
        printf "Qp_points: disk %o/%o was not supplied; constructing a representative.\n", i, #Fppts;
      end if;
      
      normalized_ok:=false;
      a0:=Rationals()!Integers()!Fppoint[1];
      if not Fppoint[3] and Valuation(Evaluate(r,Qp!a0)) gt 0 then
        if not IsDefined(normalized_fibres,a0) then
          if Evaluate(r,a0) eq 0 then
            ok,C:=V9NormalizedFiber(Q,W0,W0inverse,a0,p:profile:=printlevel gt 0,coefficient_precision:=Nwork);
          else
            ok,centre:=FastSimpleHenselLift(Qpy!Coefficients(r),Qp!a0);C:=0;
            if ok then ok,C:=V9NormalizedPadicFiber(Q,W0,W0inverse,r,centre,Qp:profile:=printlevel gt 0);end if;
          end if;
          normalized_fibres[a0]:=<ok,C>;
        end if;
        ok,C:=Explode(normalized_fibres[a0]);
        if ok then
          normalized_ok,b:=V9LiftFiberCharacter(C,Fppoint[2],Qp:profile:=printlevel gt 0);
          if not normalized_ok and Evaluate(r,a0) eq 0 then
            if not IsDefined(normalized_jets,a0) then
              normalized_jets[a0]:=V9ExactFiberRadical(Q,W0,a0:profile:=printlevel gt 0);
            end if;
            normalized_ok,b:=V9LiftReducedFiberCharacter(C,Fppoint[2],Qp,normalized_jets[a0]:profile:=printlevel gt 0);
          end if;
          x:=Qp!C`a;
        end if;
      end if;
      if normalized_ok then
        inf:=false;
        printf "EFR9_POINT_LIFT disk=%o method=normalized_local_algebra precision=%o certified=true\n",i,Nwork;
      else
      if Fppoint[3] then // infinite point
        
        inf:=true;
        
        if Fppoint[4] eq 0 then // x - point[1] local coordinate
          x:=Qp!Fppoint[1];
          b:=[];
          for j:=1 to d do


            if not assigned data`minpolys or data`minpolys[2][1,j+1] eq 0 then
              data:=update_minpolys(data,Fppoint[3],Fppoint[4]:target:=j);
            end if;
            poly:=data`minpolys[2][1,j+1];

            C:=Coefficients(poly);
            D:=[];
            for k:=1 to #C do
              D[k]:=Evaluate(C[k],x); 
            end for;
            fy:=Qpy!Zpy!D;
            fac:=Factorisation(fy); // Roots has some problems that Factorisation does not
            zeros:=[];
            for j:=1 to #fac do
              if Degree(fac[j][1]) eq 1 then
                zeros:=Append(zeros,-Coefficient(fac[j][1],0)/Coefficient(fac[j][1],1));
              end if;
            end for;

            done:=false;
            k:=1;
            while not done and k le #zeros do
              if (Fp!zeros[k]-Fppoint[2][j] eq 0) then 
                done:=true;
                b[j]:=zeros[k];
              end if;
              k:=k+1;
            end while;
          end for;
        else // x-point[1] not local coordinate
          index:=Fppoint[4];
          bindex:=Qp!Fppoint[2][index];

          if not assigned data`minpolys or data`minpolys[2][index+1,1] eq 0 then
            data:=update_minpolys(data,Fppoint[3],Fppoint[4]:target:=0);
          end if;
          poly:=data`minpolys[2][index+1,1];

          C:=Coefficients(poly);
          D:=[];
          for k:=1 to #C do
            D[k]:=Evaluate(C[k],bindex); 
          end for;
          fy:=Qpy!Zpy!D;
          fac:=Factorisation(fy); // Roots has some problems that Factorisation does not
          zeros:=[];
          for j:=1 to #fac do
            if Degree(fac[j][1]) eq 1 then
              zeros:=Append(zeros,-Coefficient(fac[j][1],0)/Coefficient(fac[j][1],1));
            end if;
          end for;

          done:=false;
          k:=1;
          while not done and k le #zeros do
            if (Fp!zeros[k]-Fppoint[1] eq 0) then 
              done:=true;
              x:=zeros[k];
            end if;
            k:=k+1;
          end while;
          b:=[];
          for j:=1 to d do
            if j eq index then
              b[j]:=bindex;
            else

              if not assigned data`minpolys or data`minpolys[2][index+1,j+1] eq 0 then
                data:=update_minpolys(data,Fppoint[3],Fppoint[4]:target:=j);
              end if;
              poly:=data`minpolys[2][index+1,j+1];

              C:=Coefficients(poly);
              D:=[];
              for k:=1 to #C do
                D[k]:=Evaluate(C[k],bindex); 
              end for;
              fy:=Qpy!Zpy!D;
              fac:=Factorisation(fy); // Roots has some problems that Factorisation does not
              zeros:=[];
              for j:=1 to #fac do
                if Degree(fac[j][1]) eq 1 then
                  zeros:=Append(zeros,-Coefficient(fac[j][1],0)/Coefficient(fac[j][1],1));
                end if;
              end for;

              done:=false;
              k:=1;
              while not done and k le #zeros do
                if (Fp!zeros[k]-Fppoint[2][j] eq 0) then 
                  done:=true;
                  b[j]:=zeros[k];
                end if;
                k:=k+1;
              end while;
            end if;
          end for; 
        end if;

      else // finite point
        inf:=false;
        if Fppoint[4] eq 0 then // x - point[1] local coordinate

          x:=Qp!Fppoint[1];

          if Valuation(Evaluate(r,x)) eq 0 then // good point
            W0invx:=Transpose(Evaluate(W0inverse,x));
            ypowersmodp:=Vector(Fppoint[2])*ChangeRing(W0invx,FiniteField(p));
            y:=Qp!ypowersmodp[2];

            C:=Coefficients(Q);
            D:=[];
            for i:=1 to #C do
              D[i]:=Evaluate(C[i],x);
            end for;
            fy:=Qpy!Zpy!D;

            fast_lift_ok, y_fast := FastSimpleHenselLift(fy, y);
            if fast_lift_ok then
              y := y_fast;
              if printlevel gt 1 then
                printf "Qp_points: disk %o/%o used direct simple-root Newton lift for y.\n", i, #Fppts;
              end if;
            else
              if printlevel gt 1 then
                printf "Qp_points: disk %o/%o falling back to Magma HenselLift for y.\n", i, #Fppts;
              end if;
              y:=HenselLift(fy,y); // Hensel lifting
            end if;
            ypowers:=[];
            ypowers[1]:=Qp!1;
            for i:=2 to d do
              ypowers[i]:=ypowers[i-1]*y;
            end for;
            ypowers:=Vector(ypowers);

            W0x:=Transpose(Evaluate(W0,x));
            b:=Eltseq(ypowers*ChangeRing(W0x,Parent(ypowers[1])));
          else // bad point
            fast_bad_lift_ok := false;
            try
              rQp := Qpy!Coefficients(r);
              fast_x_ok, x_bad := FastSimpleHenselLift(rQp, x);

              if fast_x_ok then
                W0invx:=Transpose(Evaluate(W0inverse,x));
                ypowersmodp:=Vector(Fppoint[2])*ChangeRing(W0invx,FiniteField(p));
                y:=Qp!ypowersmodp[2];

                C:=Coefficients(Q);
                D:=[];
                for k:=1 to #C do
                  D[k]:=Evaluate(C[k],x_bad);
                end for;
                fy:=Qpy!Zpy!D;
                fast_y_ok, y_bad := FastSimpleHenselLift(fy, y);

                if fast_y_ok then
                  ypowers:=[];
                  ypowers[1]:=Qp!1;
                  for k:=2 to d do
                    ypowers[k]:=ypowers[k-1]*y_bad;
                  end for;
                  ypowers:=Vector(ypowers);

                  W0xbad:=Transpose(Evaluate(W0,x_bad));
                  b_bad:=Eltseq(ypowers*ChangeRing(W0xbad,Parent(ypowers[1])));

                  if [Fp!b_bad[k]: k in [1..d]] eq Fppoint[2] then
                    x:=x_bad;
                    b:=b_bad;
                    fast_bad_lift_ok := true;
                    if printlevel gt 1 then
                      printf "Qp_points: disk %o/%o used direct finite-bad Newton lift for x and y.\n", i, #Fppts;
                    end if;
                  end if;
                end if;
              end if;
            catch e
              if printlevel gt 1 then
                printf "Qp_points: disk %o/%o direct finite-bad Newton lift failed: %o\n", i, #Fppts, e`Object;
              end if;
            end try;

            if not fast_bad_lift_ok then
              if printlevel gt 1 then
                printf "Qp_points: disk %o/%o falling back to minpoly lift for finite bad point.\n", i, #Fppts;
              end if;
              for j:=1 to d do


                if not assigned data`minpolys or data`minpolys[1][1,j+1] eq 0 then
                  data:=update_minpolys(data,Fppoint[3],Fppoint[4]:target:=j);
                end if;
                poly:=data`minpolys[1][1,j+1];

                C:=Coefficients(poly);
                D:=[];
                for k:=1 to #C do
                  D[k]:=Evaluate(C[k],x); 
                end for;
                fy:=Qpy!Zpy!D;
                fac:=Factorisation(fy); // Roots has some problems that Factorisation does not
                zeros:=[];
                for ell:=1 to #fac do
                  if Degree(fac[ell][1]) eq 1 then
                    zeros:=Append(zeros,-Coefficient(fac[ell][1],0)/Coefficient(fac[ell][1],1));
                  end if;
                end for;

                done:=false;
                k:=1;
                while not done and k le #zeros do
                  if (Fp!zeros[k]-Fppoint[2][j] eq 0) then 
                    done:=true;
                    b[j]:=zeros[k];
                  end if;
                  k:=k+1;
                end while;
              end for;
            end if;
          end if;

        else // x-point[1] not local coordinate
          index:=Fppoint[4];
          bindex:=Qp!Fppoint[2][index];
          fast_local_lift_ok := false;
          try
            x_seed := Qp!Fppoint[1];
            y_seed := Qp!Fppoint[5];
            fast_xy_ok,x_fast,y_fast :=
              FastLocalCoordinateNewtonLift(
                Q,W0,index,x_seed,y_seed,bindex);
            if fast_xy_ok then
              ypowers := [Qp | Qp!1];
              for j:=2 to d do
                Append(~ypowers,ypowers[#ypowers]*y_fast);
              end for;
              W0xfast := Transpose(Evaluate(W0,x_fast));
              b_fast := Eltseq(
                Vector(ypowers)*ChangeRing(W0xfast,Qp));
              if Fp!x_fast eq Fppoint[1] and
                 [Fp!b_fast[j]: j in [1..d]] eq Fppoint[2] then
                x := x_fast;
                b := b_fast;
                fast_local_lift_ok := true;
                if printlevel gt 1 then
                  printf "Qp_points: disk %o/%o used bounded two-variable Newton lift with local b-index %o.\n",
                    i,#Fppts,index;
                end if;
              end if;
            end if;
          catch e
            if printlevel gt 1 then
              printf "Qp_points: disk %o/%o local-coordinate Newton lift failed: %o\n",
                i,#Fppts,e`Object;
            end if;
          end try;

          if not fast_local_lift_ok then
            if not allow_expensive_minpoly_lift then
              error Sprintf(
                "Qp_points: bounded local-coordinate Newton lift failed for disk %o/%o (local-index=%o); refusing unbounded exact minpoly fallback",
                i,#Fppts,index);
            end if;
            if printlevel gt 0 then
              printf "WARNING: Qp_points: disk %o/%o falling back to unbounded exact minpoly lift for local-index %o.\n",
                i,#Fppts,index;
            end if;

            if not assigned data`minpolys or data`minpolys[1][index+1,1] eq 0 then
              data:=update_minpolys(data,Fppoint[3],Fppoint[4]:target:=0);
            end if;
            poly:=data`minpolys[1][index+1,1];

            C:=Coefficients(poly);
            D:=[];
            for k:=1 to #C do
              D[k]:=Evaluate(C[k],bindex); 
            end for;
            fy:=Qpy!Zpy!D;
            fac:=Factorisation(fy); // Roots has some problems that Factorisation does not
            zeros:=[];
            for j:=1 to #fac do
              if Degree(fac[j][1]) eq 1 then
                zeros:=Append(zeros,-Coefficient(fac[j][1],0)/Coefficient(fac[j][1],1));
              end if;
            end for;

            done:=false;
            k:=1;
            while not done and k le #zeros do
              if (Fp!zeros[k]-Fppoint[1] eq 0) then 
                done:=true;
                x:=zeros[k];
              end if;
              k:=k+1;
            end while;
            b:=[];
            for j:=1 to d do
              if j eq index then
                b[j]:=bindex;
              else

                if not assigned data`minpolys or data`minpolys[1][index+1,j+1] eq 0 then
                  data:=update_minpolys(data,Fppoint[3],Fppoint[4]:target:=j);
                end if;
                poly:=data`minpolys[1][index+1,j+1];

                C:=Coefficients(poly);
                D:=[];
                for k:=1 to #C do
                  D[k]:=Evaluate(C[k],bindex); 
                end for;
                fy:=Qpy!Zpy!D;
                fac:=Factorisation(fy); // Roots has some problems that Factorisation does not
                zeros:=[];
                for ell:=1 to #fac do
                  if Degree(fac[ell][1]) eq 1 then
                    zeros:=Append(zeros,-Coefficient(fac[ell][1],0)/Coefficient(fac[ell][1],1));
                  end if;
                end for;

                done:=false;
                k:=1;
                while not done and k le #zeros do
                  if (Fp!zeros[k]-Fppoint[2][j] eq 0) then 
                    done:=true;
                    b[j]:=zeros[k];
                  end if;
                  k:=k+1;
                end while;
              end if;
            end for;
          end if;
        end if;
        
      end if;

      end if; // normalized-algebra path or established fallback
      P:=set_bad_point(x,b,inf,data);

    end if;

    if is_bad(P,data) and not is_very_bad(P,data) then
      P:=find_bad_point_in_disk(P,data);
    end if;
    
    Qppts:=Append(Qppts,P);
    if printlevel gt 0 then
      printf "Qp_points: found Qp point for disk %o/%o; inf=%o; bad=%o; elapsed %o seconds.\n", i, #Fppts, P`inf, is_bad(P,data), Cputime()-tdisk;
    end if;
  
  end for;

  if printlevel gt 0 then
    printf "Qp_points: completed %o finite residue-disk representatives; skipped %o infinite and %o requested residue disks out of %o total F_p disks.\n",
           #Qppts, skipped_infinite_count, skipped_requested_count, #Fppts;
  end if;

  if only_good_disks then
    assert #Qppts eq #good_disk_indices;
    assert &and[not P`inf and not is_bad(P,data):P in Qppts];
    printf "QP_GOOD_AFFINE_ONLY total=%o retained_good=%o skipped_finite_bad=%o skipped_infinite=%o skipped_requested=%o\n",
      #Fppts,#Qppts,skipped_bad_affine_count,skipped_infinite_count,skipped_requested_count;
  end if;
  return Qppts,data;

end function;


Q_points:=function(data,bound : known_points:=[],fibre_method:="auto");
  assert fibre_method in {"auto","reference"};

  // Returns a list (not guaranteed to be complete) of Q-rational points 
  // upto height bound on the curve given by data.

  Q:=data`Q; p:=data`p; N:=data`N; r:=data`r; W0:=data`W0; Winf:=data`Winf;
  d:=Degree(Q);

  pointlist:=[];

  A2:=AffineSpace(RationalField(),2);
  Qxy:=PolynomialRing(RationalField(),2);
  
  QA2:=Qxy!0;
  C:=Coefficients(Q);
  for i:=1 to #C do
    D:=Coefficients(C[i]);
    for j:=1 to #D do
      QA2:=QA2+D[j]*(Qxy.1)^(j-1)*(Qxy.2)^(i-1);
    end for;
  end for;
  
  X:=Scheme(A2,QA2);
  tm_search:=coho_profile_start("qpoints_plane_search",true);
  if #known_points eq 0 then
    pts:=PointSearch(X,bound);
  else
    assert &and[#P eq 2 and Evaluate(Evaluate(Q,P[2]),P[1]) eq 0:P in known_points];
    pts:=[X!P:P in known_points];
    print "EFR7_SUPPLIED_POINTS",#pts,"Validated seeds; no completeness inferred";
  end if;
  coho_profile_end("qpoints_plane_search",tm_search,true);
  printf "QPOINTS_PLANE_COUNT %o\n",#pts;
  xvalues:=[];
  for i:=1 to #pts do
    if not pts[i][1] in xvalues then
      xvalues:=Append(xvalues,pts[i][1]);
    end if;
  end for;

  Qx:=RationalFunctionField(RationalField());
  Qxy:=PolynomialRing(Qx);
  Qfun:=Qxy!0;
  C:=Coefficients(Q);
  for i:=1 to #C do
    D:=Coefficients(C[i]);
    for j:=1 to #D do
      Qfun:=Qfun+D[j]*(Qx.1)^(j-1)*(Qxy.1)^(i-1);
    end for;
  end for;
  tm_ff:=coho_profile_start("qpoints_function_field",true);
  FF:=FunctionField(Qfun);
  coho_profile_end("qpoints_function_field",tm_ff,true);
  tm_bases:=coho_profile_start("qpoints_basis_functions",true);

  b0fun:=[];
  binffun:=[FF![Qx!Winf[i,j]:j in [1..d]]:i in [1..d]];

  coho_profile_end("qpoints_basis_functions",tm_bases,true);
  for i:=1 to #xvalues do
    tm_fibre:=coho_profile_start(Sprintf("qpoints_fibre_%o",i),true);
    // A squarefree fibre is already normal. Every degree-one place is a
    // rational root, so this is an exhaustive fibre conversion, not merely
    // conversion of the supplied seeds. Preserve the exact fallback when
    // the fibre or either chosen integral-basis evaluation is unsuitable.
    direct:=false;x0:=xvalues[i];
    tm_direct:=coho_profile_start(Sprintf("v9_qpoints_direct_fibre_%o",i),true);
    if fibre_method eq "auto" then
      q:=PolynomialRing(Rationals())![Evaluate(c,x0):c in Coefficients(Q)];
      Wchosen:=Valuation(x0,p) ge 0 select W0 else Winf;
      direct:=Degree(q) eq d and Degree(GCD(q,Derivative(q))) eq 0
        and &and[Evaluate(Denominator(w),x0) ne 0:w in Eltseq(Wchosen)];
      if direct then
        Wx:=Evaluate(Wchosen,x0);
        for root in Roots(q) do
          assert root[2] eq 1;
          yy:=root[1];values:=Eltseq(Vector(Rationals(),[yy^k:k in [0..d-1]])*Transpose(Wx));
          inf:=Valuation(x0,p) lt 0;
          Append(~pointlist,set_bad_point(inf select 1/x0 else x0,values,inf,data));
        end for;
      end if;
    end if;
    coho_profile_end(Sprintf("v9_qpoints_direct_fibre_%o",i),tm_direct,true);
    if direct then
      printf "EFR9_RATIONAL_FIBRE index=%o method=squarefree_exact_roots certified=true\n",i;
      coho_profile_end(Sprintf("qpoints_fibre_%o",i),tm_fibre,true);
      continue;
    end if;
    if #b0fun eq 0 then
      tb:=coho_profile_start("v9_qpoints_fallback_basis",true);
      b0fun:=[FF![Qx!W0[k,j]:j in [1..d]]:k in [1..d]];
      coho_profile_end("v9_qpoints_fallback_basis",tb,true);
    end if;
    tm_dec:=coho_profile_start(Sprintf("qpoints_decomposition_%o",i),true);
    places:=Decomposition(FF,Zeros(Qx.1-xvalues[i])[1]);
    coho_profile_end(Sprintf("qpoints_decomposition_%o",i),tm_dec,true);
    if Valuation(xvalues[i],p) ge 0 then
      for j:=1 to #places do
        if Degree(places[j]) eq 1 then
          x:=xvalues[i];
          b:=[];
          for k:=1 to d do
            b[k]:=Evaluate(b0fun[k],places[j]);
          end for;
          P:=set_bad_point(x,b,false,data);
          pointlist:=Append(pointlist,P);
        end if;
      end for;
    else
      for j:=1 to #places do
        if Degree(places[j]) eq 1 then
          x:=1/xvalues[i];
          b:=[];
          for k:=1 to d do
            b[k]:=Evaluate(binffun[k],places[j]);
          end for;
          P:=set_bad_point(x,b,true,data);
          pointlist:=Append(pointlist,P);
        end if;
      end for;
    end if;
    coho_profile_end(Sprintf("qpoints_fibre_%o",i),tm_fibre,true);
  end for; 

  tm_inf:=coho_profile_start("qpoints_infinite_places",true);
  // Work in the infinite maximal order directly. Generic InfinitePlaces
  // can initialize an unrelated finite maximal order on a cold field.
  Oinf:=MaximalOrderInfinite(FF);
  places:=[Place(I):I in Decomposition(Oinf,CoefficientRing(Oinf)!(1/Qx.1))];
  coho_profile_end("qpoints_infinite_places",tm_inf,true);
  tm_infeval:=coho_profile_start("qpoints_infinite_evaluation",true);
  for i:=1 to #places do
    if Degree(places[i]) eq 1 then
      x:=0;
      b:=[];
      for j:=1 to d do
        b[j]:=Evaluate(binffun[j],places[i]);
      end for;
      P:=set_bad_point(x,b,true,data);
      pointlist:=Append(pointlist,P);
    end if;
  end for; 

  coho_profile_end("qpoints_infinite_evaluation",tm_infeval,true);
  return pointlist;

end function;


my_roots_Zpt:=function(f)

  // Custom function to compute the roots of a polynomial
  // f over Z_p since the Magma intrinsic requires the leading
  // coefficient to be a unit (which is usually not the case 
  // for us).

  if f eq 0 then
    error "Polynomial has to be non-zero";
  end if;
  
  if not pos_prec(f) then
    error "Precision loss too large to get meaningful result";
  end if;

  Zps:=Parent(f);
  Zp:=BaseRing(Zps);
  Fp:=ResidueClassField(Zp);
  Fps:=PolynomialRing(Fp);
  p:=Characteristic(Fp);
  
  // Use the coefficients' own absolute precision, not the ring's cap.
  Nf:=Minimum([Precision(Zp)] cat [AbsolutePrecision(e):e in Eltseq(f)]);
  val:=Minimum([Valuation(e):e in Eltseq(f)]);
  Zp:=ChangePrecision(Zp,Nf-val);
  Zps:=PolynomialRing(Zp);
  
  f:=Zps![e/p^val :e in Eltseq(f)];

  i:=0;
  zero:=false;
  done:=false;
  while not done do
    if Coefficient(f,i) ne 0 then
      lcindex:=i;
      done:=true;
    end if;
    i:=i+1;
  end while;
  if lcindex gt 0 then
    coefs:=Coefficients(f);
    for j:=1 to lcindex do
      coefs:=Remove(coefs,1);
    end for;
    f:=Zps!coefs;
    zero:=true;
  end if;

  if not pos_prec(f) then
    error "Precision loss too large to get meaningful result";
  end if; 
  fmodp := Fps!f;
  if IsZero(fmodp) then 
    error "f*p^(-v(f)) reduces to zero. Precision loss too large?";
  end if; 
  modproots:=Roots(fmodp);
  Fproots:=[];
  for i:=1 to #modproots do
    Fproots[i]:=modproots[i][1];
  end for;
  Zproots:=[[*Zp!e,1*]:e in Fproots];
  i:=1;
  while i le #Zproots do
    z:=Zproots[i][1];
    Nz:=Zproots[i][2];
    v1:=Valuation(Evaluate(f,z));
    v2:=Valuation(Evaluate(Derivative(f),z)); 
    if not (v1 gt 2*v2 and Nz ge v2+1) and (v1 lt Nf-val) then
      Zproots:=Remove(Zproots,i);
      znew:=z+p^Nz*Zps.1;
      gNz := Evaluate(f,znew);
      if not pos_prec(gNz) then
        error "Precision loss too large to get meaningful result";
      end if;
      g:=Fps![e/p^(Nz): e in Coefficients(gNz)];
      if g ne 0 then
        Fproots:=Roots(g);
      else
        Fproots:=[[e,1]: e in Fp];
      end if;
      for j:=1 to #Fproots do
        Zproots:=Insert(Zproots,i,[*z+p^Nz*(Zp!Fproots[j][1]),Nz+1*]);
      end for;
    else
      i:=i+1;
    end if;
  end while;

  for i:=1 to #Zproots do
    z:=Zproots[i][1];
    Nz:=Zproots[i][2];
    v1:=Valuation(Evaluate(f,z));
    v2:=Valuation(Evaluate(Derivative(f),z));
    if (v1 lt Nf-val) then
      z:=HenselLift(f,z);
      Zproots[i][1]:=z;
      Zproots[i][2]:=Nf-val-v2;
    else
      Zproots[i][2]:=Nf-val-v2;
    end if;
  end for;

  if zero then
    Zproots:=Append(Zproots,[*Zp!0,Nf-val*]);
  end if;

  return Zproots;

end function;

function roots_Zpt(f)
  // Iterate my_roots_Zpt to catch a bug that causes it 
  // to miss roots in some examples.
  t := Parent(f).1;
  roots := my_roots_Zpt(f);
  all_roots := [];
  while not (Degree(f) lt 1 or IsEmpty(roots)) do
    for root in roots do
      if root[1] notin [pair[1] : pair in all_roots] then
        Append(~all_roots, root);
      end if;
      f := f div (t-root[1]);
    end for;
    if Degree(f) ge 1 then 
      roots := my_roots_Zpt(f);
    end if;
  end while;
  return all_roots;
end function;


basis_kernel:=function(A)

  // Compute a basis for the kernel of the matrix A over Qp

  val:=Minimum([0] cat [Valuation(x) : x in Eltseq(A)]); 
  Qp:=BaseRing(A);
  N:=Precision(Qp);
  p:=Prime(Qp);

  A:=p^(-val)*A; 
  N:=N-val;

  Zp:=pAdicRing(p,N);
  row:=NumberOfRows(A);
  col:=NumberOfColumns(A);
  matpN:=ZeroMatrix(Zp,row,col);
  for i:=1 to row do
    for j:=1 to col do
      matpN[i,j]:=Zp!A[i,j];
    end for;
  end for;
  S,P1,P2:=SmithForm(matpN);            
 
  b:=[];
  for i:=Rank(S)+1 to row do
    Append(~b,P1[i]);
  end for;
  if #b gt 0 then
    b:=RowSequence(HermiteForm(Matrix(b)));
  end if;
 
  b:=RowSequence(ChangeRing(Matrix(b),Qp));

  return b;
end function;


vanishing_differentials:=function(points,data:e:=1);

  // Compute the regular one forms of which the 
  // integrals vanish between all points in points.

  Q:=data`Q; p:=data`p;
  
  g:=genus(Q,p);

  IP1Pi:=[];
  NIP1Pi:=[];
  for i:=1 to #points-1 do
    Ci,Ni:=coleman_integrals_on_basis(points[1],points[i+1],data:e:=e);
    IP1Pi[i]:=Ci;
    NIP1Pi[i]:=Ni;
  end for;

  Nint:=Minimum(NIP1Pi);

  K:=pAdicField(p,Nint);
  M:=ZeroMatrix(K,g,#points-1);
  for i:=1 to g do
    for j:=1 to #points-1 do
      M[i,j]:=K!reduce_mod_pN_Q(Rationals()!IP1Pi[j][i],p,Nint);
    end for;
  end for;

  v:=basis_kernel(M);

  return v,IP1Pi,NIP1Pi;

end function;


zeros_on_disk:=function(P1,P2,v,data:prec:=0,e:=1,integral:=[**]);

  // Find all common zeros of the integrals of the v[i] (vectors 
  // of length g) from P1 to points in the residue disk of P2.

  Q:=data`Q; p:=data`p; N:=data`N; 

  g:=genus(Q,p);

  if integral eq [**] then
    IP1P2,NIP1P2:=coleman_integrals_on_basis(P1,P2,data:e:=e);
  else
    IP1P2:=integral[1];
    NIP1P2:=integral[2];
  end if;
  tinyP2toz,xt,bt,NP2toz:=tiny_integrals_on_basis_to_z(P2,data:prec:=prec);

  Nv:=Precision(Parent(v[1][1]));
  Zp:=pAdicRing(p,Nv);
  Zpt:=PolynomialRing(Zp);

  zerolist:=[];
  for i:=1 to #v do
    f:=Parent(tinyP2toz[1])!0;
    for j:=1 to g do
      f:=f+v[i][j]*(IP1P2[j]+tinyP2toz[j]);
    end for;
    h:=Zpt!0;
    for j:=0 to Degree(f) do
      h:=h+IntegerRing()!(p^j*(RationalField()!Coefficient(f,j)))*Zpt.1^j;
    end for; 
    zeros:=my_roots_Zpt(h);
    zerolist:=Append(zerolist,zeros);
  end for;

  zeroseq:=[];
  for i:=1 to #zerolist[1] do
    allzero:=true;
    for j:=2 to #zerolist do
      found:=false;
      for k:=1 to #zerolist[j] do
        if Valuation(zerolist[j][k][1]-zerolist[1][i][1]) ge Minimum(zerolist[j][k][2],zerolist[1][i][2]) then
          found:=true;
        end if;
      end for;
      if not found then
        allzero:=false;
      end if;
    end for;
    if allzero then
      zeroseq:=Append(zeroseq,zerolist[1][i][1]);
    end if; 
  end for;

  pointlist:=[];
  for i:=1 to #zeroseq do
    z:=zeroseq[i];
    x:=Evaluate(xt,p*z);         
    b:=Eltseq(Evaluate(bt,p*z)); 
    inf:=P2`inf; 
    P:=set_bad_point(x,b,P2`inf,data);
    pointlist:=Append(pointlist,P);
  end for;

  return pointlist;

end function;


effective_chabauty:=function(data:Qpoints:=[],bound:=0,e:=1,ann:=[], rank:=[]);

  // Carries out effective Chabauty for the curve given by data.
  // First does a point search up to height bound. Then uses the
  // points found to determine the vanishing differentials.
  // NOTE: this does not provably determine the full space of vanishing
  // differentials, for which knowing the rank of the Jacobian is needed.
  // Then goes over all residue disks mapping to points on the reduction
  // mod p and finds all common zeros of the vanishing differentials.

  if #Qpoints eq 0 then
    if bound eq 0 then
      error "have to specify either Qpoints or a bound for search";
    end if;
    Qpoints:=Q_points(data,bound);
  end if;
   
  for i:=1 to #Qpoints do
    _,index:=local_data(Qpoints[i],data);
    data:=update_minpolys(data,Qpoints[i]`inf,index);
    if is_bad(Qpoints[i],data) then
      if is_very_bad(Qpoints[i],data) then
        xt,bt,index:=local_coord(Qpoints[i],tadicprec(data,e),data);
        Qpoints[i]`xt:=xt;
        Qpoints[i]`bt:=bt;
        Qpoints[i]`index:=index;
      end if;
    else
      xt,bt,index:=local_coord(Qpoints[i],tadicprec(data,1),data);
      Qpoints[i]`xt:=xt;
      Qpoints[i]`bt:=bt;
      Qpoints[i]`index:=index;
    end if;
  end for;

  if rank eq 0 then
      v := Rows(ScalarMatrix(pAdicField(data`p, data`N), data`g, 1)); //instantiate the identity matrix
      IP1Pi:=[];
      NIP1Pi:=[]; //need to change this
  else
      v,IP1Pi,NIP1Pi:=vanishing_differentials(Qpoints,data:e:=e);
  end if;


  Qppoints,data:=Qp_points(data:points:=Qpoints);
  for i:=1 to #Qppoints do
      //print Qppoints[i];
    if is_bad(Qppoints[i],data) then
      xt,bt,index:=local_coord(Qppoints[i],tadicprec(data,e),data);
    else
      xt,bt,index:=local_coord(Qppoints[i],tadicprec(data,1),data);
    end if;
    Qppoints[i]`xt:=xt;
    Qppoints[i]`bt:=bt;
    Qppoints[i]`index:=index;
  end for;

  pointlist:=[];
  for i:=1 to #Qppoints do
    k:=0;
    for j:=1 to #Qpoints do
      if (Qppoints[i]`x eq Qpoints[j]`x) and (Qppoints[i]`b eq Qpoints[j]`b) and (Qppoints[i]`inf eq Qpoints[j]`inf) then
        k:=j;
      end if;
    end for;
    if k lt 2 then
      pts:=zeros_on_disk(Qpoints[1],Qppoints[i],v,data:e:=e);
    else
      pts:=zeros_on_disk(Qpoints[1],Qppoints[i],v,data:e:=e,integral:=[*IP1Pi[k-1],NIP1Pi[k-1]*]);
    end if;
    for j:=1 to #pts do
      pointlist:=Append(pointlist,pts[j]);
    end for;
  end for;

  return pointlist, v;

end function;


torsion_packet:=function(P,data:bound:=0,e:=1);

  // Compute the rational points in the torsion packet of P
  // by computing the common zeros of the integrals of all
  // regular 1-forms from P to an arbitrary point in a residue
  // disk maping to points on the reduction mod p.

  Q:=data`Q; p:=data`p; N:=data`N;
  Qp:=pAdicField(p,N);

  g:=genus(Q,p);
  v:=RowSequence(IdentityMatrix(Qp,g));

  _,index:=local_data(P,data);
  data:=update_minpolys(data,P`inf,index);
  if is_bad(P,data) then
    if is_very_bad(P,data) then
      xt,bt,index:=local_coord(P,tadicprec(data,e),data);
      P`xt:=xt;
      P`bt:=bt;
      P`index:=index;
    end if;
  else
    xt,bt,index:=local_coord(P,tadicprec(data,1),data);
    P`xt:=xt;
    P`bt:=bt;
    P`index:=index;
  end if;

  if bound ne 0 then
    Qpoints:=Q_points(data,bound); 
    Qppoints,data:=Qp_points(data:points:=Qpoints);
  else
    Qppoints,data:=Qp_points(data);
  end if;

  for i:=1 to #Qppoints do
    if is_bad(Qppoints[i],data) then
      if is_very_bad(Qppoints[i],data) then
        xt,bt,index:=local_coord(Qppoints[i],tadicprec(data,e),data);
        Qppoints[i]`xt:=xt;
        Qppoints[i]`bt:=bt;
        Qppoints[i]`index:=index;
      end if;
    else
      xt,bt,index:=local_coord(Qppoints[i],tadicprec(data,1),data);
      Qppoints[i]`xt:=xt;
      Qppoints[i]`bt:=bt;
      Qppoints[i]`index:=index;
    end if;
  end for;
  
  pointlist:=[];
  for i:=1 to #Qppoints do
    pts:=zeros_on_disk(P,Qppoints[i],v,data:e:=e);
    for j:=1 to #pts do
      pointlist:=Append(pointlist,pts[j]);
    end for;
  end for;

  return pointlist;

end function;


function separate(L)
  // L is a sequence of p-adic integers.
  // Return a sequence S of integers such that L[i] 
  // is not congruent to any L[j] modulo p^(S[i]).
  //assert #L eq #SequenceToSet(L); 
  p := Prime(Universe(L));
  // Use the elements' own absolute precision, not the parent's default, and
  // never report a separation beyond it.
  min_prec := Integers()!Min([AbsolutePrecision(l) : l in L]);
  ChangeUniverse(~L, pAdicField(p, min_prec));
  return [Min(min_prec, Max([Valuation(l - m) : m in L | m ne l])) : l in L];
end function;



procedure QC_isolate_roots(H, M, p, centre, depth, ~roots, ~unresolved)
  // Lemma 4.7 and Remark 4.8 of the corrected Section 4.
  // Certified root isolation: Lemma 4.7 applied recursively, with d the
  // number of zeros over C_p (with multiplicity) in the closed ball.
  // H: integer coefficients (H[1] = constant term) of a polynomial that agrees
  // modulo p^M with the true power series in t, where the original variable
  // is centre + p^depth*t and t runs over Z_p. Appends to roots the pairs
  // <root, absolute precision>, one for every Z_p-root, each unique in its
  // ball; appends to unresolved the balls <centre, depth> whose roots cannot
  // be separated at this precision (they may contain Z_p-roots).
  H := [c mod p^M : c in H];
  k := Min([c eq 0 select M else Min(M, Valuation(c, p)) : c in H]);
  if k ge M then Append(~unresolved, <centre, depth>); return; end if;
  M := M - k;
  H := [(c div p^k) mod p^M : c in H];
  // Number of zeros in the closed unit ball over C_p (Strassmann bound): the
  // last index of a unit coefficient. It is the same for every series
  // congruent to H modulo p^M, since M >= 1.
  w := Max([i - 1 : i in [1..#H] | H[i] mod p ne 0]);
  if w eq 0 then return; end if;
  if w eq 1 then
    // Exactly one zero in the ball; it is Galois-stable, so it lies in Z_p.
    // H'(t) is a unit on Z_p, so Newton converges, and the true zero agrees
    // with the zero of H modulo p^M.
    R := Integers(p^M); PR := PolynomialRing(R);
    P := PR!H; dP := Derivative(P);
    r := R!(-H[1] * InverseMod(H[2], p));
    for i in [1..M+1] do
      if Evaluate(P, r) eq 0 then break; end if;
      r := r - Evaluate(P, r)/Evaluate(dP, r);
    end for;
    assert Evaluate(P, r) eq 0;
    Append(~roots, <centre + p^depth*(Integers()!r), depth + M>);
    return;
  end if;
  // w >= 2: residue classes not in F_p carry no Z_p-roots. The number of
  // zeros in the residue class of a is the multiplicity of a as a root of
  // H mod p (Hensel/Weierstrass); a simple root mod p is therefore a single
  // Z_p-root, certified to depth+M digits (Remark 4.8). Recurse otherwise.
  Zt := PolynomialRing(Integers());
  Hz := Zt!H;
  for rt in Roots(PolynomialRing(GF(p))!H) do
    a := Integers()!rt[1];
    if rt[2] eq 1 then
      R := Integers(p^M); PR := PolynomialRing(R);
      P := PR!H; dP := Derivative(P); r := R!a;
      for i in [1..M+1] do
        if Evaluate(P, r) eq 0 then break; end if;
        r := r - Evaluate(P, r)/Evaluate(dP, r);
      end for;
      assert Evaluate(P, r) eq 0;
      Append(~roots, <centre + p^depth*(Integers()!r), depth + M>);
    else
      child := Coefficients(Evaluate(Hz, a + p*Zt.1));
      QC_isolate_roots(child, M, p, centre + p^depth*a, depth + 1, ~roots, ~unresolved);
    end if;
  end for;
end procedure;

function roots_with_prec(G, N)
  // return the integral roots of a p-adic polynomial f, and the precision
  // to which they are known.
  // As in Lemma 4.7, our G(t) is F(pt)
  // Unresolved root clusters are reported with the root_prec=0 sentinel.
  coeffsG := Coefficients(G);
  p := Prime(Universe(coeffsG));
  Qp := pAdicField(p,N); 
  Qptt := PowerSeriesRing(Qp);
  Zp := pAdicRing(p,N);
  Zpt := PolynomialRing(Zp);
  Qpt := PolynomialRing(Qp);
  precG := #coeffsG;
  // A zero truncation has no finite t-adic valuation. It carries no root
  // exclusion information and must reach the same unresolved-disk sentinel.
  if #coeffsG eq 0 then return [], 0, Qptt!0; end if;
  valG := Valuation(G);
  G_series := Qptt.1^valG*(Qptt![Qp!c : c in coeffsG]);
  // If every retained coefficient vanishes modulo p^N, this precision gives
  // no information about roots: the entire residue disk is still possible.
  // Return root_prec=0 as an explicit inconclusive-disk sentinel.  The QC
  // caller can then let another correspondence constrain this disk rather
  // than taking Max of an empty sequence or, worse, treating it as root-free.
  if &and[Valuation(c) ge N : c in coeffsG] then
    return [], 0, G_series;
  end if;
  min_val := Min([Valuation(c) : c in coeffsG]); // this is k in Lemma 4.7
  G_series := p^(-min_val)*G_series;
  // Certified isolation (replaces Lemma 4.7 with d = number of Q_p-roots,
  // which ignores zeros in extensions of Q_p, and the Hensel test, which
  // does not certify that all roots were found).
  v4_roots_isolate:=coho_profile_start("v4_roots_isolate",true);
  M := Min([N] cat [AbsolutePrecision(c) : c in coeffsG]) - min_val;
  // Different coefficients can have less precision than their parent.
  // Without even one normalized digit, no isolation can be certified.
  if M le 0 then
    coho_profile_end("v4_roots_isolate",v4_roots_isolate,true);
    return [], 0, G_series;
  end if;
  H := [0 : i in [1..valG]] cat
       [IntegerRing()!((Qp!c)*p^(-min_val) + O(Qp!p^M)) : c in coeffsG];
  certified := []; unresolved := [];
  QC_isolate_roots(H, M, p, 0, 0, ~certified, ~unresolved);
  coho_profile_end("v4_roots_isolate",v4_roots_isolate,true);
  if #unresolved gt 0 then
    // A cluster (e.g. a multiple root, or roots closer than the available
    // precision) may hide Z_p-roots: use the inconclusive-disk sentinel.
    return [], 0, G_series;
  end if;
  if #certified eq 0 then  // no root, so no precision loss.
    return [], N, G_series;
  end if;
  // Each root carries its certified absolute precision (used by separate).
  roots := [[* ChangePrecision(Zp!r[1], r[2]), r[2] *] : r in certified];
  root_prec := Min([r[2] : r in certified]);
  return roots, root_prec, G_series;
end function;

    
