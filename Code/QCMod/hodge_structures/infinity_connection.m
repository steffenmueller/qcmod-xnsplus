// Exact unramified infinity connection, shared by cup products and Hodge data.
// All series are obtained from U'=A U, U(0)=I over Q, with t=1/x.
// Only the initial values live in residue fields. No global normalization,
// constant-field extension or generic Completion is needed on this path.
// Unsupported ramified/irregular fibers use the original implementation.
efr_infinity_format:=recformat<Q,g,r,W0,Winf,W,Ginf,weights,transition,inverse_transition_pole,A,Gram,
    fields,constants,degrees,Ucoeff,precision>;

function efr_at_infinity(f)
    if IsZero(f) then return Rationals()!0; end if;
    u:=Numerator(f);v:=Denominator(f);assert Degree(u) le Degree(v);
    return Degree(u) lt Degree(v) select Rationals()!0 else LeadingCoefficient(u)/LeadingCoefficient(v);
end function;
function efr_order_zero(f)
    return IsZero(f) select 1000000 else Valuation(Numerator(f))-Valuation(Denominator(f));
end function;
function efr_infinity_context(S : profile:=false)
    timer:=coho_profile_start("infinity_connection_context",profile);
    try
    Q:=S`Q;n:=Degree(Q);
    KT<tt>:=RationalFunctionField(Rationals());
    // b_infinity=W*b_finite, so b_finite=W^(-1)*b_infinity. There is
    // no diagonal/monomial assumption: use this full rational transition.
    assert S`W*S`W0 eq S`Winf;
    transition:=Matrix(KT,n,n,[Evaluate(c,1/tt):c in Eltseq((S`W)^(-1))]);
    inverse_pole:=Maximum([0] cat [-efr_order_zero(Evaluate(c,1/tt)):c in Eltseq(S`W)]);
    // Retain the field name for local consumers; these are now conservative
    // pole bounds for each finite basis function, not diagonal exponents.
    weights:=[Maximum([0] cat [-efr_order_zero(transition[i,j]):j in [1..n]]):i in [1..n]];
    A:=Matrix(KT,n,n,[-tt^-2*Evaluate(c,1/tt):c in Eltseq(S`Ginf)]);
    if not (&and[IsZero(c) or Evaluate(Denominator(c),0) ne 0:c in Eltseq(A)]) then error "irregular infinity connection";end if;
    F:=function_field(Q);KF:=BaseField(F);Oinf:=MaximalOrderInfinite(F);
    places:=[Place(I):I in Decomposition(Oinf,CoefficientRing(Oinf)!(1/KF.1))];
    if not (&+[Degree(P):P in places] eq n and &and[RamificationIndex(P) eq 1:P in places]) then error "ramified infinity fiber";end if;
    E:=Matrix(KF,[Eltseq(F!b):b in Basis(Oinf)]);
    T:=Matrix(KF,S`Winf)*E^-1;
    T0:=Matrix(Rationals(),n,n,[efr_at_infinity(c):c in Eltseq(T)]);
    assert Rank(T0) eq n;
    fields:=[* *];constants:=[* *];Gram:=ZeroMatrix(Rationals(),n,n);
    for P in places do
        kP,rho:=ResidueClassField(P);
        c0:=ChangeRing(T0,kP)*Matrix(kP,n,1,[rho(Oinf!b):b in Basis(Oinf)]);
        Append(~fields,kP);Append(~constants,c0);
        Gram+:=Matrix(Rationals(),[[cup_product_Q_trace(c0[i,1]*c0[j,1]):j in [1..n]]:i in [1..n]]);
    end for;
    assert Gram eq Transpose(Gram) and Rank(Gram) eq n;
    C:=rec<efr_infinity_format|Q:=Q,g:=S`g,r:=S`r,W0:=S`W0,Winf:=S`Winf,
        W:=S`W,Ginf:=S`Ginf,weights:=weights,transition:=transition,
        inverse_transition_pole:=inverse_pole,A:=A,Gram:=Gram,
        fields:=fields,constants:=constants,degrees:=[Degree(P):P in places],
        Ucoeff:=[IdentityMatrix(Rationals(),n)],precision:=1>;
    catch profile_error
      if profile then
        printf "EF_PROFILE stage=infinity_connection_context event=end cpu=%o wall=%o outcome=error_rethrow\n",
          Cputime()-timer[1],Realtime()-timer[2];
      end if;
      error profile_error`Object;
    end try;
    coho_profile_end("infinity_connection_context",timer,profile);
    return C;
end function;
function efr_infinity_extend(C,prec : profile:=false)
    timer:=coho_profile_start("infinity_fundamental_solution",profile);
    n:=Degree(C`Q);prec:=Maximum(prec,C`precision);
    L<t>:=LaurentSeriesRing(Rationals(),prec+2);
    AL:=Matrix(L,n,n,[Evaluate(c,t):c in Eltseq(C`A)]);
    Ac:=[Matrix(Rationals(),n,n,[Coefficient(c,k):c in Eltseq(AL)]):k in [0..prec-2]];
    Uc:=C`Ucoeff;
    for m in [#Uc-1..prec-2] do
        next:=ZeroMatrix(Rationals(),n,n);
        for j in [0..m] do next+:=Ac[j+1]*Uc[m-j+1];end for;
        Append(~Uc,next/(m+1));
    end for;
    C`Ucoeff:=Uc;C`precision:=prec;
    U:=Matrix(L,[[(&+[Uc[m+1][i,j]*t^m:m in [0..prec-1]])+O(t^prec):j in [1..n]]:i in [1..n]]);
    defect:=Matrix(L,n,n,[Derivative(c):c in Eltseq(U)])-AL*U;
    assert &and[Valuation(c) ge prec-1:c in Eltseq(defect)];
    coho_profile_end("infinity_fundamental_solution",timer,profile);
    return C;
end function;
function efr_infinity_form_rows(C,basis)
    KT:=BaseRing(C`A);tt:=KT.1;n:=Degree(C`Q);
    H:=Matrix(KT,[[Evaluate(basis[i][j],1/tt):j in [1..n]]:i in [1..#basis]]);
    return (-LeadingCoefficient(C`r)*tt^-2/Evaluate(C`r,1/tt))*H*C`transition;
end function;
function efr_infinity_series(C,D,prec)
    n:=Degree(C`Q);
    pole:=Maximum(0,-Minimum([efr_order_zero(c):c in Eltseq(D)]));
    L<t>:=LaurentSeriesRing(Rationals(),prec+2*pole+4);
    Uc:=C`Ucoeff;assert #Uc ge prec;
    U:=Matrix(L,[[(&+[Uc[m+1][i,j]*t^m:m in [0..prec-1]])+O(t^prec):j in [1..n]]:i in [1..n]]);
    return Matrix(L,Nrows(D),n,[Evaluate(c,t):c in Eltseq(D)])*U,U;
end function;
function efr_rational_trace_cup(C,H : profile:=false)
    timer:=coho_profile_start("cup_rational_trace",profile);
    g:=C`g;n:=Degree(C`Q);assert #H eq 2*g;
    D:=efr_infinity_form_rows(C,H);
    pole:=Maximum(0,-Minimum([efr_order_zero(c):c in Eltseq(D)]));
    prec:=2*pole+2;C:=efr_infinity_extend(C,prec:profile:=profile);
    M,U:=efr_infinity_series(C,D,prec);
    assert &and[AbsolutePrecision(c) ge prec-pole:c in Eltseq(M)];
    assert &and[Coefficient(c,-1) eq 0:c in Eltseq(M)];
    assert &and[Valuation(c) ge 0:c in Eltseq(Submatrix(M,1,1,g,n))];
    assert &and[AbsolutePrecision(c) gt pole-2:c in Eltseq(M)];
    Mr:=[Matrix(Rationals(),2*g,n,[Coefficient(c,r):c in Eltseq(M)]):r in [-pole..pole-2]];
    Cup:=ZeroMatrix(Rationals(),2*g,2*g);
    for r in [-pole..pole-2] do
        if r ne -1 then Cup+:=Mr[r+pole+1]*C`Gram*Transpose(Mr[-2-r+pole+1])/(-1-r);end if;
    end for;
    assert Cup+Transpose(Cup) eq 0 and Rank(Cup) eq 2*g;
    assert Submatrix(Cup,1,1,g,g) eq 0;
    coho_profile_end("cup_rational_trace",timer,profile);
    return Cup,C;
end function;
