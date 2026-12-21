// QCMod precision bound with exact floor logarithms from the precision audit.
max_prec:=function(Q,p,N,g,W0,Winf,e0,einf : transition_matrix:=0);

  // Compute the p-adic precision required for provable correctness

  timer:=V7PhaseBegin("precision_accounting","max_prec");
  d:=Degree(Q);
  W:=transition_matrix cmpeq 0 select Winf*W0^(-1) else transition_matrix;
  
  Nmax:=N+flog(p,-p*(ord_0_mat(W)+1)*einf);
  while (Nmax-flog(p,p*(Nmax-1)*e0)-flog(p,-(ord_inf_mat(W^(-1))+1)*einf) lt N) do 
    Nmax:=Nmax+1;
  end while;

  Nmax:=Maximum(Nmax,2); 

  V7PhaseEnd(timer);
  return Nmax; // precision to be used in the computations
end function;
