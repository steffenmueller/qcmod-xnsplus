// Nested CPU/wall events. The report attributes each interval to the top
// stack frame only, so the seven totals partition elapsed work. EF_PROFILE
// and QC timings remain inclusive diagnostics and must not be added to them.
function V7PhaseBegin(part,label)
  assert part in {"curve_geometry","precision_accounting","frobenius_structures",
    "hodge_structures","height_calculations","disk_computations","proof_assembly"};
  token:=<part,label>;
  printf "V7_PHASE begin part=%o label=%o cpu=%o wall=%o\n",part,label,Cputime(),Realtime();
  return token;
end function;
procedure V7PhaseEnd(token)
  printf "V7_PHASE end part=%o label=%o cpu=%o wall=%o\n",token[1],token[2],Cputime(),Realtime();
end procedure;
procedure V7PhaseSwitch(~token,part,label)
  V7PhaseEnd(token);token:=V7PhaseBegin(part,label);
end procedure;
