// Labels of complete joint targets compatible with one isolated solution.
// Marginal root lists alone lose the correlation between correspondences.
function QC_joint_root_target_labels(point,disk,count,joint,zero_points)
 labels:=[];
 for target_index in [1..#joint] do
  ok:=true;
  for c in [1..count] do
   candidates:=[* *];
   for item in zero_points[c,disk] do
    if item[1] eq joint[target_index,c] then candidates cat:=item[2];end if;
   end for;
   if not exists{rt:rt in candidates|are_congruent(point,rt[3])} then
    ok:=false;break;
   end if;
  end for;
  if ok then Append(~labels,target_index);end if;
 end for;
 return labels;
end function;

// Recover target VALUE indices from each independently searched root list.
// Equal values were deduplicated before searching; no CM point label enters.
function QC_marginal_root_target_indices(point,disk,count,zero_points)
 return [[i:i in [1..#zero_points[c,disk]]|
   exists{rt:rt in zero_points[c,disk,i,2]|are_congruent(point,rt[3])}]:c in [1..count]];
end function;

// Magma prints nested sequences on several lines, even with SetColumns(0).
// Keep this TSV field on one line, as a JSON array of integer arrays.
function QC_target_indices_text(indices)
 text:="[";
 for c in [1..#indices] do
  if c gt 1 then text cat:=",";end if;
  text cat:="[";
  for j in [1..#indices[c]] do
   if j gt 1 then text cat:=",";end if;
   text cat:=IntegerToString(indices[c,j]);
  end for;
  text cat:="]";
 end for;
 return text cat "]";
end function;

// Called only after the target searches and their common-root intersection.
procedure QC_check_recovered_controls(controls,solutions,count,zero_points,precision,prefix)
  if #controls gt 0 then
    control_file:=Open(prefix cat "_control_recovery.tsv","w");
    fprintf control_file,"control_index\tpoint\tdisk_index\troot_index\tprecision\tstatus\trecovered_target_indices\n";
    delete control_file;
    for i in [1..#controls] do
      P:=controls[i];
      matches:=[];
      for d in [1..#solutions],j in [1..#solutions[d]] do
        if are_congruent(solutions[d,j,1],P) then Append(~matches,<d,j>);end if;
      end for;
      status:=#matches eq 0 select "MISSING" else "AMBIGUOUS";
      disk:=0;j:=0;recovered_targets:=[];
      if #matches eq 1 then
        disk:=matches[1,1];j:=matches[1,2];
        recovered_targets:=QC_marginal_root_target_indices(solutions[disk,j,1],disk,
          count,zero_points);
        status:=not solutions[disk,j,2] and
          &and[#values eq 1:values in recovered_targets] select "RECOVERED" else "UNCERTIFIED";
      end if;
      control_file:=Open(prefix cat "_control_recovery.tsv","a");
      fprintf control_file,"%o\t%o\t%o\t%o\t%o\t%o\t%o\n",i,P,disk,j,precision,status,QC_target_indices_text(recovered_targets);
      delete control_file;
      printf "QC_CONTROL_ROOT_CHECK control=%o status=%o precision=%o point=%o\n",
        i,status,precision,P;
      if status ne "RECOVERED" then
        error "QC_CONTROL_ROOT_RECOVERY_FAILED";
      end if;
    end for;
  end if;

end procedure;
