// Opt-in adaptive height fitting.  All point observations of the next fresh
// correspondence are withheld after a certified fit is frozen.  Replaying
// committed local results reconstructs this state without trusting a saved
// decision or refitting after seeing the held-out values.
QCAdaptiveHeightRF:=recformat<dimension,p,min_precision,expected_points,limit,
  phase,last_correspondence,observed_rows,training_correspondences,
  training_rows,holdout_correspondence,fit,minimum_check_precision,
  independent_holdout>;

function QCAdaptiveHeightNew(dimension,p,min_precision,points,limit)
  assert dimension gt 0 and IsPrime(p) and min_precision ge 1 and limit ge 2;
  assert #points gt 0 and #Seqset(points) eq #points;
  return rec<QCAdaptiveHeightRF|dimension:=dimension,p:=p,
    min_precision:=min_precision,expected_points:=points,limit:=limit,
    phase:="fitting",last_correspondence:=0,observed_rows:=0,
    training_correspondences:=0,training_rows:=0,holdout_correspondence:=0,
    fit:=0,minimum_check_precision:=0,independent_holdout:=false>;
end function;

// Rank does not suffice: a fit also needs certified precision and consistent
// unused observations. Insufficient precision may improve with more training
// rows; a visible contradiction must never be fitted away by adding rows.
function QCAdaptiveHeightCheck(rows,fit,min_precision)
  if fit`rank ne fit`dimension then return false,0,"rank";end if;
  // Large positive valuations in every observation can conceal uncertain
  // pairing coefficients. Require the coefficients themselves to retain the
  // requested absolute precision, as well as every tested height residual.
  minimum:=QCHP_minprec(Eltseq(fit`coefficients));
  for row in rows do
    prediction,residual,n,status,freeval:=QC_height_pairing_evaluate(
      row[7],row[5],row[6],fit);
    if status eq "INCONSISTENT" then
      error Sprintf("ADAPTIVE_HEIGHT_INCONSISTENT: correspondence %o point %o",
        row[1],row[2]);
    end if;
    if status notin {"AGREES_AT_WORKING_PRECISION","INSUFFICIENT_PRECISION"} then
      error "ADAPTIVE_HEIGHT_CERTIFICATE: full-rank prediction is not determined";
    end if;
    minimum:=Minimum(minimum,n);
  end for;
  assert not (minimum cmpeq Infinity());
  return minimum ge min_precision,Integers()!minimum,"precision";
end function;

procedure QCAdaptiveHeightObserve(~state,rows,correspondence,
    independent_mod_p_of_earlier : printlevel:=0)
  if state`phase eq "passed" then
    error "ADAPTIVE_HEIGHT_POLICY: no observations may be added after the holdout";
  end if;
  if correspondence ne state`last_correspondence+1 or correspondence gt state`limit then
    error "ADAPTIVE_HEIGHT_POLICY: correspondence order or cap mismatch";
  end if;
  count:=#state`expected_points;
  if #rows ne state`observed_rows+count then
    error "ADAPTIVE_HEIGHT_POINTS: incomplete correspondence observations";
  end if;
  fresh:=rows[state`observed_rows+1..#rows];
  if not &and[row[1] eq correspondence and #Eltseq(row[7]) eq state`dimension:
      row in fresh] or #Seqset([row[2]:row in fresh]) ne count or
      Seqset([row[2]:row in fresh]) ne Seqset(state`expected_points) then
    error "ADAPTIVE_HEIGHT_POINTS: wrong, duplicate, or missing point observations";
  end if;
  if state`phase eq "fitting" then
    trial:=QC_height_pairing_fit(rows,state`dimension,state`p);
    state`fit:=trial;
    acceptable,check_precision,reason:=QCAdaptiveHeightCheck(
      rows,trial,state`min_precision);
    state`minimum_check_precision:=check_precision;
    if printlevel gt 0 then
      printf "ADAPTIVE_HEIGHT phase=fitting correspondence=%o rank=%o dimension=%o observations=%o minimum_precision=%o ready=%o reason=%o\n",
        correspondence,trial`rank,state`dimension,#rows,check_precision,acceptable,reason;
    end if;
    if acceptable then
      if correspondence ge state`limit then
        error "ADAPTIVE_HEIGHT_NO_HOLDOUT: full-rank fit leaves no fresh correspondence";
      end if;
      state`phase:="frozen";state`training_correspondences:=correspondence;
      state`training_rows:=#rows;
      if printlevel gt 0 then
        printf "ADAPTIVE_HEIGHT phase=frozen correspondence=%o rank=%o dimension=%o training_correspondences=%o next_holdout=%o minimum_precision=%o\n",
          correspondence,trial`rank,state`dimension,correspondence,
          correspondence+1,check_precision;
      end if;
    end if;
  else
    assert state`phase eq "frozen";
    assert correspondence eq state`training_correspondences+1;
    if not independent_mod_p_of_earlier then
      error "ADAPTIVE_HEIGHT_DEPENDENT_HOLDOUT: next correspondence is not certified outside the training correspondence span modulo p";
    end if;
    // Do not call the fitting routine here.  Every new observation is tested
    // with precisely the previously frozen coefficients and pivot selection.
    frozen:=state`fit;
    frozen`reserved:=[state`training_rows+1..#rows];
    acceptable,check_precision,reason:=QCAdaptiveHeightCheck(
      rows,frozen,state`min_precision);
    if not acceptable then
      error Sprintf("ADAPTIVE_HEIGHT_HOLDOUT_PRECISION: %o checked digits; need %o",
        check_precision,state`min_precision);
    end if;
    assert &and[i le state`training_rows:i in frozen`selected];
    state`fit:=frozen;state`phase:="passed";
    state`holdout_correspondence:=correspondence;
    state`independent_holdout:=true;state`minimum_check_precision:=check_precision;
    if printlevel gt 0 then
      printf "ADAPTIVE_HEIGHT phase=holdout_passed correspondence=%o rank=%o dimension=%o training_correspondences=%o holdout_correspondence=%o heldout_observations=%o minimum_precision=%o refitted=false independent_correspondence=true independent_mod_p=true\n",
        correspondence,frozen`rank,state`dimension,state`training_correspondences,
        correspondence,count,check_precision;
    end if;
  end if;
  state`last_correspondence:=correspondence;state`observed_rows:=#rows;
end procedure;

function QCAdaptiveHeightFinish(state)
  if state`phase ne "passed" then
    error Sprintf("ADAPTIVE_HEIGHT_INCOMPLETE: phase %o after %o correspondences; a full-rank fit and a fresh whole-correspondence holdout are required",
      state`phase,state`last_correspondence);
  end if;
  assert state`fit`rank eq state`dimension and state`independent_holdout;
  assert state`minimum_check_precision ge state`min_precision;
  assert state`holdout_correspondence eq state`training_correspondences+1;
  assert #state`fit`reserved eq #state`expected_points;
  return state`fit,state`holdout_correspondence;
end function;
