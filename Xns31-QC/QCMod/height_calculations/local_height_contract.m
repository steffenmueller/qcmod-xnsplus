// Fail closed when local heights or reserved point sets are inconsistent.
// These checks add no height equations and perform no coefficient fitting.
procedure QC_check_two_point_away_policy(callback,training)
    // This package implements the two-non-base-point policy. Require an
    // explicit pair whenever away heights are enabled, so omission cannot fall
    // through to the legacy all-points fit.
    if not (callback cmpeq 0) and #training ne 2 then
        error "Nonzero away-height runs require exactly two explicit non-base fitting points";
    end if;
end procedure;

procedure QC_check_height_point_contract(training,heldout,base,observed)
    if #Seqset(training) ne #training or #Seqset(heldout) ne #heldout then
        error "Training and reserved point lists must each contain distinct points";
    end if;
    if base in training or base in heldout then
        error "The base point normalizes the height and is not a fitting or reserved observation";
    end if;
    if exists{P:P in training|P in heldout} then
        error "A point cannot be both a fitting point and a reserved point";
    end if;
    if exists{P:P in training cat heldout|P notin observed} then
        error "Every specified fitting and reserved point must occur in the processed good affine points";
    end if;
end procedure;

procedure QC_check_away_height_contract(callback,targets,base,index,p)
    if callback cmpeq 0 then return; end if;
    if #targets eq 0 then
        error "A nonzero away-height callback requires explicit root target sets";
    end if;
    at_base:=callback(index,base);
    if Type(at_base) ne FldPadElt or Prime(Parent(at_base)) ne p then
        error "The away-height callback must return a p-adic field element at the Chabauty prime";
    end if;
    if at_base ne 0 then
        error "The away-height callback must be normalized to zero at the base point";
    end if;
end procedure;
