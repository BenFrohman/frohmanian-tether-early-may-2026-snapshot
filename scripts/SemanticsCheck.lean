/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Lean
import Semantics
import NS_Millennium_Proof
import NS_Millennium_Proof.Definitions.FrohmanianTether
import NS_Millennium_Proof.Skeleton.PaperOverview
import NS_Millennium_Proof.Skeleton.UniquenessOverview
import NS_Millennium_Proof.Widgets.TetheredNullifier

/-!
# scripts.SemanticsCheck

Checks the semantics lock and the axioms of every built module.
-/

open Lean Elab Command

#check Semantics.intended_correspondence
#print Semantics.paper_claim
#print Semantics.formal_claim
#print axioms Semantics.intended_correspondence
#print axioms Semantics.formal_claim_proved
#print axioms Semantics.paper_claim_proved
#print axioms Semantics.step5_assumes_multiple
#print axioms Semantics.comparison_from_arbitrary_bounded_field

run_cmd do
  let env ← getEnv
  let nm := fun (s : String) => s.splitOn "." |>.foldl (fun n part => Name.mkStr n part) Name.anonymous
  let some paper := env.find? (nm "Semantics.paper_claim") | throwError "missing paper_claim"
  let some pval := paper.value? | throwError "missing paper_claim value"
  let some formal := env.find? (nm "Semantics.formal_claim") | throwError "missing formal_claim"
  let some fval := formal.value? | throwError "missing formal_claim value"
  let some corr := env.find? (nm "Semantics.intended_correspondence") | throwError "missing intended_correspondence"
  let mut todo := pval.getUsedConstants.toList
  let mut seen : NameSet := NameSet.empty
  let forbidden := ["Semantics.formal_claim", "Semantics.intended_correspondence",
    "GlobalRegularity.frohmanian_symplectic_tether_conditional_theorem",
    "GlobalRegularity.frohmanian_tether_conditional_theorem"].map nm
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then
      continue
    seen := seen.insert n
    if forbidden.contains n then
      throwError m!"paper_claim refers to the formal claim or main theorem: {n}"
    if (Name.mkSimple "Semantics").isPrefixOf n then
      if let some ci := env.find? n then
        if let some v := ci.value? then
          todo := v.getUsedConstants.toList ++ todo
  if pval == fval then
    throwError "paper_claim is identical to formal_claim"
  match corr with
  | .thmInfo ti =>
    unless ti.type.isAppOfArity (nm "Iff") 2 &&
        ti.type.getAppArgs[0]! == mkConst (nm "Semantics.formal_claim") &&
        ti.type.getAppArgs[1]! == mkConst (nm "Semantics.paper_claim") do
      throwError "intended_correspondence does not state formal_claim ↔ paper_claim"
  | _ => throwError "intended_correspondence is not a theorem"
  logInfo "Semantics dependency check passed"

run_cmd do
  let env ← getEnv
  let modules : List String := ["Modules.GlobalRegularity", "Semantics", "NS_Millennium_Proof", "NS_Millennium_Proof.Definitions.FrohmanianTether", "NS_Millennium_Proof.Modules.ArnoldGeometric", "NS_Millennium_Proof.Modules.Assumptions", "NS_Millennium_Proof.Modules.ForMathlib.Projection", "NS_Millennium_Proof.Modules.GlobalRegularity", "NS_Millennium_Proof.Modules.IndependentMajorant", "NS_Millennium_Proof.Modules.NS_Equations", "NS_Millennium_Proof.Modules.SymplecticTether", "NS_Millennium_Proof.Modules.TetheredLyapunov", "NS_Millennium_Proof.Modules.Uniqueness", "NS_Millennium_Proof.Skeleton.PaperOverview", "NS_Millennium_Proof.Skeleton.UniquenessOverview", "NS_Millennium_Proof.Widgets.TetheredNullifier"]
  let toName := fun (s : String) => s.splitOn "." |>.foldl (fun n part => Name.mkStr n part) Name.anonymous
  let allowed := ["propext", "Classical.choice", "Quot.sound"].map toName
  let mut count := 0
  for m in modules do
    let some idx := env.getModuleIdx? (toName m) | throwError m!"missing module {m}"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      if let some (.thmInfo _) := env.find? c then
        let axs ← Lean.collectAxioms c
        count := count + 1
        for a in axs do
          unless allowed.contains a do
            throwError m!"nonstandard axiom {a} in {c}"
  logInfo m!"Project axiom audit passed: {count} theorems across {modules.length} modules"
