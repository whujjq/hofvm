import HOFVM
import Lean.Util.FoldConsts

open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"

#eval show Lean.CoreM Unit from do
  let env ← getEnv
  let modules := env.header.moduleNames
  for h : idx in [0:modules.size] do
    let modName := modules[idx]
    if modName.toString.startsWith "HOFVM.PFRTTri" then
      match env.header.moduleData[idx]? with
      | none => pure ()
      | some data =>
        for (n, ci) in data.constNames.zip data.constants do
          IO.println s!"D\t{modName}\t{n}\t{kindOf ci}"
          for dep in ci.getUsedConstantsAsSet.toList do
            if dep.toString.startsWith "HOFVM.PFRTTri" then
              IO.println s!"E\t{n}\t{dep}"
