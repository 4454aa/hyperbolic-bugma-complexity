import Lake
open Lake DSL

package «hyperbolic-bugma-complexity» where
  srcDir := "src"
  moreLeanArgs := #["-s", "65536"]

def proofNames : Array String := run_io do
  let files ← (System.FilePath.mk "src").readDir
  return (files.filter (fun f => f.path.extension == some "lean")).map
    (fun f => f.path.fileStem.getD f.fileName)

@[default_target]
lean_lib BugmaProofs where
  globs := proofNames.map (fun s => .one (Lean.Name.mkSimple s))
