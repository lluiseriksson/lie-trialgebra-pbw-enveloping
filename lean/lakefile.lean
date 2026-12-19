import Lake
open Lake DSL

package «triLiePBW» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «TriLiePBW» where
