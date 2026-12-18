import Lake
open Lake DSL

package «MurrayFrobenius» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «MurrayFrobenius» where
  roots := #[`MurrayFrobenius]
