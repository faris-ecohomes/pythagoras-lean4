import Lake
open Lake DSL

package pythagoras where
  version := v!"0.1.0"

@[default_target]
lean_lib Pythagoras

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"
