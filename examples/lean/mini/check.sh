#!/bin/sh
# Runs the example's interaction trees against the SL interpreter.
#
# Each relation `Check_<case>` of MiniCheck.spectec is run by the SL
# interpreter, and MiniRun.lean runs the same input through the generated
# trees: a `#guard` there fails the Lean build when the results differ.
# Run from the repository root, after `make build`.
set -u
dir=examples/lean/mini
spec=scripts/leanprep-mini.spectec
failed=0
for name in $(sed -n 's/^relation Check_\([a-z_]*\):.*/\1/p' "$dir/MiniCheck.spectec"); do
  if ./bin/p4spectec run --rel "Test#Check_$name" -p "$dir/MiniCheck.p4" \
      "$spec" "$dir/MiniCheck.spectec" 2>/dev/null | grep -q '^passed$'; then
    result=passed
  else
    result=failed
  fi
  # `max_nat` of no number is an error in the interpreter and 0 in Lean
  case "$name" in
    width_empty) expected=failed ;;
    *) expected=passed ;;
  esac
  echo "interpreter: $name $result (expected $expected)"
  [ "$result" = "$expected" ] || failed=1
done
(cd "$dir" && lake build && lake env lean MiniExamples.lean && lake env lean MiniRun.lean) || failed=1
[ "$failed" = 0 ] && echo "all cases agree"
exit "$failed"
