set -eu
for module in Rado.Basic Rado.Measure.Area Rado.Geometry Rado.Normalize Rado.Deficit Rado.Penalty Rado.EnlargedUnion Rado.FinalInequality Rado.FourDirections Rado.Selection Rado.Main; do
  echo "leanchecker --verbose $module"
  leanchecker --verbose "$module"
  echo "$module OK"
done
