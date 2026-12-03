#!/usr/bin/env bash
set -eu
lake exe cache get
lake build
lake env lean AmplificationLaw.lean
lake env lean AsaiTensor.lean
lake env lean ConiveauDissolution.lean
lake env lean DivisorialDissolution.lean
lake env lean HodgeLadder.lean
lake env lean PositivityTransfer.lean
lake env lean SpectralRoot.lean
lake env lean WeilBarrier.lean
lake env lean WeilCriterion.lean
echo 'all files checked'
