#!/bin/sh
set -eu
cd "$(dirname "$0")"
./lean-local.sh --version
for f in Block Hyperbola Growth Tail Poles PoleSign PoleRoot PoleTail Mixed MixedScales MixedTail SparseMod SparseCount LayerOverlap LayerSkip SparseError SparseIff CounterStep Counter DiffCM DiffTail DiffBasis DiffRate DiffGreedy DiffScale DiffLayers DiffWindow DiffIff Pade PadeSize PadeTail StrictStep StrictOrbit QuadFactor QuadProduct QuadGap QuadUpper QuadSwitch QuadRate QuadSign NewNode NewCost NewOpt NewAccel BandEuler BandRate BandGap BandLift BandJump BinCount BinTaylor BinProject BinOriginal StairWeight StairPath StairBuild StairIff Orbit OrbitTail OrbitIff OrbitPerm OrbitStop OrbitRat OrbitLift OrbitDefect TelNewton TelMass TelPositive TelPhase TelError TelGate TelIff TelRencontres PartDrop PartInject PartLayer PartInsert PartRate PartBound PartSign PartDiagonal PartRect PartGrowth PartLimit PartPeak PartWave PartIff PartFrob PartShapes PartGauss NormDiff NormForm NormWr NormJet NormLower NormSize NormBox NormFinite NormBound NormPower NormQuarter NormAsym FrontMinor FrontRank FrontPoly FrontTriple FrontWindow FrontCorner FrontWidth FrontStable FrontOriginal TransPair TransCost TransGap TransDen TransPrimes TransSieve TransShift TransSharp TransUnit TransUniform TransMove PhaseTape PhaseNet PhaseLower PhaseColumn PhaseDecode PhaseOriginal MirrorBase MirrorGap MirrorSign MirrorDigits MirrorImage MirrorJump MirrorMesh MirrorOriginal RoundColumn RoundBand RoundSharp RoundTail RoundCong RoundSize RoundIff FrameRoot FrameScale FrameTail FrameY FrameShift FrameV FrameMatrix FrameStep FrameUnit FrameEval FrameMinor FrameShear FrameApply FrameLower FrameSize FrameOriginal CoupledMinor CoupledClear CoupledFlow CoupledJet CoupledProp CoupledTower CoupledRank CoupledCoeff CoupledLayer CoupledLocal CoupledHit CoupledSpot CoupledRead CoupledPrime CoupledBound CoupledDark CoupledPower CoupledSpan CoupledEval FiberBlock FiberRoot FiberGap FiberScale FiberMiss FiberLimit FiberPower GroupNorm GroupGrid GroupFit GroupMax GroupRows GroupBound GroupHahn GroupCut GroupSep GroupNodes GroupAverage GroupCount GroupSelect GroupMark GroupExact GroupProduct GroupVal GroupInitial RippleStep RippleTrack RippleGrid RippleDither RipplePerm RippleClose RippleLaw RippleEnd SlideSystem SlideUndo SlideRank SlideMulti SlideEGF SlideBuild SlideBox SlidePick SlideSize SlideFlow SlideColumn SlideSum SlideValue SlideRead SlideAir SlideAim SlideExtract SlideJoin SlideBound SlideHeight SlideOriginal SieveCell SieveNorm SievePlane SieveParity SieveStretch SieveWall SieveMatch SieveComb SieveBound SieveLayers SieveGap SieveOriginal SieveIff VertNorm VertForm VertLift VertBounds VertInt VertFactor VertTop VertGap VertBins VertRoot VertOriginal VertEdge LaneInv LaneCat LaneLimit LaneScale LaneProfile LaneZoom LaneBox LaneDet LaneSignal LaneMass LaneUpper LaneTotal LaneEval LanePaid LaneProject LaneSep LaneOriginal LaneModel RootDiv RootFront RootCut RootHalf RootQuant RootActual RootModel CrownPack CrownGrid CrownExp CrownBad CrownOrder CrownZeros CrownPrime CrownLead CrownLoss CrownActual WeaveMark WeaveQuad WeaveWall WeaveNode WeaveFactor WeaveSum WeaveLink WeaveFinal ArcStep ArcExpand ArcBounds ArcCost ArcCells ArcIter ArcSquare ArcCount ArcTie ArcScale ArcCut ArcExit ArcLower BridgeLayers BridgeLink BridgeRow BridgePhi BridgeK PrismBase PrismMode PrismBessel PrismFilter PrismSplit PrismGauge PrismRow PrismBlue PrismFlat PrismRose PrismRed PrismDegree PrismCore PrismConn PrismSpan PrismPack PrismEval PrismSeries PrismBW PrismJet PrismRead PrismOriginal SailBase SailTail SailShort SailGauge SailPole SailFree TorusSystem TorusHeight TorusValue TorusVolume TorusScale TorusTurn TorusReverse TorusDual TorusImage TorusRanks TorusExit SpineWitness SpineRise SpineFull SpineLeibniz SpineEuler SpineTrace SpineGrade SimplexMean SimplexSlice SimplexPick SimplexLift SimplexBlock MeshTerm MeshDetect MeshPair MeshWord MeshRecover MeshRays WedgeCell WedgeBox WedgeWeight WedgeExit WedgePrice WedgeLock WedgeMinor; do
  printf "lean -j1 %s.lean\n" "$f"
  ./lean-local.sh -o "$f.olean" "$f.lean"
done
python3 -B check_blocks.py
python3 -B hyperbola.py
python3 -B signed_window.py
python3 -B hankel68.py
python3 -B defect.py 7
python3 -B mixed_front.py
python3 -B sparse.py
python3 -B layeropt.py
python3 -B counter_check.py
python3 -B differences.py
python3 -B adjacent.py
python3 -B greedy.py
python3 -B quadratic.py
python3 -B newton.py
python3 -B bands.py
python3 -B bins.py
python3 -B binpade.py
python3 -B orbit.py
python3 -B orbit.py 200
python3 -B orbit_lift.py
python3 -B orbit_gaps.py
python3 -B telescope.py
python3 -B part_wave.py
python3 -B part_orbit.py
python3 -B normalize.py
python3 -B front.py
python3 -B transport.py
python3 -B phase.py
python3 -B mirror.py
python3 -B rounding.py
python3 -B rounding_density.py
python3 -B hyperframe.py
python3 -B coupled.py
python3 -B fibers.py
python3 -B grouped.py
python3 -B ripple.py
python3 -B slider.py
python3 -B sieve.py
python3 -B vertical.py
python3 -B lanes.py
python3 -B rootheight.py
python3 -B crown.py
python3 -B weave.py
python3 -B arc.py
python3 -B bridge.py
python3 -B sail.py

python3 -B torus.py
python3 -B spine.py
python3 -B simplex.py

python3 -B prism_mesh.py
python3 -B wedge.py
