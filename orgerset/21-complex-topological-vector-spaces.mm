$(
###############################################################################
  COMPLEX TOPOLOGICAL VECTOR SPACES
###############################################################################
$)

  $( The scalar field of a subcomplex vector space need not be all of
     the complex numbers.  When arbitrary complex scalars occur below,
     the base of the scalar field is explicitly specified as ` CC ` . $)

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Group operations on extensible structures
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Group identities and inverses
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xgrf.1 $e |- G e. Grp $.
    xgrf.2 $e |- B = ( Base ` G ) $.
    xgrf.3 $e |- F = ( +f ` G ) $.
    $( The restricted group operation is a binary function. See ~ grpplusf .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xgrf $p |- F : ( B X. B ) --> B $=
    cG cgrp wcel cB.wceq cB.wceq cxp cB.wceq cF wf xgrf.1 cB.wceq cF cG xgrf.2
      xgrf.3 grpplusf ax-mp $.
  $}

  ${
    xgrcl.1 $e |- G e. Grp $.
    xgrcl.2 $e |- B = ( Base ` G ) $.
    xgrcl.3 $e |- .+ = ( +g ` G ) $.
    $( Closure under the group operation. See ~ grpcl . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xgrcl $p |- ( ( X e. B /\ Y e. B ) -> ( X .+ Y ) e. B ) $=
    cG cgrp wcel cX cB.wceq wcel cY cB.wceq wcel cX cY c.pl co cB.wceq wcel
      xgrcl.1 cB.wceq c.pl cG cX cY xgrcl.2 xgrcl.3 grpcl mp3an1 $.
  $}

  ${
    xgrass.1 $e |- G e. Grp $.
    xgrass.2 $e |- B = ( Base ` G ) $.
    xgrass.3 $e |- .+ = ( +g ` G ) $.
    $( Associativity of the group operation. See ~ grpass . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xgrass $p |- ( ( X e. B /\ Y e. B /\ Z e. B ) -> ( ( X .+ Y ) .+ Z ) = ( X
      .+ ( Y .+ Z ) ) ) $=
    cG cgrp wcel cX cB.wceq wcel cY cB.wceq wcel cZ cB.wceq wcel w3a cX cY c.pl
      co cZ c.pl co cX cY cZ c.pl co c.pl co wceq xgrass.1 cB.wceq c.pl cG cX
      cY cZ xgrass.2 xgrass.3 grpass mpan $.
  $}

  ${
    xgridcl.1 $e |- G e. Grp $.
    xgridcl.2 $e |- B = ( Base ` G ) $.
    xgridcl.3 $e |- .0. = ( 0g ` G ) $.
    $( The identity belongs to the group. See ~ grpidcl . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xgridcl $p |- .0. e. B $=
    cG cgrp wcel c.0 cB.wceq wcel xgridcl.1 cB.wceq cG c.0 xgridcl.2 xgridcl.3
      grpidcl ax-mp $.
  $}

  ${
    xgrlid.1 $e |- G e. Grp $.
    xgrlid.2 $e |- B = ( Base ` G ) $.
    xgrlid.3 $e |- .+ = ( +g ` G ) $.
    xgrlid.4 $e |- .0. = ( 0g ` G ) $.
    $( Left identity law. See ~ grplid . Prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xgrlid $p |- ( X e. B -> ( .0. .+ X ) = X ) $=
    cG cgrp wcel cX cB.wceq wcel c.0 cX c.pl co cX wceq xgrlid.1 cB.wceq c.pl
      cG cX c.0 xgrlid.2 xgrlid.3 xgrlid.4 grplid mpan $.
  $}

  ${
    xgrrid.1 $e |- G e. Grp $.
    xgrrid.2 $e |- B = ( Base ` G ) $.
    xgrrid.3 $e |- .+ = ( +g ` G ) $.
    xgrrid.4 $e |- .0. = ( 0g ` G ) $.
    $( Right identity law. See ~ grprid . Prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xgrrid $p |- ( X e. B -> ( X .+ .0. ) = X ) $=
    cG cgrp wcel cX cB.wceq wcel cX c.0 c.pl co cX wceq xgrrid.1 cB.wceq c.pl
      cG cX c.0 xgrrid.2 xgrrid.3 xgrrid.4 grprid mpan $.
  $}

  ${
    xgrinvcl.1 $e |- G e. Grp $.
    xgrinvcl.2 $e |- B = ( Base ` G ) $.
    xgrinvcl.3 $e |- N = ( invg ` G ) $.
    $( Closure under inversion. See ~ grpinvcl . Prepared with AI assistance
       from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xgrinvcl $p |- ( X e. B -> ( N ` X ) e. B ) $=
    cG cgrp wcel cX cB.wceq wcel cX cN cfv cB.wceq wcel xgrinvcl.1 cB.wceq cG
      cN cX xgrinvcl.2 xgrinvcl.3 grpinvcl mpan $.
  $}

  ${
    xgrlinv.1 $e |- G e. Grp $.
    xgrlinv.2 $e |- B = ( Base ` G ) $.
    xgrlinv.3 $e |- .+ = ( +g ` G ) $.
    xgrlinv.4 $e |- .0. = ( 0g ` G ) $.
    xgrlinv.5 $e |- N = ( invg ` G ) $.
    $( Left inverse law. See ~ grplinv . Prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xgrlinv $p |- ( X e. B -> ( ( N ` X ) .+ X ) = .0. ) $=
    cG cgrp wcel cX cB.wceq wcel cX cN cfv cX c.pl co c.0 wceq xgrlinv.1
      cB.wceq c.pl cG cN cX c.0 xgrlinv.2 xgrlinv.3 xgrlinv.4 xgrlinv.5 grplinv
      mpan $.
  $}

  ${
    xgrrinv.1 $e |- G e. Grp $.
    xgrrinv.2 $e |- B = ( Base ` G ) $.
    xgrrinv.3 $e |- .+ = ( +g ` G ) $.
    xgrrinv.4 $e |- .0. = ( 0g ` G ) $.
    xgrrinv.5 $e |- N = ( invg ` G ) $.
    $( Right inverse law. See ~ grprinv . Prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xgrrinv $p |- ( X e. B -> ( X .+ ( N ` X ) ) = .0. ) $=
    cG cgrp wcel cX cB.wceq wcel cX cX cN cfv c.pl co c.0 wceq xgrrinv.1
      cB.wceq c.pl cG cN cX c.0 xgrrinv.2 xgrrinv.3 xgrrinv.4 xgrrinv.5 grprinv
      mpan $.
  $}

  ${
    xgrinvinv.1 $e |- G e. Grp $.
    xgrinvinv.2 $e |- B = ( Base ` G ) $.
    xgrinvinv.3 $e |- N = ( invg ` G ) $.
    $( Inversion is involutive. See ~ grpinvinv . Prepared with AI assistance
       from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xgrinvinv $p |- ( X e. B -> ( N ` ( N ` X ) ) = X ) $=
    cG cgrp wcel cX cB.wceq wcel cX cN cfv cN cfv cX wceq xgrinvinv.1 cB.wceq
      cG cN cX xgrinvinv.2 xgrinvinv.3 grpinvinv mpan $.
  $}

  ${
    xgrlcan.1 $e |- G e. Grp $.
    xgrlcan.2 $e |- B = ( Base ` G ) $.
    xgrlcan.3 $e |- .+ = ( +g ` G ) $.
    $( Left cancellation in a group. See ~ grplcan . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xgrlcan $p |- ( ( X e. B /\ Y e. B /\ Z e. B ) -> ( ( Z .+ X ) = ( Z .+ Y )
      <-> X = Y ) ) $=
    cG cgrp wcel cX cB.wceq wcel cY cB.wceq wcel cZ cB.wceq wcel w3a cZ cX c.pl
      co cZ cY c.pl co wceq cX cY wceq wb xgrlcan.1 cB.wceq c.pl cG cX cY cZ
      xgrlcan.2 xgrlcan.3 grplcan mpan $.
  $}

  ${
    xgrrcan.1 $e |- G e. Grp $.
    xgrrcan.2 $e |- B = ( Base ` G ) $.
    xgrrcan.3 $e |- .+ = ( +g ` G ) $.
    $( Right cancellation in a group. See ~ grprcan . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xgrrcan $p |- ( ( X e. B /\ Y e. B /\ Z e. B ) -> ( ( X .+ Z ) = ( Y .+ Z )
      <-> X = Y ) ) $=
    cG cgrp wcel cX cB.wceq wcel cY cB.wceq wcel cZ cB.wceq wcel w3a cX cZ c.pl
      co cY cZ c.pl co wceq cX cY wceq wb xgrrcan.1 cB.wceq c.pl cG cX cY cZ
      xgrrcan.2 xgrrcan.3 grprcan mpan $.
  $}

  ${
    xgrsubcl.1 $e |- G e. Grp $.
    xgrsubcl.2 $e |- B = ( Base ` G ) $.
    xgrsubcl.3 $e |- .- = ( -g ` G ) $.
    $( Closure under group subtraction. See ~ grpsubcl . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xgrsubcl $p |- ( ( X e. B /\ Y e. B ) -> ( X .- Y ) e. B ) $=
    cG cgrp wcel cX cB.wceq wcel cY cB.wceq wcel cX cY c.mi co cB.wceq wcel
      xgrsubcl.1 cB.wceq cG c.mi cX cY xgrsubcl.2 xgrsubcl.3 grpsubcl mp3an1 $.
  $}

  ${
    xgrsubid.1 $e |- G e. Grp $.
    xgrsubid.2 $e |- B = ( Base ` G ) $.
    xgrsubid.3 $e |- .0. = ( 0g ` G ) $.
    xgrsubid.4 $e |- .- = ( -g ` G ) $.
    $( Subtracting an element from itself gives the identity. See ~ grpsubid .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xgrsubid $p |- ( X e. B -> ( X .- X ) = .0. ) $=
    cG cgrp wcel cX cB.wceq wcel cX cX c.mi co c.0 wceq xgrsubid.1 cB.wceq cG
      c.mi cX c.0 xgrsubid.2 xgrsubid.3 xgrsubid.4 grpsubid mpan $.
  $}

  ${
    xgrsubeq0.1 $e |- G e. Grp $.
    xgrsubeq0.2 $e |- B = ( Base ` G ) $.
    xgrsubeq0.3 $e |- .0. = ( 0g ` G ) $.
    xgrsubeq0.4 $e |- .- = ( -g ` G ) $.
    $( A difference is zero exactly when the elements coincide. See ~ grpsubeq0
       . Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xgrsubeq0 $p |- ( ( X e. B /\ Y e. B ) -> ( ( X .- Y ) = .0. <-> X = Y ) )
      $=
    cG cgrp wcel cX cB.wceq wcel cY cB.wceq wcel cX cY c.mi co c.0 wceq cX cY
      wceq wb xgrsubeq0.1 cB.wceq cG c.mi cX cY c.0 xgrsubeq0.2 xgrsubeq0.3
      xgrsubeq0.4 grpsubeq0 mp3an1 $.
  $}

  ${
    xgrpncan.1 $e |- G e. Grp $.
    xgrpncan.2 $e |- B = ( Base ` G ) $.
    xgrpncan.3 $e |- .+ = ( +g ` G ) $.
    xgrpncan.4 $e |- .- = ( -g ` G ) $.
    $( Cancel a summand by subtraction. See ~ grppncan . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xgrpncan $p |- ( ( X e. B /\ Y e. B ) -> ( ( X .+ Y ) .- Y ) = X ) $=
    cG cgrp wcel cX cB.wceq wcel cY cB.wceq wcel cX cY c.pl co cY c.mi co cX
      wceq xgrpncan.1 cB.wceq c.pl cG c.mi cX cY xgrpncan.2 xgrpncan.3
      xgrpncan.4 grppncan mp3an1 $.
  $}

  ${
    xgrnpcan.1 $e |- G e. Grp $.
    xgrnpcan.2 $e |- B = ( Base ` G ) $.
    xgrnpcan.3 $e |- .+ = ( +g ` G ) $.
    xgrnpcan.4 $e |- .- = ( -g ` G ) $.
    $( Undo subtraction by addition. See ~ grpnpcan . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xgrnpcan $p |- ( ( X e. B /\ Y e. B ) -> ( ( X .- Y ) .+ Y ) = X ) $=
    cG cgrp wcel cX cB.wceq wcel cY cB.wceq wcel cX cY c.mi co cY c.pl co cX
      wceq xgrnpcan.1 cB.wceq c.pl cG c.mi cX cY xgrnpcan.2 xgrnpcan.3
      xgrnpcan.4 grpnpcan mp3an1 $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Commutative group operations
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xablcom.1 $e |- G e. Abel $.
    xablcom.2 $e |- B = ( Base ` G ) $.
    xablcom.3 $e |- .+ = ( +g ` G ) $.
    $( Commutativity of addition. See ~ ablcom . Prepared with AI assistance
       from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xablcom $p |- ( ( X e. B /\ Y e. B ) -> ( X .+ Y ) = ( Y .+ X ) ) $=
    cG cabl wcel cX cB.wceq wcel cY cB.wceq wcel cX cY c.pl co cY cX c.pl co
      wceq xablcom.1 cB.wceq c.pl cG cX cY xablcom.2 xablcom.3 ablcom mp3an1 $.
  $}

  ${
    xablinvadd.1 $e |- G e. Abel $.
    xablinvadd.2 $e |- B = ( Base ` G ) $.
    xablinvadd.3 $e |- .+ = ( +g ` G ) $.
    xablinvadd.4 $e |- N = ( invg ` G ) $.
    $( The inverse of a sum is the sum of the inverses. See ~ ablinvadd .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xablinvadd $p |- ( ( X e. B /\ Y e. B ) -> ( N ` ( X .+ Y ) ) = ( ( N ` X )
      .+ ( N ` Y ) ) ) $=
    cG cabl wcel cX cB.wceq wcel cY cB.wceq wcel cX cY c.pl co cN cfv cX cN cfv
      cY cN cfv c.pl co wceq xablinvadd.1 cB.wceq c.pl cG cN cX cY xablinvadd.2
      xablinvadd.3 xablinvadd.4 ablinvadd mp3an1 $.
  $}

  ${
    xablsub4.1 $e |- G e. Abel $.
    xablsub4.2 $e |- B = ( Base ` G ) $.
    xablsub4.3 $e |- .+ = ( +g ` G ) $.
    xablsub4.4 $e |- .- = ( -g ` G ) $.
    $( A difference of sums is a sum of differences. See ~ ablsub4 . Prepared
       with AI assistance from OpenAI Codex.  (Contributed by Owen Orger,
       12-Dec-2026.) $)
    xablsub4 $p |- ( ( ( X e. B /\ Y e. B ) /\ ( Z e. B /\ W e. B ) ) -> ( ( X
      .+ Y ) .- ( Z .+ W ) ) = ( ( X .- Z ) .+ ( Y .- W ) ) ) $=
    cG cabl wcel cX cB.wceq wcel cY cB.wceq wcel wa cZ cB.wceq wcel cW cB.wceq
      wcel wa cX cY c.pl co cZ cW c.pl co c.mi co cX cZ c.mi co cY cW c.mi co
      c.pl co wceq xablsub4.1 cB.wceq c.pl cG c.mi cW cX cY cZ xablsub4.2
      xablsub4.3 xablsub4.4 ablsub4 mp3an1 $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Complex vector spaces
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Addition and scalar multiplication in complex vector spaces
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xcvaddcl.1 $e |- W e. CVec $.
    xcvaddcl.2 $e |- V = ( Base ` W ) $.
    xcvaddcl.3 $e |- .+ = ( +g ` W ) $.
    $( Closure under vector addition. See ~ lmodvacl . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xcvaddcl $p |- ( ( X e. V /\ Y e. V ) -> ( X .+ Y ) e. V ) $=
    cW clmod wcel cX cV wcel cY cV wcel cX cY c.pl co cV wcel cW cclm wcel cW
      clmod wcel cW ccvs wcel cW cclm wcel xcvaddcl.1 cW ccvs wcel cW cclm wcel
      cW csca cfv cdr wcel cW iscvs simplbi ax-mp cW clmlmod ax-mp c.pl cV cW
      cX cY xcvaddcl.2 xcvaddcl.3 lmodvacl mp3an1 $.
  $}

  ${
    xcvcom.1 $e |- W e. CVec $.
    xcvcom.2 $e |- V = ( Base ` W ) $.
    xcvcom.3 $e |- .+ = ( +g ` W ) $.
    $( Commutativity of vector addition. See ~ lmodcom . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xcvcom $p |- ( ( X e. V /\ Y e. V ) -> ( X .+ Y ) = ( Y .+ X ) ) $=
    cW clmod wcel cX cV wcel cY cV wcel cX cY c.pl co cY cX c.pl co wceq cW
      cclm wcel cW clmod wcel cW ccvs wcel cW cclm wcel xcvcom.1 cW ccvs wcel
      cW cclm wcel cW csca cfv cdr wcel cW iscvs simplbi ax-mp cW clmlmod ax-mp
      c.pl cV cW cX cY xcvcom.2 xcvcom.3 lmodcom mp3an1 $.
  $}

  ${
    xcvass.1 $e |- W e. CVec $.
    xcvass.2 $e |- V = ( Base ` W ) $.
    xcvass.3 $e |- .+ = ( +g ` W ) $.
    $( Associativity of vector addition. See ~ lmodass . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xcvass $p |- ( ( X e. V /\ Y e. V /\ Z e. V ) -> ( ( X .+ Y ) .+ Z ) = ( X
      .+ ( Y .+ Z ) ) ) $=
    cW clmod wcel cX cV wcel cY cV wcel cZ cV wcel w3a cX cY c.pl co cZ c.pl co
      cX cY cZ c.pl co c.pl co wceq cW cclm wcel cW clmod wcel cW ccvs wcel cW
      cclm wcel xcvass.1 cW ccvs wcel cW cclm wcel cW csca cfv cdr wcel cW
      iscvs simplbi ax-mp cW clmlmod ax-mp c.pl cV cW cX cY cZ xcvass.2
      xcvass.3 lmodass mpan $.
  $}

  ${
    xcvzcl.1 $e |- W e. CVec $.
    xcvzcl.2 $e |- V = ( Base ` W ) $.
    xcvzcl.3 $e |- .0. = ( 0g ` W ) $.
    $( The zero vector belongs to the space. See ~ lmod0vcl . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xcvzcl $p |- .0. e. V $=
    cW clmod wcel c.0 cV wcel cW cclm wcel cW clmod wcel cW ccvs wcel cW cclm
      wcel xcvzcl.1 cW ccvs wcel cW cclm wcel cW csca cfv cdr wcel cW iscvs
      simplbi ax-mp cW clmlmod ax-mp cV cW c.0 xcvzcl.2 xcvzcl.3 lmod0vcl ax-mp
      $.
  $}

  ${
    xcvrid.1 $e |- W e. CVec $.
    xcvrid.2 $e |- V = ( Base ` W ) $.
    xcvrid.3 $e |- .+ = ( +g ` W ) $.
    xcvrid.4 $e |- .0. = ( 0g ` W ) $.
    $( Adding zero on the right leaves a vector unchanged. See ~ lmod0vrid .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xcvrid $p |- ( X e. V -> ( X .+ .0. ) = X ) $=
    cW clmod wcel cX cV wcel cX c.0 c.pl co cX wceq cW cclm wcel cW clmod wcel
      cW ccvs wcel cW cclm wcel xcvrid.1 cW ccvs wcel cW cclm wcel cW csca cfv
      cdr wcel cW iscvs simplbi ax-mp cW clmlmod ax-mp c.pl cV cW cX c.0
      xcvrid.2 xcvrid.3 xcvrid.4 lmod0vrid mpan $.
  $}

  ${
    xcvlcan.1 $e |- W e. CVec $.
    xcvlcan.2 $e |- V = ( Base ` W ) $.
    xcvlcan.3 $e |- .+ = ( +g ` W ) $.
    $( Left cancellation for vector addition. See ~ lmodlcan . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xcvlcan $p |- ( ( X e. V /\ Y e. V /\ Z e. V ) -> ( ( Z .+ X ) = ( Z .+ Y )
      <-> X = Y ) ) $=
    cW clmod wcel cX cV wcel cY cV wcel cZ cV wcel w3a cZ cX c.pl co cZ cY c.pl
      co wceq cX cY wceq wb cW cclm wcel cW clmod wcel cW ccvs wcel cW cclm
      wcel xcvlcan.1 cW ccvs wcel cW cclm wcel cW csca cfv cdr wcel cW iscvs
      simplbi ax-mp cW clmlmod ax-mp c.pl cV cW cX cY cZ xcvlcan.2 xcvlcan.3
      lmodlcan mpan $.
  $}

  ${
    xcvsmcl.1 $e |- W e. CVec $.
    xcvsmcl.2 $e |- V = ( Base ` W ) $.
    xcvsmcl.3 $e |- F = ( Scalar ` W ) $.
    xcvsmcl.4 $e |- .x. = ( .s ` W ) $.
    xcvsmcl.5 $e |- CC = ( Base ` F ) $.
    $( Closure under multiplication by any complex scalar. See ~ clmvscl .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xcvsmcl $p |- ( ( Q e. CC /\ X e. V ) -> ( Q .x. X ) e. V ) $=
    cW cclm wcel cQ cc wcel cX cV wcel cQ cX c.x co cV wcel cW ccvs wcel cW
      cclm wcel xcvsmcl.1 cW ccvs wcel cW cclm wcel cW csca cfv cdr wcel cW
      iscvs simplbi ax-mp cQ c.x cF cc cV cW cX xcvsmcl.2 xcvsmcl.3 xcvsmcl.4
      xcvsmcl.5 clmvscl mp3an1 $.
  $}

  ${
    xcvsm1.1 $e |- W e. CVec $.
    xcvsm1.2 $e |- V = ( Base ` W ) $.
    xcvsm1.3 $e |- .x. = ( .s ` W ) $.
    $( Multiplication by one fixes every vector. See ~ clmvs1 . Prepared with
       AI assistance from OpenAI Codex.  (Contributed by Owen Orger,
       12-Dec-2026.) $)
    xcvsm1 $p |- ( X e. V -> ( 1 .x. X ) = X ) $=
    cW cclm wcel cX cV wcel c1 cX c.x co cX wceq cW ccvs wcel cW cclm wcel
      xcvsm1.1 cW ccvs wcel cW cclm wcel cW csca cfv cdr wcel cW iscvs simplbi
      ax-mp c.x cV cW cX xcvsm1.2 xcvsm1.3 clmvs1 mpan $.
  $}

  ${
    xcvsmass.1 $e |- W e. CVec $.
    xcvsmass.2 $e |- V = ( Base ` W ) $.
    xcvsmass.3 $e |- F = ( Scalar ` W ) $.
    xcvsmass.4 $e |- .x. = ( .s ` W ) $.
    xcvsmass.5 $e |- CC = ( Base ` F ) $.
    $( Compatibility of scalar multiplication with complex multiplication. See
       ~ clmvsass . Prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcvsmass $p |- ( ( Q e. CC /\ R e. CC /\ X e. V ) -> ( ( Q x. R ) .x. X ) =
      ( Q .x. ( R .x. X ) ) ) $=
    cW cclm wcel cQ cc wcel cR cc wcel cX cV wcel w3a cQ cR cmul co cX c.x co
      cQ cR cX c.x co c.x co wceq cW ccvs wcel cW cclm wcel xcvsmass.1 cW ccvs
      wcel cW cclm wcel cW csca cfv cdr wcel cW iscvs simplbi ax-mp cQ cR c.x
      cF cc cV cW cX xcvsmass.2 xcvsmass.3 xcvsmass.4 xcvsmass.5 clmvsass mpan
      $.
  $}

  ${
    xcvdi.1 $e |- W e. CVec $.
    xcvdi.2 $e |- V = ( Base ` W ) $.
    xcvdi.3 $e |- F = ( Scalar ` W ) $.
    xcvdi.4 $e |- .x. = ( .s ` W ) $.
    xcvdi.5 $e |- CC = ( Base ` F ) $.
    xcvdi.6 $e |- .+ = ( +g ` W ) $.
    $( Scalar multiplication distributes over vector addition. See ~ clmvsdi .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xcvdi $p |- ( ( A e. CC /\ X e. V /\ Y e. V ) -> ( A .x. ( X .+ Y ) ) = ( (
      A .x. X ) .+ ( A .x. Y ) ) ) $=
    cW cclm wcel cA.wceq cc wcel cX cV wcel cY cV wcel w3a cA.wceq cX cY c.pl
      co c.x co cA.wceq cX c.x co cA.wceq cY c.x co c.pl co wceq cW ccvs wcel
      cW cclm wcel xcvdi.1 cW ccvs wcel cW cclm wcel cW csca cfv cdr wcel cW
      iscvs simplbi ax-mp cA.wceq c.pl c.x cF cc cV cW cX cY xcvdi.2 xcvdi.3
      xcvdi.4 xcvdi.5 xcvdi.6 clmvsdi mpan $.
  $}

  ${
    xcvdir.1 $e |- W e. CVec $.
    xcvdir.2 $e |- V = ( Base ` W ) $.
    xcvdir.3 $e |- F = ( Scalar ` W ) $.
    xcvdir.4 $e |- .x. = ( .s ` W ) $.
    xcvdir.5 $e |- CC = ( Base ` F ) $.
    xcvdir.6 $e |- .+ = ( +g ` W ) $.
    $( Scalar multiplication distributes over complex addition. See ~ clmvsdir
       . Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xcvdir $p |- ( ( Q e. CC /\ R e. CC /\ X e. V ) -> ( ( Q + R ) .x. X ) = (
      ( Q .x. X ) .+ ( R .x. X ) ) ) $=
    cW cclm wcel cQ cc wcel cR cc wcel cX cV wcel w3a cQ cR caddc co cX c.x co
      cQ cX c.x co cR cX c.x co c.pl co wceq cW ccvs wcel cW cclm wcel xcvdir.1
      cW ccvs wcel cW cclm wcel cW csca cfv cdr wcel cW iscvs simplbi ax-mp
      c.pl cQ cR c.x cF cc cV cW cX xcvdir.2 xcvdir.3 xcvdir.4 xcvdir.5
      xcvdir.6 clmvsdir mpan $.
  $}

  ${
    xcvsm0.1 $e |- W e. CVec $.
    xcvsm0.2 $e |- V = ( Base ` W ) $.
    xcvsm0.3 $e |- F = ( Scalar ` W ) $.
    xcvsm0.4 $e |- .x. = ( .s ` W ) $.
    xcvsm0.5 $e |- .0. = ( 0g ` W ) $.
    $( Multiplication by zero gives the zero vector. See ~ clm0vs . Prepared
       with AI assistance from OpenAI Codex.  (Contributed by Owen Orger,
       12-Dec-2026.) $)
    xcvsm0 $p |- ( X e. V -> ( 0 .x. X ) = .0. ) $=
    cW cclm wcel cX cV wcel cc0 cX c.x co c.0 wceq cW ccvs wcel cW cclm wcel
      xcvsm0.1 cW ccvs wcel cW cclm wcel cW csca cfv cdr wcel cW iscvs simplbi
      ax-mp c.x cF cV cW cX c.0 xcvsm0.2 xcvsm0.3 xcvsm0.4 xcvsm0.5 clm0vs mpan
      $.
  $}

  ${
    xcvneg.1 $e |- W e. CVec $.
    xcvneg.2 $e |- V = ( Base ` W ) $.
    xcvneg.3 $e |- .x. = ( .s ` W ) $.
    xcvneg.4 $e |- .+ = ( +g ` W ) $.
    xcvneg.5 $e |- .0. = ( 0g ` W ) $.
    $( Multiplication by minus one gives an additive inverse. See ~ clmvsrinv .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xcvneg $p |- ( A e. V -> ( A .+ ( -u 1 .x. A ) ) = .0. ) $=
    cW cclm wcel cA.wceq cV wcel cA.wceq c1 cneg cA.wceq c.x co c.pl co c.0
      wceq cW ccvs wcel cW cclm wcel xcvneg.1 cW ccvs wcel cW cclm wcel cW csca
      cfv cdr wcel cW iscvs simplbi ax-mp cA.wceq c.pl c.x cV cW c.0 xcvneg.2
      xcvneg.3 xcvneg.4 xcvneg.5 clmvsrinv mpan $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  The complex field as a vector space
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( The complex numbers form a vector space over themselves. Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xccnvec $p |- ( ringLMod ` CCfld ) e. CVec $=
    ccnfld crglmod cfv ccvs wcel ccnfld crglmod cfv cclm wcel ccnfld crglmod
      cfv csca cfv cdr wcel ccnfld crglmod cfv clmod wcel ccnfld ccnfld cc
      cress co wceq cc ccnfld csubrg cfv wcel ccnfld crglmod cfv cclm wcel
      ccnfld crglmod cfv cnlm wcel ccnfld crglmod cfv clmod wcel ccnfld cnrg
      wcel ccnfld crglmod cfv cnlm wcel cnnrg ccnfld rlmnlm ax-mp ccnfld
      crglmod cfv nlmlmod ax-mp ccnfld cc cress co ccnfld ccnfld crg wcel
      ccnfld cc cress co ccnfld wceq cnring cc ccnfld crg cnfldbas ressid ax-mp
      eqcomi ccnfld crg wcel cc ccnfld csubrg cfv wcel cnring cc ccnfld
      cnfldbas subrgid ax-mp ccnfld cc ccnfld crglmod cfv ccnfld crg wcel
      ccnfld ccnfld crglmod cfv csca cfv wceq cnring ccnfld crg rlmsca ax-mp
      isclmi mp3an ccnfld ccnfld crglmod cfv csca cfv cdr ccnfld crg wcel
      ccnfld ccnfld crglmod cfv csca cfv wceq cnring ccnfld crg rlmsca ax-mp
      cndrng eqeltrri ccnfld crglmod cfv iscvs mpbir2an $.
  $}


$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Normed complex vector spaces
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Norm inequalities for normed vector spaces
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xnvf.1 $e |- W e. NrmVec $.
    xnvf.2 $e |- X = ( Base ` W ) $.
    xnvf.3 $e |- N = ( norm ` W ) $.
    $( The norm is a real-valued function. See ~ nmf . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xnvf $p |- N : X --> RR $=
    cW cngp wcel cX cr cN wf cW cnlm wcel cW cngp wcel cW cnvc wcel cW cnlm
      wcel xnvf.1 cW nvcnlm ax-mp cW nlmngp ax-mp cW cN cX xnvf.2 xnvf.3 nmf
      ax-mp $.
  $}

  ${
    xnvcl.1 $e |- W e. NrmVec $.
    xnvcl.2 $e |- X = ( Base ` W ) $.
    xnvcl.3 $e |- N = ( norm ` W ) $.
    $( The norm of a vector is real. See ~ nmcl . Prepared with AI assistance
       from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xnvcl $p |- ( A e. X -> ( N ` A ) e. RR ) $=
    cW cngp wcel cA.wceq cX wcel cA.wceq cN cfv cr wcel cW cnlm wcel cW cngp
      wcel cW cnvc wcel cW cnlm wcel xnvcl.1 cW nvcnlm ax-mp cW nlmngp ax-mp
      cA.wceq cW cN cX xnvcl.2 xnvcl.3 nmcl mpan $.
  $}

  ${
    xnvge0.1 $e |- W e. NrmVec $.
    xnvge0.2 $e |- X = ( Base ` W ) $.
    xnvge0.3 $e |- N = ( norm ` W ) $.
    $( A norm is nonnegative. See ~ nmge0 . Prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xnvge0 $p |- ( A e. X -> 0 <_ ( N ` A ) ) $=
    cW cngp wcel cA.wceq cX wcel cc0 cA.wceq cN cfv cle wbr cW cnlm wcel cW
      cngp wcel cW cnvc wcel cW cnlm wcel xnvge0.1 cW nvcnlm ax-mp cW nlmngp
      ax-mp cA.wceq cW cN cX xnvge0.2 xnvge0.3 nmge0 mpan $.
  $}

  ${
    xnvzero.1 $e |- W e. NrmVec $.
    xnvzero.2 $e |- N = ( norm ` W ) $.
    xnvzero.3 $e |- .0. = ( 0g ` W ) $.
    $( The zero vector has norm zero. See ~ nm0 . Prepared with AI assistance
       from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xnvzero $p |- ( N ` .0. ) = 0 $=
    cW cngp wcel c.0 cN cfv cc0 wceq cW cnlm wcel cW cngp wcel cW cnvc wcel cW
      cnlm wcel xnvzero.1 cW nvcnlm ax-mp cW nlmngp ax-mp cW cN c.0 xnvzero.2
      xnvzero.3 nm0 ax-mp $.
  $}

  ${
    xnveq0.1 $e |- W e. NrmVec $.
    xnveq0.2 $e |- X = ( Base ` W ) $.
    xnveq0.3 $e |- N = ( norm ` W ) $.
    xnveq0.4 $e |- .0. = ( 0g ` W ) $.
    $( The norm vanishes exactly at zero. See ~ nmeq0 . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xnveq0 $p |- ( A e. X -> ( ( N ` A ) = 0 <-> A = .0. ) ) $=
    cW cngp wcel cA.wceq cX wcel cA.wceq cN cfv cc0 wceq cA.wceq c.0 wceq wb cW
      cnlm wcel cW cngp wcel cW cnvc wcel cW cnlm wcel xnveq0.1 cW nvcnlm ax-mp
      cW nlmngp ax-mp cA.wceq cW cN cX c.0 xnveq0.2 xnveq0.3 xnveq0.4 nmeq0
      mpan $.
  $}

  ${
    xnvgt0.1 $e |- W e. NrmVec $.
    xnvgt0.2 $e |- X = ( Base ` W ) $.
    xnvgt0.3 $e |- N = ( norm ` W ) $.
    xnvgt0.4 $e |- .0. = ( 0g ` W ) $.
    $( A vector is nonzero exactly when its norm is positive. See ~ nmgt0 .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xnvgt0 $p |- ( A e. X -> ( A =/= .0. <-> 0 < ( N ` A ) ) ) $=
    cW cngp wcel cA.wceq cX wcel cA.wceq c.0 wne cc0 cA.wceq cN cfv clt wbr wb
      cW cnlm wcel cW cngp wcel cW cnvc wcel cW cnlm wcel xnvgt0.1 cW nvcnlm
      ax-mp cW nlmngp ax-mp cA.wceq cW cN cX c.0 xnvgt0.2 xnvgt0.3 xnvgt0.4
      nmgt0 mpan $.
  $}

  ${
    xnvinv.1 $e |- W e. NrmVec $.
    xnvinv.2 $e |- X = ( Base ` W ) $.
    xnvinv.3 $e |- N = ( norm ` W ) $.
    xnvinv.4 $e |- I = ( invg ` W ) $.
    $( Negation preserves the norm. See ~ nminv . Prepared with AI assistance
       from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xnvinv $p |- ( A e. X -> ( N ` ( I ` A ) ) = ( N ` A ) ) $=
    cW cngp wcel cA.wceq cX wcel cA.wceq cI cfv cN cfv cA.wceq cN cfv wceq cW
      cnlm wcel cW cngp wcel cW cnvc wcel cW cnlm wcel xnvinv.1 cW nvcnlm ax-mp
      cW nlmngp ax-mp cA.wceq cW cI cN cX xnvinv.2 xnvinv.3 xnvinv.4 nminv mpan
      $.
  $}

  ${
    xnvtri.1 $e |- W e. NrmVec $.
    xnvtri.2 $e |- X = ( Base ` W ) $.
    xnvtri.3 $e |- N = ( norm ` W ) $.
    xnvtri.4 $e |- .+ = ( +g ` W ) $.
    $( Triangle inequality. See ~ nmtri . Prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xnvtri $p |- ( ( A e. X /\ B e. X ) -> ( N ` ( A .+ B ) ) <_ ( ( N ` A ) +
      ( N ` B ) ) ) $=
    cW cngp wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq cB.wceq c.pl co cN cfv
      cA.wceq cN cfv cB.wceq cN cfv caddc co cle wbr cW cnlm wcel cW cngp wcel
      cW cnvc wcel cW cnlm wcel xnvtri.1 cW nvcnlm ax-mp cW nlmngp ax-mp
      cA.wceq cB.wceq c.pl cW cN cX xnvtri.2 xnvtri.3 xnvtri.4 nmtri mp3an1 $.
  $}

  ${
    xnvsubtri.1 $e |- W e. NrmVec $.
    xnvsubtri.2 $e |- X = ( Base ` W ) $.
    xnvsubtri.3 $e |- N = ( norm ` W ) $.
    xnvsubtri.4 $e |- .- = ( -g ` W ) $.
    $( Triangle inequality for a difference. See ~ nmmtri . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xnvsubtri $p |- ( ( A e. X /\ B e. X ) -> ( N ` ( A .- B ) ) <_ ( ( N ` A )
      + ( N ` B ) ) ) $=
    cW cngp wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq cB.wceq c.mi co cN cfv
      cA.wceq cN cfv cB.wceq cN cfv caddc co cle wbr cW cnlm wcel cW cngp wcel
      cW cnvc wcel cW cnlm wcel xnvsubtri.1 cW nvcnlm ax-mp cW nlmngp ax-mp
      cA.wceq cB.wceq cW c.mi cN cX xnvsubtri.2 xnvsubtri.3 xnvsubtri.4 nmmtri
      mp3an1 $.
  $}

  ${
    xnvrtri.1 $e |- W e. NrmVec $.
    xnvrtri.2 $e |- X = ( Base ` W ) $.
    xnvrtri.3 $e |- N = ( norm ` W ) $.
    xnvrtri.4 $e |- .- = ( -g ` W ) $.
    $( Reverse triangle inequality. See ~ nmrtri . Prepared with AI assistance
       from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.) $)
    xnvrtri $p |- ( ( A e. X /\ B e. X ) -> ( abs ` ( ( N ` A ) - ( N ` B ) ) )
      <_ ( N ` ( A .- B ) ) ) $=
    cW cngp wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq cN cfv cB.wceq cN cfv
      cmin co cabs cfv cA.wceq cB.wceq c.mi co cN cfv cle wbr cW cnlm wcel cW
      cngp wcel cW cnvc wcel cW cnlm wcel xnvrtri.1 cW nvcnlm ax-mp cW nlmngp
      ax-mp cA.wceq cB.wceq cW c.mi cN cX xnvrtri.2 xnvrtri.3 xnvrtri.4 nmrtri
      mp3an1 $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Induced metric of a normed vector space
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xnvds.1 $e |- W e. NrmVec $.
    xnvds.2 $e |- N = ( norm ` W ) $.
    xnvds.3 $e |- X = ( Base ` W ) $.
    xnvds.4 $e |- .- = ( -g ` W ) $.
    xnvds.5 $e |- D = ( dist ` W ) $.
    $( Distance is the norm of the difference. See ~ ngpds . Prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger, 12-Dec-2026.)
       $)
    xnvds $p |- ( ( A e. X /\ B e. X ) -> ( A D B ) = ( N ` ( A .- B ) ) ) $=
    cW cngp wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq cB.wceq cD co cA.wceq
      cB.wceq c.mi co cN cfv wceq cW cnlm wcel cW cngp wcel cW cnvc wcel cW
      cnlm wcel xnvds.1 cW nvcnlm ax-mp cW nlmngp ax-mp cA.wceq cB.wceq cD cW
      c.mi cN cX xnvds.2 xnvds.3 xnvds.4 xnvds.5 ngpds mp3an1 $.
  $}

  ${
    xnvmet.1 $e |- W e. NrmVec $.
    xnvmet.2 $e |- X = ( Base ` W ) $.
    xnvmet.3 $e |- D = ( ( dist ` W ) |` ( X X. X ) ) $.
    $( Restricting distance to pairs of vectors gives a metric. See ~ ngpmet .
       Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 12-Dec-2026.) $)
    xnvmet $p |- D e. ( Met ` X ) $=
    cW cngp wcel cD cX cmet cfv wcel cW cnlm wcel cW cngp wcel cW cnvc wcel cW
      cnlm wcel xnvmet.1 cW nvcnlm ax-mp cW nlmngp ax-mp cD cW cX xnvmet.2
      xnvmet.3 ngpmet ax-mp $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Normed modules over the full complex field
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $c NVecC $.
    $( Syntax for ` NVecC ` . $)
    cxcnvecc $a class NVecC $.
  ${
    $( Normed complex modules with the standard complex field as scalar
      structure. The field condition allows unrestricted complex scalars.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    df-xcnvecc $a |- NVecC = { w e. ( NrmMod i^i CMod ) | ( Scalar ` w ) =
      CCfld } $.
  $}

  ${
    $d U w $.
    $( Membership criterion for a normed complex module. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcisnv $p |- ( U e. NVecC <-> ( U e. ( NrmMod i^i CMod ) /\ ( Scalar ` U )
      = CCfld ) ) $=
    vw cv csca cfv ccnfld wceq cU csca cfv ccnfld wceq vw cU cnlm cclm cin
      cxcnvecc vw cv cU wceq vw cv csca cfv cU csca cfv ccnfld vw cv cU csca
      fveq2 eqeq1d vw df-xcnvecc elrab2 $.
  $}

  ${
    $( The scalar structure is the complex field. Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcnvfield $p |- ( U e. NVecC -> ( Scalar ` U ) = CCfld ) $=
    cU cxcnvecc wcel cU cnlm cclm cin wcel cU csca cfv ccnfld wceq cU xcisnv
      simprbi $.
  $}

  ${
    $( A normed complex module belongs to ` NrmMod ` . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcnvnlm $p |- ( U e. NVecC -> U e. NrmMod ) $=
    cU cxcnvecc wcel cU cnlm cclm cin wcel cU cnlm wcel cU cxcnvecc wcel cU
      cnlm cclm cin wcel cU csca cfv ccnfld wceq cU xcisnv simplbi cU cnlm cclm
      cin wcel cU cnlm wcel cU cclm wcel cU cnlm cclm elin simplbi syl $.
  $}

  ${
    $( A normed complex module belongs to ` CMod ` . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcnvclm $p |- ( U e. NVecC -> U e. CMod ) $=
    cU cxcnvecc wcel cU cnlm cclm cin wcel cU cclm wcel cU cxcnvecc wcel cU
      cnlm cclm cin wcel cU csca cfv ccnfld wceq cU xcisnv simplbi cU cnlm cclm
      cin wcel cU cnlm wcel cU cclm wcel cU cnlm cclm elin simprbi syl $.
  $}

  ${
    $( Every normed space over the complex field is a complex vector space.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xcnvvc $p |- ( U e. NVecC -> U e. CVec ) $=
    cU cxcnvecc wcel cU cclm wcel cU csca cfv cdr wcel wa cU ccvs wcel cU
      cxcnvecc wcel cU cclm wcel cU csca cfv cdr wcel cU xcnvclm cU cxcnvecc
      wcel cU csca cfv ccnfld cdr cU xcnvfield cndrng eqeltrdi jca cU iscvs
      sylibr $.
  $}


  ${
    $( A normed complex module belongs to ` LMod ` . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcnvlm $p |- ( U e. NVecC -> U e. LMod ) $=
    cU cxcnvecc wcel cU cnlm wcel cU clmod wcel cU xcnvnlm cU nlmlmod syl $.
  $}

  ${
    $( A normed complex module belongs to ` NrmGrp ` . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcnvngp $p |- ( U e. NVecC -> U e. NrmGrp ) $=
    cU cxcnvecc wcel cU cnlm wcel cU cngp wcel cU xcnvnlm cU nlmngp syl $.
  $}

  ${
    $( A normed complex module belongs to ` Abel ` . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcnvabl $p |- ( U e. NVecC -> U e. Abel ) $=
    cU cxcnvecc wcel cU clmod wcel cU cabl wcel cU xcnvlm cU lmodabl syl $.
  $}

  ${
    $( A normed complex module belongs to ` Grp ` . Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcnvgrp $p |- ( U e. NVecC -> U e. Grp ) $=
    cU cxcnvecc wcel cU cabl wcel cU cgrp wcel cU xcnvabl cU ablgrp syl $.
  $}

  ${
    $( The scalar selector ` Base ` gives ` CC ` . Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcnvscabas $p |- ( U e. NVecC -> ( Base ` ( Scalar ` U ) ) = CC ) $=
    cU cxcnvecc wcel cU csca cfv cbs cfv ccnfld cbs cfv cc cU cxcnvecc wcel cU
      csca cfv ccnfld cbs cU xcnvfield fveq2d cnfldbas eqtr4di $.
  $}

  ${
    $( The scalar selector ` norm ` gives ` abs ` . Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcnvscanm $p |- ( U e. NVecC -> ( norm ` ( Scalar ` U ) ) = abs ) $=
    cU cxcnvecc wcel cU csca cfv cnm cfv ccnfld cnm cfv cabs cU cxcnvecc wcel
      cU csca cfv ccnfld cnm cU xcnvfield fveq2d cnfldnm eqtr4di $.
  $}

  ${
    $( The scalar selector ` 0g ` gives ` 0 ` . Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcnvsca0 $p |- ( U e. NVecC -> ( 0g ` ( Scalar ` U ) ) = 0 ) $=
    cU cxcnvecc wcel cU csca cfv c0g cfv ccnfld c0g cfv cc0 cU cxcnvecc wcel cU
      csca cfv ccnfld c0g cU xcnvfield fveq2d cnfld0 eqtr4di $.
  $}

  ${
    $( The scalar selector ` 1r ` gives ` 1 ` . Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcnvsca1 $p |- ( U e. NVecC -> ( 1r ` ( Scalar ` U ) ) = 1 ) $=
    cU cxcnvecc wcel cU csca cfv cur cfv ccnfld cur cfv c1 cU cxcnvecc wcel cU
      csca cfv ccnfld cur cU xcnvfield fveq2d cnfld1 eqtr4di $.
  $}

  ${
    xcnvgcl.1 $e |- X = ( Base ` U ) $.
    xcnvgcl.2 $e |- G = ( +g ` U ) $.
    $( Closure law for the vector addition (group) operation of a normed
      complex vector space. (Contributed by NM, 23-Apr-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvgcl $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A G B ) e. X ) $=
    cU cxcnvecc wcel cU cgrp wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq
      cB.wceq cG co cX wcel cU xcnvgrp cX cG cU cA.wceq cB.wceq xcnvgcl.1
      xcnvgcl.2 grpcl syl3an1 $.
  $}

  ${
    xcnvcom.1 $e |- X = ( Base ` U ) $.
    xcnvcom.2 $e |- G = ( +g ` U ) $.
    $( The vector addition (group) operation is commutative. (Contributed by
      NM, 4-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnvcom $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A G B ) = ( B G A )
      ) $=
    cU cxcnvecc wcel cU cabl wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq
      cB.wceq cG co cB.wceq cA.wceq cG co wceq cU xcnvabl cX cG cU cA.wceq
      cB.wceq xcnvcom.1 xcnvcom.2 ablcom syl3an1 $.
  $}

  ${
    xcnvass.1 $e |- X = ( Base ` U ) $.
    xcnvass.2 $e |- G = ( +g ` U ) $.
    $( The vector addition (group) operation is associative. (Contributed by
      NM, 4-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnvass $p |- ( ( U e. NVecC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( ( A G
      B ) G C ) = ( A G ( B G C ) ) ) $=
    cU cxcnvecc wcel cU cgrp wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel
      w3a cA.wceq cB.wceq cG co cC cG co cA.wceq cB.wceq cC cG co cG co wceq cU
      xcnvgrp cX cG cU cA.wceq cB.wceq cC xcnvass.1 xcnvass.2 grpass sylan $.
  $}

  ${
    xcnvrcan.1 $e |- X = ( Base ` U ) $.
    xcnvrcan.2 $e |- G = ( +g ` U ) $.
    $( Right cancellation law for vector addition. (Contributed by NM,
      4-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvrcan $p |- ( ( U e. NVecC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( ( A
      G C ) = ( B G C ) <-> A = B ) ) $=
    cU cxcnvecc wcel cU cgrp wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel
      w3a cA.wceq cC cG co cB.wceq cC cG co wceq cA.wceq cB.wceq wceq wb cU
      xcnvgrp cX cG cU cA.wceq cB.wceq cC xcnvrcan.1 xcnvrcan.2 grprcan sylan
      $.
  $}

  ${
    xcnvzcl.1 $e |- X = ( Base ` U ) $.
    xcnvzcl.2 $e |- Z = ( 0g ` U ) $.
    $( Closure law for the zero vector of a normed complex vector space.
      (Contributed by NM, 27-Nov-2007.) (Revised by Mario Carneiro,
      21-Dec-2013.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvzcl $p |- ( U e. NVecC -> Z e. X ) $=
    cU cxcnvecc wcel cU cgrp wcel cZ cX wcel cU xcnvgrp cX cU cZ xcnvzcl.1
      xcnvzcl.2 grpidcl syl $.
  $}

  ${
    xcnv0rid.1 $e |- X = ( Base ` U ) $.
    xcnv0rid.2 $e |- G = ( +g ` U ) $.
    xcnv0rid.3 $e |- Z = ( 0g ` U ) $.
    $( The zero vector is a right identity element. (Contributed by NM,
      28-Nov-2007.) (Revised by Mario Carneiro, 21-Dec-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnv0rid $p |- ( ( U e. NVecC /\ A e. X ) -> ( A G Z ) = A ) $=
    cU cxcnvecc wcel cU cgrp wcel cA.wceq cX wcel cA.wceq cZ cG co cA.wceq wceq
      cU xcnvgrp cX cG cU cA.wceq cZ xcnv0rid.1 xcnv0rid.2 xcnv0rid.3 grprid
      sylan $.
  $}

  ${
    xcnv0lid.1 $e |- X = ( Base ` U ) $.
    xcnv0lid.2 $e |- G = ( +g ` U ) $.
    xcnv0lid.3 $e |- Z = ( 0g ` U ) $.
    $( The zero vector is a left identity element. (Contributed by NM,
      28-Nov-2007.) (Revised by Mario Carneiro, 21-Dec-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnv0lid $p |- ( ( U e. NVecC /\ A e. X ) -> ( Z G A ) = A ) $=
    cU cxcnvecc wcel cU cgrp wcel cA.wceq cX wcel cZ cA.wceq cG co cA.wceq wceq
      cU xcnvgrp cX cG cU cA.wceq cZ xcnv0lid.1 xcnv0lid.2 xcnv0lid.3 grplid
      sylan $.
  $}

  ${
    xcnvsid.1 $e |- X = ( Base ` U ) $.
    xcnvsid.2 $e |- S = ( .s ` U ) $.
    $( Identity element for the scalar product of a normed complex vector
      space. (Contributed by NM, 4-Dec-2007.) Prepared with AI assistance from
      OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvsid $p |- ( ( U e. NVecC /\ A e. X ) -> ( 1 S A ) = A ) $=
    cU cxcnvecc wcel cU cclm wcel cA.wceq cX wcel c1 cA.wceq cS co cA.wceq wceq
      cU xcnvclm cS cX cU cA.wceq xcnvsid.1 xcnvsid.2 clmvs1 sylan $.
  $}

  ${
    xcnvmf.1 $e |- X = ( Base ` U ) $.
    xcnvmf.2 $e |- M = ( -g ` U ) $.
    $( Mapping for the vector subtraction operation. (Contributed by NM,
      11-Sep-2007.) (Revised by Mario Carneiro, 23-Dec-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvmf $p |- ( U e. NVecC -> M : ( X X. X ) --> X ) $=
    cU cxcnvecc wcel cU cgrp wcel cX cX cxp cX cM wf cU xcnvgrp cX cU cM
      xcnvmf.1 xcnvmf.2 grpsubf syl $.
  $}

  ${
    xcnvmcl.1 $e |- X = ( Base ` U ) $.
    xcnvmcl.2 $e |- M = ( -g ` U ) $.
    $( Closure law for the vector subtraction operation of a normed complex
      vector space. (Contributed by NM, 11-Sep-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvmcl $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A M B ) e. X ) $=
    cU cxcnvecc wcel cU clmod wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq
      cB.wceq cM co cX wcel cU xcnvlm cM cX cU cA.wceq cB.wceq xcnvmcl.1
      xcnvmcl.2 lmodvsubcl syl3an1 $.
  $}

  ${
    xcnvf.1 $e |- X = ( Base ` U ) $.
    xcnvf.2 $e |- N = ( norm ` U ) $.
    $( Mapping for the norm function. (Contributed by NM, 11-Nov-2006.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnvf $p |- ( U e. NVecC -> N : X --> RR ) $=
    cU cxcnvecc wcel cU cngp wcel cX cr cN wf cU xcnvngp cU cN cX xcnvf.1
      xcnvf.2 nmf syl $.
  $}

  ${
    xcnvcl.1 $e |- X = ( Base ` U ) $.
    xcnvcl.2 $e |- N = ( norm ` U ) $.
    $( The norm of a normed complex vector space is a real number. (Contributed
      by NM, 24-Nov-2006.) Prepared with AI assistance from OpenAI Codex.
      (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvcl $p |- ( ( U e. NVecC /\ A e. X ) -> ( N ` A ) e. RR ) $=
    cU cxcnvecc wcel cU cngp wcel cA.wceq cX wcel cA.wceq cN cfv cr wcel cU
      xcnvngp cA.wceq cU cN cX xcnvcl.1 xcnvcl.2 nmcl sylan $.
  $}

  ${
    xcnvz0.1 $e |- Z = ( 0g ` U ) $.
    xcnvz0.2 $e |- N = ( norm ` U ) $.
    $( The norm of a zero vector is zero. (Contributed by NM, 24-Nov-2006.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnvz0 $p |- ( U e. NVecC -> ( N ` Z ) = 0 ) $=
    cU cxcnvecc wcel cU cngp wcel cZ cN cfv cc0 wceq cU xcnvngp cU cN cZ
      xcnvz0.2 xcnvz0.1 nm0 syl $.
  $}

  ${
    xcnvz.1 $e |- X = ( Base ` U ) $.
    xcnvz.2 $e |- Z = ( 0g ` U ) $.
    xcnvz.3 $e |- N = ( norm ` U ) $.
    $( The norm of a vector is zero iff the vector is zero. First part of
      Problem 2 of [Kreyszig] p. 64. (Contributed by NM, 24-Nov-2006.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnvz $p |- ( ( U e. NVecC /\ A e. X ) -> ( ( N ` A ) = 0 <-> A = Z ) ) $=
    cU cxcnvecc wcel cU cngp wcel cA.wceq cX wcel cA.wceq cN cfv cc0 wceq
      cA.wceq cZ wceq wb cU xcnvngp cA.wceq cU cN cX cZ xcnvz.1 xcnvz.3 xcnvz.2
      nmeq0 sylan $.
  $}

  ${
    xcnvtri.1 $e |- X = ( Base ` U ) $.
    xcnvtri.2 $e |- G = ( +g ` U ) $.
    xcnvtri.3 $e |- N = ( norm ` U ) $.
    $( Triangle inequality for the norm of a normed complex vector space.
      (Contributed by NM, 11-Nov-2006.) (Revised by Mario Carneiro,
      21-Dec-2013.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvtri $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( N ` ( A G B ) ) <_
      ( ( N ` A ) + ( N ` B ) ) ) $=
    cU cxcnvecc wcel cU cngp wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq
      cB.wceq cG co cN cfv cA.wceq cN cfv cB.wceq cN cfv caddc co cle wbr cU
      xcnvngp cA.wceq cB.wceq cG cU cN cX xcnvtri.1 xcnvtri.3 xcnvtri.2 nmtri
      syl3an1 $.
  $}

  ${
    xcnvge0.1 $e |- X = ( Base ` U ) $.
    xcnvge0.2 $e |- N = ( norm ` U ) $.
    $( The norm of a normed complex vector space is nonnegative. Second part of
      Problem 2 of [Kreyszig] p. 64. (Contributed by NM, 28-Nov-2006.) (Proof
      shortened by AV, 10-Jul-2022.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvge0 $p |- ( ( U e. NVecC /\ A e. X ) -> 0 <_ ( N ` A ) ) $=
    cU cxcnvecc wcel cU cngp wcel cA.wceq cX wcel cc0 cA.wceq cN cfv cle wbr cU
      xcnvngp cA.wceq cU cN cX xcnvge0.1 xcnvge0.2 nmge0 sylan $.
  $}

  ${
    xcnvadd32.1 $e |- X = ( Base ` U ) $.
    xcnvadd32.2 $e |- G = ( +g ` U ) $.
    $( Commutative/associative law for vector addition. (Contributed by NM,
      27-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvadd32 $p |- ( ( U e. NVecC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( ( A
      G B ) G C ) = ( ( A G C ) G B ) ) $=
    cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a wa cX cG cU
      cA.wceq cB.wceq cC xcnvadd32.1 xcnvadd32.2 cU cxcnvecc wcel cA.wceq cX
      wcel cB.wceq cX wcel cC cX wcel w3a wa cU cxcnvecc wcel cU cabl wcel cU
      cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a simpl cU
      xcnvabl syl cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel
      w3a wa cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a cA.wceq cX wcel cU
      cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a simpr
      cA.wceq cX wcel cB.wceq cX wcel cC cX wcel simp1 syl cU cxcnvecc wcel
      cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a wa cA.wceq cX wcel cB.wceq
      cX wcel cC cX wcel w3a cB.wceq cX wcel cU cxcnvecc wcel cA.wceq cX wcel
      cB.wceq cX wcel cC cX wcel w3a simpr cA.wceq cX wcel cB.wceq cX wcel cC
      cX wcel simp2 syl cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX
      wcel w3a wa cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a cC cX wcel cU
      cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a simpr
      cA.wceq cX wcel cB.wceq cX wcel cC cX wcel simp3 syl abl32 $.
  $}

  ${
    xcnvscl.1 $e |- X = ( Base ` U ) $.
    xcnvscl.2 $e |- S = ( .s ` U ) $.
    $( Closure law for the scalar product operation of a normed complex vector
      space. (Contributed by NM, 1-Feb-2007.) Prepared with AI assistance from
      OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvscl $p |- ( ( U e. NVecC /\ A e. CC /\ B e. X ) -> ( A S B ) e. X ) $=
    cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel w3a cU cclm wcel cA.wceq
      cU csca cfv cbs cfv wcel cB.wceq cX wcel cA.wceq cB.wceq cS co cX wcel cU
      cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel w3a cU cxcnvecc wcel cU
      cclm wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel simp1 cU
      xcnvclm syl cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel w3a cA.wceq
      cU csca cfv cbs cfv wcel cA.wceq cc wcel cU cxcnvecc wcel cA.wceq cc wcel
      cB.wceq cX wcel simp2 cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel
      w3a cU csca cfv cbs cfv cc cA.wceq cU cxcnvecc wcel cA.wceq cc wcel
      cB.wceq cX wcel w3a cU cxcnvecc wcel cU csca cfv cbs cfv cc wceq cU
      cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel simp1 cU xcnvscabas syl
      eleq2d mpbird cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel simp3
      cA.wceq cS cU csca cfv cU csca cfv cbs cfv cX cU cB.wceq xcnvscl.1 cU
      csca cfv eqid xcnvscl.2 cU csca cfv cbs cfv eqid clmvscl syl3anc $.
  $}

  ${
    xcnvsass.1 $e |- X = ( Base ` U ) $.
    xcnvsass.2 $e |- S = ( .s ` U ) $.
    $( Associative law for the scalar product of a normed complex vector space.
      (Contributed by NM, 17-Nov-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvsass $p |- ( ( U e. NVecC /\ ( A e. CC /\ B e. CC /\ C e. X ) ) -> ( (
      A x. B ) S C ) = ( A S ( B S C ) ) ) $=
    cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a wa cU cclm
      wcel cA.wceq cU csca cfv cbs cfv wcel cB.wceq cU csca cfv cbs cfv wcel cC
      cX wcel w3a cA.wceq cB.wceq cmul co cC cS co cA.wceq cB.wceq cC cS co cS
      co wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a
      wa cU cxcnvecc wcel cU cclm wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq
      cc wcel cC cX wcel w3a simpl cU xcnvclm syl cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cc wcel cC cX wcel w3a wa cA.wceq cU csca cfv cbs cfv wcel
      cB.wceq cU csca cfv cbs cfv wcel cC cX wcel cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cc wcel cC cX wcel w3a wa cA.wceq cU csca cfv cbs cfv wcel
      cA.wceq cc wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX
      wcel w3a wa cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a cA.wceq cc
      wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a
      simpr cA.wceq cc wcel cB.wceq cc wcel cC cX wcel simp1 syl cU cxcnvecc
      wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a wa cU csca cfv cbs
      cfv cc cA.wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX
      wcel w3a wa cU cxcnvecc wcel cU csca cfv cbs cfv cc wceq cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a simpl cU xcnvscabas syl
      eleq2d mpbird cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel
      w3a wa cB.wceq cU csca cfv cbs cfv wcel cB.wceq cc wcel cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a wa cA.wceq cc wcel cB.wceq
      cc wcel cC cX wcel w3a cB.wceq cc wcel cU cxcnvecc wcel cA.wceq cc wcel
      cB.wceq cc wcel cC cX wcel w3a simpr cA.wceq cc wcel cB.wceq cc wcel cC
      cX wcel simp2 syl cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX
      wcel w3a wa cU csca cfv cbs cfv cc cB.wceq cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cc wcel cC cX wcel w3a wa cU cxcnvecc wcel cU csca cfv cbs
      cfv cc wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel
      w3a simpl cU xcnvscabas syl eleq2d mpbird cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cc wcel cC cX wcel w3a wa cA.wceq cc wcel cB.wceq cc wcel cC
      cX wcel w3a cC cX wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel
      cC cX wcel w3a simpr cA.wceq cc wcel cB.wceq cc wcel cC cX wcel simp3 syl
      3jca cA.wceq cB.wceq cS cU csca cfv cU csca cfv cbs cfv cX cU cC
      xcnvsass.1 cU csca cfv eqid xcnvsass.2 cU csca cfv cbs cfv eqid clmvsass
      syl2anc $.
  $}

  ${
    xcnvdi.1 $e |- X = ( Base ` U ) $.
    xcnvdi.2 $e |- G = ( +g ` U ) $.
    xcnvdi.3 $e |- S = ( .s ` U ) $.
    $( Distributive law for the scalar product of a complex vector space.
      (Contributed by NM, 4-Dec-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvdi $p |- ( ( U e. NVecC /\ ( A e. CC /\ B e. X /\ C e. X ) ) -> ( A S (
      B G C ) ) = ( ( A S B ) G ( A S C ) ) ) $=
    cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a wa cU cclm
      wcel cA.wceq cU csca cfv cbs cfv wcel cB.wceq cX wcel cC cX wcel w3a
      cA.wceq cB.wceq cC cG co cS co cA.wceq cB.wceq cS co cA.wceq cC cS co cG
      co wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a
      wa cU cxcnvecc wcel cU cclm wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq
      cX wcel cC cX wcel w3a simpl cU xcnvclm syl cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cX wcel cC cX wcel w3a wa cA.wceq cU csca cfv cbs cfv wcel
      cB.wceq cX wcel cC cX wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX
      wcel cC cX wcel w3a wa cA.wceq cU csca cfv cbs cfv wcel cA.wceq cc wcel
      cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a wa
      cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a cA.wceq cc wcel cU
      cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a simpr
      cA.wceq cc wcel cB.wceq cX wcel cC cX wcel simp1 syl cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a wa cU csca cfv cbs cfv cc
      cA.wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a
      wa cU cxcnvecc wcel cU csca cfv cbs cfv cc wceq cU cxcnvecc wcel cA.wceq
      cc wcel cB.wceq cX wcel cC cX wcel w3a simpl cU xcnvscabas syl eleq2d
      mpbird cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a wa
      cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a cB.wceq cX wcel cU
      cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a simpr
      cA.wceq cc wcel cB.wceq cX wcel cC cX wcel simp2 syl cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cX wcel cC cX wcel w3a wa cA.wceq cc wcel cB.wceq
      cX wcel cC cX wcel w3a cC cX wcel cU cxcnvecc wcel cA.wceq cc wcel
      cB.wceq cX wcel cC cX wcel w3a simpr cA.wceq cc wcel cB.wceq cX wcel cC
      cX wcel simp3 syl 3jca cA.wceq cG cS cU csca cfv cU csca cfv cbs cfv cX
      cU cB.wceq cC xcnvdi.1 cU csca cfv eqid xcnvdi.3 cU csca cfv cbs cfv eqid
      xcnvdi.2 clmvsdi syl2anc $.
  $}

  ${
    xcnvdir.1 $e |- X = ( Base ` U ) $.
    xcnvdir.2 $e |- G = ( +g ` U ) $.
    xcnvdir.3 $e |- S = ( .s ` U ) $.
    $( Distributive law for the scalar product of a complex vector space.
      (Contributed by NM, 4-Dec-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvdir $p |- ( ( U e. NVecC /\ ( A e. CC /\ B e. CC /\ C e. X ) ) -> ( ( A
      + B ) S C ) = ( ( A S C ) G ( B S C ) ) ) $=
    cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a wa cU cclm
      wcel cA.wceq cU csca cfv cbs cfv wcel cB.wceq cU csca cfv cbs cfv wcel cC
      cX wcel w3a cA.wceq cB.wceq caddc co cC cS co cA.wceq cC cS co cB.wceq cC
      cS co cG co wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX
      wcel w3a wa cU cxcnvecc wcel cU cclm wcel cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cc wcel cC cX wcel w3a simpl cU xcnvclm syl cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a wa cA.wceq cU csca cfv cbs
      cfv wcel cB.wceq cU csca cfv cbs cfv wcel cC cX wcel cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a wa cA.wceq cU csca cfv cbs
      cfv wcel cA.wceq cc wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel
      cC cX wcel w3a wa cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a cA.wceq
      cc wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a
      simpr cA.wceq cc wcel cB.wceq cc wcel cC cX wcel simp1 syl cU cxcnvecc
      wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a wa cU csca cfv cbs
      cfv cc cA.wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX
      wcel w3a wa cU cxcnvecc wcel cU csca cfv cbs cfv cc wceq cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a simpl cU xcnvscabas syl
      eleq2d mpbird cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel
      w3a wa cB.wceq cU csca cfv cbs cfv wcel cB.wceq cc wcel cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cc wcel cC cX wcel w3a wa cA.wceq cc wcel cB.wceq
      cc wcel cC cX wcel w3a cB.wceq cc wcel cU cxcnvecc wcel cA.wceq cc wcel
      cB.wceq cc wcel cC cX wcel w3a simpr cA.wceq cc wcel cB.wceq cc wcel cC
      cX wcel simp2 syl cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX
      wcel w3a wa cU csca cfv cbs cfv cc cB.wceq cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cc wcel cC cX wcel w3a wa cU cxcnvecc wcel cU csca cfv cbs
      cfv cc wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel cC cX wcel
      w3a simpl cU xcnvscabas syl eleq2d mpbird cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cc wcel cC cX wcel w3a wa cA.wceq cc wcel cB.wceq cc wcel cC
      cX wcel w3a cC cX wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cc wcel
      cC cX wcel w3a simpr cA.wceq cc wcel cB.wceq cc wcel cC cX wcel simp3 syl
      3jca cG cA.wceq cB.wceq cS cU csca cfv cU csca cfv cbs cfv cX cU cC
      xcnvdir.1 cU csca cfv eqid xcnvdir.3 cU csca cfv cbs cfv eqid xcnvdir.2
      clmvsdir syl2anc $.
  $}

  ${
    xcnvsz.1 $e |- S = ( .s ` U ) $.
    xcnvsz.2 $e |- Z = ( 0g ` U ) $.
    $( Anything times the zero vector is the zero vector. (Contributed by NM,
      28-Nov-2007.) (Revised by Mario Carneiro, 21-Dec-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvsz $p |- ( ( U e. NVecC /\ A e. CC ) -> ( A S Z ) = Z ) $=
    cU cxcnvecc wcel cA.wceq cc wcel wa cU clmod wcel cA.wceq cU csca cfv cbs
      cfv wcel cA.wceq cZ cS co cZ wceq cU cxcnvecc wcel cA.wceq cc wcel wa cU
      cxcnvecc wcel cU clmod wcel cU cxcnvecc wcel cA.wceq cc wcel simpl cU
      xcnvlm syl cU cxcnvecc wcel cA.wceq cc wcel wa cA.wceq cU csca cfv cbs
      cfv wcel cA.wceq cc wcel cU cxcnvecc wcel cA.wceq cc wcel simpr cU
      cxcnvecc wcel cA.wceq cc wcel wa cU csca cfv cbs cfv cc cA.wceq cU
      cxcnvecc wcel cA.wceq cc wcel wa cU cxcnvecc wcel cU csca cfv cbs cfv cc
      wceq cU cxcnvecc wcel cA.wceq cc wcel simpl cU xcnvscabas syl eleq2d
      mpbird cS cU csca cfv cU csca cfv cbs cfv cU cA.wceq cZ cU csca cfv eqid
      xcnvsz.1 cU csca cfv cbs cfv eqid xcnvsz.2 lmodvs0 syl2anc $.
  $}

  ${
    xcnv0.1 $e |- X = ( Base ` U ) $.
    xcnv0.2 $e |- S = ( .s ` U ) $.
    xcnv0.3 $e |- Z = ( 0g ` U ) $.
    $( Zero times a vector is the zero vector. (Contributed by NM,
      27-Nov-2007.) (Revised by Mario Carneiro, 21-Dec-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnv0 $p |- ( ( U e. NVecC /\ A e. X ) -> ( 0 S A ) = Z ) $=
    cU cxcnvecc wcel cA.wceq cX wcel wa cU csca cfv c0g cfv cA.wceq cS co cc0
      cA.wceq cS co cZ cU cxcnvecc wcel cA.wceq cX wcel wa cU csca cfv c0g cfv
      cc0 cA.wceq cS cU cxcnvecc wcel cA.wceq cX wcel wa cU cxcnvecc wcel cU
      csca cfv c0g cfv cc0 wceq cU cxcnvecc wcel cA.wceq cX wcel simpl cU
      xcnvsca0 syl oveq1d cU cxcnvecc wcel cU clmod wcel cA.wceq cX wcel cU
      csca cfv c0g cfv cA.wceq cS co cZ wceq cU xcnvlm cS cU csca cfv cU csca
      cfv c0g cfv cX cU cA.wceq cZ xcnv0.1 cU csca cfv eqid xcnv0.2 cU csca cfv
      c0g cfv eqid xcnv0.3 lmod0vs sylan eqtr3d $.
  $}

  ${
    xcnvs.1 $e |- X = ( Base ` U ) $.
    xcnvs.2 $e |- S = ( .s ` U ) $.
    xcnvs.3 $e |- N = ( norm ` U ) $.
    $( Proportionality property of the norm of a scalar product in a normed
      complex vector space. (Contributed by NM, 11-Nov-2006.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvs $p |- ( ( U e. NVecC /\ A e. CC /\ B e. X ) -> ( N ` ( A S B ) ) = (
      ( abs ` A ) x. ( N ` B ) ) ) $=
    cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel w3a cA.wceq cB.wceq cS co
      cN cfv cA.wceq cU csca cfv cnm cfv cfv cB.wceq cN cfv cmul co cA.wceq
      cabs cfv cB.wceq cN cfv cmul co cU cxcnvecc wcel cA.wceq cc wcel cB.wceq
      cX wcel w3a cU cnlm wcel cA.wceq cU csca cfv cbs cfv wcel cB.wceq cX wcel
      cA.wceq cB.wceq cS co cN cfv cA.wceq cU csca cfv cnm cfv cfv cB.wceq cN
      cfv cmul co wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel w3a cU
      cxcnvecc wcel cU cnlm wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX
      wcel simp1 cU xcnvnlm syl cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX
      wcel w3a cA.wceq cU csca cfv cbs cfv wcel cA.wceq cc wcel cU cxcnvecc
      wcel cA.wceq cc wcel cB.wceq cX wcel simp2 cU cxcnvecc wcel cA.wceq cc
      wcel cB.wceq cX wcel w3a cU csca cfv cbs cfv cc cA.wceq cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cX wcel w3a cU cxcnvecc wcel cU csca cfv cbs cfv
      cc wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel simp1 cU
      xcnvscabas syl eleq2d mpbird cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX
      wcel simp3 cU csca cfv cnm cfv cS cU csca cfv cU csca cfv cbs cfv cN cX
      cU cA.wceq cB.wceq xcnvs.1 xcnvs.3 xcnvs.2 cU csca cfv eqid cU csca cfv
      cbs cfv eqid cU csca cfv cnm cfv eqid nmvs syl3anc cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cX wcel w3a cA.wceq cU csca cfv cnm cfv cfv
      cA.wceq cabs cfv cB.wceq cN cfv cmul cU cxcnvecc wcel cA.wceq cc wcel
      cB.wceq cX wcel w3a cA.wceq cU csca cfv cnm cfv cabs cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cX wcel w3a cU cxcnvecc wcel cU csca cfv cnm cfv
      cabs wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel simp1 cU
      xcnvscanm syl fveq1d oveq1d eqtrd $.
  $}

  ${
    xcnvmval.1 $e |- X = ( Base ` U ) $.
    xcnvmval.2 $e |- G = ( +g ` U ) $.
    xcnvmval.3 $e |- S = ( .s ` U ) $.
    xcnvmval.4 $e |- M = ( -g ` U ) $.
    $( Value of vector subtraction on a normed complex vector space.
      (Contributed by NM, 11-Sep-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvmval $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A M B ) = ( A G (
      -u 1 S B ) ) ) $=
    cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel w3a cA.wceq cB.wceq cM co
      cA.wceq cU csca cfv cur cfv cU csca cfv cminusg cfv cfv cB.wceq cS co cG
      co cA.wceq c1 cneg cB.wceq cS co cG co cU cxcnvecc wcel cU clmod wcel
      cA.wceq cX wcel cB.wceq cX wcel cA.wceq cB.wceq cM co cA.wceq cU csca cfv
      cur cfv cU csca cfv cminusg cfv cfv cB.wceq cS co cG co wceq cU xcnvlm
      cA.wceq cB.wceq cG cS cU csca cfv cur cfv cU csca cfv cM cU csca cfv
      cminusg cfv cX cU xcnvmval.1 xcnvmval.2 xcnvmval.4 cU csca cfv eqid
      xcnvmval.3 cU csca cfv cminusg cfv eqid cU csca cfv cur cfv eqid
      lmodvsubval2 syl3an1 cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel w3a
      cU csca cfv cur cfv cU csca cfv cminusg cfv cfv cB.wceq cS co c1 cneg
      cB.wceq cS co cA.wceq cG cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel
      w3a cU csca cfv cur cfv cU csca cfv cminusg cfv cfv c1 cneg cB.wceq cS cU
      cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel w3a cU cxcnvecc wcel cU
      csca cfv cur cfv cU csca cfv cminusg cfv cfv c1 cneg wceq cU cxcnvecc
      wcel cA.wceq cX wcel cB.wceq cX wcel simp1 cU cxcnvecc wcel cU csca cfv
      cur cfv cU csca cfv cminusg cfv cfv c1 ccnfld cminusg cfv cfv c1 cneg cU
      cxcnvecc wcel cU csca cfv cur cfv c1 cU csca cfv cminusg cfv ccnfld
      cminusg cfv cU cxcnvecc wcel cU csca cfv ccnfld cminusg cU xcnvfield
      fveq2d cU xcnvsca1 fveq12d c1 cc wcel c1 ccnfld cminusg cfv cfv c1 cneg
      wceq c1 1re recni c1 cnfldneg ax-mp eqtrdi syl oveq1d oveq2d eqtrd $.
  $}

  ${
    xcnvgf.1 $e |- X = ( Base ` U ) $.
    xcnvgf.2 $e |- G = ( +f ` U ) $.
    $( Addition restricted to the vector carrier is a binary function. Prepared
      with AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xcnvgf $p |- ( U e. NVecC -> G : ( X X. X ) --> X ) $=
    cU cxcnvecc wcel cU cgrp wcel cX cX cxp cX cG wf cU xcnvgrp cX cG cU
      xcnvgf.1 xcnvgf.2 grpplusf syl $.
  $}

  ${
    xcnvsf.1 $e |- X = ( Base ` U ) $.
    xcnvsf.2 $e |- S = ( .sf ` U ) $.
    $( The domain of restricted scalar multiplication is the product of the
      complex numbers and the vector carrier. Prepared with AI assistance from
      OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcnvsf $p |- ( U e. NVecC -> S : ( CC X. X ) --> X ) $=
    cU cxcnvecc wcel cU csca cfv cbs cfv cX cxp cX cS wf cc cX cxp cX cS wf cU
      cxcnvecc wcel cU clmod wcel cU csca cfv cbs cfv cX cxp cX cS wf cU xcnvlm
      cX cS cU csca cfv cU csca cfv cbs cfv cU xcnvsf.1 cU csca cfv eqid cU
      csca cfv cbs cfv eqid xcnvsf.2 lmodscaf syl cU cxcnvecc wcel cU csca cfv
      cbs cfv cX cxp cc cX cxp cX cS cU cxcnvecc wcel cU csca cfv cbs cfv cc cX
      cU xcnvscabas xpeq1d feq2d mpbid $.
  $}

  ${
    $d G x $.
    $d G y $.
    $d U x $.
    $d U y $.
    $d X x $.
    $d X y $.
    $d x y $.
    xcnvmfval.1 $e |- X = ( Base ` U ) $.
    xcnvmfval.2 $e |- G = ( +g ` U ) $.
    xcnvmfval.3 $e |- S = ( .s ` U ) $.
    xcnvmfval.4 $e |- M = ( -g ` U ) $.
    $( Subtraction as a binary function, using the scalar negative one.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xcnvmfval $p |- ( U e. NVecC -> M = ( x e. X , y e. X |-> ( x G ( -u 1 S y
      ) ) ) ) $=
    cU cxcnvecc wcel cM vx.wal cX cX vy.tru vx.wal cv vy.tru cv cU cminusg cfv
      cfv cG co cmpo vx.wal cX cX vy.tru vx.wal cv c1 cneg vy.tru cv cS co cG
      co cmpo vx.wal cX vy.tru cG cU cU cminusg cfv cM xcnvmfval.1 xcnvmfval.2
      cU cminusg cfv eqid xcnvmfval.4 grpsubfval cU cxcnvecc wcel vx.wal cX cX
      vy.tru vx.wal cv vy.tru cv cU cminusg cfv cfv cG co vx.wal cv c1 cneg
      vy.tru cv cS co cG co cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX
      wcel w3a vx.wal cv vy.tru cv cM co vx.wal cv vy.tru cv cU cminusg cfv cfv
      cG co vx.wal cv c1 cneg vy.tru cv cS co cG co vx.wal cv cX wcel vy.tru cv
      cX wcel vx.wal cv vy.tru cv cM co vx.wal cv vy.tru cv cU cminusg cfv cfv
      cG co wceq cU cxcnvecc wcel cX cG cU cU cminusg cfv cM vx.wal cv vy.tru
      cv xcnvmfval.1 xcnvmfval.2 cU cminusg cfv eqid xcnvmfval.4 grpsubval
      3adant1 vx.wal cv vy.tru cv cS cU cG cM cX xcnvmfval.1 xcnvmfval.2
      xcnvmfval.3 xcnvmfval.4 xcnvmval eqtr3d mpoeq3dva eqtrid $.
  $}


  ${
    xcnvpncan2.1 $e |- X = ( Base ` U ) $.
    xcnvpncan2.2 $e |- G = ( +g ` U ) $.
    xcnvpncan2.3 $e |- M = ( -g ` U ) $.
    $( Cancellation law for vector subtraction. (Contributed by NM,
      27-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvpncan2 $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( ( A G B ) M A )
      = B ) $=
    cU cxcnvecc wcel cU cabl wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq
      cB.wceq cG co cA.wceq cM co cB.wceq wceq cU xcnvabl cX cG cU cM cA.wceq
      cB.wceq xcnvpncan2.1 xcnvpncan2.2 xcnvpncan2.3 ablpncan2 syl3an1 $.
  $}

  ${
    xcnvrinv.1 $e |- X = ( Base ` U ) $.
    xcnvrinv.2 $e |- G = ( +g ` U ) $.
    xcnvrinv.3 $e |- S = ( .s ` U ) $.
    xcnvrinv.4 $e |- Z = ( 0g ` U ) $.
    $( A vector minus itself. (Contributed by NM, 4-Dec-2007.) (Revised by
      Mario Carneiro, 21-Dec-2013.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvrinv $p |- ( ( U e. NVecC /\ A e. X ) -> ( A G ( -u 1 S A ) ) = Z ) $=
    cU cxcnvecc wcel cA.wceq cX wcel wa cA.wceq cA.wceq cU csg cfv co cA.wceq
      c1 cneg cA.wceq cS co cG co cZ cU cxcnvecc wcel cA.wceq cX wcel wa cU
      cxcnvecc wcel cA.wceq cX wcel cA.wceq cX wcel cA.wceq cA.wceq cU csg cfv
      co cA.wceq c1 cneg cA.wceq cS co cG co wceq cU cxcnvecc wcel cA.wceq cX
      wcel simpl cU cxcnvecc wcel cA.wceq cX wcel simpr cU cxcnvecc wcel
      cA.wceq cX wcel simpr cA.wceq cA.wceq cS cU cG cU csg cfv cX xcnvrinv.1
      xcnvrinv.2 xcnvrinv.3 cU csg cfv eqid xcnvmval syl3anc cU cxcnvecc wcel
      cU cgrp wcel cA.wceq cX wcel cA.wceq cA.wceq cU csg cfv co cZ wceq cU
      xcnvgrp cX cU cU csg cfv cA.wceq cZ xcnvrinv.1 xcnvrinv.4 cU csg cfv eqid
      grpsubid sylan eqtr3d $.
  $}

  ${
    xcnv2.1 $e |- X = ( Base ` U ) $.
    xcnv2.2 $e |- G = ( +g ` U ) $.
    xcnv2.3 $e |- S = ( .s ` U ) $.
    $( A vector plus itself is two times the vector. (Contributed by NM,
      9-Feb-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnv2 $p |- ( ( U e. NVecC /\ A e. X ) -> ( A G A ) = ( 2 S A ) ) $=
    cU cxcnvecc wcel cU cclm wcel cA.wceq cX wcel cA.wceq cA.wceq cG co c2
      cA.wceq cS co wceq cU xcnvclm cA.wceq cG cS cX cU xcnv2.1 xcnv2.3 xcnv2.2
      clmvs2 sylan $.
  $}

  ${
    xcnvadd4.1 $e |- X = ( Base ` U ) $.
    xcnvadd4.2 $e |- G = ( +g ` U ) $.
    $( Rearrangement of 4 terms in a vector sum. (Contributed by NM,
      8-Feb-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvadd4 $p |- ( ( U e. NVecC /\ ( A e. X /\ B e. X ) /\ ( C e. X /\ D e. X
      ) ) -> ( ( A G B ) G ( C G D ) ) = ( ( A G C ) G ( B G D ) ) ) $=
    cU cxcnvecc wcel cU clmod wcel cA.wceq cX wcel cB.wceq cX wcel wa cC cX
      wcel cD cX wcel wa cA.wceq cB.wceq cG co cC cD cG co cG co cA.wceq cC cG
      co cB.wceq cD cG co cG co wceq cU xcnvlm cG cD cX cU cA.wceq cB.wceq cC
      xcnvadd4.1 xcnvadd4.2 lmod4 syl3an1 $.
  $}

  ${
    xcnvaddsub.1 $e |- X = ( Base ` U ) $.
    xcnvaddsub.2 $e |- G = ( +g ` U ) $.
    xcnvaddsub.3 $e |- M = ( -g ` U ) $.
    $( Commutative/associative law for vector addition and subtraction.
      (Contributed by NM, 24-Jan-2008.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvaddsub $p |- ( ( U e. NVecC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( (
      A G B ) M C ) = ( ( A M C ) G B ) ) $=
    cU cxcnvecc wcel cU cabl wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel
      w3a cA.wceq cB.wceq cG co cC cM co cA.wceq cC cM co cB.wceq cG co wceq cU
      xcnvabl cX cG cU cM cA.wceq cB.wceq cC xcnvaddsub.1 xcnvaddsub.2
      xcnvaddsub.3 abladdsub sylan $.
  $}

  ${
    xcnvnegneg.1 $e |- X = ( Base ` U ) $.
    xcnvnegneg.2 $e |- S = ( .s ` U ) $.
    $( Double negative of a vector. (Contributed by NM, 4-Dec-2007.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnvnegneg $p |- ( ( U e. NVecC /\ A e. X ) -> ( -u 1 S ( -u 1 S A ) ) = A
      ) $=
    cU cxcnvecc wcel cU cclm wcel cA.wceq cX wcel c1 cneg c1 cneg cA.wceq cS co
      cS co cA.wceq wceq cU xcnvclm cA.wceq cU cplusg cfv cS cX cU xcnvnegneg.1
      xcnvnegneg.2 cU cplusg cfv eqid clmnegneg sylan $.
  $}

  ${
    xcnvnnncan1.1 $e |- X = ( Base ` U ) $.
    xcnvnnncan1.2 $e |- M = ( -g ` U ) $.
    $( Cancellation law for vector subtraction. ( ~ nnncan1 analog.)
      (Contributed by NM, 7-Mar-2008.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvnnncan1 $p |- ( ( U e. NVecC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( (
      A M B ) M ( A M C ) ) = ( C M B ) ) $=
    cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a wa cX cU cM
      cA.wceq cB.wceq cC xcnvnnncan1.1 xcnvnnncan1.2 cU cxcnvecc wcel cA.wceq
      cX wcel cB.wceq cX wcel cC cX wcel w3a wa cU cxcnvecc wcel cU cabl wcel
      cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a simpl cU
      xcnvabl syl cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel
      w3a wa cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a cA.wceq cX wcel cU
      cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a simpr
      cA.wceq cX wcel cB.wceq cX wcel cC cX wcel simp1 syl cU cxcnvecc wcel
      cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a wa cA.wceq cX wcel cB.wceq
      cX wcel cC cX wcel w3a cB.wceq cX wcel cU cxcnvecc wcel cA.wceq cX wcel
      cB.wceq cX wcel cC cX wcel w3a simpr cA.wceq cX wcel cB.wceq cX wcel cC
      cX wcel simp2 syl cU cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX
      wcel w3a wa cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a cC cX wcel cU
      cxcnvecc wcel cA.wceq cX wcel cB.wceq cX wcel cC cX wcel w3a simpr
      cA.wceq cX wcel cB.wceq cX wcel cC cX wcel simp3 syl ablnnncan1 $.
  $}

  ${
    xcnvscom.1 $e |- X = ( Base ` U ) $.
    xcnvscom.2 $e |- S = ( .s ` U ) $.
    $( Commutative law for the scalar product of a normed complex vector space.
      (Contributed by NM, 14-Feb-2008.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvscom $p |- ( ( U e. NVecC /\ ( A e. CC /\ B e. CC /\ C e. X ) ) -> ( A
      S ( B S C ) ) = ( B S ( A S C ) ) ) $=
    ( cxcnvecc wcel cc w3a wa cmul co wceq mulcom oveq1d 3adant3 adantl
      xcnvsass 3ancoma sylan2b 3eqtr3d )
      EIJZAKJZBKJZCFJZLZMABNOZCDOZBANOZCDOZABCDODOBACDODOZUIUKUMPZUEUFUGUOUHUFU
      GMUJULCDABQRSTABCDEFGHUAUIUEUGUFUHLUMUNPUFUGUHUBBACDEFGHUAUCUD $.
  $}

  ${
    xcnvmval2.1 $e |- X = ( Base ` U ) $.
    xcnvmval2.2 $e |- G = ( +g ` U ) $.
    xcnvmval2.3 $e |- S = ( .s ` U ) $.
    xcnvmval2.4 $e |- M = ( -g ` U ) $.
    $( Value of vector subtraction on a normed complex vector space.
      (Contributed by Mario Carneiro, 19-Nov-2013.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvmval2 $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A M B ) = ( ( -u
      1 S B ) G A ) ) $=
    ( cxcnvecc wcel w3a co c1 cneg xcnvmval wceq cc neg1cn xcnvscl mp3an2
      3adant2 xcnvcom syld3an3 eqtrd )
      DLMZAGMZBGMZNABFOAPQZBCOZEOZULAEOZABCDEFGHIJKRUHUIUJULGMZUMUNSUHUJUOUIUHU
      KTMUJUOUAUKBCDGHJUBUCUDAULDEGHIUEUFUG $.
  $}

  ${
    xcnvmdi.1 $e |- X = ( Base ` U ) $.
    xcnvmdi.2 $e |- M = ( -g ` U ) $.
    xcnvmdi.3 $e |- S = ( .s ` U ) $.
    $( Distributive law for scalar product over subtraction. (Contributed by
      NM, 14-Feb-2008.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnvmdi $p |- ( ( U e. NVecC /\ ( A e. CC /\ B e. X /\ C e. X ) ) -> ( A S
      ( B M C ) ) = ( ( A S B ) M ( A S C ) ) ) $=
    ( cxcnvecc wcel cc w3a wa c1 cneg co cplusg cfv wceq simpr1 simpr2 neg1cn
      xcnvscl mp3an2 3ad2antr3 3jca eqid xcnvdi syldan xcnvscom mp3anr2
      3adantr2 oveq2d eqtrd xcnvmval 3adant3r1 simpl 3adant3r3 3adant3r2
      syl3anc 3eqtr4d )
      EKLZAMLZBGLZCGLZNZOZABPQZCDRZESTZRZDRZABDRZVJACDRZDRZVLRZABCFRZDRVOVPFRZV
      IVNVOAVKDRZVLRZVRVDVHVEVFVKGLZNVNWBUAVIVEVFWCVDVEVFVGUBVDVEVFVGUCVDVEVGWC
      VFVDVJMLZVGWCUDVJCDEGHJUEUFUGUHABVKDEVLGHVLUIZJUJUKVIWAVQVOVLVDVEVGWAVQUA
      ZVFVDVEWDVGWFUDAVJCDEGHJULUMUNUOUPVIVSVMADVDVFVGVSVMUAVEBCDEVLFGHWEJIUQUR
      UOVIVDVOGLZVPGLZVTVRUAVDVHUSVDVEVFWGVGABDEGHJUEUTVDVEVGWHVFACDEGHJUEVAVOV
      PDEVLFGHWEJIUQVBVC $.
  $}

  ${
    xcnvlinv.1 $e |- X = ( Base ` U ) $.
    xcnvlinv.2 $e |- G = ( +g ` U ) $.
    xcnvlinv.3 $e |- S = ( .s ` U ) $.
    xcnvlinv.4 $e |- Z = ( 0g ` U ) $.
    $( Minus a vector plus itself. (Contributed by NM, 4-Dec-2007.) (Revised by
      Mario Carneiro, 21-Dec-2013.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvlinv $p |- ( ( U e. NVecC /\ A e. X ) -> ( ( -u 1 S A ) G A ) = Z ) $=
    cU cxcnvecc wcel cA.wceq cX wcel wa cA.wceq cA.wceq cU csg cfv co c1 cneg
      cA.wceq cS co cA.wceq cG co cZ cU cxcnvecc wcel cA.wceq cX wcel wa cU
      cxcnvecc wcel cA.wceq cX wcel cA.wceq cX wcel cA.wceq cA.wceq cU csg cfv
      co c1 cneg cA.wceq cS co cA.wceq cG co wceq cU cxcnvecc wcel cA.wceq cX
      wcel simpl cU cxcnvecc wcel cA.wceq cX wcel simpr cU cxcnvecc wcel
      cA.wceq cX wcel simpr cA.wceq cA.wceq cS cU cG cU csg cfv cX xcnvlinv.1
      xcnvlinv.2 xcnvlinv.3 cU csg cfv eqid xcnvmval2 syl3anc cU cxcnvecc wcel
      cU cgrp wcel cA.wceq cX wcel cA.wceq cA.wceq cU csg cfv co cZ wceq cU
      xcnvgrp cX cU cU csg cfv cA.wceq cZ xcnvlinv.1 xcnvlinv.4 cU csg cfv eqid
      grpsubid sylan eqtr3d $.
  $}

  ${
    xcnvmul0or.1 $e |- X = ( Base ` U ) $.
    xcnvmul0or.2 $e |- S = ( .s ` U ) $.
    xcnvmul0or.3 $e |- Z = ( 0g ` U ) $.
    $( If a scalar product is zero, one of its factors must be zero.
      (Contributed by NM, 6-Dec-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvmul0or $p |- ( ( U e. NVecC /\ A e. CC /\ B e. X ) -> ( ( A S B ) = Z
      <-> ( A = 0 \/ B = Z ) ) ) $=
    ( cxcnvecc wcel cc w3a co wceq cc0 wo wa wn wne df-ne c1 cdiv oveq2
      ad2antlr cmul recid2 oveq1d 3ad2antl2 simpl1 reccl simpl2 simpl3 xcnvsass
      syl13anc xcnvsid 3adant2 adantr 3eqtr3d adantlr xcnvsz sylan2 anassrs
      3adantl3 ex biimtrrid orrd wi xcnv0 oveq1 eqeq1d syl5ibrcom 3adant3 jaod
      impbid )
      DJKZALKZBEKZMZABCNZFOZAPOZBFOZQZVSWAWDVSWARZWBWCWBSAPTZWEWCAPUAWEWFWCWEWF
      RUBAUCNZVTCNZWGFCNZBFWAWHWIOVSWFVTFWGCUDUEVSWFWHBOWAVSWFRZWGAUFNZBCNZUBBC
      NZWHBVQVPWFWLWMOVRVQWFRZWKUBBCAUGUHUIWJVPWGLKZVQVRWLWHOVPVQVRWFUJVQVPWFWO
      VRAUKZUIVPVQVRWFULVPVQVRWFUMWGABCDEGHUNUOVSWMBOZWFVPVRWQVQBCDEGHUPUQURUSU
      TVSWFWIFOZWAVPVQWFWRVRVPVQWFWRWNVPWOWRWPWGCDFHIVAVBVCVDUTUSVEVFVGVEVSWBWA
      WCVPVRWBWAVHVQVPVRRWAWBPBCNZFOBCDEFGHIVIWBVTWSFAPBCVJVKVLUQVPVQWCWAVHVRVP
      VQRWAWCAFCNZFOACDFHIVAWCVTWTFBFACUDVKVLVMVNVO $.
  $}

  ${
    xcnvpncan.1 $e |- X = ( Base ` U ) $.
    xcnvpncan.2 $e |- G = ( +g ` U ) $.
    xcnvpncan.3 $e |- M = ( -g ` U ) $.
    $( Cancellation law for vector subtraction. (Contributed by NM,
      24-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvpncan $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( ( A G B ) M B ) =
      A ) $=
    ( cxcnvecc wcel co wceq w3a xcnvcom oveq1d xcnvpncan2 eqtr3d 3com23 )
      CJKZBFKZAFKZABDLZBELZAMTUAUBNZBADLZBELUDAUEUFUCBEBACDFGHOPBACDEFGHIQRS $.
  $}

  ${
    xcnvnpcan.1 $e |- X = ( Base ` U ) $.
    xcnvnpcan.2 $e |- G = ( +g ` U ) $.
    xcnvnpcan.3 $e |- M = ( -g ` U ) $.
    $( Cancellation law for a normed complex vector space. (Contributed by NM,
      24-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvnpcan $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( ( A M B ) G B ) =
      A ) $=
    ( cxcnvecc wcel w3a co wceq wa simprl simprr 3jca xcnvaddsub syldan 3impb
      xcnvpncan eqtr3d )
      CJKZAFKZBFKZLABDMBEMZABEMBDMZAUDUEUFUGUHNZUDUEUFOZUEUFUFLUIUDUJOUEUFUFUDU
      EUFPUDUEUFQZUKRABBCDEFGHISTUAABCDEFGHIUBUC $.
  $}

  ${
    xcnvaddsub4.1 $e |- X = ( Base ` U ) $.
    xcnvaddsub4.2 $e |- G = ( +g ` U ) $.
    xcnvaddsub4.3 $e |- M = ( -g ` U ) $.
    $( Rearrangement of 4 terms in a mixed vector addition and subtraction.
      (Contributed by NM, 8-Feb-2008.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvaddsub4 $p |- ( ( U e. NVecC /\ ( A e. X /\ B e. X ) /\ ( C e. X /\ D
      e. X ) ) -> ( ( A G B ) M ( C G D ) ) = ( ( A M C ) G ( B M D ) ) ) $=
    ( cxcnvecc wcel wa w3a co c1 cneg cvsca cfv wceq cc neg1cn eqid xcnvdi
      mp3anr1 3adant2 oveq2d xcnvscl mp3an2 anim12dan xcnvadd4 syld3an3 eqtrd
      simp1 xcnvgcl 3expb 3adant3 xcnvmval syl3anc 3adant3r 3adant2r 3adant3l
      3adant2l oveq12d 3eqtr4d )
      ELMZAHMZBHMZNZCHMZDHMZNZOZABFPZQRZCDFPZESTZPZFPZAVPCVRPZFPZBVPDVRPZFPZFPZ
      VOVQGPZACGPZBDGPZFPVNVTVOWAWCFPZFPZWEVNVSWIVOFVGVMVSWIUAZVJVGVPUBMZVKVLWK
      UCVPCDVREFHIJVRUDZUEUFUGUHVGVJVMWAHMZWCHMZNZWJWEUAVGVMWPVJVGVKWNVLWOVGWLV
      KWNUCVPCVREHIWMUIUJVGWLVLWOUCVPDVREHIWMUIUJUKUGABWAWCEFHIJULUMUNVNVGVOHMZ
      VQHMZWFVTUAVGVJVMUOVGVJWQVMVGVHVIWQABEFHIJUPUQURVGVMWRVJVGVKVLWRCDEFHIJUP
      UQUGVOVQVREFGHIJWMKUSUTVNWGWBWHWDFVGVHVMWGWBUAZVIVGVHVKWSVLACVREFGHIJWMKU
      SVAVBVGVIVMWHWDUAZVHVGVIVLWTVKBDVREFGHIJWMKUSVCVDVEVF $.
  $}

  ${
    xcnvmeq0.1 $e |- X = ( Base ` U ) $.
    xcnvmeq0.2 $e |- M = ( -g ` U ) $.
    xcnvmeq0.3 $e |- Z = ( 0g ` U ) $.
    $( The difference between two vectors is zero iff they are equal.
      (Contributed by NM, 24-Jan-2008.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvmeq0 $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( ( A M B ) = Z <->
      A = B ) ) $=
    ( cxcnvecc wcel w3a co cplusg cfv wceq wb wa xcnvmcl 3expb xcnvzcl adantr
      simprr 3jca eqid xcnvrcan syldan 3impb xcnvnpcan xcnv0lid 3adant2 eqeq12d
      bitr3d )
      CJKZAEKZBEKZLZABDMZBCNOZMZFBUSMZPZURFPZABPUNUOUPVBVCQZUNUOUPRZUREKZFEKZUP
      LVDUNVERVFVGUPUNUOUPVFABCDEGHSTUNVGVECEFGIUAUBUNUOUPUCUDURFBCUSEGUSUEZUFU
      GUHUQUTAVABABCUSDEGVHHUIUNUPVABPUOBCUSEFGVHIUJUKULUM $.
  $}

  ${
    xcnvmid.1 $e |- X = ( Base ` U ) $.
    xcnvmid.2 $e |- M = ( -g ` U ) $.
    xcnvmid.3 $e |- Z = ( 0g ` U ) $.
    $( A vector minus itself is the zero vector. (Contributed by NM,
      28-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvmid $p |- ( ( U e. NVecC /\ A e. X ) -> ( A M A ) = Z ) $=
    ( cxcnvecc wcel wa co wceq eqid wb xcnvmeq0 3anidm23 mpbiri )
      BIJZADJZKAACLEMZAAMZANSTUAUBOAABCDEFGHPQR $.
  $}

  ${
    xcnvcli.1 $e |- X = ( Base ` U ) $.
    xcnvcli.2 $e |- N = ( norm ` U ) $.
    xcnvcli.3 $e |- U e. NVecC $.
    xcnvcli.4 $e |- A e. X $.
    $( The norm of a normed complex vector space is a real number. (Contributed
      by NM, 20-Apr-2007.) Prepared with AI assistance from OpenAI Codex.
      (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvcli $p |- ( N ` A ) e. RR $=
    ( cxcnvecc wcel cfv cr xcnvcl mp2an )
      BIJADJACKLJGHABCDEFMN $.
  $}

  ${
    xcnvsge0.1 $e |- X = ( Base ` U ) $.
    xcnvsge0.2 $e |- S = ( .s ` U ) $.
    xcnvsge0.3 $e |- N = ( norm ` U ) $.
    $( The norm of a scalar product with a nonnegative real. (Contributed by
      NM, 1-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnvsge0 $p |- ( ( U e. NVecC /\ ( A e. RR /\ 0 <_ A ) /\ B e. X ) -> ( N `
      ( A S B ) ) = ( A x. ( N ` B ) ) ) $=
    ( cxcnvecc wcel cr cc0 cle wbr wa w3a co cfv cabs cmul cc wceq recn adantr
      xcnvs syl3an2 absid 3ad2ant2 oveq1d eqtrd )
      DJKZALKZMANOZPZBFKZQZABCRESZATSZBESZUARZAUTUARUOULAUBKZUPURVAUCUMVBUNAUDU
      EABCDEFGHIUFUGUQUSAUTUAUOULUSAUCUPAUHUIUJUK $.
  $}

  ${
    xcnvm1.1 $e |- X = ( Base ` U ) $.
    xcnvm1.2 $e |- S = ( .s ` U ) $.
    xcnvm1.3 $e |- N = ( norm ` U ) $.
    $( The norm of the negative of a vector. (Contributed by NM, 28-Nov-2006.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnvm1 $p |- ( ( U e. NVecC /\ A e. X ) -> ( N ` ( -u 1 S A ) ) = ( N ` A )
      ) $=
    ( cxcnvecc wcel wa c1 cneg co cfv cabs cmul cc wceq neg1cn xcnvs mp3an2 1re
      recni absnegi abs1 eqtri oveq1i xcnvcl recnd mullidd eqtrid eqtrd )
      CIJZAEJZKZLMZABNDOZUQPOZADOZQNZUTUNUQRJUOURVASTUQABCDEFGHUAUBUPVALUTQN
      UTUSLUTQUSLPOLLLUCUDUEUFUGUHUPUTUPUTACDEFHUIUJUKULUM $.
  $}

  ${
    xcnvdif.1 $e |- X = ( Base ` U ) $.
    xcnvdif.2 $e |- G = ( +g ` U ) $.
    xcnvdif.3 $e |- S = ( .s ` U ) $.
    xcnvdif.4 $e |- N = ( norm ` U ) $.
    $( The norm of the difference between two vectors. (Contributed by NM,
      1-Dec-2006.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnvdif $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( N ` ( A G ( -u 1 S
      B ) ) ) = ( N ` ( B G ( -u 1 S A ) ) ) ) $=
    ( cxcnvecc wcel w3a c1 cneg co cfv cc wceq simp1 neg1cn a1i simp3 xcnvscl
      mp3an2 3adant3 xcnvdi syl13anc xcnvnegneg oveq2d 3adant2 simp2 xcnvcom
      syl3anc 3eqtrd fveq2d xcnvgcl xcnvm1 syl2anc eqtr3d )
      DLMZAGMZBGMZNZOPZBVFACQZEQZCQZFRZAVFBCQZEQZFRVHFRZVEVIVLFVEVIVKVFVGCQZEQZ
      VKAEQZVLVEVBVFSMZVDVGGMZVIVOTVBVCVDUAZVQVEUBUCVBVCVDUDZVBVCVRVDVBVQVCVRUB
      VFACDGHJUEUFUGZVFBVGCDEGHIJUHUIVEVNAVKEVBVCVNATVDACDGHJUJUGUKVEVBVKGMZVCV
      PVLTVSVBVDWBVCVBVQVDWBUBVFBCDGHJUEUFULVBVCVDUMVKADEGHIUNUOUPUQVEVBVHGMZVJ
      VMTVSVEVBVDVRWCVSVTWABVGDEGHIURUOVHCDFGHJKUSUTVA $.
  $}

  ${
    xcnvpi.1 $e |- X = ( Base ` U ) $.
    xcnvpi.2 $e |- G = ( +g ` U ) $.
    xcnvpi.3 $e |- S = ( .s ` U ) $.
    xcnvpi.4 $e |- N = ( norm ` U ) $.
    $( The norm of a vector plus the imaginary scalar product of another.
      (Contributed by NM, 2-Feb-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvpi $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( N ` ( A G ( _i S B )
      ) ) = ( N ` ( B G ( -u _i S A ) ) ) ) $=
    ( cxcnvecc wcel w3a c1 ci co cfv cmul cneg cr simp1 cc axicn xcnvscl mp3an2
      3adant2 xcnvgcl syld3an3 xcnvcl syl2anc recnd mullidd cabs absnegi absi
      eqtri oveq1i wceq negicn xcnvs simp2 xcnvdi mp3anr1 syl12anc wa mulneg1i
      ixi negeqi negneg1e1 xcnvsass mpanr1 xcnvsid 3eqtr3a oveq2d 3adant3
      xcnvcom syld3an2 3eqtrd fveq2d eqtr3d eqtr3id )
      DLMZAGMZBGMZNZOAPBCQZEQZFRZSQZWIBPTZACQZEQZFRZWFWIWFWIWFWCWHGMZWIUAMWCWDW
      EUBZWCWDWEWGGMZWOWCWEWQWDWCPUCMZWEWQUDPBCDGHJUEUFUGZAWGDEGHIUHUIZWHDFGHKU
      JUKULUMWFWJWKUNRZWISQZWNXAOWISXAPUNROPUDUOUPUQURWFWKWHCQZFRZXBWNWFWCWOXDX
      BUSZWPWTWCWKUCMZWOXEUTWKWHCDFGHJKVAUFUKWFXCWMFWFXCWLWKWGCQZEQZWLBEQZWMWFW
      CWDWQXCXHUSZWPWCWDWEVBWSWCXFWDWQXJUTWKAWGCDEGHIJVCVDVEWFXGBWLEWCWEXGBUSWD
      WCWEVFWKPSQZBCQZOBCQXGBXKOBCXKPPSQZTZOPPUDUDVGXNOTZTOXMXOVHVIVJUQUQURWCWR
      WEXLXGUSZUDWCXFWRWEXPUTWKPBCDGHJVKVDVLBCDGHJVMVNUGVOWCWLGMZWDWEXIWMUSWCWD
      XQWEWCXFWDXQUTWKACDGHJUEUFVPWLBDEGHIVQVRVSVTWAWBWA $.
  $}

  ${
    xcnvmtri.1 $e |- X = ( Base ` U ) $.
    xcnvmtri.2 $e |- M = ( -g ` U ) $.
    xcnvmtri.3 $e |- N = ( norm ` U ) $.
    $( Triangle inequality for the norm of a vector difference. (Contributed by
      NM, 27-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnvmtri $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( N ` ( A M B ) ) <_
      ( ( N ` A ) + ( N ` B ) ) ) $=
    ( cxcnvecc wcel w3a c1 cneg cvsca cfv co cplusg caddc cle wbr cc neg1cn
      eqid xcnvscl mp3an2 3adant2 xcnvtri syld3an3 xcnvmval fveq2d wceq wa cabs
      cmul xcnvs 1re recni absnegi abs1 eqtri oveq1i xcnvcl recnd mullidd
      eqtrid eqtr2d oveq2d 3brtr4d )
      CJKZAFKZBFKZLZAMNZBCOPZQZCRPZQZEPZAEPZVPEPZSQZABDQZEPVTBEPZSQTVJVKVLVP
      FKZVSWBTUAVJVLWEVKVJVNUBKZVLWEUCVNBVOCFGVOUDZUEUFUGAVPCVQEFGVQUDZIUHUI
      VMWCVREABVOCVQDFGWHWGHUJUKVMWDWAVTSVJVLWDWAULVKVJVLUMZWAVNUNPZWDUOQZWD
      VJWFVLWAWKULUCVNBVOCEFGWGIUPUFWIWKMWDUOQWDWJMWDUOWJMUNPMMMUQURUSUTVAVB
      WIWDWIWDBCEFGIVCVDVEVFVGUGVHVI $.
  $}

  ${
    xcnvabs.1 $e |- X = ( Base ` U ) $.
    xcnvabs.2 $e |- G = ( +g ` U ) $.
    xcnvabs.3 $e |- S = ( .s ` U ) $.
    xcnvabs.4 $e |- N = ( norm ` U ) $.
    $( Norm difference property of a normed complex vector space. Problem 3 of
      [Kreyszig] p. 64. (Contributed by NM, 4-Dec-2006.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvabs $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( abs ` ( ( N ` A ) -
      ( N ` B ) ) ) <_ ( N ` ( A G ( -u 1 S B ) ) ) ) $=
    ( cxcnvecc wcel w3a cfv cmin co cabs c1 cneg cle wbr xcnvdif negeqd cr
      xcnvcl 3adant2 3adant3 simp1 cc neg1cn xcnvscl mp3an2 xcnvgcl syld3an3
      3com23 syl2anc renegcld caddc wceq xcnvcom c0g wa simprr adantrr simprl
      3jca xcnvass syldan 3impb eqid xcnvlinv oveq2d xcnv0rid 3eqtrd eqtrd
      fveq2d xcnvtri eqbrtrrd recnd subnegd breqtrrd lesubd eqbrtrd simp2 simp3
      syl13anc syld3an2 lesubaddd mpbird resubcld absled mpbir2and )
      DLMZAGMZBGMZNZAFOZBFOZPQZROASTZBCQZEQZFOZUAUBXDTZWTUAUBWTXDUAUBZWQXEBXAAC
      QZEQZFOZTZWTUAWQXDXIABCDEFGHIJKUCUDWQWSWRXJWNWPWSUEMWOBDFGHKUFUGZWNWOWRUE
      MWPADFGHKUFUHZWQXIWQWNXHGMZXIUEMWNWOWPUIZWNWPWOXMWNWPWOXGGMZXMWNWOXOWPWNX
      AUJMZWOXOUKXAACDGHJULUMZUGBXGDEGHIUNUOUPZXHDFGHKUFUQZURWQWSWRXIUSQZWRXJPQ
      UAWQAXHEQZFOZWSXTUAWQYABFWQYAXHAEQZBWNWOWPXMYAYCUTXRAXHDEGHIVAUOWQYCBXGAE
      QZEQZBDVBOZEQZBWNWOWPYCYEUTZWNWOWPVCZWPXOWONYHWNYIVCWPXOWOWNWOWPVDWNWOXOW
      PXQVEWNWOWPVFVGBXGADEGHIVHVIVJWQYDYFBEWNWOYDYFUTWPACDEGYFHIJYFVKZVLUHVMWN
      WPYGBUTWOBDEGYFHIYJVNUGVOVPVQWNWOWPXMYBXTUAUBXRAXHDEFGHIKVRUOVSWQWRXIWQWR
      XLVTWQXIXSVTWAWBWCWDWQXFWRXDWSUSQZUAUBWQXCBEQZFOZWRYKUAWQYLAFWQYLAXBBEQZE
      QZAYFEQZAWQWNWOXBGMZWPYLYOUTXNWNWOWPWEWNWPYQWOWNXPWPYQUKXABCDGHJULUMUGZWN
      WOWPWFAXBBDEGHIVHWGWQYNYFAEWNWPYNYFUTWOBCDEGYFHIJYJVLUGVMWNWOYPAUTWPADEGY
      FHIYJVNUHVOVQWNXCGMZWOWPYMYKUAUBWNWOWPYQYSYRAXBDEGHIUNUOZXCBDEFGHIKVRWHVS
      WQWRWSXDXLXKWQWNYSXDUEMXNYTXCDFGHKUFUQZWIWJWQWTXDWQWRWSXLXKWKUUAWLWM $.
  $}

  ${
    xcnvgt0.1 $e |- X = ( Base ` U ) $.
    xcnvgt0.2 $e |- Z = ( 0g ` U ) $.
    xcnvgt0.3 $e |- N = ( norm ` U ) $.
    $( A nonzero norm is positive. (Contributed by NM, 20-Nov-2007.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnvgt0 $p |- ( ( U e. NVecC /\ A e. X ) -> ( A =/= Z <-> 0 < ( N ` A ) ) )
      $=
    ( cxcnvecc wcel wa cfv cc0 wne clt wbr xcnvz necon3bid cr cle wb xcnvcl
      xcnvge0 ne0gt0 syl2anc bitr3d )
      BIJADJKZACLZMNZAENMUHOPZUGUHMAEABCDEFGHQRUGUHSJMUHTPUIUJUAABCDFHUBABCDFHU
      CUHUDUEUF $.
  $}

  ${
    xcnv1.1 $e |- X = ( Base ` U ) $.
    xcnv1.2 $e |- S = ( .s ` U ) $.
    xcnv1.3 $e |- Z = ( 0g ` U ) $.
    xcnv1.4 $e |- N = ( norm ` U ) $.
    $( From any nonzero vector, construct a vector whose norm is one.
      (Contributed by NM, 6-Dec-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnv1 $p |- ( ( U e. NVecC /\ A e. X /\ A =/= Z ) -> ( N ` ( ( 1 / ( N ` A
      ) ) S A ) ) = 1 ) $=
    ( cxcnvecc wcel wne w3a c1 cfv cdiv co cmul cr cc0 cle wbr wceq simp1
      xcnvcl 3adant3 wa xcnvz necon3bid biimp3ar rereccld clt xcnvgt0 biimp3a
      1re 0le1 divge0 mpanl12 syl2anc simp2 xcnvsge0 syl121anc cc recnd recid2d
      eqtrd )
      CKLZAELZAFMZNZOADPZQRZABRDPZVMVLSRZOVKVHVMTLUAVMUBUCZVIVNVOUDVHVIVJUEVKVL
      VHVIVLTLZVJACDEGJUFZUGZVHVIVLUAMVJVHVIUHZVLUAAFACDEFGIJUIUJUKZULVKVQUAVLU
      MUCZVPVSVHVIVJWBACDEFGIJUNUOOTLUAOUBUCVQWBUHVPUPUQOVLURUSUTVHVIVJVAVMABCD
      EGHJVBVCVKVLVHVIVLVDLVJVTVLVRVEUGWAVFVG $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  The distance function and the norm
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  $c NDist $.
    $( Syntax for ` NDist ` . $)
    cxcndist $a class NDist $.
  ${
    $( The distance induced by the norm on a complex module. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    df-xcndist $a |- NDist = ( u e. NVecC |-> ( ( norm ` u ) o. ( -g ` u ) ) )
      $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  The complex numbers as a normed module
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $( The complex field as a module over itself is a normed complex module.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xccnmodule $p |- ( ringLMod ` CCfld ) e. NVecC $=
    ccnfld crglmod cfv cxcnvecc wcel ccnfld crglmod cfv cnlm cclm cin wcel
      ccnfld crglmod cfv csca cfv ccnfld wceq ccnfld crglmod cfv cnlm cclm cin
      wcel ccnfld crglmod cfv cnlm wcel ccnfld crglmod cfv cclm wcel ccnfld
      cnrg wcel ccnfld crglmod cfv cnlm wcel cnnrg ccnfld rlmnlm ax-mp ccnfld
      crglmod cfv clmod wcel ccnfld ccnfld cc cress co wceq cc ccnfld csubrg
      cfv wcel ccnfld crglmod cfv cclm wcel ccnfld crglmod cfv cnlm wcel ccnfld
      crglmod cfv clmod wcel ccnfld cnrg wcel ccnfld crglmod cfv cnlm wcel
      cnnrg ccnfld rlmnlm ax-mp ccnfld crglmod cfv nlmlmod ax-mp ccnfld cc
      cress co ccnfld ccnfld crg wcel ccnfld cc cress co ccnfld wceq cnring cc
      ccnfld crg cnfldbas ressid ax-mp eqcomi ccnfld crg wcel cc ccnfld csubrg
      cfv wcel cnring cc ccnfld cnfldbas subrgid ax-mp ccnfld cc ccnfld crglmod
      cfv ccnfld crg wcel ccnfld ccnfld crglmod cfv csca cfv wceq cnring ccnfld
      crg rlmsca ax-mp isclmi mp3an ccnfld crglmod cfv cnlm cclm elin mpbir2an
      ccnfld ccnfld crglmod cfv csca cfv ccnfld crg wcel ccnfld ccnfld crglmod
      cfv csca cfv wceq cnring ccnfld crg rlmsca ax-mp eqcomi ccnfld crglmod
      cfv xcisnv mpbir2an $.
  $}

  ${
    xccnnv.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The complex numbers form a normed complex space under their usual
      operations. Prepared with AI assistance from OpenAI Codex. (Contributed
      by Owen Orger, 12-Dec-2026.) $)
    xccnnv $p |- U e. NVecC $=
    cU ccnfld crglmod cfv cxcnvecc xccnnv.1 xccnmodule eqeltri $.
  $}

  ${
    xccnnvba.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The base set of the complex numbers viewed as a module. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xccnnvba $p |- CC = ( Base ` U ) $=
    cc ccnfld crglmod cfv cbs cfv cU cbs cfv cc ccnfld cbs cfv ccnfld crglmod
      cfv cbs cfv cnfldbas ccnfld rlmbas eqtri cU ccnfld crglmod cfv cbs
      xccnnvba.1 fveq2i eqtr4i $.
  $}

  ${
    xccnnvg.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The addition of the complex numbers viewed as a module. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xccnnvg $p |- + = ( +g ` U ) $=
    caddc ccnfld crglmod cfv cplusg cfv cU cplusg cfv caddc ccnfld cplusg cfv
      ccnfld crglmod cfv cplusg cfv cnfldadd ccnfld rlmplusg eqtri cU ccnfld
      crglmod cfv cplusg xccnnvg.1 fveq2i eqtr4i $.
  $}

  ${
    xccnnvs.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The scalar multiplication of the complex numbers viewed as a module.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xccnnvs $p |- x. = ( .s ` U ) $=
    cmul ccnfld crglmod cfv cvsca cfv cU cvsca cfv cmul ccnfld cmulr cfv ccnfld
      crglmod cfv cvsca cfv cnfldmul ccnfld rlmvsca eqtri cU ccnfld crglmod cfv
      cvsca xccnnvs.1 fveq2i eqtr4i $.
  $}

  ${
    xccnnvnm.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The norm of the complex numbers viewed as a module. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xccnnvnm $p |- abs = ( norm ` U ) $=
    cabs ccnfld crglmod cfv cnm cfv cU cnm cfv cabs ccnfld cnm cfv ccnfld
      crglmod cfv cnm cfv cnfldnm ccnfld rlmnm eqtri cU ccnfld crglmod cfv cnm
      xccnnvnm.1 fveq2i eqtr4i $.
  $}

  ${
    xccnnvm.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The subtraction of the complex numbers viewed as a module. Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xccnnvm $p |- - = ( -g ` U ) $=
    cmin ccnfld crglmod cfv csg cfv cU csg cfv cmin ccnfld csg cfv ccnfld
      crglmod cfv csg cfv cnfldsub ccnfld rlmsub eqtri cU ccnfld crglmod cfv
      csg xccnnvm.1 fveq2i eqtr4i $.
  $}

  ${
    $( Hypothesis elimination lemma for normed complex vector spaces to assist
      weak deduction theorem. (Contributed by NM, 16-May-2007.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcelimnvu $p |- if ( U e. NVecC , U , ( ringLMod ` CCfld ) ) e. NVecC $=
    ( ccnfld crglmod cfv cxcnvecc eqid xccnnv elimel )
      ABCDZEIIFGH $.
  $}

  ${
    $d U u $.
    xcimsval.1 $e |- M = ( -g ` U ) $.
    xcimsval.2 $e |- N = ( norm ` U ) $.
    xcimsval.3 $e |- D = ( NDist ` U ) $.
    $( Value of the induced metric of a normed complex vector space.
      (Contributed by NM, 11-Sep-2007.) (Revised by Mario Carneiro,
      16-Nov-2013.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcimsval $p |- ( U e. NVecC -> D = ( N o. M ) ) $=
    ( cxcnvecc wcel cxcndist cfv cnm csg ccom vu cv wceq fveq2 coeq12d
      df-xcndist fvex coex fvmpt coeq12i 3eqtr4g )
      BHIBJKBLKZBMKZNZADCNOBOPZLKZUIMKZNUHHJUIBQUJUFUKUGUIBLRUIBMRSOTUFUGBLUABM
      UAUBUCGDUFCUGFEUDUE $.
  $}

  ${
    xcimsdval.1 $e |- X = ( Base ` U ) $.
    xcimsdval.2 $e |- M = ( -g ` U ) $.
    xcimsdval.3 $e |- N = ( norm ` U ) $.
    xcimsdval.4 $e |- D = ( NDist ` U ) $.
    $( Value of the induced metric (distance function) of a normed complex
      vector space. Equation 1 of [Kreyszig] p. 59. (Contributed by NM,
      11-Sep-2007.) (Revised by Mario Carneiro, 27-Dec-2014.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcimsdval $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A D B ) = ( N ` (
      A M B ) ) ) $=
    ( cxcnvecc wcel w3a cop cfv co ccom wceq xcimsval 3ad2ant1 fveq1d cxp wf wa
      xcnvmf opelxpi fvco3 syl2an 3impb eqtrd df-ov fveq2i 3eqtr4g )
      DLMZAGMZBGMZNZABOZCPZUSEPZFPZABCQABEQZFPURUTUSFERZPZVBURUSCVDUOUPCVDSUQCD
      EFIJKTUAUBUOUPUQVEVBSZUOGGUCZGEUDUSVGMVFUPUQUEDEGHIUFABGGUGVGGUSFEUHUIUJU
      KABCULVCVAFABEULUMUN $.
  $}

  ${
    xcimsdval2.1 $e |- X = ( Base ` U ) $.
    xcimsdval2.2 $e |- G = ( +g ` U ) $.
    xcimsdval2.3 $e |- S = ( .s ` U ) $.
    xcimsdval2.4 $e |- N = ( norm ` U ) $.
    xcimsdval2.5 $e |- D = ( NDist ` U ) $.
    $( Value of the distance function of the induced metric of a normed complex
      vector space. Equation 1 of [Kreyszig] p. 59. (Contributed by NM,
      28-Nov-2006.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcimsdval2 $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A D B ) = ( N `
      ( A G ( -u 1 S B ) ) ) ) $=
    ( cxcnvecc wcel w3a co csg cfv c1 cneg eqid xcimsdval xcnvmval fveq2d eqtrd
      )
      ENOAHOBHOPZABCQABERSZQZGSATUABDQFQZGSABCEUHGHIUHUBZLMUCUGUIUJGABDEFUHHIJK
      UKUDUEUF $.
  $}

  ${
    xcnvnd.1 $e |- X = ( Base ` U ) $.
    xcnvnd.2 $e |- Z = ( 0g ` U ) $.
    xcnvnd.3 $e |- N = ( norm ` U ) $.
    xcnvnd.4 $e |- D = ( NDist ` U ) $.
    $( The norm of a normed complex vector space expressed in terms of the
      distance function of its induced metric. Problem 1 of [Kreyszig] p. 63.
      (Contributed by NM, 4-Dec-2006.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnvnd $p |- ( ( U e. NVecC /\ A e. X ) -> ( N ` A ) = ( A D Z ) ) $=
    ( cxcnvecc wcel wa co csg cfv wceq xcnvzcl adantr eqid xcimsdval mpd3an3 c1
      cneg cvsca cplusg xcnvmval cc neg1cn xcnvsz mpan2 oveq2d xcnv0rid 3eqtrd
      fveq2d eqtr2d )
      CKLZAELZMZAFBNZAFCOPZNZDPZADPUQURFELZUTVCQUQVDURCEFGHRSZAFBCVADEGVATZIJUA
      UBUSVBADUSVBAUCUDZFCUEPZNZCUFPZNZAFVJNZAUQURVDVBVKQVEAFVHCVJVAEGVJTZVHTZV
      FUGUBUQVKVLQURUQVIFAVJUQVGUHLVIFQUIVGVHCFVNHUJUKULSACVJEFGVMHUMUNUOUP $.
  $}

  ${
    xcimsdf.1 $e |- X = ( Base ` U ) $.
    xcimsdf.2 $e |- D = ( NDist ` U ) $.
    $( Mapping for the induced metric distance function of a normed complex
      vector space. (Contributed by NM, 29-Nov-2006.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcimsdf $p |- ( U e. NVecC -> D : ( X X. X ) --> RR ) $=
    ( cxcnvecc wcel cxp cr wf cnm cfv csg ccom eqid xcnvf xcnvmf fco syl2anc
      xcimsval feq1d mpbird )
      BFGZCCHZIAJUDIBKLZBMLZNZJZUCCIUEJUDCUFJUHBUECDUEOZPBUFCDUFOZQUDCIUEUFRSUC
      UDIAUGABUFUEUJUIETUAUB $.
  $}

  ${
    xcimsres.1 $e |- X = ( Base ` U ) $.
    xcimsres.2 $e |- D = ( NDist ` U ) $.
    $( The induced distance agrees with the structure metric restricted to
      pairs of vectors. Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcimsres $p |- ( U e. NVecC -> D = ( ( dist ` U ) |` ( X X. X ) ) ) $=
    cU cxcnvecc wcel cD cU cnm cfv cU csg cfv ccom cU cds cfv cX cX cxp cres cD
      cU cU csg cfv cU cnm cfv cU csg cfv eqid cU cnm cfv eqid xcimsres.2
      xcimsval cU cxcnvecc wcel cU cngp wcel cU cnm cfv cU csg cfv ccom cU cds
      cfv cX cX cxp cres wceq cU xcnvngp cU cngp wcel cU cgrp wcel cU cms wcel
      cU cnm cfv cU csg cfv ccom cU cds cfv cX cX cxp cres wceq cU cds cfv cU
      cds cfv cX cX cxp cres cU cU csg cfv cU cnm cfv cX cU cnm cfv eqid cU csg
      cfv eqid cU cds cfv eqid xcimsres.1 cU cds cfv cX cX cxp cres eqid isngp2
      simp3bi syl eqtrd $.
  $}

  ${
    xcimsmet.1 $e |- X = ( Base ` U ) $.
    xcimsmet.2 $e |- D = ( NDist ` U ) $.
    $( The induced metric of a normed complex vector space is a metric space.
      Part of Definition 2.2-1 of [Kreyszig] p. 58. (Contributed by NM,
      4-Dec-2006.) (Revised by Mario Carneiro, 10-Sep-2015.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcimsmet $p |- ( U e. NVecC -> D e. ( Met ` X ) ) $=
    cU cxcnvecc wcel cD cU cds cfv cX cX cxp cres cX cmet cfv cD cU cX
      xcimsmet.1 xcimsmet.2 xcimsres cU cxcnvecc wcel cU cngp wcel cU cds cfv
      cX cX cxp cres cX cmet cfv wcel cU xcnvngp cU cds cfv cX cX cxp cres cU
      cX xcimsmet.1 cU cds cfv cX cX cxp cres eqid ngpmet syl eqeltrd $.
  $}

  ${
    xcimsxmet.1 $e |- X = ( Base ` U ) $.
    xcimsxmet.2 $e |- D = ( NDist ` U ) $.
    $( The induced metric of a normed complex vector space is an extended
      metric space. (Contributed by Mario Carneiro, 10-Sep-2015.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcimsxmet $p |- ( U e. NVecC -> D e. ( *Met ` X ) ) $=
    ( cxcnvecc wcel cmet cfv cxmet xcimsmet metxmet syl )
      BFGACHIGACJIGABCDEKACLM $.
  $}

  ${
    xccnims.1 $e |- U = ( ringLMod ` CCfld ) $.
    xccnims.2 $e |- D = ( abs o. - ) $.
    $( The metric induced on the complex numbers. ~ cnmet proves that it is a
      metric. (Contributed by Steve Rodriguez, 5-Dec-2006.) (Revised by NM,
      15-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xccnims $p |- D = ( NDist ` U ) $=
    ( cabs cmin ccom cxcndist cfv cxcnvecc wcel wceq xccnnv xccnnvm xccnnvnm
      eqid xcimsval ax-mp eqtr4i )
      AEFGZBHIZDBJKUATLBCMUABFEBCNBCOUAPQRS $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Continuity of the vector operations and norm
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    xcimstop.1 $e |- X = ( Base ` U ) $.
    xcimstop.2 $e |- C = ( NDist ` U ) $.
    xcimstop.3 $e |- J = ( MetOpen ` C ) $.
    $( The metric induced by the norm generates the topology of the module.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xcimstop $p |- ( U e. NVecC -> ( TopOpen ` U ) = J ) $=
    cU cxcnvecc wcel cU ctopn cfv cC cmopn cfv cJ cU cxcnvecc wcel cU ctopn cfv
      cU cds cfv cX cX cxp cres cmopn cfv cC cmopn cfv cU cxcnvecc wcel cU cms
      wcel cU ctopn cfv cU cds cfv cX cX cxp cres cmopn cfv wceq cU cxcnvecc
      wcel cU cngp wcel cU cms wcel cU xcnvngp cU ngpms syl cU cds cfv cX cX
      cxp cres cU ctopn cfv cU cX cU ctopn cfv eqid xcimstop.1 cU cds cfv cX cX
      cxp cres eqid mstopn syl cU cxcnvecc wcel cC cU cds cfv cX cX cxp cres
      cmopn cC cU cX xcimstop.1 xcimstop.2 xcimsres fveq2d eqtr4d xcimstop.3
      eqtr4di $.
  $}

  ${
    xcvacn.1 $e |- C = ( NDist ` U ) $.
    xcvacn.2 $e |- J = ( MetOpen ` C ) $.
    xcvacn.3 $e |- G = ( +f ` U ) $.
    $( Vector addition on the product of the two vector carriers is continuous.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xcvacn $p |- ( U e. NVecC -> G e. ( ( J tX J ) Cn J ) ) $=
    cU cxcnvecc wcel cG cU ctopn cfv cU ctopn cfv ctx co cU ctopn cfv ccn co
      wcel cG cJ cJ ctx co cJ ccn co wcel cU cxcnvecc wcel cU ctgp wcel cG cU
      ctopn cfv cU ctopn cfv ctx co cU ctopn cfv ccn co wcel cU cxcnvecc wcel
      cU cngp wcel cU cabl wcel cU ctgp wcel cU xcnvngp cU xcnvabl cU ngptgp
      syl2anc cG cU cU ctopn cfv cU ctopn cfv eqid xcvacn.3 tgpcn syl cU
      cxcnvecc wcel cU ctopn cfv cU ctopn cfv ctx co cU ctopn cfv ccn co cJ cJ
      ctx co cJ ccn co cG cU cxcnvecc wcel cU ctopn cfv cU ctopn cfv ctx co cJ
      cJ ctx co cU ctopn cfv cJ ccn cU cxcnvecc wcel cU ctopn cfv cJ cU ctopn
      cfv cJ ctx cC cU cJ cU cbs cfv cU cbs cfv eqid xcvacn.1 xcvacn.2 xcimstop
      cC cU cJ cU cbs cfv cU cbs cfv eqid xcvacn.1 xcvacn.2 xcimstop oveq12d cC
      cU cJ cU cbs cfv cU cbs cfv eqid xcvacn.1 xcvacn.2 xcimstop oveq12d
      eleq2d mpbid $.
  $}

  ${
    xcvmcn.1 $e |- C = ( NDist ` U ) $.
    xcvmcn.2 $e |- J = ( MetOpen ` C ) $.
    xcvmcn.3 $e |- M = ( -g ` U ) $.
    $( Subtraction is continuous. Prepared with AI assistance from OpenAI
      Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcvmcn $p |- ( U e. NVecC -> M e. ( ( J tX J ) Cn J ) ) $=
    cU cxcnvecc wcel cM cU ctopn cfv cU ctopn cfv ctx co cU ctopn cfv ccn co
      wcel cM cJ cJ ctx co cJ ccn co wcel cU cxcnvecc wcel cU ctgp wcel cM cU
      ctopn cfv cU ctopn cfv ctx co cU ctopn cfv ccn co wcel cU cxcnvecc wcel
      cU cngp wcel cU cabl wcel cU ctgp wcel cU xcnvngp cU xcnvabl cU ngptgp
      syl2anc cU cU ctopn cfv cM cU ctopn cfv eqid xcvmcn.3 tgpsubcn syl cU
      cxcnvecc wcel cU ctopn cfv cU ctopn cfv ctx co cU ctopn cfv ccn co cJ cJ
      ctx co cJ ccn co cM cU cxcnvecc wcel cU ctopn cfv cU ctopn cfv ctx co cJ
      cJ ctx co cU ctopn cfv cJ ccn cU cxcnvecc wcel cU ctopn cfv cJ cU ctopn
      cfv cJ ctx cC cU cJ cU cbs cfv cU cbs cfv eqid xcvmcn.1 xcvmcn.2 xcimstop
      cC cU cJ cU cbs cfv cU cbs cfv eqid xcvmcn.1 xcvmcn.2 xcimstop oveq12d cC
      cU cJ cU cbs cfv cU cbs cfv eqid xcvmcn.1 xcvmcn.2 xcimstop oveq12d
      eleq2d mpbid $.
  $}

  ${
    xcsmcn.1 $e |- C = ( NDist ` U ) $.
    xcsmcn.2 $e |- J = ( MetOpen ` C ) $.
    xcsmcn.3 $e |- S = ( .sf ` U ) $.
    xcsmcn.4 $e |- K = ( TopOpen ` CCfld ) $.
    $( Scalar multiplication on the product of the scalar and vector carriers
      is continuous. Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcsmcn $p |- ( U e. NVecC -> S e. ( ( K tX J ) Cn J ) ) $=
    cU cxcnvecc wcel cS cU csca cfv ctopn cfv cU ctopn cfv ctx co cU ctopn cfv
      ccn co wcel cS cK cJ ctx co cJ ccn co wcel cU cxcnvecc wcel cU ctlm wcel
      cS cU csca cfv ctopn cfv cU ctopn cfv ctx co cU ctopn cfv ccn co wcel cU
      cxcnvecc wcel cU cnlm wcel cU ctlm wcel cU xcnvnlm cU nlmtlm syl cS cU
      csca cfv cU ctopn cfv cU csca cfv ctopn cfv cU xcsmcn.3 cU ctopn cfv eqid
      cU csca cfv eqid cU csca cfv ctopn cfv eqid vscacn syl cU cxcnvecc wcel
      cU csca cfv ctopn cfv cU ctopn cfv ctx co cU ctopn cfv ccn co cK cJ ctx
      co cJ ccn co cS cU cxcnvecc wcel cU csca cfv ctopn cfv cU ctopn cfv ctx
      co cK cJ ctx co cU ctopn cfv cJ ccn cU cxcnvecc wcel cU csca cfv ctopn
      cfv cK cU ctopn cfv cJ ctx cU cxcnvecc wcel cU csca cfv ctopn cfv ccnfld
      ctopn cfv cK cU cxcnvecc wcel cU csca cfv ccnfld ctopn cU xcnvfield
      fveq2d xcsmcn.4 eqtr4di cC cU cJ cU cbs cfv cU cbs cfv eqid xcsmcn.1
      xcsmcn.2 xcimstop oveq12d cC cU cJ cU cbs cfv cU cbs cfv eqid xcsmcn.1
      xcsmcn.2 xcimstop oveq12d eleq2d mpbid $.
  $}

  ${
    $d C d $.
    $d C e $.
    $d C x $.
    $d C y $.
    $d J d $.
    $d J e $.
    $d J x $.
    $d J y $.
    $d K d $.
    $d K e $.
    $d K x $.
    $d K y $.
    $d N d $.
    $d N e $.
    $d N x $.
    $d N y $.
    $d U d $.
    $d U e $.
    $d U x $.
    $d U y $.
    $d d e $.
    $d d x $.
    $d d y $.
    $d e x $.
    $d e y $.
    $d x y $.
    xcnmcvcn.1 $e |- N = ( norm ` U ) $.
    xcnmcvcn.2 $e |- C = ( NDist ` U ) $.
    xcnmcvcn.3 $e |- J = ( MetOpen ` C ) $.
    xcnmcvcn.4 $e |- K = ( topGen ` ran (,) ) $.
    $( The norm of a normed complex vector space is a continuous function.
      (Contributed by NM, 16-May-2007.) (Proof shortened by Mario Carneiro,
      10-Jan-2014.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnmcvcn $p |- ( U e. NVecC -> N e. ( J Cn K ) ) $=
    ( cxcnvecc wcel ccn co cbs cfv cr wf vx.wal cv vy.tru vd clt wbr cabs cmin
      ccom cxp cres ve wi wral crp wrex eqid xcnvf wa simprr cle w3a xcnvcl ex
      anim12d cmet remet metcl mp3an1 syl6 3impib xcimsmet syl3an1 c1 cneg
      cvsca cplusg xcnvabs wceq remetdval syl xcimsdval2 3brtr4d jca31 3expa
      rpre lelttr expdimp an32s syl2an ralrimdva impr breq2 rspceaimv syl2anc
      ralrimivva cxmet wb xcimsxmet rexmet cioo crn ctg cmopn tgioo eqtri metcn
      sylancl mpbir2and )
      BJKZECDLMKZBNOZPEQZRSZTSZAMZUASZUBUCZXKEOZXLEOZUDUEUFPPUGUHZMZUISZUBUCZUJ
      TXIUKUAULUMZUIULUKRXIUKZBEXIXIUNZFUOXGYBRXIULUIXGXKXIKZXTULKZUPUPYFXMXTUB
      UCZYAUJZTXIUKZYBXGYEYFUQXGYEYFYIXGYEUPZYFYHTXIYJXLXIKZUPZYFYHYLXSPKZXMPKZ
      UPZXSXMURUCZUPZXTPKZYHYFXGYEYKYQXGYEYKUSZYMYNYPXGYEYKYMXGYEYKUPXPPKZXQPKZ
      UPZYMXGYEYTYKUUAXGYEYTXKBEXIYDFUTVAXGYKUUAXLBEXIYDFUTVAVBZXRPVCOKYTUUAYMX
      RXRUNZVDXPXQXRPVEVFVGVHXGAXIVCOKYEYKYNABXIYDGVIXKXLAXIVEVJYSXPXQUEMUDOZXK
      VKVLXLBVMOZMBVNOZMEOXSXMURXKXLUUFBUUGEXIYDUUGUNZUUFUNZFVOYSUUBXSUUEVPXGYE
      YKUUBUUCVHXPXQXRUUDVQVRXKXLAUUFBUUGEXIYDUUHUUIFGVSVTWAWBXTWCYOYRYPYHYOYRU
      PYPYGYAYMYNYRYPYGUPYAUJXSXMXTWDWBWEWFWGVAWHWIXOYGYAUAXTULTXIXNXTXMUBWJWKW
      LWMXGAXIWNOKXRPWNOKXHXJYCUPWOABXIYDGWPXRUUDWQRUIUATAXRECDXIPHDWRWSWTOXRXA
      OZIXRUUJUUDUUJUNXBXCXDXEXF $.
  $}

  ${
    xcnmcnc.1 $e |- N = ( norm ` U ) $.
    xcnmcnc.2 $e |- C = ( NDist ` U ) $.
    xcnmcnc.3 $e |- J = ( MetOpen ` C ) $.
    xcnmcnc.4 $e |- K = ( TopOpen ` CCfld ) $.
    $( The norm of a normed complex vector space is a continuous function to `
      CC ` . (For ` RR ` , see ~ xcnmcvcn .) (Contributed by NM, 12-Aug-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnmcnc $p |- ( U e. NVecC -> N e. ( J Cn K ) ) $=
    ( cxcnvecc wcel cr crest co ccn ctop wss cnfldtop cnrest2r ax-mp cioo crn
      ctg cfv tgioo2 eqcomi xcnmcvcn sselid )
      BJKCDLMNZONZCDONZEDPKUJUKQDIRLCDSTABCUIEFGHUAUBUCUDUIDIUEUFUGUH $.
  $}

  ${
    xcelimnv.1 $e |- X = ( Base ` U ) $.
    xcelimnv.2 $e |- Z = ( 0g ` U ) $.
    xcelimnv.3 $e |- U e. NVecC $.
    $( Hypothesis elimination lemma for normed complex vector spaces to assist
      weak deduction theorem. (Contributed by NM, 16-May-2007.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcelimnv $p |- if ( A e. X , A , Z ) e. X $=
    ( cxcnvecc wcel xcnvzcl ax-mp elimel )
      ADCBHIDCIGBCDEFJKL $.
  $}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Induced structures on complex linear subspaces
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xcsubbase.2 $e |- S = ( LSubSp ` W ) $.
    xcsubbase.3 $e |- U e. S $.
    xcsubbase.4 $e |- X = ( W |`s U ) $.
    xcsubbase.5 $e |- V = ( Base ` W ) $.
    $( The restricted structure has the given linear subspace as its carrier.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xcsubbase $p |- U = ( Base ` X ) $=
    ( wss cbs cfv wceq wcel lssss ax-mp ressbas2 )
      BCJBEKLMBANBCJGABCDIFOPBCEDHIQP $.
  $}

  ${
    xcsubnv.1 $e |- W e. NVecC $.
    xcsubnv.2 $e |- S = ( LSubSp ` W ) $.
    xcsubnv.3 $e |- U e. S $.
    xcsubnv.4 $e |- X = ( W |`s U ) $.
    $( A linear subspace with the induced structure is a normed module over the
      same complex field. Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcsubnv $p |- X e. NVecC $=
    cX cxcnvecc wcel cX cnlm cclm cin wcel cX csca cfv ccnfld wceq cX cnlm cclm
      cin wcel cX cnlm wcel cX cclm wcel cW cnlm wcel cU cS wcel cX cnlm wcel
      cW cxcnvecc wcel cW cnlm wcel xcsubnv.1 cW xcnvnlm ax-mp xcsubnv.3 cS cU
      cW cX xcsubnv.4 xcsubnv.2 lssnlm mp2an cX clmod wcel ccnfld ccnfld cc
      cress co wceq cc ccnfld csubrg cfv wcel cX cclm wcel cX cnlm wcel cX
      clmod wcel cW cnlm wcel cU cS wcel cX cnlm wcel cW cxcnvecc wcel cW cnlm
      wcel xcsubnv.1 cW xcnvnlm ax-mp xcsubnv.3 cS cU cW cX xcsubnv.4 xcsubnv.2
      lssnlm mp2an cX nlmlmod ax-mp ccnfld cc cress co ccnfld ccnfld crg wcel
      ccnfld cc cress co ccnfld wceq cnring cc ccnfld crg cnfldbas ressid ax-mp
      eqcomi ccnfld crg wcel cc ccnfld csubrg cfv wcel cnring cc ccnfld
      cnfldbas subrgid ax-mp ccnfld cc cX cU cS wcel ccnfld cX csca cfv wceq
      xcsubnv.3 cU ccnfld cW cX cS xcsubnv.4 cW csca cfv ccnfld cW cxcnvecc
      wcel cW csca cfv ccnfld wceq xcsubnv.1 cW xcnvfield ax-mp eqcomi resssca
      ax-mp isclmi mp3an cX cnlm cclm elin mpbir2an ccnfld cX csca cfv cU cS
      wcel ccnfld cX csca cfv wceq xcsubnv.3 cU ccnfld cW cX cS xcsubnv.4 cW
      csca cfv ccnfld cW cxcnvecc wcel cW csca cfv ccnfld wceq xcsubnv.1 cW
      xcnvfield ax-mp eqcomi resssca ax-mp eqcomi cX xcisnv mpbir2an $.
  $}

  ${
    xcsubchar.1 $e |- W e. NVecC $.
    xcsubchar.2 $e |- V = ( Base ` W ) $.
    xcsubchar.3 $e |- S = ( LSubSp ` W ) $.
    xcsubchar.4 $e |- X = ( W |`s U ) $.
    $( A subset is a linear subspace exactly when its induced structure is a
      normed space over the complex field. Prepared with AI assistance from
      OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcsubchar $p |- ( U e. S <-> ( U C_ V /\ X e. NVecC ) ) $=
    cU cS wcel cU cV wss cX cxcnvecc wcel wa cU cS wcel cU cV wss cX cxcnvecc
      wcel cS cU cV cW xcsubchar.2 xcsubchar.3 lssss cU cS wcel cW cU cress co
      cxcnvecc wcel cX cxcnvecc wcel cU cS wcel cW cU cress co cxcnvecc wcel cW
      cU cS wcel cU cV cif cress co cxcnvecc wcel cU cV cU cU cS wcel cU cV cif
      wceq cW cU cress co cW cU cS wcel cU cV cif cress co cxcnvecc cU cU cS
      wcel cU cV cif cW cress oveq2 eleq1d cS cU cS wcel cU cV cif cW cW cU cS
      wcel cU cV cif cress co xcsubchar.1 xcsubchar.3 cU cV cS cW clmod wcel cV
      cS wcel cW cxcnvecc wcel cW clmod wcel xcsubchar.1 cW xcnvlm ax-mp cS cV
      cW xcsubchar.2 xcsubchar.3 lss1 ax-mp elimel cW cU cS wcel cU cV cif
      cress co eqid xcsubnv dedth cX cW cU cress co cxcnvecc xcsubchar.4 eleq1i
      sylibr jca cU cV wss cX cxcnvecc wcel wa cU cV wss cX clmod wcel wa cU cS
      wcel cX cxcnvecc wcel cX clmod wcel cU cV wss cX xcnvlm anim2i cW clmod
      wcel cU cS wcel cU cV wss cX clmod wcel wa wb cW cxcnvecc wcel cW clmod
      wcel xcsubchar.1 cW xcnvlm ax-mp cS cU cV cW cX xcsubchar.4 xcsubchar.2
      xcsubchar.3 islss3 ax-mp sylibr impbii $.
  $}


  ${
    xcsubadd.3 $e |- U e. S $.
    xcsubadd.4 $e |- X = ( W |`s U ) $.
    xcsubadd.5 $e |- .+ = ( +g ` W ) $.
    $( The induced structure retains the ambient addition. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcsubadd $p |- .+ = ( +g ` X ) $=
    ( wcel cplusg cfv wceq ressplusg ax-mp )
      CBIAEJKLFCADEBGHMN $.
  $}

  ${
    xcsubsm.3 $e |- U e. S $.
    xcsubsm.4 $e |- X = ( W |`s U ) $.
    xcsubsm.5 $e |- .x. = ( .s ` W ) $.
    $( The induced structure retains the ambient scalar multiplication.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xcsubsm $p |- .x. = ( .s ` X ) $=
    ( wcel cvsca cfv wceq ressvsca ax-mp )
      CAIBEJKLFCBDEAGHMN $.
  $}

  ${
    xcsubdist.3 $e |- U e. S $.
    xcsubdist.4 $e |- X = ( W |`s U ) $.
    xcsubdist.5 $e |- D = ( dist ` W ) $.
    $( The induced structure retains the ambient distance operation. Prepared
      with AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xcsubdist $p |- D = ( dist ` X ) $=
    ( wcel cds cfv wceq ressds ax-mp )
      CBIAEJKLFCADEBGHMN $.
  $}

  ${
    xcsubzero.1 $e |- W e. NVecC $.
    xcsubzero.2 $e |- S = ( LSubSp ` W ) $.
    xcsubzero.3 $e |- U e. S $.
    xcsubzero.4 $e |- X = ( W |`s U ) $.
    xcsubzero.5 $e |- .0. = ( 0g ` W ) $.
    xcsubzero.6 $e |- Z = ( 0g ` X ) $.
    $( The induced zero vector is the ambient zero vector. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcsubzero $p |- Z = .0. $=
    cW clmod wcel cU cS wcel cZ c.0 wceq cW cxcnvecc wcel cW clmod wcel
      xcsubzero.1 cW xcnvlm ax-mp xcsubzero.3 cU cS cW cX c.0 cZ xcsubzero.4
      xcsubzero.5 xcsubzero.6 xcsubzero.2 lss0v mp2an $.
  $}

  ${
    xcsubdif.1 $e |- W e. NVecC $.
    xcsubdif.2 $e |- S = ( LSubSp ` W ) $.
    xcsubdif.3 $e |- U e. S $.
    xcsubdif.4 $e |- X = ( W |`s U ) $.
    xcsubdif.5 $e |- .- = ( -g ` W ) $.
    xcsubdif.6 $e |- M = ( -g ` X ) $.
    $( Subtraction agrees on pairs of subspace vectors. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xcsubdif $p |- ( ( A e. U /\ B e. U ) -> ( A .- B ) = ( A M B ) ) $=
    cU cW csubg cfv wcel cA.wceq cU wcel cB.wceq cU wcel cA.wceq cB.wceq c.mi
      co cA.wceq cB.wceq cM co wceq cW clmod wcel cU cS wcel cU cW csubg cfv
      wcel cW cxcnvecc wcel cW clmod wcel xcsubdif.1 cW xcnvlm ax-mp xcsubdif.3
      cS cU cW xcsubdif.2 lsssubg mp2an cU cW cX c.mi cM cA.wceq cB.wceq
      xcsubdif.5 xcsubdif.4 xcsubdif.6 subgsub mp3an1 $.
  $}

  ${
    xcsubnorm.1 $e |- W e. NVecC $.
    xcsubnorm.2 $e |- S = ( LSubSp ` W ) $.
    xcsubnorm.3 $e |- U e. S $.
    xcsubnorm.4 $e |- X = ( W |`s U ) $.
    xcsubnorm.5 $e |- V = ( Base ` W ) $.
    xcsubnorm.6 $e |- .0. = ( 0g ` W ) $.
    xcsubnorm.7 $e |- N = ( norm ` W ) $.
    $( The induced norm is the restriction of the ambient norm. Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xcsubnorm $p |- ( N |` U ) = ( norm ` X ) $=
    cW cmnd wcel c.0 cU wcel cU cV wss cN cU cres cX cnm cfv wceq cW cgrp wcel
      cW cmnd wcel cW cxcnvecc wcel cW cgrp wcel xcsubnorm.1 cW xcnvgrp ax-mp
      cW grpmnd ax-mp cW clmod wcel cU cS wcel c.0 cU wcel cW cxcnvecc wcel cW
      clmod wcel xcsubnorm.1 cW xcnvlm ax-mp xcsubnorm.3 cS cU cW c.0
      xcsubnorm.6 xcsubnorm.2 lss0cl mp2an cU cS wcel cU cV wss xcsubnorm.3 cS
      cU cV cW xcsubnorm.5 xcsubnorm.2 lssss ax-mp cU cV cW cX cN c.0
      xcsubnorm.4 xcsubnorm.5 xcsubnorm.6 xcsubnorm.7 ressnm mp3an $.
  $}

  ${
    xcsubmetric.1 $e |- W e. NVecC $.
    xcsubmetric.2 $e |- S = ( LSubSp ` W ) $.
    xcsubmetric.3 $e |- U e. S $.
    xcsubmetric.4 $e |- X = ( W |`s U ) $.
    xcsubmetric.5 $e |- V = ( Base ` W ) $.
    xcsubmetric.6 $e |- D = ( NDist ` W ) $.
    xcsubmetric.7 $e |- E = ( NDist ` X ) $.
    $( On the subspace, the induced metric is the ambient metric restricted to
      pairs of subspace vectors. Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcsubmetric $p |- E = ( D |` ( U X. U ) ) $=
    ( cds cfv cxp cres cxcnvecc wcel wceq xcsubnv xcsubbase xcimsres ax-mp
      reseq1i wss lssss xpss12 mp2an resabs1 eqtri eqid xcsubdist eqtr4i )
      DGOPCCQRACCQRGSTDGOPCCQRUABCFGHIJKUBDGCBCEFGIJKLUCNUDUEACCQRFOPCCQRGOP
      CCQRACCQRFOPEEQRCCQRFOPCCQRAFOPEEQRCCQFSTAFOPEEQRUAHAFELMUDUEUFCCQEEQU
      GFOPEEQRCCQRFOPCCQRUACEUGCEUGCCQEEQUGCBTCEUGJBCEFLIUHUECBTCEUGJBCEFLIU
      HUECECEUIUJFOPCCQEEQUKUEULFOPGOPCCQFOPBCFGJKFOPUMUNUFULUO $.
  $}


$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Operators on complex vector spaces
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Linear maps and subspaces
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xlof.1 $e |- F e. ( S LMHom T ) $.
    xlof.2 $e |- B = ( Base ` S ) $.
    xlof.3 $e |- C = ( Base ` T ) $.
    $( A linear map is a function between the underlying vector sets. See ~
      lmhmf . Prepared with AI assistance from OpenAI Codex. (Contributed by
      Owen Orger, 12-Dec-2026.) $)
    xlof $p |- F : B --> C $=
    cF cS cT clmhm co wcel cB.wceq cC cF wf xlof.1 cB.wceq cC cS cT cF xlof.2
      xlof.3 lmhmf ax-mp $.
  $}

  ${
    xlozero.1 $e |- F e. ( S LMHom T ) $.
    xlozero.2 $e |- Y = ( 0g ` S ) $.
    xlozero.3 $e |- .0. = ( 0g ` T ) $.
    $( A linear map preserves the zero vector. See ~ ghmid . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xlozero $p |- ( F ` Y ) = .0. $=
    cF cS cT cghm co wcel cY cF cfv c.0 wceq cF cS cT clmhm co wcel cF cS cT
      cghm co wcel xlozero.1 cS cT cF lmghm ax-mp cS cT cF cY c.0 xlozero.2
      xlozero.3 ghmid ax-mp $.
  $}

  ${
    xloadd.1 $e |- F e. ( S LMHom T ) $.
    xloadd.2 $e |- X = ( Base ` S ) $.
    xloadd.3 $e |- .+ = ( +g ` S ) $.
    xloadd.4 $e |- .+^ = ( +g ` T ) $.
    $( A linear map preserves vector addition. See ~ ghmlin . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xloadd $p |- ( ( U e. X /\ V e. X ) -> ( F ` ( U .+ V ) ) = ( ( F ` U ) .+^
      ( F ` V ) ) ) $=
    cF cS cT cghm co wcel cU cX wcel cV cX wcel cU cV c.pl co cF cfv cU cF cfv
      cV cF cfv c.pd co wceq cF cS cT clmhm co wcel cF cS cT cghm co wcel
      xloadd.1 cS cT cF lmghm ax-mp c.pl c.pd cS cT cU cF cV cX xloadd.2
      xloadd.3 xloadd.4 ghmlin mp3an1 $.
  $}

  ${
    xloinv.1 $e |- F e. ( S LMHom T ) $.
    xloinv.2 $e |- B = ( Base ` S ) $.
    xloinv.3 $e |- M = ( invg ` S ) $.
    xloinv.4 $e |- N = ( invg ` T ) $.
    $( A linear map preserves additive inverses. See ~ ghminv . Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xloinv $p |- ( X e. B -> ( F ` ( M ` X ) ) = ( N ` ( F ` X ) ) ) $=
    cF cS cT cghm co wcel cX cB.wceq wcel cX cM cfv cF cfv cX cF cfv cN cfv
      wceq cF cS cT clmhm co wcel cF cS cT cghm co wcel xloinv.1 cS cT cF lmghm
      ax-mp cB.wceq cS cT cF cM cN cX xloinv.2 xloinv.3 xloinv.4 ghminv mpan $.
  $}

  ${
    xlosub.1 $e |- F e. ( S LMHom T ) $.
    xlosub.2 $e |- B = ( Base ` S ) $.
    xlosub.3 $e |- .- = ( -g ` S ) $.
    xlosub.4 $e |- N = ( -g ` T ) $.
    $( A linear map preserves subtraction. See ~ ghmsub . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xlosub $p |- ( ( U e. B /\ V e. B ) -> ( F ` ( U .- V ) ) = ( ( F ` U ) N (
      F ` V ) ) ) $=
    cF cS cT cghm co wcel cU cB.wceq wcel cV cB.wceq wcel cU cV c.mi co cF cfv
      cU cF cfv cV cF cfv cN co wceq cF cS cT clmhm co wcel cF cS cT cghm co
      wcel xlosub.1 cS cT cF lmghm ax-mp cB.wceq cS cT cU cF c.mi cN cV
      xlosub.2 xlosub.3 xlosub.4 ghmsub mp3an1 $.
  $}

  ${
    xlosm.1 $e |- F e. ( S LMHom T ) $.
    xlosm.2 $e |- K = ( Scalar ` S ) $.
    xlosm.3 $e |- B = ( Base ` K ) $.
    xlosm.4 $e |- E = ( Base ` S ) $.
    xlosm.5 $e |- .x. = ( .s ` S ) $.
    xlosm.6 $e |- .X. = ( .s ` T ) $.
    $( A linear map preserves scalar multiples. See ~ lmhmlin . Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xlosm $p |- ( ( X e. B /\ Y e. E ) -> ( F ` ( X .x. Y ) ) = ( X .X. ( F ` Y
      ) ) ) $=
    cF cS cT clmhm co wcel cX cB.wceq wcel cY cE wcel cX cY c.x co cF cfv cX cY
      cF cfv c.xp co wceq xlosm.1 cB.wceq cS cT c.x c.xp cE cF cK cX cY xlosm.2
      xlosm.3 xlosm.4 xlosm.5 xlosm.6 lmhmlin mp3an1 $.
  $}

  ${
    xloima.1 $e |- F e. ( S LMHom T ) $.
    xloima.2 $e |- X = ( LSubSp ` S ) $.
    xloima.3 $e |- Y = ( LSubSp ` T ) $.
    $( A linear image of a subspace is a subspace. See ~ lmhmima . Prepared
      with AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xloima $p |- ( U e. X -> ( F " U ) e. Y ) $=
    cF cS cT clmhm co wcel cU cX wcel cF cU cima cY wcel xloima.1 cS cT cU cF
      cX cY xloima.2 xloima.3 lmhmima mpan $.
  $}

  ${
    xlopre.1 $e |- F e. ( S LMHom T ) $.
    xlopre.2 $e |- X = ( LSubSp ` S ) $.
    xlopre.3 $e |- Y = ( LSubSp ` T ) $.
    $( The inverse image of a subspace under a linear map is a subspace. See ~
      lmhmpreima . Prepared with AI assistance from OpenAI Codex. (Contributed
      by Owen Orger, 12-Dec-2026.) $)
    xlopre $p |- ( U e. Y -> ( `' F " U ) e. X ) $=
    cF cS cT clmhm co wcel cU cY wcel cF ccnv cU cima cX wcel xlopre.1 cS cT cU
      cF cX cY xlopre.2 xlopre.3 lmhmpreima mpan $.
  $}

  ${
    xlospan.1 $e |- F e. ( S LMHom T ) $.
    xlospan.2 $e |- V = ( Base ` S ) $.
    xlospan.3 $e |- K = ( LSpan ` S ) $.
    xlospan.4 $e |- L = ( LSpan ` T ) $.
    $( A linear map carries the span onto the span of the image. See ~ lmhmlsp
      . Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xlospan $p |- ( U C_ V -> ( F " ( K ` U ) ) = ( L ` ( F " U ) ) ) $=
    cF cS cT clmhm co wcel cU cV wss cF cU cK cfv cima cF cU cima cL cfv wceq
      xlospan.1 cS cT cU cF cK cL cV xlospan.2 xlospan.3 xlospan.4 lmhmlsp mpan
      $.
  $}

  ${
    xloran.1 $e |- F e. ( S LMHom T ) $.
    $( The range of a linear map is a subspace. See ~ lmhmrnlss . Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xloran $p |- ran F e. ( LSubSp ` T ) $=
    cF cS cT clmhm co wcel cF crn cT clss cfv wcel xloran.1 cS cT cF lmhmrnlss
      ax-mp $.
  $}

  ${
    xloker.1 $e |- F e. ( S LMHom T ) $.
    xloker.2 $e |- K = ( `' F " { .0. } ) $.
    xloker.3 $e |- .0. = ( 0g ` T ) $.
    xloker.4 $e |- U = ( LSubSp ` S ) $.
    $( The kernel of a linear map is a subspace. See ~ lmhmkerlss . Prepared
      with AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xloker $p |- K e. U $=
    cF cS cT clmhm co wcel cK cU wcel xloker.1 cS cT cU cF cK c.0 xloker.2
      xloker.3 xloker.4 lmhmkerlss ax-mp $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Bounded linear maps and operator norms
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xbolin.1 $e |- F e. ( S NMHom T ) $.
    $( A bounded linear map is linear. See ~ nmhmlmhm . Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xbolin $p |- F e. ( S LMHom T ) $=
    cF cS cT cnmhm co wcel cF cS cT clmhm co wcel xbolin.1 cS cT cF nmhmlmhm
      ax-mp $.
  $}

  ${
    xbobound.1 $e |- F e. ( S NMHom T ) $.
    xbobound.2 $e |- N = ( S normOp T ) $.
    xbobound.3 $e |- V = ( Base ` S ) $.
    xbobound.4 $e |- L = ( norm ` S ) $.
    xbobound.5 $e |- M = ( norm ` T ) $.
    $( Bound the norm of the image by the operator norm times the norm of the
      vector. See ~ nmoi . Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    xbobound $p |- ( X e. V -> ( M ` ( F ` X ) ) <_ ( ( N ` F ) x. ( L ` X ) )
      ) $=
    cF cS cT cnghm co wcel cX cV wcel cX cF cfv cM cfv cF cN cfv cX cL cfv cmul
      co cle wbr cF cS cT cnmhm co wcel cF cS cT cnghm co wcel xbobound.1 cS cT
      cF nmhmnghm ax-mp cS cT cF cL cM cN cV cX xbobound.2 xbobound.3
      xbobound.4 xbobound.5 nmoi mpan $.
  $}

  ${
    xbolip.1 $e |- F e. ( S NMHom T ) $.
    xbolip.2 $e |- N = ( S normOp T ) $.
    xbolip.3 $e |- V = ( Base ` S ) $.
    xbolip.4 $e |- C = ( dist ` S ) $.
    xbolip.5 $e |- D = ( dist ` T ) $.
    $( A bounded linear map is Lipschitz with its operator norm as a bound. See
      ~ nmods . Prepared with AI assistance from OpenAI Codex. (Contributed by
      Owen Orger, 12-Dec-2026.) $)
    xbolip $p |- ( ( A e. V /\ B e. V ) -> ( ( F ` A ) D ( F ` B ) ) <_ ( ( N `
      F ) x. ( A C B ) ) ) $=
    cF cS cT cnghm co wcel cA.wceq cV wcel cB.wceq cV wcel cA.wceq cF cfv
      cB.wceq cF cfv cD co cF cN cfv cA.wceq cB.wceq cC co cmul co cle wbr cF
      cS cT cnmhm co wcel cF cS cT cnghm co wcel xbolip.1 cS cT cF nmhmnghm
      ax-mp cA.wceq cB.wceq cC cD cS cT cF cN cV xbolip.2 xbolip.3 xbolip.4
      xbolip.5 nmods mp3an1 $.
  $}

  ${
    xbonorm.1 $e |- F e. ( S NMHom T ) $.
    xbonorm.2 $e |- N = ( S normOp T ) $.
    $( The norm of a bounded linear map is real. See ~ nmhmcl . Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xbonorm $p |- ( N ` F ) e. RR $=
    cF cS cT cnmhm co wcel cF cN cfv cr wcel xbonorm.1 cS cT cF cN xbonorm.2
      nmhmcl ax-mp $.
  $}

  ${
    xboadd.1 $e |- F e. ( S NMHom T ) $.
    xboadd.2 $e |- .+ = ( +g ` T ) $.
    $( The pointwise sum of two bounded linear maps is bounded and linear. See
      ~ nmhmplusg . Prepared with AI assistance from OpenAI Codex. (Contributed
      by Owen Orger, 12-Dec-2026.) $)
    xboadd $p |- ( G e. ( S NMHom T ) -> ( F oF .+ G ) e. ( S NMHom T ) ) $=
    cF cS cT cnmhm co wcel cG cS cT cnmhm co wcel cF cG c.pl cof co cS cT cnmhm
      co wcel xboadd.1 c.pl cS cT cF cG xboadd.2 nmhmplusg mpan $.
  $}

  ${
    xboco.1 $e |- F e. ( T NMHom U ) $.
    $( A composite of bounded linear maps is bounded and linear. See ~ nmhmco .
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xboco $p |- ( G e. ( S NMHom T ) -> ( F o. G ) e. ( S NMHom U ) ) $=
    cF cT cU cnmhm co wcel cG cS cT cnmhm co wcel cF cG ccom cS cU cnmhm co
      wcel xboco.1 cS cT cU cF cG nmhmco mpan $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Linear maps and the supremum over the unit ball
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $c LinC $.
    $( Syntax for ` LinC ` . $)
    cxclinc $a class LinC $.
  ${
    $d x y z w u t $.
    $( Complex linear maps characterized by preservation of linear
      combinations. Prepared with AI assistance from OpenAI Codex. (Contributed
      by Owen Orger, 12-Dec-2026.) $)
    df-xclinc $a |- LinC = ( u e. NVecC , w e. NVecC |-> { t e. ( ( Base ` w )
      ^m ( Base ` u ) ) | A. x e. CC A. y e. ( Base ` u ) A. z e. ( Base ` u )
      ( t ` ( ( x ( .s ` u ) y ) ( +g ` u ) z ) ) = ( ( x ( .s ` w ) ( t ` y )
      ) ( +g ` w ) ( t ` z ) ) } ) $.
  $}

  $c BallNorm $.
    $( Syntax for ` BallNorm ` . $)
    cxcballnorm $a class BallNorm $.
  ${
    $d x z w u t $.
    $( The supremum of the output norms over the closed unit ball. It may be
      infinite and the map need not be linear. Prepared with AI assistance from
      OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    df-xcballnorm $a |- BallNorm = ( u e. NVecC , w e. NVecC |-> ( t e. ( (
      Base ` w ) ^m ( Base ` u ) ) |-> sup ( { x | E. z e. ( Base ` u ) ( ( (
      norm ` u ) ` z ) <_ 1 /\ x = ( ( norm ` w ) ` ( t ` z ) ) ) } , RR* , < )
      ) ) $.
  $}

  $c BLinC $.
    $( Syntax for ` BLinC ` . $)
    cxcblinc $a class BLinC $.
  ${
    $d w u t $.
    $( Linear maps with finite supremum over the closed unit ball. Prepared
      with AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    df-xcblinc $a |- BLinC = ( u e. NVecC , w e. NVecC |-> { t e. ( u LinC w )
      | ( ( u BallNorm w ) ` t ) < +oo } ) $.
  $}

  $c ZeroC $.
    $( Syntax for ` ZeroC ` . $)
    cxczeroc $a class ZeroC $.
  ${
    $d w u $.
    $( The zero map between normed complex modules. Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    df-xczeroc $a |- ZeroC = ( u e. NVecC , w e. NVecC |-> ( ( Base ` u ) X. {
      ( 0g ` w ) } ) ) $.
  $}

  ${
    $d G u $.
    $d G w $.
    $d H u $.
    $d H w $.
    $d R u $.
    $d R w $.
    $d S u $.
    $d S w $.
    $d U t $.
    $d U u $.
    $d U w $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d W t $.
    $d W u $.
    $d W w $.
    $d W x $.
    $d W y $.
    $d W z $.
    $d X t $.
    $d X u $.
    $d X w $.
    $d Y t $.
    $d Y u $.
    $d Y w $.
    $d t u $.
    $d t w $.
    $d t x $.
    $d t y $.
    $d t z $.
    $d u w $.
    $d u x $.
    $d u y $.
    $d u z $.
    $d w x $.
    $d w y $.
    $d w z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xclnoval.1 $e |- X = ( Base ` U ) $.
    xclnoval.2 $e |- Y = ( Base ` W ) $.
    xclnoval.3 $e |- G = ( +g ` U ) $.
    xclnoval.4 $e |- H = ( +g ` W ) $.
    xclnoval.5 $e |- R = ( .s ` U ) $.
    xclnoval.6 $e |- S = ( .s ` W ) $.
    xclnoval.7 $e |- L = ( U LinC W ) $.
    $( The set of linear operators between two normed complex vector spaces.
      (Contributed by NM, 6-Nov-2007.) (Revised by Mario Carneiro,
      16-Nov-2013.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xclnoval $p |- ( ( U e. NVecC /\ W e. NVecC ) -> L = { t e. ( Y ^m X ) | A.
      x e. CC A. y e. X A. z e. X ( t ` ( ( x R y ) G z ) ) = ( ( x S ( t ` y )
      ) H ( t ` z ) ) } ) $=
    ( cxcnvecc wcel wa cxclinc co cv cfv wceq wral cc cmap crab vu vw cvsca
      cplusg cbs fveq2 eqtr4di oveq2d oveqd eqidd oveq123d fveqeq2d raleqbidv
      ralbidv rabeqbidv oveq1d eqeq2d 2ralbidv df-xclinc ovex rabex ovmpo
      eqtrid )
      GUAUBKUAUBUCJGKUDUEAUFZBUFZEUEZCUFZHUEZDUFZUGZVPVQWAUGZFUEZVSWAUGZIUEZUHZ
      CLUIBLUIZAUJUIZDMLUKUEZULZTUMGKUNUAUAVPVQUMUFZUOUGZUEZVSWLUPUGZUEZWAUGVPW
      CUNUFZUOUGZUEZWEWQUPUGZUEZUHZCWLUQUGZUIZBXCUIZAUJUIZDWQUQUGZXCUKUEZULWKUD
      WBXAUHZCLUIZBLUIZAUJUIZDXGLUKUEZULWLGUHZXFXLDXHXMXNXCLXGUKXNXCGUQUGLWLGUQ
      URNUSZUTXNXEXKAUJXNXDXJBXCLXOXNXBXICXCLXOXNWPVTXAWAXNWNVRVSVSWOHXNWOGUPUG
      HWLGUPURPUSXNWMEVPVQXNWMGUOUGEWLGUOURRUSVAXNVSVBVCVDVEVEVFVGWQKUHZXLWIDXM
      WJXPXGMLUKXPXGKUQUGMWQKUQUROUSVHXPXKWHAUJXPXIWGBLLCXPXAWFWBXPWSWDWEWEWTIX
      PWTKUPUGIWQKUPURQUSXPWRFVPWCXPWRKUOUGFWQKUOURSUSVAXPWEVBVCVIVJVFVGABCUNUM
      DVKWIDWJMLUKVLVMVNVO $.
  $}

  ${
    $d G w $.
    $d H w $.
    $d R w $.
    $d S w $.
    $d T w $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U w $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d W w $.
    $d W x $.
    $d W y $.
    $d W z $.
    $d X w $.
    $d Y w $.
    $d w x $.
    $d w y $.
    $d w z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcislno.1 $e |- X = ( Base ` U ) $.
    xcislno.2 $e |- Y = ( Base ` W ) $.
    xcislno.3 $e |- G = ( +g ` U ) $.
    xcislno.4 $e |- H = ( +g ` W ) $.
    xcislno.5 $e |- R = ( .s ` U ) $.
    xcislno.6 $e |- S = ( .s ` W ) $.
    xcislno.7 $e |- L = ( U LinC W ) $.
    $( The predicate "is a linear operator." (Contributed by NM, 4-Dec-2007.)
      (Revised by Mario Carneiro, 16-Nov-2013.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcislno $p |- ( ( U e. NVecC /\ W e. NVecC ) -> ( T e. L <-> ( T : X --> Y
      /\ A. x e. CC A. y e. X A. z e. X ( T ` ( ( x R y ) G z ) ) = ( ( x S ( T
      ` y ) ) H ( T ` z ) ) ) ) ) $=
    ( cxcnvecc wcel wa cv co vw cfv wceq wral cc cmap crab wf xclnoval eleq2d
      fveq1 oveq2d oveq12d eqeq12d 2ralbidv ralbidv elrab cbs fvexi elmap
      anbi1i bitri bitrdi )
      GUAUBKUAUBUCZFJUBFAUDZBUDZDUECUDZHUEZUFUDZUGZVJVKVNUGZEUEZVLVNUGZIUEZUHZC
      LUIBLUIZAUJUIZUFMLUKUEZULZUBZLMFUMZVMFUGZVJVKFUGZEUEZVLFUGZIUEZUHZCLUIBLU
      IZAUJUIZUCZVIJWDFABCUFDEGHIJKLMNOPQRSTUNUOWEFWCUBZWNUCWOWBWNUFFWCVNFUHZWA
      WMAUJWQVTWLBLLCWQVOWGVSWKVMVNFUPWQVQWIVRWJIWQVPWHVJEVKVNFUPUQVLVNFUPURUSU
      TVAVBWPWFWNMLFMKVCOVDLGVCNVDVEVFVGVH $.
  $}

  ${
    $d A t $.
    $d A u $.
    $d A w $.
    $d B t $.
    $d B w $.
    $d C t $.
    $d G t $.
    $d G u $.
    $d G w $.
    $d H t $.
    $d H u $.
    $d H w $.
    $d R t $.
    $d R u $.
    $d R w $.
    $d S t $.
    $d S u $.
    $d S w $.
    $d T t $.
    $d T u $.
    $d T w $.
    $d U t $.
    $d U u $.
    $d U w $.
    $d W t $.
    $d W u $.
    $d W w $.
    $d X t $.
    $d X u $.
    $d X w $.
    $d t u $.
    $d t w $.
    $d u w $.
    xclnolin.1 $e |- X = ( Base ` U ) $.
    xclnolin.2 $e |- Y = ( Base ` W ) $.
    xclnolin.3 $e |- G = ( +g ` U ) $.
    xclnolin.4 $e |- H = ( +g ` W ) $.
    xclnolin.5 $e |- R = ( .s ` U ) $.
    xclnolin.6 $e |- S = ( .s ` W ) $.
    xclnolin.7 $e |- L = ( U LinC W ) $.
    $( Basic linearity property of a linear operator. (Contributed by NM,
      4-Dec-2007.) (Revised by Mario Carneiro, 16-Nov-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xclnolin $p |- ( ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) /\ ( A e. CC /\ B
      e. X /\ C e. X ) ) -> ( T ` ( ( A R B ) G C ) ) = ( ( A S ( T ` B ) ) H (
      T ` C ) ) ) $=
    ( cxcnvecc wcel w3a vu cv vw co vt cfv wceq wral cc wf wa xcislno biimp3a
      simprd oveq1 fvoveq1d oveq1d eqeq12d oveq2 fveq2 oveq2d fveq2d rspc3v
      mpan9 )
      GUAUBZKUAUBZFJUBZUCZUDUEZUFUEZDUGZUHUEZHUGFUIZVLVMFUIZEUGZVOFUIZIUGZUJZUH
      LUKUFLUKUDULUKZAULUBBLUBCLUBUCABDUGZCHUGZFUIZABFUIZEUGZCFUIZIUGZUJZVKLMFU
      MZWBVHVIVJWKWBUNUDUFUHDEFGHIJKLMNOPQRSTUOUPUQWAWJAVMDUGZVOHUGFUIZAVQEUGZV
      SIUGZUJWCVOHUGZFUIZWGVSIUGZUJUDABUFUHCULLLVLAUJZVPWMVTWOWSVNWLVOFHVLAVMDU
      RUSWSVRWNVSIVLAVQEURUTVAVMBUJZWMWQWOWRWTWLWCVOFHVMBADVBUSWTWNWGVSIWTVQWFA
      EVMBFVCVDUTVAVOCUJZWQWEWRWIXAWPWDFVOCWCHVBVEXAVSWHWGIVOCFVCVDVAVFVG $.
  $}

  ${
    $d T x $.
    $d T y $.
    $d T z $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d W x $.
    $d W y $.
    $d W z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xclnof.1 $e |- X = ( Base ` U ) $.
    xclnof.2 $e |- Y = ( Base ` W ) $.
    xclnof.3 $e |- L = ( U LinC W ) $.
    $( A linear operator is a mapping. (Contributed by NM, 4-Dec-2007.)
      (Revised by Mario Carneiro, 18-Nov-2013.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xclnof $p |- ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) -> T : X --> Y ) $=
    ( cxcnvecc wcel wf wa vx.wal cv vy.tru cvsca cfv co vz cplusg wceq wral cc
      eqid xcislno simprbda 3impa )
      BJKZDJKZACKZEFALZUIUJMUKULNOZPOZBQRZSTOZBUARZSARUMUNARDQRZSUPARDUARZSUBTE
      UCPEUCNUDUCNPTUOURABUQUSCDEFGHUQUEUSUEUOUEURUEIUFUGUH $.
  $}

  ${
    xclno0.1 $e |- X = ( Base ` U ) $.
    xclno0.2 $e |- Y = ( Base ` W ) $.
    xclno0.3 $e |- Q = ( 0g ` U ) $.
    xclno0.4 $e |- Z = ( 0g ` W ) $.
    xclno0.5 $e |- L = ( U LinC W ) $.
    $( The value of a linear operator at zero is zero. (Contributed by NM,
      4-Dec-2007.) (Revised by Mario Carneiro, 18-Nov-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xclno0 $p |- ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) -> ( T ` Q ) = Z ) $=
    ( cxcnvecc wcel w3a c1 cneg cvsca cfv co cplusg cc wceq neg1cn a1i xcnvzcl
      3ad2ant1 3jca eqid xclnolin mpdan xcnvlinv fveq2d simp2 xclnof ffvelcdmd
      syl2anc 3eqtr3d )
      CNOZENOZBDOZPZQRZACSTZUAACUBTZUAZBTZVDABTZESTZUAVIEUBTZUAZVIHVCVDUCOZAFOZ
      VNPVHVLUDVCVMVNVNVMVCUEUFUTVAVNVBCFAIKUGZUHZVPUIVDAAVEVJBCVFVKDEFGIJVFUJZ
      VKUJZVEUJZVJUJZMUKULUTVAVHVIUDVBUTVGABUTVNVGAUDVOAVECVFFAIVQVSKUMULUNUHVC
      VAVIGOVLHUDUTVAVBUOVCFGABBCDEFGIJMUPVPUQVIVJEVKGHJVRVTLUMURUS $.
  $}

  ${
    $d S x $.
    $d S y $.
    $d S z $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d X x $.
    $d X y $.
    $d X z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xclnocoi.1 $e |- L = ( U LinC W ) $.
    xclnocoi.2 $e |- M = ( W LinC X ) $.
    xclnocoi.3 $e |- N = ( U LinC X ) $.
    xclnocoi.4 $e |- U e. NVecC $.
    xclnocoi.5 $e |- W e. NVecC $.
    xclnocoi.6 $e |- X e. NVecC $.
    xclnocoi.7 $e |- S e. L $.
    xclnocoi.8 $e |- T e. M $.
    $( The composition of two linear operators is linear. (Contributed by NM,
      12-Jan-2008.) (Revised by Mario Carneiro, 19-Nov-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xclnocoi $p |- ( T o. S ) e. N $=
    ( ccom wcel cbs cfv wf vx.wal cv vy.tru cvsca co vz cplusg wceq wral cc
      cxcnvecc eqid xclnof mp3an fco mp2an w3a xcnvscl mp3an1 xcnvgcl stoic3
      fvco3 sylancr id ffvelcdmi 3pm3.2i xclnolin mpan syl3an fveq2d simp2
      oveq2d simp3 oveq12d 3eqtr4rd eqtr4d rgen3 wa wb xcislno mpbir2an )
      BAQZFRZCSTZHSTZWCUAZUBUCZUDUCZCUETZUFZUGUCZCUHTZUFZWCTZWHWIWCTZHUETZUFZWL
      WCTZHUHTZUFZUIZUGWEUJUDWEUJUBUKUJZGSTZWFBUAZWEXDAUAZWGGULRZHULRZBERZXEMNP
      BGEHXDWFXDUMZWFUMZJUNUOCULRZXGADRZXFLMOACDGWEXDWEUMZXJIUNUOZWEXDWFBAUPUQX
      BUBUKWEUDUGWEWHUKRZWIWERZWLWERZURZWOWNATZBTZXAXSXFWNWERZWOYAUIXOXPXQWKWER
      ZXRYBXLXPXQYCLWHWIWJCWEXNWJUMZUSUTXLYCXRYBLWKWLCWMWEXNWMUMZVAUTVBWEXDWNBA
      VCVDXSWHWIATZGUETZUFWLATZGUHTZUFZBTZWHYFBTZWQUFZYHBTZWTUFZYAXAXPXPXQYFXDR
      ZXRYHXDRZYKYOUIZXPVEWEXDWIAXOVFWEXDWLAXOVFXGXHXIURXPYPYQURYRXGXHXIMNPVGWH
      YFYHYGWQBGYIWTEHXDWFXJXKYIUMZWTUMZYGUMZWQUMZJVHVIVJXSXTYJBXLXGXMURXSXTYJU
      IXLXGXMLMOVGWHWIWLWJYGACWMYIDGWEXDXNXJYEYSYDUUAIVHVIVKXSWRYMWSYNWTXSWPYLW
      HWQXSXFXQWPYLUIXOXPXQXRVLWEXDWIBAVCVDVMXSXFXRWSYNUIXOXPXQXRVNWEXDWLBAVCVD
      VOVPVQVRXLXHWDWGXCVSVTLNUBUDUGWJWQWCCWMWTFHWEWFXNXKYEYTYDUUBKWAUQWB $.
  $}

  ${
    xclnoadd.1 $e |- X = ( Base ` U ) $.
    xclnoadd.2 $e |- G = ( +g ` U ) $.
    xclnoadd.3 $e |- H = ( +g ` W ) $.
    xclnoadd.4 $e |- L = ( U LinC W ) $.
    $( Addition property of a linear operator. (Contributed by NM, 7-Dec-2007.)
      (Revised by Mario Carneiro, 19-Nov-2013.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xclnoadd $p |- ( ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) /\ ( A e. X /\ B
      e. X ) ) -> ( T ` ( A G B ) ) = ( ( T ` A ) H ( T ` B ) ) ) $=
    ( cxcnvecc wcel w3a wa c1 cvsca cfv co cc wceq 1re recni cbs eqid xclnolin
      mp3anr1 simp1 simpl xcnvsid syl2an fvoveq1d simpl2 wf xclnof ffvelcdm
      syl2anc oveq1d 3eqtr3d )
      DNOZHNOZCGOZPZAIOZBIOZQZQZRADSTZUAZBEUACTZRACTZHSTZUAZBCTZFUAZABEUACTV
      MVPFUAVERUBOVFVGVLVQUCRUDUERABVJVNCDEFGHIHUFTZJVRUGZKLVJUGZVNUGZMUHUIV
      IVKABCEVEVBVFVKAUCVHVBVCVDUJVFVGUKZAVJDIJVTULUMUNVIVOVMVPFVIVCVMVROZVO
      VMUCVBVCVDVHUOVEIVRCUPVFWCVHCDGHIVRJVSMUQWBIVRACURUMVMVNHVRVSWAULUSUTV
      A $.
  $}

  ${
    xclnosub.1 $e |- X = ( Base ` U ) $.
    xclnosub.2 $e |- M = ( -g ` U ) $.
    xclnosub.3 $e |- N = ( -g ` W ) $.
    xclnosub.4 $e |- L = ( U LinC W ) $.
    $( Subtraction property of a linear operator. (Contributed by NM,
      7-Dec-2007.) (Revised by Mario Carneiro, 19-Nov-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xclnosub $p |- ( ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) /\ ( A e. X /\ B
      e. X ) ) -> ( T ` ( A M B ) ) = ( ( T ` A ) N ( T ` B ) ) ) $=
    ( cxcnvecc wcel w3a wa c1 cneg cvsca cfv co cplusg wceq cc neg1cn cbs eqid
      xclnolin mp3anr1 ancom2s xcnvmval2 3expb 3ad2antl1 fveq2d simpl2 wf
      xclnof simpl ffvelcdm syl2an simpr syl3anc 3eqtr4d )
      DNOZHNOZCEOZPZAIOZBIOZQZQZRSZBDTUAZUBADUCUAZUBZCUAZVMBCUAZHTUAZUBACUAZHUC
      UAZUBZABFUBZCUAVTVRGUBZVHVJVIVQWBUDZVHVMUEOVJVIWEUFVMBAVNVSCDVOWAEHIHUGUA
      ZJWFUHZVOUHZWAUHZVNUHZVSUHZMUIUJUKVLWCVPCVEVFVKWCVPUDZVGVEVIVJWLABVNDVOFI
      JWHWJKULUMUNUOVLVFVTWFOZVRWFOZWDWBUDVEVFVGVKUPVHIWFCUQZVIWMVKCDEHIWFJWGMU
      RZVIVJUSIWFACUTVAVHWOVJWNVKWPVIVJVBIWFBCUTVAVTVRVSHWAGWFWGWIWKLULVCVD $.
  $}

  ${
    xclnomul.1 $e |- X = ( Base ` U ) $.
    xclnomul.2 $e |- R = ( .s ` U ) $.
    xclnomul.3 $e |- S = ( .s ` W ) $.
    xclnomul.4 $e |- L = ( U LinC W ) $.
    $( Scalar multiplication property of a linear operator. (Contributed by NM,
      5-Dec-2007.) (Revised by Mario Carneiro, 19-Nov-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xclnomul $p |- ( ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) /\ ( A e. CC /\ B
      e. X ) ) -> ( T ` ( A R B ) ) = ( A S ( T ` B ) ) ) $=
    ( cxcnvecc wcel w3a cc wa co c0g cfv cplusg wceq simpl simprl simprr simpl1
      eqid xcnvzcl syl cbs xclnolin syl13anc xcnvscl syl3anc xcnv0rid syl2anc
      fveq2d xclno0 oveq2d adantr simpl2 wf xclnof ffvelcdmd eqtrd 3eqtr3d )
      FNOZHNOZEGOZPZAQOZBIOZRZRZABCSZFTUAZFUBUAZSZEUAZABEUAZDSZVQEUAZHUBUAZSZVP
      EUAWBVOVKVLVMVQIOZVTWEUCVKVNUDVKVLVMUEZVKVLVMUFZVOVHWFVHVIVJVNUGZFIVQJVQU
      HZUIUJABVQCDEFVRWDGHIHUKUAZJWKUHZVRUHZWDUHZKLMULUMVOVSVPEVOVHVPIOZVSVPUCW
      IVOVHVLVMWOWIWGWHABCFIJKUNUOVPFVRIVQJWMWJUPUQURVOWEWBHTUAZWDSZWBVKWEWQUCV
      NVKWCWPWBWDVQEFGHIWKWPJWLWJWPUHZMUSUTVAVOVIWBWKOZWQWBUCVHVIVJVNVBZVOVIVLW
      AWKOWSWTWGVOIWKBEVKIWKEVCVNEFGHIWKJWLMVDVAWHVEAWADHWKWLLUNUOWBHWDWKWPWLWN
      WRUPUQVFVG $.
  $}

  ${
    xcnvo00.1 $e |- X = ( Base ` U ) $.
    $( Two ways to express a zero operator. (Contributed by NM, 27-Nov-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnvo00 $p |- ( ( U e. NVecC /\ T : X --> Y ) -> ( T = ( X X. { Z } ) <->
      ran T = { Z } ) ) $=
    ( wf wfn c0 wne csn cxp wceq crn wb cxcnvecc wcel ffn c0g cfv eqid xcnvzcl
      ne0d fconst5 syl2anr )
      CDAGACHCIJACEKZLMANUFMOBPQZCDARUGCBSTZBCUHFUHUAUBUCCEAUDUE $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Bounds for the operator norm
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d L u $.
    $d L w $.
    $d M u $.
    $d M w $.
    $d U t $.
    $d U u $.
    $d U w $.
    $d U x $.
    $d U z $.
    $d W t $.
    $d W u $.
    $d W w $.
    $d W x $.
    $d W z $.
    $d X t $.
    $d X u $.
    $d X w $.
    $d Y t $.
    $d Y u $.
    $d Y w $.
    $d t u $.
    $d t w $.
    $d t x $.
    $d t z $.
    $d u w $.
    $d u x $.
    $d u z $.
    $d w x $.
    $d w z $.
    $d x z $.
    xcnmoofval.1 $e |- X = ( Base ` U ) $.
    xcnmoofval.2 $e |- Y = ( Base ` W ) $.
    xcnmoofval.3 $e |- L = ( norm ` U ) $.
    xcnmoofval.4 $e |- M = ( norm ` W ) $.
    xcnmoofval.5 $e |- N = ( U BallNorm W ) $.
    $( The operator norm function. (Contributed by NM, 6-Nov-2007.) (Revised by
      Mario Carneiro, 16-Nov-2013.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmoofval $p |- ( ( U e. NVecC /\ W e. NVecC ) -> N = ( t e. ( Y ^m X )
      |-> sup ( { x | E. z e. X ( ( L ` z ) <_ 1 /\ x = ( M ` ( t ` z ) ) ) } ,
      RR* , < ) ) ) $=
    ( cxcnvecc wcel wa cxcballnorm co cmap cv cfv c1 cle wbr wceq wrex cab cxr
      clt csup cmpt vu vw cbs cnm fveq2 eqtr4di oveq2d fveq1d breq1d anbi1d
      rexeqbidv abbidv supeq1d mpteq12dv oveq1d eqeq2d anbi2d rexbidv
      df-xcballnorm ovex mptex ovmpo eqtrid )
      DPQHPQRGDHSTCJIUATZBUBZEUCZUDUEUFZAUBZVRCUBUCZFUCZUGZRZBIUHZAUIZUJUKULZUM
      ZOUNDHUOPPCUOUBZUPUCZUNUBZUPUCZUATZVRWLUQUCZUCZUDUEUFZWAWBWJUQUCZUCZUGZRZ
      BWMUHZAUIZUJUKULZUMWISCWKIUATZVTWTRZBIUHZAUIZUJUKULZUMWLDUGZCWNXDXEXIXJWM
      IWKUAXJWMDUPUCIWLDUPURKUSZUTXJUJXCXHUKXJXBXGAXJXAXFBWMIXKXJWQVTWTXJWPVSUD
      UEXJVRWOEXJWODUQUCEWLDUQURMUSVAVBVCVDVEVFVGWJHUGZCXEXIVQWHXLWKJIUAXLWKHUP
      UCJWJHUPURLUSVHXLUJXHWGUKXLXGWFAXLXFWEBIXLWTWDVTXLWSWCWAXLWBWRFXLWRHUQUCF
      WJHUQURNUSVAVIVJVKVEVFVGABUOUNCVLCVQWHJIUAVMVNVOVP $.
  $}

  ${
    $d L t $.
    $d M t $.
    $d T t $.
    $d T x $.
    $d T z $.
    $d U t $.
    $d U x $.
    $d U z $.
    $d W t $.
    $d W x $.
    $d W z $.
    $d X t $.
    $d Y t $.
    $d t x $.
    $d t z $.
    $d x z $.
    xcnmooval.1 $e |- X = ( Base ` U ) $.
    xcnmooval.2 $e |- Y = ( Base ` W ) $.
    xcnmooval.3 $e |- L = ( norm ` U ) $.
    xcnmooval.4 $e |- M = ( norm ` W ) $.
    xcnmooval.5 $e |- N = ( U BallNorm W ) $.
    $( The operator norm function. (Contributed by NM, 27-Nov-2007.) (Revised
      by Mario Carneiro, 16-Nov-2013.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmooval $p |- ( ( U e. NVecC /\ W e. NVecC /\ T : X --> Y ) -> ( N ` T )
      = sup ( { x | E. z e. X ( ( L ` z ) <_ 1 /\ x = ( M ` ( T ` z ) ) ) } ,
      RR* , < ) ) $=
    ( cxcnvecc wcel wf cfv cv c1 cle wbr wceq wa wrex cab cxr clt csup cmap co
      cbs fvexi elmap vt cmpt xcnmoofval fveq1d fveq1 fveq2d eqeq2d anbi2d
      rexbidv abbidv supeq1d eqid xrltso supex fvmpt sylan9eq sylan2br 3impa )
      DPQZHPQZIJCRZCGSZBTZESUAUBUCZATZVRCSZFSZUDZUEZBIUFZAUGZUHUIUJZUDZVPVNVOUE
      ZCJIUKULZQZWHJICJHUMLUNIDUMKUNUOWIWKVQCUPWJVSVTVRUPTZSZFSZUDZUEZBIUFZAUGZ
      UHUIUJZUQZSWGWICGWTABUPDEFGHIJKLMNOURUSUPCWSWGWJWTWLCUDZUHWRWFUIXAWQWEAXA
      WPWDBIXAWOWCVSXAWNWBVTXAWMWAFVRWLCUTVAVBVCVDVEVFWTVGUHWFUIVHVIVJVKVLVM $.
  $}

  ${
    $d T x $.
    $d T z $.
    $d W x $.
    $d W z $.
    $d X x $.
    $d X z $.
    $d Y x $.
    $d Y z $.
    $d x z $.
    xcnmosetre.1 $e |- Y = ( Base ` W ) $.
    xcnmosetre.2 $e |- N = ( norm ` W ) $.
    $( The set in the supremum of the operator norm definition ~ df-xcballnorm
      is a set of reals. (Contributed by NM, 13-Nov-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmosetre $p |- ( ( W e. NVecC /\ T : X --> Y ) -> { x | E. z e. X ( ( M `
      z ) <_ 1 /\ x = ( N ` ( T ` z ) ) ) } C_ RR ) $=
    ( cxcnvecc wcel wf wa cv cfv c1 cle wbr wceq wrex cr ffvelcdm xcnvcl sylan2
      anassrs eleq1 imbitrrid impcom adantrl rexlimdva2 abssdv )
      FKLZGHCMZNZBOZDPQRSZAOZUPCPZEPZTZNZBGUAAUBUOVBURUBLZBGUOUPGLZNZVAVCUQVAVE
      VCVEVCVAUTUBLZUMUNVDVFUNVDNUMUSHLVFGHUPCUCUSFEHIJUDUEUFURUTUBUGUHUIUJUKUL
      $.
  $}

  ${
    $d M x $.
    $d M y $.
    $d N x $.
    $d N y $.
    $d T x $.
    $d T y $.
    $d X x $.
    $d X y $.
    $d Z x $.
    $d Z y $.
    $d x y $.
    xcnmosetn0.1 $e |- X = ( Base ` U ) $.
    xcnmosetn0.2 $e |- Z = ( 0g ` U ) $.
    xcnmosetn0.3 $e |- M = ( norm ` U ) $.
    $( The set in the supremum of the operator norm definition ~ df-xcballnorm
      is nonempty. (Contributed by NM, 8-Dec-2007.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmosetn0 $p |- ( U e. NVecC -> ( N ` ( T ` Z ) ) e. { x | E. y e. X ( ( M
      ` y ) <_ 1 /\ x = ( N ` ( T ` y ) ) ) } ) $=
    ( cxcnvecc wcel cv cfv c1 cle wbr wceq wa wrex cab xcnvzcl cc0 xcnvz0 0le1
      eqbrtrdi eqid jctir fveq2 breq1d 2fveq3 eqeq2d anbi12d rspcev syl2anc
      fvex eqeq1 anbi2d rexbidv elab sylibr )
      DLMZBNZEOZPQRZHCOZFOZVDCOFOZSZTZBGUAZVHVFANZVISZTZBGUAZAUBMVCHGMHEOZPQRZV
      HVHSZTZVLDGHIJUCVCVRVSVCVQUDPQDEHJKUEUFUGVHUHUIVKVTBHGVDHSZVFVRVJVSWAVEVQ
      PQVDHEUJUKWAVIVHVHVDHFCULUMUNUOUPVPVLAVHVGFUQVMVHSZVOVKBGWBVNVJVFVMVHVIUR
      USUTVAVB $.
  $}

  ${
    $d T x $.
    $d T z $.
    $d U x $.
    $d U z $.
    $d W x $.
    $d W z $.
    $d X x $.
    $d X z $.
    $d Y x $.
    $d Y z $.
    $d x z $.
    xcnmoxr.1 $e |- X = ( Base ` U ) $.
    xcnmoxr.2 $e |- Y = ( Base ` W ) $.
    xcnmoxr.3 $e |- N = ( U BallNorm W ) $.
    $( The norm of an operator is an extended real. (Contributed by NM,
      27-Nov-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnmoxr $p |- ( ( U e. NVecC /\ W e. NVecC /\ T : X --> Y ) -> ( N ` T ) e.
      RR* ) $=
    ( cxcnvecc wcel wf w3a cfv vz cv cnm c1 cle wbr vx.wal wceq wa wrex cab cxr
      clt csup eqid xcnmooval wss cr xcnmosetre ressxr sstrdi supxrcl syl
      3adant1 eqeltrd )
      BJKZDJKZEFALZMACNOPZBQNZNRSTUAPVCANDQNZNUBUCOEUDUAUEZUFUGUHZUFUAOABVDVECD
      EFGHVDUIVEUIZIUJVAVBVGUFKZUTVAVBUCZVFUFUKVIVJVFULUFUAOAVDVEDEFHVHUMUNUOVF
      UPUQURUS $.
  $}

  ${
    $d T x $.
    $d T z $.
    $d U x $.
    $d U z $.
    $d W x $.
    $d W z $.
    $d X x $.
    $d X z $.
    $d Y x $.
    $d Y z $.
    $d x z $.
    xcnmooge0.1 $e |- X = ( Base ` U ) $.
    xcnmooge0.2 $e |- Y = ( Base ` W ) $.
    xcnmooge0.3 $e |- N = ( U BallNorm W ) $.
    $( The norm of an operator is nonnegative. (Contributed by NM, 8-Dec-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnmooge0 $p |- ( ( U e. NVecC /\ W e. NVecC /\ T : X --> Y ) -> 0 <_ ( N `
      T ) ) $=
    ( cxcnvecc wcel wf w3a cc0 c0g cfv cnm cxr 0xr a1i cr simp2 eqid xcnvzcl
      ffvelcdm sylan2 ancoms 3adant2 xcnvcl syl2anc rexrd xcnmoxr cle wbr
      xcnvge0 vz cv c1 vx.wal wceq wa wrex cab clt csup wss xcnmosetre ressxr
      sstrdi xcnmosetn0 supxrub syl2an 3impa 3comr xcnmooval breqtrrd xrletrd )
      BJKZDJKZEFALZMZNBOPZAPZDQPZPZACPZNRKWASTWAWEWAVSWCFKZWEUAKVRVSVTUBZVRVTWG
      VSVTVRWGVRVTWBEKWGBEWBGWBUCZUDEFWBAUEUFUGUHZWCDWDFHWDUCZUIUJUKABCDEFGHIUL
      WAVSWGNWEUMUNWHWJWCDWDFHWKUOUJWAWEUPUQZBQPZPURUMUNUSUQWLAPWDPUTVAUPEVBUSV
      CZRVDVEZWFUMVSVTVRWEWOUMUNZVSVTVRWPVSVTVAZWNRVFWEWNKWPVRWQWNUARUSUPAWMWDD
      EFHWKVGVHVIUSUPABWMWDEWBGWIWMUCZVJWNWEVKVLVMVNUSUPABWMWDCDEFGHWRWKIVOVPVQ
      $.
  $}

  ${
    $d T x $.
    $d T z $.
    $d U x $.
    $d U z $.
    $d W x $.
    $d W z $.
    $d X x $.
    $d X z $.
    $d Y x $.
    $d Y z $.
    $d x z $.
    xcnmorepnf.1 $e |- X = ( Base ` U ) $.
    xcnmorepnf.2 $e |- Y = ( Base ` W ) $.
    xcnmorepnf.3 $e |- N = ( U BallNorm W ) $.
    $( The norm of an operator is either real or plus infinity. (Contributed by
      NM, 8-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnmorepnf $p |- ( ( U e. NVecC /\ W e. NVecC /\ T : X --> Y ) -> ( ( N ` T
      ) e. RR <-> ( N ` T ) =/= +oo ) ) $=
    ( cxcnvecc wcel wf w3a vz cv cnm cfv c1 cle wbr vx.wal wceq wa wrex cab cxr
      clt csup cr cpnf wne wb wss c0 eqid xcnmosetre c0g xcnmosetn0 ne0d
      supxrre2 syl2anr 3impb xcnmooval eleq1d neeq1d 3bitr4d )
      BJKZDJKZEFALZMZNOZBPQZQRSTUAOVKAQDPQZQUBUCNEUDUAUEZUFUGUHZUIKZVOUJUKZACQZ
      UIKVRUJUKVGVHVIVPVQULZVHVIUCVNUIUMVNUNUKVSVGUANAVLVMDEFHVMUOZUPVGVNBUQQZA
      QVMQUANABVLVMEWAGWAUOVLUOZURUSVNUTVAVBVJVRVOUIUANABVLVMCDEFGHWBVTIVCZVDVJ
      VRVOUJWCVEVF $.
  $}

  ${
    xcnmoreltpnf.1 $e |- X = ( Base ` U ) $.
    xcnmoreltpnf.2 $e |- Y = ( Base ` W ) $.
    xcnmoreltpnf.3 $e |- N = ( U BallNorm W ) $.
    $( The norm of any operator is real iff it is less than plus infinity.
      (Contributed by NM, 8-Dec-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmoreltpnf $p |- ( ( U e. NVecC /\ W e. NVecC /\ T : X --> Y ) -> ( ( N `
      T ) e. RR <-> ( N ` T ) < +oo ) ) $=
    ( cxcnvecc wcel wf w3a cfv cr cpnf wne clt wbr xcnmorepnf cxr wceq wn wb
      xcnmoxr nltpnft syl necon2abid bitr4d )
      BJKDJKEFALMZACNZOKUKPQUKPRSZABCDEFGHITUJULUKPUJUKUAKUKPUBULUCUDABCDEFGHIU
      EUKUFUGUHUI $.
  $}

  ${
    xcnmogtmnf.1 $e |- X = ( Base ` U ) $.
    xcnmogtmnf.2 $e |- Y = ( Base ` W ) $.
    xcnmogtmnf.3 $e |- N = ( U BallNorm W ) $.
    $( The norm of an operator is greater than minus infinity. (Contributed by
      NM, 8-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnmogtmnf $p |- ( ( U e. NVecC /\ W e. NVecC /\ T : X --> Y ) -> -oo < ( N
      ` T ) ) $=
    ( cxcnvecc wcel wf w3a cfv cr cpnf wceq wn wb wo cmnf clt wbr wne
      xcnmorepnf df-ne bitrdi xor3 nbior sylbir mnfltxr 3syl )
      BJKDJKEFALMZACNZOKZUNPQZRZSZUOUPTZUAUNUBUCUMUOUNPUDUQABCDEFGHIUEUNPUFUGUR
      UOUPSRUSUOUPUHUOUPUIUJUNUKUL $.
  $}

  ${
    $d A x $.
    $d A y $.
    $d L x $.
    $d L y $.
    $d M x $.
    $d M y $.
    $d T x $.
    $d T y $.
    $d U x $.
    $d U y $.
    $d W x $.
    $d W y $.
    $d X x $.
    $d X y $.
    $d Y x $.
    $d Y y $.
    $d x y $.
    xcnmoolb.1 $e |- X = ( Base ` U ) $.
    xcnmoolb.2 $e |- Y = ( Base ` W ) $.
    xcnmoolb.3 $e |- L = ( norm ` U ) $.
    xcnmoolb.4 $e |- M = ( norm ` W ) $.
    xcnmoolb.5 $e |- N = ( U BallNorm W ) $.
    $( A lower bound for an operator norm. (Contributed by NM, 8-Dec-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnmoolb $p |- ( ( ( U e. NVecC /\ W e. NVecC /\ T : X --> Y ) /\ ( A e. X
      /\ ( L ` A ) <_ 1 ) ) -> ( M ` ( T ` A ) ) <_ ( N ` T ) ) $=
    ( cxcnvecc wcel wf w3a cfv c1 cle wbr wa vy.tru cv vx.wal wceq wrex cab cxr
      clt csup wss cr xcnmosetre ressxr sstrdi 3adant1 fveq2 breq1d 2fveq3
      eqeq2d anbi12d eqid biantru bitr4di rspcev fvex eqeq1 anbi2d rexbidv elab
      sylibr supxrub syl2an xcnmooval adantr breqtrrd )
      COPZGOPZHIBQZRZAHPADSZTUAUBZUCZUCABSZESZUDUEZDSZTUAUBZUFUEZWHBSESZUGZUCZU
      DHUHZUFUIZUJUKULZBFSZUAWBWPUJUMZWGWPPZWGWQUAUBWEVTWAWSVSVTWAUCWPUNUJUFUDB
      DEGHIKMUOUPUQURWEWJWGWLUGZUCZUDHUHZWTXBWDUDAHWHAUGZXBWDWGWGUGZUCWDXDWJWDX
      AXEXDWIWCTUAWHADUSUTXDWLWGWGWHAEBVAVBVCXEWDWGVDVEVFVGWOXCUFWGWFEVHWKWGUGZ
      WNXBUDHXFWMXAWJWKWGWLVIVJVKVLVMWPWGVNVOWBWRWQUGWEUFUDBCDEFGHIJKLMNVPVQVR
      $.
  $}

  ${
    $d A x $.
    $d A z $.
    $d L y $.
    $d L z $.
    $d M y $.
    $d M z $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U x $.
    $d U y $.
    $d W x $.
    $d W y $.
    $d X x $.
    $d X y $.
    $d X z $.
    $d Y x $.
    $d Y y $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcnmoubi.1 $e |- X = ( Base ` U ) $.
    xcnmoubi.2 $e |- Y = ( Base ` W ) $.
    xcnmoubi.3 $e |- L = ( norm ` U ) $.
    xcnmoubi.4 $e |- M = ( norm ` W ) $.
    xcnmoubi.5 $e |- N = ( U BallNorm W ) $.
    xcnmoubi.6 $e |- U e. NVecC $.
    xcnmoubi.7 $e |- W e. NVecC $.
    $( An upper bound for an operator norm. (Contributed by NM, 11-Dec-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnmoubi $p |- ( ( T : X --> Y /\ A e. RR* ) -> ( ( N ` T ) <_ A <-> A. x
      e. X ( ( L ` x ) <_ 1 -> ( M ` ( T ` x ) ) <_ A ) ) ) $=
    ( wf cxr wcel wa cfv cle wbr vz cv c1 vy.tru wceq wrex cab wral wi clt csup
      wb cxcnvecc xcnmooval mp3an12 breq1d adantr wss cr xcnmosetre mpan ressxr
      sstrdi supxrleub sylan bitrd wal eqeq1 anbi2d rexbidv ralab ralcom4
      ancomst impexp bitri albii fvex breq1 imbi2d ceqsalv ralbii r19.23v
      3bitr3i bitr4i bitrdi )
      IJCRZBSTZUAZCGUBZBUCUDZUEUFZBUCUDZUEAUFZEUBUGUCUDZUHUFZWQCUBZFUBZUIZUAZAI
      UJZUHUKZULZWRXABUCUDZUMZAIULZWLWNXESUNUOZBUCUDZXFWJWNXKUPWKWJWMXJBUCDUQTH
      UQTZWJWMXJUIPQUHACDEFGHIJKLMNOURUSUTVAWJXESVBWKXKXFUPWJXEVCSXLWJXEVCVBQUH
      ACEFHIJLNVDVEVFVGUEXEBVHVIVJXFWRWOXAUIZUAZAIUJZWPUMZUEVKZXIXDXOWPUEUHWSWO
      UIZXCXNAIXRXBXMWRWSWOXAVLVMVNVOXNWPUMZUEVKZAIULXSAIULZUEVKXIXQXSAIUEVPXTX
      HAIXTXMWRWPUMZUMZUEVKXHXSYCUEXSXMWRUAWPUMYCWRXMWPVQXMWRWPVRVSVTYBXHUEXAWT
      FWAXMWPXGWRWOXABUCWBWCWDVSWEYAXPUEXNWPAIWFVTWGWHWI $.
  $}

  ${
    $d A x $.
    $d T x $.
    $d U x $.
    $d W x $.
    $d X x $.
    $d Y x $.
    xcnmoub3i.1 $e |- X = ( Base ` U ) $.
    xcnmoub3i.2 $e |- Y = ( Base ` W ) $.
    xcnmoub3i.3 $e |- L = ( norm ` U ) $.
    xcnmoub3i.4 $e |- M = ( norm ` W ) $.
    xcnmoub3i.5 $e |- N = ( U BallNorm W ) $.
    xcnmoub3i.6 $e |- U e. NVecC $.
    xcnmoub3i.7 $e |- W e. NVecC $.
    $( An upper bound for an operator norm. (Contributed by NM, 12-Dec-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnmoub3i $p |- ( ( T : X --> Y /\ A e. RR /\ A. x e. X ( M ` ( T ` x ) )
      <_ ( A x. ( L ` x ) ) ) -> ( N ` T ) <_ ( abs ` A ) ) $=
    ( wf cr wcel cv cfv cmul co cle wbr wral cabs wa c1 wi cxcnvecc xcnvcl mpan
      remulcl sylan2 adantr recn abscld syl2an ad2antrr cc0 simpl xcnvge0 jca
      adantl leabs lemul1a syl31anc w3a 1red absge0d 3jca lemul2a sylan wceq
      recnd mulridd breqtrd letrd adantlll ffvelcdm sylancr adantlr adantll
      ad2antlr letr syl3anc mpan2d ex com23 ralimdva imp cxr wb rexrd xcnmoubi
      biimpar syldan 3impa )
      IJCRZBSTZAUAZCUBZFUBZBXCEUBZUCUDZUEUFZAIUGZCGUBBUHUBZUEUFZXAXBUIZXIXFUJUE
      UFZXEXJUEUFZUKZAIUGZXKXLXIXPXLXHXOAIXLXCITZUIZXMXHXNXRXMXHXNUKXRXMUIXHXGX
      JUEUFZXNXBXQXMXSXAXBXQUIZXMUIZXGXJXFUCUDZXJXTXGSTZXMXQXBXFSTZYCDULTZXQYDP
      XCDEIKMUMUNZBXFUOUPZUQXTYBSTZXMXBXJSTZYDYHXQXBBBURZUSZYFXJXFUOUTUQXBYIXQX
      MYKVAXTXGYBUEUFZXMXTXBYIYDVBXFUEUFZUIZBXJUEUFZYLXBXQVCXBYIXQYKUQZXQYNXBXQ
      YDYMYFYEXQYMPXCDEIKMVDUNVEVFXBYOXQBVGUQBXJXFVHVIUQYAYBXJUJUCUDZXJUEXTYDUJ
      STZYIVBXJUEUFZUIZVJXMYBYQUEUFXTYDYRYTXQYDXBYFVFXTVKXTYIYSYPXBYSXQXBBYJVLU
      QVEVMXFUJXJVNVOXBYQXJVPXQXMXBXJXBXJYKVQVRVAVSVTWAXRXHXSUIXNUKZXMXRXESTZYC
      YIUUAXAXQUUBXBXAXQUIHULTXDJTUUBQIJXCCWBXDHFJLNUMWCWDXBXQYCXAYGWEXBYIXAXQY
      KWFXEXGXJWGWHUQWIWJWKWLWMXLXKXPXBXAXJWNTXKXPWOXBXJYKWPAXJCDEFGHIJKLMNOPQW
      QUPWRWSWT $.
  $}

  ${
    $d A x $.
    $d T x $.
    $d U x $.
    $d W x $.
    $d X x $.
    $d Y x $.
    xcnmoub2i.1 $e |- X = ( Base ` U ) $.
    xcnmoub2i.2 $e |- Y = ( Base ` W ) $.
    xcnmoub2i.3 $e |- L = ( norm ` U ) $.
    xcnmoub2i.4 $e |- M = ( norm ` W ) $.
    xcnmoub2i.5 $e |- N = ( U BallNorm W ) $.
    xcnmoub2i.6 $e |- U e. NVecC $.
    xcnmoub2i.7 $e |- W e. NVecC $.
    $( An upper bound for an operator norm. (Contributed by NM, 11-Dec-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnmoub2i $p |- ( ( T : X --> Y /\ ( A e. RR /\ 0 <_ A ) /\ A. x e. X ( M `
      ( T ` x ) ) <_ ( A x. ( L ` x ) ) ) -> ( N ` T ) <_ A ) $=
    ( wf cr wcel cc0 cle wbr wa cv cfv cmul co wral w3a cabs xcnmoub3i 3adant2r
      wceq absid 3ad2ant2 breqtrd )
      IJCRZBSTZUABUBUCZUDZAUEZCUFFUFBVBEUFUGUHUBUCAIUIZUJCGUFZBUKUFZBUBURUSVCVD
      VEUBUCUTABCDEFGHIJKLMNOPQULUMVAURVEBUNVCBUOUPUQ $.
  $}

  ${
    $d N r $.
    $d T r $.
    $d T y $.
    $d U y $.
    $d W y $.
    $d X r $.
    $d X y $.
    $d Y r $.
    $d Y y $.
    $d r y $.
    xcnmobndi.1 $e |- X = ( Base ` U ) $.
    xcnmobndi.2 $e |- Y = ( Base ` W ) $.
    xcnmobndi.3 $e |- L = ( norm ` U ) $.
    xcnmobndi.4 $e |- M = ( norm ` W ) $.
    xcnmobndi.5 $e |- N = ( U BallNorm W ) $.
    xcnmobndi.6 $e |- U e. NVecC $.
    xcnmobndi.7 $e |- W e. NVecC $.
    $( Two ways to express that an operator is bounded. (Contributed by NM,
      11-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnmobndi $p |- ( T : X --> Y -> ( ( N ` T ) e. RR <-> E. r e. RR A. y e. X
      ( ( L ` y ) <_ 1 -> ( M ` ( T ` y ) ) <_ r ) ) ) $=
    ( wf cfv cr wcel cv cle wbr wrex c1 wi wral leid breq2 rspcev mpdan wa cxr
      cmnf clt cxcnvecc xcnmoxr mp3an12 adantr simprl xcnmogtmnf simprr xrre
      syl22anc rexlimdvaa impbid2 wb rexr xcnmoubi sylan2 rexbidva bitrd )
      HIBRZBFSZTUAZVOJUBZUCUDZJTUEZAUBZDSUFUCUDVTBSESVQUCUDUGAHUHZJTUEVNVPVSVPV
      OVOUCUDZVSVOUIVRWBJVOTVQVOVOUCUJUKULVNVRVPJTVNVQTUAZVRUMZUMVOUNUAZWCUOVOU
      PUDZVRVPVNWEWDCUQUAZGUQUAZVNWEPQBCFGHIKLOURUSUTVNWCVRVAVNWFWDWGWHVNWFPQBC
      FGHIKLOVBUSUTVNWCVRVCVOVQVDVEVFVGVNVRWAJTWCVNVQUNUAVRWAVHVQVIAVQBCDEFGHIK
      LMNOPQVJVKVLVM $.
  $}

  ${
    $d N r $.
    $d T r $.
    $d T y $.
    $d U y $.
    $d W y $.
    $d X r $.
    $d X y $.
    $d Y r $.
    $d Y y $.
    $d r y $.
    xcnmounbi.1 $e |- X = ( Base ` U ) $.
    xcnmounbi.2 $e |- Y = ( Base ` W ) $.
    xcnmounbi.3 $e |- L = ( norm ` U ) $.
    xcnmounbi.4 $e |- M = ( norm ` W ) $.
    xcnmounbi.5 $e |- N = ( U BallNorm W ) $.
    xcnmounbi.6 $e |- U e. NVecC $.
    xcnmounbi.7 $e |- W e. NVecC $.
    $( Two ways two express that an operator is unbounded. (Contributed by NM,
      11-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnmounbi $p |- ( T : X --> Y -> ( ( N ` T ) = +oo <-> A. r e. RR E. y e. X
      ( ( L ` y ) <_ 1 /\ r < ( M ` ( T ` y ) ) ) ) ) $=
    ( wf cv cfv c1 cle wbr clt wa wrex cr wral cpnf wcel wi wne wn xcnmobndi
      cxcnvecc wb xcnmorepnf mp3an12 ffvelcdm xcnvcl sylancr lenlt sylan an32s
      imbi2d imnan bitrdi ralbidva ralnex rexbidva rexnal 3bitr3d necon4abid )
      HIBRZASZDTUAUBUCZJSZVOBTZETZUDUCZUEZAHUFZJUGUHZBFTZUIVNWDUGUJZVPVSVQUBUCZ
      UKZAHUHZJUGUFZWDUIULZWCUMZABCDEFGHIJKLMNOPQUNCUOUJGUOUJZVNWEWJUPPQBCFGHIK
      LOUQURVNWIWBUMZJUGUFWKVNWHWMJUGVNVQUGUJZUEZWHWAUMZAHUHWMWOWGWPAHWOVOHUJZU
      EZWGVPVTUMZUKWPWRWFWSVPVNWQWNWFWSUPZVNWQUEZVSUGUJZWNWTXAWLVRIUJXBQHIVOBUS
      VRGEILNUTVAVSVQVBVCVDVEVPVTVFVGVHWAAHVIVGVJWBJUGVKVGVLVM $.
  $}

  ${
    $d L f $.
    $d L y $.
    $d M f $.
    $d M y $.
    $d N k $.
    $d T f $.
    $d T k $.
    $d T y $.
    $d U y $.
    $d W y $.
    $d X f $.
    $d X k $.
    $d X y $.
    $d Y k $.
    $d Y y $.
    $d f k $.
    $d f y $.
    $d k y $.
    xcnmounbseqi.1 $e |- X = ( Base ` U ) $.
    xcnmounbseqi.2 $e |- Y = ( Base ` W ) $.
    xcnmounbseqi.3 $e |- L = ( norm ` U ) $.
    xcnmounbseqi.4 $e |- M = ( norm ` W ) $.
    xcnmounbseqi.5 $e |- N = ( U BallNorm W ) $.
    xcnmounbseqi.6 $e |- U e. NVecC $.
    xcnmounbseqi.7 $e |- W e. NVecC $.
    $( An unbounded operator determines an unbounded sequence. (Contributed by
      NM, 11-Jan-2008.) (Revised by Mario Carneiro, 7-Apr-2013.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmounbseqi $p |- ( ( T : X --> Y /\ ( N ` T ) = +oo ) -> E. f ( f : NN
      --> X /\ A. k e. NN ( ( L ` ( f ` k ) ) <_ 1 /\ k < ( M ` ( T ` ( f ` k )
      ) ) ) ) ) $=
    ( wf cfv cpnf wceq wa vy.tru cv c1 cle wbr clt wrex cr wral cn wex
      xcnmounbi biimpa wcel nnre imim1i ralimi2 cbs fvexi nnenom fveq2 breq1d
      2fveq3 breq2d anbi12d axcc4 3syl )
      IJBRZBGSTUAZUBUCUDZESZUEUFUGZDUDZVLBSFSZUHUGZUBZUCIUIZDUJUKZVSDULUKULIAUD
      ZRVOWASZESZUEUFUGZVOWBBSFSZUHUGZUBZDULUKUBAUMVJVKVTUCBCEFGHIJDKLMNOPQUNUO
      VSVSDUJULVOULUPVOUJUPVSVOUQURUSVRWGUCIADULICUTKVAVBVLWBUAZVNWDVQWFWHVMWCU
      EUFVLWBEVCVDWHVPWEVOUHVLWBFBVEVFVGVHVI $.
  $}

  ${
    $d L f $.
    $d L y $.
    $d M f $.
    $d M y $.
    $d N k $.
    $d T f $.
    $d T k $.
    $d T y $.
    $d U y $.
    $d W y $.
    $d X f $.
    $d X k $.
    $d X y $.
    $d Y k $.
    $d Y y $.
    $d f k $.
    $d f y $.
    $d k y $.
    xcnmobndseqi.1 $e |- X = ( Base ` U ) $.
    xcnmobndseqi.2 $e |- Y = ( Base ` W ) $.
    xcnmobndseqi.3 $e |- L = ( norm ` U ) $.
    xcnmobndseqi.4 $e |- M = ( norm ` W ) $.
    xcnmobndseqi.5 $e |- N = ( U BallNorm W ) $.
    xcnmobndseqi.6 $e |- U e. NVecC $.
    xcnmobndseqi.7 $e |- W e. NVecC $.
    $( A bounded sequence determines a bounded operator. (Contributed by NM,
      18-Jan-2008.) (Revised by Mario Carneiro, 7-Apr-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmobndseqi $p |- ( ( T : X --> Y /\ A. f ( ( f : NN --> X /\ A. k e. NN (
      L ` ( f ` k ) ) <_ 1 ) -> E. k e. NN ( M ` ( T ` ( f ` k ) ) ) <_ k ) )
      -> ( N ` T ) e. RR ) $=
    ( wf cn cv cfv c1 cle wbr wral wa wrex wi wal cr wcel vy.tru impexp r19.35
      imbi2i bitr4i albii wn wex cbs fvexi nnenom wceq fveq2 breq1d 2fveq3
      imbi12d notbid axcc4 con3i dfrex2 alinexa bitri dfral2 rexbii rexnal
      3imtr4i nnre anim1i reximi2 syl sylbi xcnmobndi imbitrrid imp )
      IJBRZSIATZRZDTZWGUAZEUAZUBUCUDZDSUEZUFWJBUAFUAZWIUCUDZDSUGZUHZAUIZBGUAUJU
      KZWRWSWFULTZEUAZUBUCUDZWTBUAFUAZWIUCUDZUHZULIUEZDUJUGZWRWHWLWOUHZDSUGZUHZ
      AUIZXGWQXJAWQWHWMWPUHZUHXJWHWMWPUMXIXLWHWLWODSUNUOUPUQXKXFDSUGZXGWHXHURZD
      SUEZUFAUSZURZXEURZULIUGZDSUEZURZXKXMXTXPXRXNULIADSICUTKVAVBWTWJVCZXEXHYBX
      BWLXDWOYBXAWKUBUCWTWJEVDVEYBXCWNWIUCWTWJFBVFVEVGVHVIVJXKWHXOURZUHZAUIXQXJ
      YDAXIYCWHXHDSVKUOUQWHXOAVLVMXMXSURZDSUGYAXFYEDSXEULIVNVOXSDSVPVMVQXFXFDSU
      JWISUKWIUJUKXFWIVRVSVTWAWBULBCEFGHIJDKLMNOPQWCWDWE $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Finiteness of the unit ball supremum
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d L t $.
    $d L u $.
    $d L w $.
    $d N u $.
    $d N w $.
    $d U t $.
    $d U u $.
    $d U w $.
    $d W t $.
    $d W u $.
    $d W w $.
    $d t u $.
    $d t w $.
    $d u w $.
    xcbloval.1 $e |- N = ( U BallNorm W ) $.
    xcbloval.2 $e |- L = ( U LinC W ) $.
    xcbloval.3 $e |- B = ( U BLinC W ) $.
    $( The class of bounded linear operators between two normed complex vector
      spaces. (Contributed by NM, 6-Nov-2007.) (Revised by Mario Carneiro,
      16-Nov-2013.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcbloval $p |- ( ( U e. NVecC /\ W e. NVecC ) -> B = { t e. L | ( N ` t ) <
      +oo } ) $=
    ( cxcnvecc wcel wa cxcblinc co cv cfv cpnf clt wbr crab vu vw cxcballnorm
      cxclinc wceq oveq1 fveq1d breq1d rabeqbidv oveq2 eqtr4di df-xcblinc ovexi
      rabex ovmpo eqtrid )
      CJKFJKLACFMNBOZEPZQRSZBDTZIUACFUBJJUQUAOZUBOZUCNZPZQRSZBVAVBUDNZTUTMUQCVB
      UCNZPZQRSZBCVBUDNZTVACUEZVEVIBVFVJVACVBUDUFVKVDVHQRVKUQVCVGVACVBUCUFUGUHU
      IVBFUEZVIUSBVJDVLVJCFUDNDVBFCUDUJHUKVLVHURQRVLUQVGEVLVGCFUCNEVBFCUCUJGUKU
      GUHUIUBUABULUSBDDCFUDHUMUNUOUP $.
  $}

  ${
    $d L t $.
    $d N t $.
    $d T t $.
    $d U t $.
    $d W t $.
    xcisblo.1 $e |- N = ( U BallNorm W ) $.
    xcisblo.2 $e |- L = ( U LinC W ) $.
    xcisblo.3 $e |- B = ( U BLinC W ) $.
    $( The predicate "is a bounded linear operator." (Contributed by NM,
      6-Nov-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcisblo $p |- ( ( U e. NVecC /\ W e. NVecC ) -> ( T e. B <-> ( T e. L /\ (
      N ` T ) < +oo ) ) ) $=
    ( cxcnvecc wcel wa vt cv cfv cpnf clt wbr crab xcbloval eleq2d wceq fveq2
      breq1d elrab bitrdi )
      CJKFJKLZBAKBMNZEOZPQRZMDSZKBDKBEOZPQRZLUGAUKBAMCDEFGHITUAUJUMMBDUHBUBUIUL
      PQUHBEUCUDUEUF $.
  $}

  ${
    xcisblo2.1 $e |- N = ( U BallNorm W ) $.
    xcisblo2.2 $e |- L = ( U LinC W ) $.
    xcisblo2.3 $e |- B = ( U BLinC W ) $.
    $( The predicate "is a bounded linear operator." (Contributed by NM,
      8-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcisblo2 $p |- ( ( U e. NVecC /\ W e. NVecC ) -> ( T e. B <-> ( T e. L /\ (
      N ` T ) e. RR ) ) ) $=
    ( cxcnvecc wcel wa cfv cpnf clt wbr cr xcisblo wb cbs wf eqid xclnof
      xcnmoreltpnf syld3an3 3expa pm5.32da bitr4d )
      CJKZFJKZLZBAKBDKZBEMZNOPZLULUMQKZLABCDEFGHIRUKULUOUNUIUJULUOUNSZUIUJULCTM
      ZFTMZBUAUPBCDFUQURUQUBZURUBZHUCBCEFUQURUSUTGUDUEUFUGUH $.
  $}

  ${
    xcbloln.1 $e |- L = ( U LinC W ) $.
    xcbloln.2 $e |- B = ( U BLinC W ) $.
    $( A bounded operator is a linear operator. (Contributed by NM,
      8-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcbloln $p |- ( ( U e. NVecC /\ W e. NVecC /\ T e. B ) -> T e. L ) $=
    ( cxcnvecc wcel wa cxcballnorm co cfv cpnf clt wbr eqid xcisblo simprbda
      3impa )
      CHIZEHIZBAIZBDIZUAUBJUCUDBCEKLZMNOPABCDUEEUEQFGRST $.
  $}

  ${
    xcblof.1 $e |- X = ( Base ` U ) $.
    xcblof.2 $e |- Y = ( Base ` W ) $.
    xcblof.3 $e |- B = ( U BLinC W ) $.
    $( A bounded operator is an operator. (Contributed by NM, 8-Dec-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcblof $p |- ( ( U e. NVecC /\ W e. NVecC /\ T e. B ) -> T : X --> Y ) $=
    ( cxcnvecc wcel cxclinc co wf eqid xcbloln xclnof syld3an3 )
      CJKDJKBAKBCDLMZKEFBNABCSDSOZIPBCSDEFGHTQR $.
  $}

  ${
    xcnmblore.1 $e |- X = ( Base ` U ) $.
    xcnmblore.2 $e |- Y = ( Base ` W ) $.
    xcnmblore.3 $e |- N = ( U BallNorm W ) $.
    xcnmblore.4 $e |- B = ( U BLinC W ) $.
    $( The norm of a bounded operator is a real number. (Contributed by NM,
      8-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnmblore $p |- ( ( U e. NVecC /\ W e. NVecC /\ T e. B ) -> ( N ` T ) e. RR
      ) $=
    ( cxcnvecc wcel w3a cfv cr cmnf clt wbr cpnf wf xcblof xcnmogtmnf syld3an3
      wa cxclinc co eqid xcisblo simplbda 3impa cxr wb xcnmoxr xrrebnd syl
      mpbir2and )
      CLMZELMZBAMZNZBDOZPMZQVBRSZVBTRSZURUSUTFGBUAZVDABCEFGHIKUBZBCDEFGHIJUCUDU
      RUSUTVEURUSUEUTBCEUFUGZMVEABCVHDEJVHUHKUIUJUKVAVBULMZVCVDVEUEUMURUSUTVFVI
      VGBCDEFGHIJUNUDVBUOUPUQ $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  The zero map and its norm
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d U u $.
    $d U w $.
    $d W u $.
    $d W w $.
    $d X u $.
    $d X w $.
    $d Z u $.
    $d Z w $.
    $d u w $.
    xc0ofval.1 $e |- X = ( Base ` U ) $.
    xc0ofval.2 $e |- Z = ( 0g ` W ) $.
    xc0ofval.3 $e |- O = ( U ZeroC W ) $.
    $( The zero operator between two normed complex vector spaces. (Contributed
      by NM, 28-Nov-2007.) (Revised by Mario Carneiro, 16-Nov-2013.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xc0ofval $p |- ( ( U e. NVecC /\ W e. NVecC ) -> O = ( X X. { Z } ) ) $=
    ( cxcnvecc wcel wa cxczeroc co csn cxp vu vw cv cbs cfv c0g wceq fveq2
      eqtr4di xpeq1d sneqd xpeq2d df-xczeroc fvexi snex xpex ovmpo eqtrid )
      AIJCIJKBACLMDENZOZHPACQIIPRZSTZQRZUATZNZOUOLDUTOUPAUBZUQDUTVAUQASTDUPASUC
      FUDUEURCUBZUTUNDVBUSEVBUSCUATEURCUAUCGUDUFUGQPUHDUNDASFUIEUJUKULUM $.
  $}

  ${
    xc0oval.1 $e |- X = ( Base ` U ) $.
    xc0oval.2 $e |- Z = ( 0g ` W ) $.
    xc0oval.3 $e |- O = ( U ZeroC W ) $.
    $( Value of the zero operator. (Contributed by NM, 28-Nov-2007.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xc0oval $p |- ( ( U e. NVecC /\ W e. NVecC /\ A e. X ) -> ( O ` A ) = Z )
      $=
    ( cxcnvecc wcel w3a cfv csn cxp wceq wa xc0ofval fveq1d 3adant3 c0g fvexi
      fvconst2 3ad2ant3 eqtrd )
      BJKZDJKZAEKZLACMZAEFNOZMZFUFUGUIUKPUHUFUGQACUJBCDEFGHIRSTUHUFUKFPUGEFAFDU
      AHUBUCUDUE $.
  $}

  ${
    xc0oo.1 $e |- X = ( Base ` U ) $.
    xc0oo.2 $e |- Y = ( Base ` W ) $.
    xc0oo.3 $e |- Z = ( U ZeroC W ) $.
    $( The zero operator is an operator. (Contributed by NM, 28-Nov-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xc0oo $p |- ( ( U e. NVecC /\ W e. NVecC ) -> Z : X --> Y ) $=
    ( cxcnvecc wcel wa wf c0g cfv csn cxp wss fvex fconst eqid xcnvzcl snssd
      fss sylancr adantl xc0ofval feq1d mpbird )
      AIJZBIJZKZCDELCDCBMNZOZPZLZUJUOUIUJCUMUNLUMDQUOCULBMRSUJULDBDULGULTZUAUBC
      UMDUNUCUDUEUKCDEUNAEBCULFUPHUFUGUH $.
  $}

  ${
    $d U x $.
    $d U y $.
    $d U z $.
    $d W x $.
    $d W y $.
    $d W z $.
    $d Z x $.
    $d Z y $.
    $d Z z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xc0lno.1 $e |- Z = ( U ZeroC W ) $.
    xc0lno.2 $e |- L = ( U LinC W ) $.
    $( The zero operator is linear. (Contributed by NM, 28-Nov-2007.) (Revised
      by Mario Carneiro, 19-Nov-2013.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xc0lno $p |- ( ( U e. NVecC /\ W e. NVecC ) -> Z e. L ) $=
    ( cxcnvecc wcel wa cbs cfv wf vx.wal cv vy.tru cvsca co vz cplusg wceq wral
      cc eqid xc0oo c0g simplll simpllr simplr simprl xcnvscl syl3anc simprr
      xcnvgcl xc0oval oveq2d oveq12d xcnvsz syl2anc oveq1d xcnvzcl xcnv0rid
      syl2anc2 3eqtrd eqtr4d ralrimivva ralrimiva xcislno mpbir2and )
      AGHZCGHZIZDBHAJKZCJKZDLMNZONZAPKZQZRNZASKZQZDKZVNVODKZCPKZQZVRDKZCSKZQZTZ
      RVLUAOVLUAZMUBUAACVLVMDVLUCZVMUCZEUDVKWIMUBVKVNUBHZIZWHOVLVLRWMVOVLHZVRVL
      HZIZIZWACUEKZWGWQVIVJVTVLHZWAWRTVIVJWLWPUFZVIVJWLWPUGZWQVIVQVLHZWOWSWTWQV
      IWLWNXBWTVKWLWPUHZWMWNWOUIZVNVOVPAVLWJVPUCZUJUKWMWNWOULZVQVRAVSVLWJVSUCZU
      MUKVTADCVLWRWJWRUCZEUNUKWQWGVNWRWCQZWRWFQWRWRWFQZWRWQWDXIWEWRWFWQWBWRVNWC
      WQVIVJWNWBWRTWTXAXDVOADCVLWRWJXHEUNUKUOWQVIVJWOWEWRTWTXAXFVRADCVLWRWJXHEU
      NUKUPWQXIWRWRWFWQVJWLXIWRTXAXCVNWCCWRWCUCZXHUQURUSWQVJWRVMHXJWRTXACVMWRWK
      XHUTWRCWFVMWRWKWFUCZXHVAVBVCVDVEVFMORVPWCDAVSWFBCVLVMWJWKXGXLXEXKFVGVH $.
  $}

  ${
    $d U x $.
    $d U z $.
    $d W x $.
    $d W z $.
    $d Z x $.
    $d Z z $.
    $d x z $.
    xcnmoo0.1 $e |- N = ( U BallNorm W ) $.
    xcnmoo0.2 $e |- Z = ( U ZeroC W ) $.
    $( The operator norm of the zero operator. (Contributed by NM,
      27-Nov-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnmoo0 $p |- ( ( U e. NVecC /\ W e. NVecC ) -> ( N ` Z ) = 0 ) $=
    ( cxcnvecc wcel wa cfv cc0 csn cxr clt csup vz cv cnm c1 cle wbr vx.wal
      wceq cbs wrex cab wf eqid xc0oo xcnmooval mpd3an3 df-sn wb c0g xcnvzcl
      xcnvz0 0le1 eqbrtrdi fveq2 breq1d rspcev syl2anc biantrurd adantr xc0oval
      3expa fveq2d ad2antlr eqtrd eqeq2d anbi2d rexbidva r19.41v bitr2di bitrd
      abbidv eqtr2id supeq1d wor xrltso 0xr supsn mp2an eqtrdi )
      AGHZCGHZIZDBJZKLZMNOZKWGWHPQZARJZJZSTUAZUBQZWKDJZCRJZJZUCZIZPAUDJZUEZUBUF
      ZMNOZWJWEWFXACUDJZDUGWHXDUCACXAXEDXAUHZXEUHZFUIUBPDAWLWQBCXAXEXFXGWLUHZWQ
      UHZEUJUKWGMXCWINWGWIWOKUCZUBUFXCUBKULWGXJXBUBWGXJWNPXAUEZXJIZXBWEXJXLUMWF
      WEXKXJWEAUNJZXAHXMWLJZSTUAZXKAXAXMXFXMUHZUOWEXNKSTAWLXMXPXHUPUQURWNXOPXMX
      AWKXMUCWMXNSTWKXMWLUSUTVAVBVCVDWGXBWNXJIZPXAUEXLWGWTXQPXAWGWKXAHZIZWSXJWN
      XSWRKWOXSWRCUNJZWQJZKXSWPXTWQWEWFXRWPXTUCWKADCXAXTXFXTUHZFVEVFVGWFYAKUCWE
      XRCWQXTYBXIUPVHVIVJVKVLWNXJPXAVMVNVOVPVQVRVIMNVSKMHWJKUCVTWAMKNWBWCWD $.
  $}

  ${
    xc0blo.1 $e |- Z = ( U ZeroC W ) $.
    xc0blo.2 $e |- B = ( U BLinC W ) $.
    $( The zero operator is a bounded linear operator. (Contributed by NM,
      8-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xc0blo $p |- ( ( U e. NVecC /\ W e. NVecC ) -> Z e. B ) $=
    ( cxcnvecc wcel wa cxclinc co cxcballnorm cfv cr eqid xc0lno cc0 xcnmoo0
      0re eqeltrdi xcisblo2 mpbir2and )
      BGHCGHIZDAHDBCJKZHDBCLKZMZNHBUDCDEUDOZPUCUFQNBUECDUEOZERSTADBUDUECUHUGFUA
      UB $.
  $}

  ${
    $d K y $.
    $d K z $.
    $d M y $.
    $d M z $.
    $d N x $.
    $d R z $.
    $d S y $.
    $d S z $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U y $.
    $d U z $.
    $d W y $.
    $d W z $.
    $d X x $.
    $d X y $.
    $d X z $.
    $d Y y $.
    $d Y z $.
    $d Z x $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcnmlno0lem.1 $e |- N = ( U BallNorm W ) $.
    xcnmlno0lem.2 $e |- Z = ( U ZeroC W ) $.
    xcnmlno0lem.3 $e |- L = ( U LinC W ) $.
    xcnmlno0lem.4 $e |- U e. NVecC $.
    xcnmlno0lem.5 $e |- W e. NVecC $.
    xcnmlno0lem.6 $e |- T e. L $.
    xcnmlno0lem.7 $e |- X = ( Base ` U ) $.
    xcnmlno0lem.8 $e |- Y = ( Base ` W ) $.
    xcnmlno0lem.9 $e |- R = ( .s ` U ) $.
    xcnmlno0lem.10 $e |- S = ( .s ` W ) $.
    xcnmlno0lem.11 $e |- P = ( 0g ` U ) $.
    xcnmlno0lem.12 $e |- Q = ( 0g ` W ) $.
    xcnmlno0lem.13 $e |- K = ( norm ` U ) $.
    xcnmlno0lem.14 $e |- M = ( norm ` W ) $.
    $( Lemma for ~ xcnmlno0i . (Contributed by NM, 28-Nov-2007.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmlno0lem $p |- ( ( N ` T ) = 0 <-> T = Z ) $=
    ( cfv cc0 wceq vx.wal cv wral wcel wa wne wn c1 cdiv co clt wbr wi cc
      cxcnvecc cr xcnvcl mpan recnd adantr wb xcnvz fveq2 xclno0 mp3an eqtrdi
      biimtrdi necon3d imp recne0d simpr wo reccld wf xclnof ffvelcdmi
      xcnvmul0or mp3an1 syl2anc necon3abid neanior bitr4di mpbir2and xcnvscl
      xcnvgt0 sylancr mpbid ex adantl cle vz vy.tru wrex cab cxr csup wss
      xcnmosetre mp2an ressxr sstri simpl necon3i xcnv1 sylan2 1re eqeltrdi
      eqle w3a 3pm3.2i xclnomul eqcomd fveq2d breq1d 2fveq3 eqeq2d anbi12d
      rspcev syl12anc fvex eqeq1 anbi2d rexbidv elab sylibr supxrub adantll
      xcnmooval eqeq1i biimpi ad2antrr breqtrd 0re lenlt sylancl pm2.65d nne
      sylib xc0oval mp3an12 eqtr4d ralrimiva wfn ffn ax-mp xc0oo eqfnfv xcnmoo0
      impbii )
      EJUIZUJUKZENUKZUVBULUMZEUIZUVDNUIZUKZULLUNZUVCUVBUVGULLUVBUVDLUOZUPZUVEBU
      VFUVJUVEBUQZURUVEBUKZUVJUVKUJUSUVDGUIZUTVAZUVEDVAZIUIZVBVCZUVIUVKUVQVDUVB
      UVIUVKUVQUVIUVKUPZUVOBUQZUVQUVRUVSUVNUJUQZUVKUVRUVMUVIUVMVEUOUVKUVIUVMFVF
      UOZUVIUVMVGUORUVDFGLUAUGVHVIVJVKZUVIUVKUVMUJUQUVIUVMUJUVEBUVIUVMUJUKZUVDA
      UKZUVLUWAUVIUWCUWDVLRUVDFGLAUAUEUGVMVIUWDUVEAEUIZBUVDAEVNUWAKVFUOZEHUOZUW
      EBUKRSTAEFHKLMBUAUBUEUFQVOVPVQZVRVSVTZWAUVIUVKWBUVRUVSUVNUJUKUVLWCZURUVTU
      VKUPUVRUWJUVOBUVRUVNVEUOZUVEMUOZUVOBUKUWJVLZUVRUVMUWBUWIWDZUVIUWLUVKLMUVD
      EUWAUWFUWGLMEWEZRSTEFHKLMUAUBQWFVPZWGVKZUWFUWKUWLUWMSUVNUVEDKMBUBUDUFWHWI
      WJWKUVNUJUVEBWLWMWNUVRUWFUVOMUOZUVSUVQVLSUVRUWKUWLUWRUWNUWQUWFUWKUWLUWRSU
      VNUVEDKMUBUDWOWIWJZUVOKIMBUBUFUHWPWQWRWSWTUVJUVKUVQURZUVJUVKUPZUVPUJXAVCZ
      UWTUXAUVPXBUMZGUIZUSXAVCZXCUMZUXCEUIIUIZUKZUPZXBLXDZXCXEZXFVBXGZUJXAUVIUV
      KUVPUXLXAVCZUVBUVRUXKXFXHUVPUXKUOZUXMUXKVGXFUWFUWOUXKVGXHSUWPXCXBEGIKLMUB
      UHXIXJXKXLUVRUXEUVPUXGUKZUPZXBLXDZUXNUVRUVNUVDCVAZLUOZUXRGUIZUSXAVCZUVPUX
      REUIZIUIZUKZUXQUVRUWKUVIUXSUWNUVIUVKXMZUWAUWKUVIUXSRUVNUVDCFLUAUCWOWIWJUV
      RUXTVGUOUXTUSUKZUYAUVRUXTUSVGUVKUVIUVDAUQZUYFUVDAUVEBUWHXNUWAUVIUYGUYFRUV
      DCFGLAUAUCUEUGXOWIXPZXQXRUYHUXTUSXSWJUVRUVOUYBIUVRUYBUVOUVRUWKUVIUYBUVOUK
      ZUWNUYEUWAUWFUWGXTUWKUVIUPUYIUWAUWFUWGRSTYAUVNUVDCDEFHKLUAUCUDQYBVIWJYCYD
      UXPUYAUYDUPXBUXRLUXCUXRUKZUXEUYAUXOUYDUYJUXDUXTUSXAUXCUXRGVNYEUYJUXGUYCUV
      PUXCUXRIEYFYGYHYIYJUXJUXQXCUVPUVOIYKUXFUVPUKZUXIUXPXBLUYKUXHUXOUXEUXFUVPU
      XGYLYMYNYOYPUXKUVPYQWQYRUVBUXLUJUKZUVIUVKUVBUYLUVAUXLUJUWAUWFUWOUVAUXLUKR
      SUWPXCXBEFGIJKLMUAUBUGUHOYSVPYTUUAUUBUUCUVIUVKUXBUWTVLZUVBUVRUVPVGUOZUJVG
      UOUYMUVRUWFUWRUYNSUWSUVOKIMUBUHVHWQUUDUVPUJUUEUUFYRWRWSUUGUVEBUUHUUIUVIUV
      FBUKZUVBUWAUWFUVIUYORSUVDFNKLBUAUFPUUJUUKWTUULUUMELUUNZNLUUNZUVCUVHVLUWOU
      YPUWPLMEUUOUUPLMNWEZUYQUWAUWFUYRRSFKLMNUAUBPUUQXJLMNUUOUUPULLENUURXJYPUVC
      UVANJUIZUJENJVNUWAUWFUYSUJUKRSFJKNOPUUSXJVQUUT $.
  $}

  ${
    xcnmlno0i.1 $e |- N = ( U BallNorm W ) $.
    xcnmlno0i.2 $e |- Z = ( U ZeroC W ) $.
    xcnmlno0i.3 $e |- L = ( U LinC W ) $.
    xcnmlno0i.4 $e |- U e. NVecC $.
    xcnmlno0i.5 $e |- W e. NVecC $.
    $( The norm of a linear operator is zero iff the operator is zero.
      (Contributed by NM, 6-Dec-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmlno0i $p |- ( T e. L -> ( ( N ` T ) = 0 <-> T = Z ) ) $=
    ( wcel cfv cc0 wceq wb cif fveqeq2 eqeq1 bibi12d c0g cvsca cnm cbs cxcnvecc
      xc0lno mp2an elimel eqid xcnmlno0lem dedth )
      ACLZADMNOZAFOZPULAFQZDMNOZUOFOZPAFAUOOUMUPUNUQAUONDRAUOFSTBUAMZEUAMZBUBMZ
      EUBMZUOBBUCMZCEUCMZDEBUDMZEUDMZFGHIJKAFCBUELEUELFCLJKBCEFHIUFUGUHVDUIVEUI
      UTUIVAUIURUIUSUIVBUIVCUIUJUK $.
  $}

  ${
    xcnmlno0.1 $e |- N = ( U BallNorm W ) $.
    xcnmlno0.2 $e |- Z = ( U ZeroC W ) $.
    xcnmlno0.3 $e |- L = ( U LinC W ) $.
    $( The norm of a linear operator is zero iff the operator is zero.
      (Contributed by NM, 24-Nov-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcnmlno0 $p |- ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) -> ( ( N ` T ) = 0
      <-> T = Z ) ) $=
    ( cxcnvecc wcel cfv cc0 wceq wb wi ccnfld crglmod cif cxclinc co
      cxcballnorm cxczeroc oveq1 eqtrid eleq2d fveq1d eqeq1d eqeq2d bibi12d
      imbi12d oveq2 eqid xcelimnvu xcnmlno0i dedth2h 3impia )
      BJKZEJKZACKZADLZMNZAFNZOZURUSUTVDPAURBQRLZSZETUAZKZAVFEUBUAZLZMNZAVFEUCUA
      ZNZOZPAVFUSEVESZTUAZKZAVFVOUBUAZLZMNZAVFVOUCUAZNZOZPBEVEVEBVFNZUTVHVDVNWD
      CVGAWDCBETUAVGIBVFETUDUEUFWDVBVKVCVMWDVAVJMWDADVIWDDBEUBUAVIGBVFEUBUDUEUG
      UHWDFVLAWDFBEUCUAVLHBVFEUCUDUEUIUJUKEVONZVHVQVNWCWEVGVPAEVOVFTULUFWEVKVTV
      MWBWEVJVSMWEAVIVREVOVFUBULUGUHWEVLWAAEVOVFUCULUIUJUKAVFVPVRVOWAVRUMWAUMVP
      UMBUNEUNUOUPUQ $.
  $}

  ${
    $d A x $.
    $d L x $.
    $d T x $.
    $d U x $.
    $d W x $.
    $d X x $.
    xcnmlnoubi.1 $e |- X = ( Base ` U ) $.
    xcnmlnoubi.2 $e |- Z = ( 0g ` U ) $.
    xcnmlnoubi.3 $e |- K = ( norm ` U ) $.
    xcnmlnoubi.4 $e |- M = ( norm ` W ) $.
    xcnmlnoubi.5 $e |- N = ( U BallNorm W ) $.
    xcnmlnoubi.6 $e |- L = ( U LinC W ) $.
    xcnmlnoubi.7 $e |- U e. NVecC $.
    xcnmlnoubi.8 $e |- W e. NVecC $.
    $( An upper bound for the operator norm of a linear operator, using only
      the properties of nonzero arguments. (Contributed by NM, 1-Jan-2008.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcnmlnoubi $p |- ( ( T e. L /\ ( A e. RR /\ 0 <_ A ) /\ A. x e. X ( x =/= Z
      -> ( M ` ( T ` x ) ) <_ ( A x. ( K ` x ) ) ) ) -> ( N ` T ) <_ A ) $=
    ( wcel cr cc0 cle wbr wa cv wne cfv cmul co wi wral wceq 2fveq3 fveq2
      oveq2d breq12d id imp adantll 0le0 c0g cxcnvecc cbs eqid xclno0 mp3an12
      fveq2d xcnvz0 ax-mp eqtrdi adantr oveq2i recn mul01d eqtrid ad2antrl
      mpbiri pm2.61ne ex ralimdv 3impia wf xclnof xcnmoub2i syl3an1 syld3an3 )
      CFTZBUATZUBBUCUDZUEZAUFZKUGZWLCUHGUHZBWLEUHZUIUJZUCUDZUKZAJULZWQAJULZCHUH
      BUCUDZWHWKWSWTWHWKUEZWRWQAJXBWRWQXBWRUEWQKCUHZGUHZBKEUHZUIUJZUCUDZWLKWLKU
      MZWNXDWPXFUCWLKGCUNXHWOXEBUIWLKEUOUPUQWRWMWQXBWRWMWQWRURUSUTXBXGWRXBXGUBU
      BUCUDVAXBXDUBXFUBUCWHXDUBUMWKWHXDIVBUHZGUHZUBWHXCXIGDVCTZIVCTZWHXCXIUMRSK
      CDFIJIVDUHZXILXMVEZMXIVEZQVFVGVHXLXJUBUMSIGXIXOOVIVJVKVLWIXFUBUMWHWJWIXFB
      UBUIUJUBXEUBBUIXKXEUBUMRDEKMNVIVJVMWIBBVNVOVPVQUQVRVLVSVTWAWBWHJXMCWCZWKW
      TXAXKXLWHXPRSCDFIJXMLXNQWDVGABCDEGHIJXMLXNNOPRSWEWFWG $.
  $}

  ${
    xcnmlnogt0.1 $e |- N = ( U BallNorm W ) $.
    xcnmlnogt0.2 $e |- Z = ( U ZeroC W ) $.
    xcnmlnogt0.3 $e |- L = ( U LinC W ) $.
    $( The norm of a nonzero linear operator is positive. (Contributed by NM,
      10-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcnmlnogt0 $p |- ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) -> ( T =/= Z <->
      0 < ( N ` T ) ) ) $=
    ( cxcnvecc wcel w3a cfv cc0 wne clt wbr xcnmlno0 necon3bid cbs wf wb eqid
      xclnof cxr cle xcnmoxr xcnmooge0 wa wo 0xr xrlttri2 mpan2 adantr wn
      xrlenlt mpan biimpa biorf syl bitr4d syl2anc syld3an3 bitr3d )
      BJKZEJKZACKZLZADMZNOZAFONVIPQZVHVINAFABCDEFGHIRSVEVFVGBTMZETMZAUAZVJVKUBZ
      ABCEVLVMVLUCZVMUCZIUDVEVFVNLVIUEKZNVIUFQZVOABDEVLVMVPVQGUGABDEVLVMVPVQGUH
      VRVSUIZVJVINPQZVKUJZVKVRVJWBUBZVSVRNUEKZWCUKVINULUMUNVTWAUOZVKWBUBVRVSWEW
      DVRVSWEUBUKNVIUPUQURWAVKUSUTVAVBVCVD $.
  $}

  ${
    $d L x $.
    $d T x $.
    $d U x $.
    $d W x $.
    $d X x $.
    xclnon0.1 $e |- X = ( Base ` U ) $.
    xclnon0.2 $e |- Z = ( 0g ` U ) $.
    xclnon0.3 $e |- O = ( U ZeroC W ) $.
    xclnon0.4 $e |- L = ( U LinC W ) $.
    $( The domain of a nonzero linear operator contains a nonzero vector.
      (Contributed by NM, 15-Dec-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xclnon0 $p |- ( ( ( U e. NVecC /\ W e. NVecC /\ T e. L ) /\ T =/= O ) -> E.
      x e. X x =/= Z ) $=
    ( cxcnvecc wcel w3a wne cv wrex wn wceq wral ralnex nne ralbii bitr3i c0g
      cfv csn cxp wfn wa fveq2 cbs eqid xclno0 sylan9eqr ex ralimdv xclnof ffnd
      jctild wf fconstfv fvex fconst2 imbitrdi xc0ofval 3adant3 eqeq2d sylibrd
      biimtrid necon1ad imp )
      CMNZFMNZBDNZOZBEPAQZHPZAGRZVQVTBEVTSZVRHTZAGUAZVQBETZWAVSSZAGUAWCVSAGUBWE
      WBAGVRHUCUDUEVQWCBGFUFUGZUHZUIZTZWDVQWCBGUJZVRBUGZWFTZAGUAZUKZWIVQWCWMWJV
      QWBWLAGVQWBWLWBVQWKHBUGWFVRHBULHBCDFGFUMUGZWFIWOUNZJWFUNZLUOUPUQURVQGWOBB
      CDFGWOIWPLUSUTVAWNGWGBVBWIAGWFBVCGWFBFUFVDVEUEVFVQEWHBVNVOEWHTVPCEFGWFIWQ
      KVGVHVIVJVKVLVM $.
  $}

  ${
    xcnmblolbii.1 $e |- X = ( Base ` U ) $.
    xcnmblolbii.2 $e |- L = ( norm ` U ) $.
    xcnmblolbii.3 $e |- M = ( norm ` W ) $.
    xcnmblolbii.4 $e |- N = ( U BallNorm W ) $.
    xcnmblolbii.5 $e |- B = ( U BLinC W ) $.
    xcnmblolbii.6 $e |- U e. NVecC $.
    xcnmblolbii.7 $e |- W e. NVecC $.
    xcnmblolbii.8 $e |- T e. B $.
    $( A lower bound for the norm of a bounded linear operator. (Contributed by
      NM, 7-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnmblolbii $p |- ( A e. X -> ( M ` ( T ` A ) ) <_ ( ( N ` T ) x. ( L ` A )
      ) ) $=
    ( wcel cfv cmul co cle wbr c0g wceq fveq2 fveq2d oveq2d breq12d wne wa cdiv
      c1 cvsca cr cc0 cbs cxcnvecc xcnvcl mpan adantr wb eqid xcnvz necon3bid
      biimpar rereccld clt xcnvgt0 biimpa recgt0d wi 0re ltle sylancr mpd wf
      xcblof mp3an ffvelcdmi xcnvsge0 mp3an1 syl21anc cc recnd simpl cxclinc
      w3a xcbloln 3pm3.2i xclnomul syl2anc divrec2d 3eqtr4rd xcnvscl ancoms
      syldan xcnv1 eqle xcnmoolb eqbrtrd xcnmblore a1i ledivmul2 syl112anc
      mpbid 0le0 xclno0 fveq2i xcnvz0 ax-mp eqtri oveq2i recni mul01i 3brtr4i
      pm2.61ne )
      AIRZACSZFSZCGSZAESZTUAZUBUCZDUDSZCSZFSZYAYEESZTUAZUBUCZAYEAYEUEZXTYGYCYIU
      BYKXSYFFAYECUFUGYKYBYHYATAYEEUFUHUIXRAYEUJZUKZXTYBULUAZYAUBUCZYDYMYNUMYBU
      LUAZADUNSZUAZCSZFSZYAUBYMYPXSHUNSZUAZFSZYPXTTUAZYTYNYMYPUORZUPYPUBUCZXSHU
      QSZRZUUCUUDUEZYMYBXRYBUORZYLDURRZXRUUJOADEIJKUSUTVAZXRYBUPUJYLXRYBUPAYEUU
      KXRYBUPUEYKVBOADEIYEJYEVCZKVDUTVEVFZVGZYMUPYPVHUCZUUFYMYBUULXRYLUPYBVHUCZ
      UUKXRYLUUQVBOADEIYEJUUMKVIUTVJZVKYMUPUORUUEUUPUUFVLVMUUOUPYPVNVOVPXRUUHYL
      IUUGACUUKHURRZCBRZIUUGCVQZOPQBCDHIUUGJUUGVCZNVRVSZVTZVAUUSUUEUUFUKUUHUUIP
      YPXSUUAHFUUGUVBUUAVCZLWAWBWCYMYSUUBFYMYPWDRZXRYSUUBUEZYMYPUUOWEZXRYLWFUUK
      UUSCDHWGUAZRZWHUVFXRUKUVGUUKUUSUVJOPUUKUUSUUTUVJOPQBCDUVIHUVIVCZNWIVSZWJY
      PAYQUUACDUVIHIJYQVCZUVEUVKWKUTWLUGYMXTYBYMXTXRXTUORZYLXRUUSUUHUVNPUVDXSHF
      UUGUVBLUSVOVAZWEYMYBUULWEUUNWMWNYMYRIRZYRESZUMUBUCZYTYAUBUCZXRYLUVFUVPUVH
      UVFXRUVPUUKUVFXRUVPOYPAYQDIJUVMWOWBWPWQZYMUVQUORZUVQUMUEZUVRYMUUKUVPUWAOU
      VTYRDEIJKUSVOUUKXRYLUWBOAYQDEIYEJUVMUUMKWRWBUVQUMWSWLUUKUUSUVAWHUVPUVRUKU
      VSUUKUUSUVAOPUVCWJYRCDEFGHIUUGJUVBKLMWTUTWLXAYMUVNYAUORZUUJUUQYOYDVBUVOUW
      CYMUUKUUSUUTUWCOPQBCDGHIUUGJUVBMNXBVSZXCUULUURXTYAYBXDXEXFYJXRUPUPYGYIUBX
      GYGHUDSZFSZUPYFUWEFUUKUUSUVJYFUWEUEOPUVLYECDUVIHIUUGUWEJUVBUUMUWEVCZUVKXH
      VSXIUUSUWFUPUEPHFUWEUWGLXJXKXLYIYAUPTUAUPYHUPYATUUKYHUPUEODEYEUUMKXJXKXMY
      AYAUWDXNXOXLXPXCXQ $.
  $}

  ${
    xcnmblolbi.1 $e |- X = ( Base ` U ) $.
    xcnmblolbi.2 $e |- L = ( norm ` U ) $.
    xcnmblolbi.3 $e |- M = ( norm ` W ) $.
    xcnmblolbi.4 $e |- N = ( U BallNorm W ) $.
    xcnmblolbi.5 $e |- B = ( U BLinC W ) $.
    xcnmblolbi.6 $e |- U e. NVecC $.
    xcnmblolbi.7 $e |- W e. NVecC $.
    $( A lower bound for the norm of a bounded linear operator. (Contributed by
      NM, 10-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcnmblolbi $p |- ( ( T e. B /\ A e. X ) -> ( M ` ( T ` A ) ) <_ ( ( N ` T )
      x. ( L ` A ) ) ) $=
    ( wcel cfv cmul co cle wbr wi cxczeroc cif wceq fveq1 fveq2d fveq2 oveq1d
      breq12d imbi2d cxcnvecc eqid xc0blo mp2an elimel xcnmblolbii dedth imp )
      CBQZAIQZACRZFRZCGRZAERZSTZUAUBZVAVBVHUCVBAVACDHUDTZUEZRZFRZVJGRZVFSTZUAUB
      ZUCCVICVJUFZVHVOVBVPVDVLVGVNUAVPVCVKFACVJUGUHVPVEVMVFSCVJGUIUJUKULABVJDEF
      GHIJKLMNOPCVIBDUMQHUMQVIBQOPBDHVIVIUNNUOUPUQURUSUT $.
  $}

  ${
    $d B x $.
    $d B y $.
    $d L x $.
    $d M x $.
    $d N x $.
    $d T x $.
    $d T y $.
    $d U x $.
    $d U y $.
    $d W x $.
    $d W y $.
    $d X x $.
    $d X y $.
    $d x y $.
    xcisblo3i.1 $e |- X = ( Base ` U ) $.
    xcisblo3i.2 $e |- M = ( norm ` U ) $.
    xcisblo3i.3 $e |- N = ( norm ` W ) $.
    xcisblo3i.4 $e |- L = ( U LinC W ) $.
    xcisblo3i.5 $e |- B = ( U BLinC W ) $.
    xcisblo3i.6 $e |- U e. NVecC $.
    xcisblo3i.7 $e |- W e. NVecC $.
    $( The predicate "is a bounded linear operator." Definition 2.7-1 of
      [Kreyszig] p. 91. (Contributed by NM, 11-Dec-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcisblo3i $p |- ( T e. B <-> ( T e. L /\ E. x e. RR A. y e. X ( N ` ( T ` y
      ) ) <_ ( x x. ( M ` y ) ) ) ) $=
    ( wcel cv cfv cmul co cle wbr wral cr wrex wa cxcnvecc xcbloln mp3an12
      cxcballnorm cbs eqid xcnmblore xcnmblolbi ralrimiva wceq oveq1 breq2d
      ralbidv rspcev syl2anc jca w3a cpnf clt simp1 wf xclnof cabs cxr xcnmoxr
      3ad2ant1 recn abscld rexrd 3ad2ant2 pnfxr a1i xcnmoub3i ltpnf syl
      xrlelttrd syl3an1 wb xcisblo mp2an sylanbrc rexlimdv3a imp impbii )
      DBRZDFRZCSZDTHTZASZWOGTZUAUBZUCUDZCJUEZAUFUGZUHWMWNXBEUIRZIUIRZWMWNPQBDEF
      INOUJUKWMDEIULUBZTZUFRZWPXFWRUAUBZUCUDZCJUEZXBXCXDWMXGPQBDEXEIJIUMTZKXKUN
      ZXEUNZOUOUKWMXICJWOBDEGHXEIJKLMXMOPQUPUQXAXJAXFUFWQXFURZWTXICJXNWSXHWPUCW
      QXFWRUAUSUTVAVBVCVDWNXBWMWNXAWMAUFWNWQUFRZXAVEWNXFVFVGUDZWMWNXOXAVHWNJXKD
      VIZXOXAXPXCXDWNXQPQDEFIJXKKXLNVJUKXQXOXAVEZXFWQVKTZVFXQXOXFVLRZXAXCXDXQXT
      PQDEXEIJXKKXLXMVMUKVNXOXQXSVLRXAXOXSXOWQWQVOVPZVQVRVFVLRXRVSVTCWQDEGHXEIJ
      XKKXLLMXMPQWAXOXQXSVFVGUDZXAXOXSUFRYBYAXSWBWCVRWDWEXCXDWMWNXPUHWFPQBDEFXE
      IXMNOWGWHWIWJWKWL $.
  $}

  ${
    $d A x $.
    $d A y $.
    $d B x $.
    $d B y $.
    $d L x $.
    $d M x $.
    $d N x $.
    $d T x $.
    $d T y $.
    $d U x $.
    $d U y $.
    $d W x $.
    $d W y $.
    $d X x $.
    $d X y $.
    $d x y $.
    xcblo3i.1 $e |- X = ( Base ` U ) $.
    xcblo3i.2 $e |- M = ( norm ` U ) $.
    xcblo3i.3 $e |- N = ( norm ` W ) $.
    xcblo3i.4 $e |- L = ( U LinC W ) $.
    xcblo3i.5 $e |- B = ( U BLinC W ) $.
    xcblo3i.6 $e |- U e. NVecC $.
    xcblo3i.7 $e |- W e. NVecC $.
    $( Properties that determine a bounded linear operator. (Contributed by NM,
      13-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcblo3i $p |- ( ( T e. L /\ A e. RR /\ A. y e. X ( N ` ( T ` y ) ) <_ ( A
      x. ( M ` y ) ) ) -> T e. B ) $=
    ( wcel cr cv cfv cmul co cle wbr wral wa vx.wal wrex wceq oveq1 breq2d
      ralbidv rspcev xcisblo3i biimpri sylan2 3impb )
      DFRZASRZCTZDUAHUAZAVAGUAZUBUCZUDUEZCJUFZDBRZUTVFUGUSVBUHTZVCUBUCZUDUEZCJU
      FZUHSUIZVGVKVFUHASVHAUJZVJVECJVMVIVDVBUDVHAVCUBUKULUMUNVGUSVLUGUHBCDEFGHI
      JKLMNOPQUOUPUQUR $.
  $}

  ${
    xcblometi.1 $e |- X = ( Base ` U ) $.
    xcblometi.2 $e |- Y = ( Base ` W ) $.
    xcblometi.3 $e |- C = ( NDist ` U ) $.
    xcblometi.4 $e |- D = ( NDist ` W ) $.
    xcblometi.5 $e |- N = ( U BallNorm W ) $.
    xcblometi.6 $e |- B = ( U BLinC W ) $.
    xcblometi.7 $e |- U e. NVecC $.
    xcblometi.8 $e |- W e. NVecC $.
    $( Upper bound for the distance between the values of a bounded linear
      operator. (Contributed by NM, 11-Dec-2007.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcblometi $p |- ( ( T e. B /\ P e. X /\ Q e. X ) -> ( ( T ` P ) D ( T ` Q )
      ) <_ ( ( N ` T ) x. ( P C Q ) ) ) $=
    ( wcel w3a csg cfv co cnm cmul cle wbr wa cxcnvecc eqid xcnvmcl mp3an1
      xcnmblolbi sylan2 3impb wceq wf xcblof mp3an12 ffvelcdmda 3adant3 3adant2
      xcimsdval syl2anc cxclinc xcbloln xclnosub mp3anl1 mpanl1 syl3an1 fveq2d
      eqtr4d 3adant1 oveq2d 3brtr4d )
      FATZDJTZEJTZUAZDEGUBUCZUDZFUCZIUEUCZUCZFHUCZWBGUEUCZUCZUFUDZDFUCZEFUCZCUD
      ZWFDEBUDZUFUDUGVQVRVSWEWIUGUHZVRVSUIZVQWBJTZWNGUJTZVRVSWPRDEGWAJLWAUKZULU
      MWBAFGWGWDHIJLWGUKZWDUKZPQRSUNUOUPVTWLWJWKIUBUCZUDZWDUCZWEVTWJKTZWKKTZWLX
      CUQZVQVRXDVSVQJKDFWQIUJTZVQJKFURRSAFGIJKLMQUSUTZVAVBVQVSXEVRVQJKEFXHVAVCX
      GXDXEXFSWJWKCIXAWDKMXAUKZWTOVDUMVEVTWCXBWDVQFGIVFUDZTZVRVSWCXBUQZWQXGVQXK
      RSAFGXJIXJUKZQVGUTXKVRVSXLXGXKWOXLSWQXGXKWOXLRDEFGXJWAXAIJLWRXIXMVHVIVJUP
      VKVLVMVTWMWHWFUFVRVSWMWHUQZVQWQVRVSXNRDEBGWAWGJLWRWSNVDUMVNVOVP $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Continuity of bounded linear maps
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d B x $.
    $d B z $.
    $d C x $.
    $d C y $.
    $d D x $.
    $d D y $.
    $d J x $.
    $d J y $.
    $d K x $.
    $d K y $.
    $d L x $.
    $d P x $.
    $d P y $.
    $d P z $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d W x $.
    $d W y $.
    $d W z $.
    $d X x $.
    $d X y $.
    $d X z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcblocnilem.1 $e |- C = ( NDist ` U ) $.
    xcblocnilem.2 $e |- D = ( NDist ` W ) $.
    xcblocnilem.3 $e |- J = ( MetOpen ` C ) $.
    xcblocnilem.4 $e |- K = ( MetOpen ` D ) $.
    xcblocnilem.5 $e |- L = ( U LinC W ) $.
    xcblocnilem.6 $e |- B = ( U BLinC W ) $.
    xcblocnilem.7 $e |- U e. NVecC $.
    xcblocnilem.8 $e |- W e. NVecC $.
    xcblocnilem.9 $e |- T e. L $.
    xcblocnilem.10 $e |- X = ( Base ` U ) $.
    $( Lemma for ~ xcblocni and ~ xclnocni . If a linear operator is continuous
      at any point, it is bounded. (Contributed by NM, 17-Dec-2007.) (Revised
      by Mario Carneiro, 10-Jan-2014.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcblocnilem $p |- ( ( P e. X /\ T e. ( ( J CnP K ) ` P ) ) -> T e. B ) $=
    ( wcel ccnp co cfv wa vz cv cnm vx.wal cmul cle wbr wral cr wrex vy.tru c1
      wi crp cxmet cbs cxcnvecc xcimsxmet ax-mp eqid 1rp metcnpi3 mpanr2
      mpanl12 cdiv rpreccl rpred ad2antlr csg wb wceq xcimsdval mp3an1 breq1d
      wf xclnof mp3an ffvelcdmi syl2an w3a 3pm3.2i xclnosub mpan fveq2d eqtr4d
      imbi12d ancoms adantlr ralbidva c0g 2fveq3 fveq2 oveq2d breq12d wne cvsca
      cplusg a1i simpll cc simpr xcnvcl adantr cc0 clt xcnvgt0 biimpa elrpd
      rpdivcl rpcnd simprl xcnvscl syl3anc xcnvpncan2 rprege0d xcnvsge0 rpcn
      ad2antrl recnd xcnvz necon3bid biimpar adantl divcan1d 3eqtrd rpre leidd
      eqbrtrd xcnvgcl fvoveq1 rspcv syl mpid sylancr 1red lemuldiv2d xclnomul
      syl2anc eqtrd rpcnne0 recdiv rpne0 divrec2d eqtr2d breq2d 3bitr4d sylibd
      anassrs imp an32s xclno0 fveq2i xcnvz0 eqtri 0le0 eqbrtri oveq2i mul01
      eqtrid breqtrrid ad3antlr pm2.61ne ex ralrimdva sylbid oveq1 ralbidv
      rspcev rexlimdva2 syl5 xcisblo3i mpbiran sylibr )
      DKUBZEDGHUCUDUEUBZUFUGUHZEUEZJUIUEZUEZUJUHZUWBFUIUEZUEZUKUDZULUMZUGKUNZUJ
      UOUPZEAUBZUVTUWAUWLUWAUWFDBUDZUQUHZULUMZUWFEUEZDEUEZCUDZURULUMZUSZUJKUNZU
      QUTUPZUVTUWLBKVAUEUBZCJVBUEZVAUEUBZUWAUXCFVCUBZUXDRBFKUALVDVEJVCUBZUXFSCJ
      UXEUXEVFZMVDVEUXDUXFUFUWAURUTUBUXCVGUQURUJBCDEGHKUXENOVHVIVJUVTUXBUWLUQUT
      UVTUWOUTUBZUFZUXBUFURUWOVKUDZUOUBZUWEUXLUWHUKUDZULUMZUGKUNZUWLUXJUXMUVTUX
      BUXJUXLUWOVLZVMVNUXKUXBUXPUXKUXBUWFDFVOUEZUDZUWGUEZUWOULUMZUXSEUEZUWDUEZU
      RULUMZUSZUJKUNZUXPUXKUXAUYEUJKUVTUWFKUBZUXAUYEVPZUXJUYGUVTUYHUYGUVTUFZUWP
      UYAUWTUYDUYIUWNUXTUWOULUXGUYGUVTUWNUXTVQRUWFDBFUXRUWGKUAUXRVFZUWGVFZLVRVS
      VTUYIUWSUYCURULUYIUWSUWQUWRJVOUEZUDZUWDUEZUYCUYGUWQUXEUBZUWRUXEUBZUWSUYNV
      QZUVTKUXEUWFEUXGUXHEIUBZKUXEEWARSTEFIJKUXEUAUXIPWBWCZWDKUXEDEUYSWDUXHUYOU
      YPUYQSUWQUWRCJUYLUWDUXEUXIUYLVFZUWDVFZMVRVSWEUYIUYBUYMUWDUXGUXHUYRWFZUYIU
      YBUYMVQUXGUXHUYRRSTWGZUWFDEFIUXRUYLJKUAUYJUYTPWHWIWJWKVTWLWMWNWOUXKUYFUXO
      UGKUXKUWBKUBZUFZUYFUXOVUEUYFUFUXOFWPUEZEUEZUWDUEZUXLVUFUWGUEZUKUDZULUMZUW
      BVUFUWBVUFVQZUWEVUHUXNVUJULUWBVUFUWDEWQVULUWHVUIUXLUKUWBVUFUWGWRWSWTVUEUW
      BVUFXAZUYFUXOVUEVUMUFUYFUXOUXKVUDVUMUYFUXOUSUXKVUDVUMUFZUFZUYFDUWOUWHVKUD
      ZUWBFXBUEZUDZFXCUEZUDZDUXRUDZEUEZUWDUEZURULUMZUXOVUOUYFVVAUWGUEZUWOULUMZV
      VDVUOVVEUWOUWOULVUOVVEVURUWGUEZVUPUWHUKUDZUWOVUOVVAVURUWGVUOUXGUVTVURKUBZ
      VVAVURVQUXGVUORXDZUVTUXJVUNXEZVUOUXGVUPXFUBZVUDVVIVVJVUOVUPUXKUXJUWHUTUBZ
      VUPUTUBVUNUVTUXJXGZVUNUWHVUDUWHUOUBZVUMUXGVUDVVORUWBFUWGKUAUYKXHWIZXIVUDV
      UMXJUWHXKUMZUXGVUDVUMVVQVPRUWBFUWGKVUFUAVUFVFZUYKXLWIXMXNZUWOUWHXOWEZXPZU
      XKVUDVUMXQZVUPUWBVUQFKUAVUQVFZXRXSZDVURFVUSUXRKUAVUSVFZUYJXTXSZWJVUOUXGVU
      PUOUBXJVUPULUMUFZVUDVVGVVHVQVVJVUOVUPVVTYAZVWBVUPUWBVUQFUWGKUAVWCUYKYBXSV
      UOUWOUWHUXJUWOXFUBZUVTVUNUWOYCVNZVUOUWHVUDVVOUXKVUMVVPYDYEZVUNUWHXJXAZUXK
      VUDVWLVUMVUDUWHXJUWBVUFUXGVUDUWHXJVQVULVPRUWBFUWGKVUFUAVVRUYKYFWIYGYHYIYJ
      YKUXJUWOUWOULUMUVTVUNUXJUWOUWOYLYMVNYNVUOVUTKUBZUYFVVFVVDUSZUSVUOUXGUVTVV
      IVWMVVJVVKVWDDVURFVUSKUAVWEYOXSUYEVWNUJVUTKUWFVUTVQZUYAVVFUYDVVDVWOUXTVVE
      UWOULUWFVUTDUWGUXRYPVTVWOUYCVVCURULVWOUYBVVBUWDUWFVUTDEUXRYPWJVTWLYQYRYSV
      UOVUPUWEUKUDZURULUMUWEURVUPVKUDZULUMVVDUXOVUOUWEURVUPVUDUWEUOUBZUXKVUMVUD
      UXHUWCUXEUBZVWRSKUXEUWBEUYSWDZUWCJUWDUXEUXIVUAXHYTYDVUOUUAVVTUUBVUOVVCVWP
      URULVUOVVCVUPUWCJXBUEZUDZUWDUEZVWPVUOVVBVXBUWDVUOVVBVUREUEZVXBVUOVVAVUREV
      WFWJVUOVVLVUDVXDVXBVQZVWAVWBVUBVVLVUDUFVXEVUCVUPUWBVUQVXAEFIJKUAVWCVXAVFZ
      PUUCWIUUDUUEWJVUOUXHVWGVWSVXCVWPVQUXHVUOSXDVWHVUDVWSUXKVUMVWTYDVUPUWCVXAJ
      UWDUXEUXIVXFVUAYBXSUUEVTVUOUXNVWQUWEULVUOVWQUWHUWOVKUDZUXNUXKUXJVVMVWQVXG
      VQZVUNVVNVVSUXJVWIUWOXJXAZUFUWHXFUBVWLUFVXHVVMUWOUUFUWHUUFUWOUWHUUGWEWEVU
      OUWHUWOVWKVWJUXJVXIUVTVUNUWOUUHVNUUIUUJUUKUULUUMUUNUUOUUPUXJVUKUVTVUDUYFU
      XJVUHXJVUJULVUHXJXJULVUHJWPUEZUWDUEZXJVUGVXJUWDUXGUXHUYRVUGVXJVQRSTVUFEFI
      JKUXEVXJUAUXIVVRVXJVFZPUUQWCUURUXHVXKXJVQSJUWDVXJVXLVUAUUSVEUUTUVAUVBUXJU
      XLXFUBZVUJXJVQUXJUXLUXQXPVXMVUJUXLXJUKUDXJVUIXJUXLUKUXGVUIXJVQRFUWGVUFVVR
      UYKUUSVEUVCUXLUVDUVEYRUVFUVGUVHUVIUVJUVKUUOUWKUXPUJUXLUOUWFUXLVQZUWJUXOUG
      KVXNUWIUXNUWEULUWFUXLUWHUKUVLUUKUVMUVNUUDUVOUVPUUOUWMUYRUWLTUJAUGEFIUWGUW
      DJKUAUYKVUAPQRSUVQUVRUVS $.
  $}

  ${
    $d B w $.
    $d B x $.
    $d B y $.
    $d C w $.
    $d C x $.
    $d C y $.
    $d C z $.
    $d D w $.
    $d D x $.
    $d D y $.
    $d D z $.
    $d J w $.
    $d J x $.
    $d J y $.
    $d J z $.
    $d K w $.
    $d K x $.
    $d K y $.
    $d K z $.
    $d T w $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U w $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d W w $.
    $d W x $.
    $d W y $.
    $d W z $.
    $d w x $.
    $d w y $.
    $d w z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcblocni.1 $e |- C = ( NDist ` U ) $.
    xcblocni.2 $e |- D = ( NDist ` W ) $.
    xcblocni.3 $e |- J = ( MetOpen ` C ) $.
    xcblocni.4 $e |- K = ( MetOpen ` D ) $.
    xcblocni.5 $e |- L = ( U LinC W ) $.
    xcblocni.6 $e |- B = ( U BLinC W ) $.
    xcblocni.7 $e |- U e. NVecC $.
    xcblocni.8 $e |- W e. NVecC $.
    xcblocni.9 $e |- T e. L $.
    $( A linear operator is continuous iff it is bounded. Theorem 2.7-9(a) of
      [Kreyszig] p. 97. (Contributed by NM, 18-Dec-2007.) (Revised by Mario
      Carneiro, 10-Jan-2014.) Prepared with AI assistance from OpenAI Codex.
      (Revised by Owen Orger, 12-Dec-2026.) $)
    xcblocni $p |- ( T e. ( J Cn K ) <-> T e. B ) $=
    ( ccn co wcel c0g cfv cbs ccnp cxcnvecc eqid xcnvzcl ax-mp cxmet ctopon
      cmet xcimsmet metxmet mopntopon toponunii cncnpi mpan2 xcblocnilem
      sylancr cxczeroc eleq1 wne wa wf vx.wal cv vw vz clt wbr vy.tru wi wral
      crp wrex cxcballnorm cdiv simprr cr cc0 xcnmblore mp3an12 wb xcnmlnogt0
      mp3an biimpi anim12i elrp sylibr adantr rpdivcld cmul simprl metcl mp3an1
      sylan simplrr rpred ad2antrr ltmuldiv2 syl3anc cle id ad2ant2r xcblometi
      3expa xclnof ffvelcdmi syl2an remulcl anassrs adantllr adantlrr lelttr
      mpand sylbird ralrimiva breq2 rspceaimv syl2anc ralrimivva jctil metcn
      mp2an csn cxp wceq xc0ofval cnconst2 eqeltri a1i pm2.61ne impbii )
      DFGSTZUAZDAUAZYPEUBUCZEUDUCZUAZDYRFGUETUCUAZYQEUFUAZYTPEYSYRYSUGZYRUGUHUI
      ZYPYTUUAUUDYRDFGYSYSFBYSUJUCUAZFYSUKUCUAZBYSULUCUAZUUEUUBUUGPBEYSUUCJUMUI
      ZBYSUNUIZBFYSLUOUIZUPUQURABCYRDEFGHIYSJKLMNOPQRUUCUSUTYQYPEIVATZYOUAZDUUK
      DUUKYOVBYQDUUKVCZVDZYSIUDUCZDVEZVFVGZVHVGZBTZVIVGZVJVKZUUQDUCZUURDUCZCTZV
      LVGZVJVKZVMVHYSVNVIVOVPZVLVOVNVFYSVNZVDZYPUUNUVHUUPUUNUVGVFYSVOVLUUNUUQYS
      UAZUVEVOUAZVDZVDZUVEDEIVQTZUCZVRTZVOUAUUSUVPVJVKZUVFVMZVHYSVNUVGUVMUVEUVO
      UUNUVJUVKVSUUNUVOVOUAZUVLUUNUVOVTUAZWAUVOVJVKZVDZUVSYQUVTUUMUWAUUBIUFUAZY
      QUVTPQADEUVNIYSUUOUUCUUOUGZUVNUGZOWBWCZUUMUWAUUBUWCDHUAZUUMUWAWDPQRDEHUVN
      IUUKUWEUUKUGZNWEWFWGWHZUVOWIWJWKWLUVMUVRVHYSUVMUURYSUAZVDZUVQUVOUUSWMTZUV
      EVJVKZUVFUWKUUSVTUAZUVEVTUAZUWBUWMUVQWDUVMUVJUWJUWNUUNUVJUVKWNZUUGUVJUWJU
      WNUUHUUQUURBYSWOWPZWQUWKUVEUUNUVJUVKUWJWRWSZUUNUWBUVLUWJUWIWTUUSUVEUVOXAX
      BUWKUVDUWLXCVKZUWMUVFUVMYQUVJVDZUWJUWSYQUVJUWTUUMUVKUWTXDXEYQUVJUWJUWSABC
      UUQUURDEUVNIYSUUOUUCUWDJKUWEOPQXFXGWQUWKUVDVTUAZUWLVTUAZUWOUWSUWMVDUVFVMU
      VMUVJUWJUXAUWPUVJUVBUUOUAZUVCUUOUAZUXAUWJYSUUOUUQDUUBUWCUWGUUPPQRDEHIYSUU
      OUUCUWDNXHWFZXIYSUUOUURDUXEXICUUOULUCUAZUXCUXDUXAUWCUXFQCIUUOUWDKUMUIZUVB
      UVCCUUOWOWPXJWQUUNUVJUWJUXBUVKYQUVJUWJUXBUUMYQUVJUWJUXBYQUVTUWNUXBUVJUWJV
      DUWFUWQUVOUUSXKXJXLXMXNUWRUVDUWLUVEXOXBXPXQXRUVAUVQUVFVIUVPVOVHYSUUTUVPUU
      SVJXSXTYAYBUXEYCUUECUUOUJUCUAZYPUVIWDUUIUXFUXHUXGCUUOUNUIZVFVLVIVHBCDFGYS
      UUOLMYDYEWJUULYQUUKYSIUBUCZYFYGZYOUUBUWCUUKUXKYHPQEUUKIYSUXJUUCUXJUGZUWHY
      IYEUUFGUUOUKUCUAZUXJUUOUAZUXKYOUAUUJUXHUXMUXICGUUOMUOUIUWCUXNQIUUOUXJUWDU
      XLUHUIUXJFGYSUUOYJWFYKYLYMYN $.
  $}

  ${
    xclnocni.1 $e |- C = ( NDist ` U ) $.
    xclnocni.2 $e |- D = ( NDist ` W ) $.
    xclnocni.3 $e |- J = ( MetOpen ` C ) $.
    xclnocni.4 $e |- K = ( MetOpen ` D ) $.
    xclnocni.5 $e |- L = ( U LinC W ) $.
    xclnocni.6 $e |- B = ( U BLinC W ) $.
    xclnocni.7 $e |- U e. NVecC $.
    xclnocni.8 $e |- W e. NVecC $.
    xclnocni.9 $e |- T e. L $.
    xclnocni.10 $e |- X = ( Base ` U ) $.
    $( If a linear operator is continuous at any point, it is continuous
      everywhere. Theorem 2.7-9(b) of [Kreyszig] p. 97. (Contributed by NM,
      18-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xclnocni $p |- ( ( P e. X /\ T e. ( ( J CnP K ) ` P ) ) -> T e. ( J Cn K )
      ) $=
    ( wcel ccnp co cfv wa ccn xcblocnilem xcblocni sylibr )
      DKUBEDGHUCUDUEUBUFEAUBEGHUGUDUBABCDEFGHIJKLMNOPQRSTUAUHABCEFGHIJLMNOPQRST
      UIUJ $.
  $}

  ${
    xcblocn.1 $e |- C = ( NDist ` U ) $.
    xcblocn.2 $e |- D = ( NDist ` W ) $.
    xcblocn.3 $e |- J = ( MetOpen ` C ) $.
    xcblocn.4 $e |- K = ( MetOpen ` D ) $.
    xcblocn.5 $e |- B = ( U BLinC W ) $.
    xcblocn.6 $e |- U e. NVecC $.
    xcblocn.7 $e |- W e. NVecC $.
    xcblocn.8 $e |- L = ( U LinC W ) $.
    $( A linear operator is continuous iff it is bounded. Theorem 2.7-9(a) of
      [Kreyszig] p. 97. (Contributed by NM, 25-Dec-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcblocn $p |- ( T e. L -> ( T e. ( J Cn K ) <-> T e. B ) ) $=
    ( wcel ccn co wb cxczeroc cif wceq eleq1 bibi12d cxcnvecc eqid xc0lno mp2an
      elimel xcblocni dedth )
      DHRZDFGSTZRZDARZUAUNDEIUBTZUCZUORZUSARZUADURDUSUDUPUTUQVADUSUOUEDUSAUEUFA
      BCUSEFGHIJKLMQNOPDURHEUGRIUGRURHROPEHIURURUHQUIUJUKULUM $.
  $}

  ${
    xcblocn2.1 $e |- C = ( NDist ` U ) $.
    xcblocn2.2 $e |- D = ( NDist ` W ) $.
    xcblocn2.3 $e |- J = ( MetOpen ` C ) $.
    xcblocn2.4 $e |- K = ( MetOpen ` D ) $.
    xcblocn2.5 $e |- B = ( U BLinC W ) $.
    xcblocn2.6 $e |- U e. NVecC $.
    xcblocn2.7 $e |- W e. NVecC $.
    $( A bounded linear operator is continuous. (Contributed by NM,
      25-Dec-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcblocn2 $p |- ( T e. B -> T e. ( J Cn K ) ) $=
    ( cxclinc co wcel ccn cxcnvecc eqid xcbloln mp3an12 xcblocn biimprd mpcom )
      DEHPQZRZDARZDFGSQRZETRHTRUIUHNOADEUGHUGUAZMUBUCUHUJUIABCDEFGUGHIJKLMNOUKU
      DUEUF $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Complex inner product spaces
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Norm and inner product on a pre-Hilbert space
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xphnm.1 $e |- W e. CPreHil $.
    xphnm.2 $e |- V = ( Base ` W ) $.
    xphnm.3 $e |- ., = ( .i ` W ) $.
    xphnm.4 $e |- N = ( norm ` W ) $.
    $( The norm is the square root of the self inner product. See ~ cphnm .
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xphnm $p |- ( A e. V -> ( N ` A ) = ( sqrt ` ( A ., A ) ) ) $=
    cW ccph wcel cA.wceq cV wcel cA.wceq cN cfv cA.wceq cA.wceq c.xi co csqrt
      cfv wceq xphnm.1 cA.wceq c.xi cN cV cW xphnm.2 xphnm.3 xphnm.4 cphnm mpan
      $.
  $}

  ${
    xphnmvs.1 $e |- W e. CPreHil $.
    xphnmvs.2 $e |- V = ( Base ` W ) $.
    xphnmvs.3 $e |- N = ( norm ` W ) $.
    xphnmvs.4 $e |- .x. = ( .s ` W ) $.
    xphnmvs.5 $e |- F = ( Scalar ` W ) $.
    xphnmvs.6 $e |- CC = ( Base ` F ) $.
    $( Homogeneity of the norm for complex scalars. See ~ cphnmvs . Prepared
      with AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xphnmvs $p |- ( ( X e. CC /\ Y e. V ) -> ( N ` ( X .x. Y ) ) = ( ( abs ` X
      ) x. ( N ` Y ) ) ) $=
    cW ccph wcel cX cc wcel cY cV wcel cX cY c.x co cN cfv cX cabs cfv cY cN
      cfv cmul co wceq xphnmvs.1 c.x cF cc cN cV cW cX cY xphnmvs.2 xphnmvs.3
      xphnmvs.4 xphnmvs.5 xphnmvs.6 cphnmvs mp3an1 $.
  $}

  ${
    xphpar.1 $e |- W e. CPreHil $.
    xphpar.2 $e |- V = ( Base ` W ) $.
    xphpar.3 $e |- .+ = ( +g ` W ) $.
    xphpar.4 $e |- .- = ( -g ` W ) $.
    xphpar.5 $e |- N = ( norm ` W ) $.
    $( Parallelogram identity. See ~ nmpar . Prepared with AI assistance from
      OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xphpar $p |- ( ( A e. V /\ B e. V ) -> ( ( ( N ` ( A .+ B ) ) ^ 2 ) + ( ( N
      ` ( A .- B ) ) ^ 2 ) ) = ( 2 x. ( ( ( N ` A ) ^ 2 ) + ( ( N ` B ) ^ 2 ) )
      ) ) $=
    cW ccph wcel cA.wceq cV wcel cB.wceq cV wcel cA.wceq cB.wceq c.pl co cN cfv
      c2 cexp co cA.wceq cB.wceq c.mi co cN cfv c2 cexp co caddc co c2 cA.wceq
      cN cfv c2 cexp co cB.wceq cN cfv c2 cexp co caddc co cmul co wceq
      xphpar.1 cA.wceq cB.wceq c.pl c.mi cN cV cW xphpar.2 xphpar.3 xphpar.4
      xphpar.5 nmpar mp3an1 $.
  $}

  ${
    xphcn.1 $e |- W e. CPreHil $.
    xphcn.2 $e |- ., = ( .if ` W ) $.
    xphcn.3 $e |- J = ( TopOpen ` W ) $.
    xphcn.4 $e |- K = ( TopOpen ` CCfld ) $.
    $( The restricted inner product is jointly continuous. See ~ ipcn .
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xphcn $p |- ., e. ( ( J tX J ) Cn K ) $=
    cW ccph wcel c.xi cJ cJ ctx co cK ccn co wcel xphcn.1 c.xi cJ cK cW xphcn.2
      xphcn.3 xphcn.4 ipcn ax-mp $.
  $}

  ${
    xphss.1 $e |- W e. CPreHil $.
    xphss.2 $e |- X = ( W |`s U ) $.
    xphss.3 $e |- S = ( LSubSp ` W ) $.
    $( Restriction to a linear subspace preserves the pre-Hilbert structure.
      See ~ cphsscph . Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    xphss $p |- ( U e. S -> X e. CPreHil ) $=
    cW ccph wcel cU cS wcel cX ccph wcel xphss.1 cS cU cW cX xphss.2 xphss.3
      cphsscph mpan $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Polarization of a complex norm
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $c PolarC $.
    $( Syntax for ` PolarC ` . $)
    cxcpolarc $a class PolarC $.
  ${
    $d x y u k $.
    $( Polarization of a complex norm. The expression is defined even when the
      parallelogram law fails. In that case it need not be linear in the first
      variable. Prepared with AI assistance from OpenAI Codex. (Contributed by
      Owen Orger, 12-Dec-2026.) $)
    df-xcpolarc $a |- PolarC = ( u e. NVecC |-> ( x e. ( Base ` u ) , y e. (
      Base ` u ) |-> ( sum_ k e. ( 1 ... 4 ) ( ( _i ^ k ) x. ( ( ( norm ` u ) `
      ( x ( +g ` u ) ( ( _i ^ k ) ( .s ` u ) y ) ) ) ^ 2 ) ) / 4 ) ) ) $.
  $}

  ${
    $d G u $.
    $d N u $.
    $d S u $.
    $d U k $.
    $d U u $.
    $d U x $.
    $d U y $.
    $d X u $.
    $d X x $.
    $d X y $.
    $d k u $.
    $d k x $.
    $d k y $.
    $d u x $.
    $d u y $.
    $d x y $.
    xcdipfval.1 $e |- X = ( Base ` U ) $.
    xcdipfval.2 $e |- G = ( +g ` U ) $.
    xcdipfval.3 $e |- S = ( .s ` U ) $.
    xcdipfval.4 $e |- N = ( norm ` U ) $.
    xcdipfval.5 $e |- P = ( PolarC ` U ) $.
    $( Polarization gives an inner product when the norm satisfies the
      parallelogram law. (Contributed by NM, 10-Apr-2007.) (Revised by Mario
      Carneiro, 16-Nov-2013.) Prepared with AI assistance from OpenAI Codex.
      (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdipfval $p |- ( U e. NVecC -> P = ( x e. X , y e. X |-> ( sum_ k e. ( 1
      ... 4 ) ( ( _i ^ k ) x. ( ( N ` ( x G ( ( _i ^ k ) S y ) ) ) ^ 2 ) ) / 4
      ) ) ) $=
    ( cxcnvecc wcel cxcpolarc cfv c1 c4 cfz co ci cv cexp c2 cmul csu cdiv cmpo
      vu cbs cvsca cplusg cnm wceq fveq2 eqtr4di eqidd oveqd oveq123d fveq12d
      oveq1d oveq2d sumeq2sdv mpoeq123dv df-xcpolarc fvexi mpoex fvmpt eqtrid )
      EOPCEQRAIIBSTUAUBZUCFUDUEUBZAUDZVMBUDZDUBZGUBZHRZUFUEUBZUGUBZFUHZTUIUBZUJ
      ZNUKEAUKUDZULRZWEBVLVMVNVMVOWDUMRZUBZWDUNRZUBZWDUORZRZUFUEUBZUGUBZFUHZTUI
      UBZUJWCOQWDEUPZAWEWEBWOIIWBWPWEEULRIWDEULUQJURZWQWPWNWATUIWPVLWMVTFWPWLVS
      VMUGWPWKVRUFUEWPWIVQWJHWPWJEUORHWDEUOUQMURWPVNVNWGVPWHGWPWHEUNRGWDEUNUQKU
      RWPVNUSWPWFDVMVOWPWFEUMRDWDEUMUQLURUTVAVBVCVDVEVCVFABUKFVGAIIBWBIEULJVHZW
      RVIVJVK $.
  $}

  ${
    $d A k $.
    $d A x $.
    $d A y $.
    $d B k $.
    $d B x $.
    $d B y $.
    $d G x $.
    $d G y $.
    $d N x $.
    $d N y $.
    $d S x $.
    $d S y $.
    $d U k $.
    $d U x $.
    $d U y $.
    $d X x $.
    $d X y $.
    $d k x $.
    $d k y $.
    $d x y $.
    xcipval.1 $e |- X = ( Base ` U ) $.
    xcipval.2 $e |- G = ( +g ` U ) $.
    xcipval.3 $e |- S = ( .s ` U ) $.
    xcipval.4 $e |- N = ( norm ` U ) $.
    xcipval.5 $e |- P = ( PolarC ` U ) $.
    $( Value of the inner product. The definition is meaningful for normed
      complex vector spaces that are also inner product spaces, i.e. satisfy
      the parallelogram law, although for convenience we define it for any
      normed complex vector space. The vector (group) addition operation is ` G
      ` , the scalar product is ` S ` , the norm is ` N ` , and the set of
      vectors is ` X ` . Equation 6.45 of [Ponnusamy] p. 361. (Contributed by
      NM, 31-Jan-2007.) (Revised by Mario Carneiro, 16-Nov-2013.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipval $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A P B ) = ( sum_ k
      e. ( 1 ... 4 ) ( ( _i ^ k ) x. ( ( N ` ( A G ( ( _i ^ k ) S B ) ) ) ^ 2 )
      ) / 4 ) ) $=
    ( cxcnvecc wcel co c1 c4 cfz ci cv cexp cfv c2 cmul csu cdiv wceq wa vx.wal
      vy.tru cmpo xcdipfval oveqd fvoveq1 oveq1d oveq2d sumeq2sdv oveq2 fveq2d
      eqid ovex ovmpo sylan9eq 3impb )
      EOPZAIPZBIPZABCQZRSTQZUAFUBUCQZAVLBDQZGQZHUDZUEUCQZUFQZFUGZSUHQZUIVGVHVIU
      JVJABUKIIULVKVLUKUBZVLULUBZDQZGQHUDZUEUCQZUFQZFUGZSUHQZUMZQVSVGCWHABUKULC
      DEFGHIJKLMNUNUOUKABULIIWGVSWHVKVLAWBGQZHUDZUEUCQZUFQZFUGZSUHQVTAUIZWFWMSU
      HWNVKWEWLFWNWDWKVLUFWNWCWJUEUCVTAWBHGUPUQURUSUQWABUIZWMVRSUHWOVKWLVQFWOWK
      VPVLUFWOWJVOUEUCWOWIVNHWOWBVMAGWABVLDUTURVAUQURUSUQWHVBVRSUHVCVDVEVF $.
  $}

  ${
    xcipval2lem2.1 $e |- X = ( Base ` U ) $.
    xcipval2lem2.2 $e |- G = ( +g ` U ) $.
    xcipval2lem2.3 $e |- S = ( .s ` U ) $.
    xcipval2lem2.4 $e |- N = ( norm ` U ) $.
    $( Lemma for ~ xcipval3 . (Contributed by NM, 1-Feb-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipval2lem2 $p |- ( ( ( U e. NVecC /\ A e. X /\ B e. X ) /\ C e. CC ) -> (
      ( N ` ( A G ( C S B ) ) ) ^ 2 ) e. RR ) $=
    ( cxcnvecc wcel w3a cc wa co cfv cr simpl1 simpl2 xcnvscl 3com23 3expa
      3adantl2 xcnvgcl syl3anc xcnvcl syl2anc resqcld )
      EMNZAHNZBHNZOCPNZQZACBDRZFRZGSZUPULURHNZUSTNULUMUNUOUAZUPULUMUQHNZUTVA
      ULUMUNUOUBULUNUOVBUMULUNUOVBULUOUNVBCBDEHIKUCUDUEUFAUQEFHIJUGUHUREGHIL
      UIUJUK $.
  $}

  ${
    xcipval2lem3.1 $e |- X = ( Base ` U ) $.
    xcipval2lem3.2 $e |- G = ( +g ` U ) $.
    xcipval2lem3.3 $e |- S = ( .s ` U ) $.
    xcipval2lem3.4 $e |- N = ( norm ` U ) $.
    $( Lemma for ~ xcipval3 . (Contributed by NM, 1-Feb-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipval2lem3 $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( ( N ` ( A G B
      ) ) ^ 2 ) e. RR ) $=
    ( cxcnvecc wcel w3a c1 co cfv c2 cexp cr wceq wa xcnvsid oveq2d fveq2d
      oveq1d 3adant2 cc 1re recni xcipval2lem2 mpan2 eqeltrrd )
      DLMZAGMZBGMZNZAOBCPZEPZFQZRSPZABEPZFQZRSPZTUNUPVAVDUAUOUNUPUBZUTVCRSVE
      USVBFVEURBAEBCDGHJUCUDUEUFUGUQOUHMVATMOUIUJABOCDEFGHIJKUKULUM $.
  $}

  ${
    xcipval2lem4.1 $e |- X = ( Base ` U ) $.
    xcipval2lem4.2 $e |- G = ( +g ` U ) $.
    xcipval2lem4.3 $e |- S = ( .s ` U ) $.
    xcipval2lem4.4 $e |- N = ( norm ` U ) $.
    $( Lemma for ~ xcipval3 . (Contributed by NM, 1-Feb-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipval2lem4 $p |- ( ( ( U e. NVecC /\ A e. X /\ B e. X ) /\ C e. CC ) -> (
      ( N ` ( A G ( C S B ) ) ) ^ 2 ) e. CC ) $=
    ( cxcnvecc wcel w3a cc wa co cfv c2 cexp xcipval2lem2 recnd )
      EMNAHNBHNOCPNQACBDRFRGSTUARABCDEFGHIJKLUBUC $.
  $}

  ${
    $d A k $.
    $d B k $.
    $d G k $.
    $d N k $.
    $d S k $.
    $d U k $.
    $d X k $.
    xcipval2.1 $e |- X = ( Base ` U ) $.
    xcipval2.2 $e |- G = ( +g ` U ) $.
    xcipval2.3 $e |- S = ( .s ` U ) $.
    xcipval2.4 $e |- N = ( norm ` U ) $.
    xcipval2.5 $e |- P = ( PolarC ` U ) $.
    $( Expansion of the polarization formula ~ xcipval . (Contributed by NM,
      31-Jan-2007.) (Revised by Mario Carneiro, 5-May-2014.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipval2 $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A P B ) = ( ( ( (
      ( N ` ( A G B ) ) ^ 2 ) - ( ( N ` ( A G ( -u 1 S B ) ) ) ^ 2 ) ) + ( _i
      x. ( ( ( N ` ( A G ( _i S B ) ) ) ^ 2 ) - ( ( N ` ( A G ( -u _i S B ) ) )
      ^ 2 ) ) ) ) / 4 ) ) $=
    ( cxcnvecc wcel w3a co c1 c4 cfz ci vk cv cexp cfv c2 cmul csu cdiv cneg
      cmin caddc xcipval cc axicn xcipval2lem4 mpan2 mulcl sylancr neg1cn
      subcld negicn negsubd mulm1d oveq2d eqtrd wceq mulneg1 oveq12d subdi
      mp3an1 syl2anc oveq1d sub32d 3eqtr4d wa xcnvsid fveq2d 3adant2
      xcipval2lem3 recnd mullidd cn c3 nnuz df-4 oveq2 i4 eqtrdi cn0 nnnn0
      expcl adantl sylan2 mulcld df-3 i3 df-2 i2 cz 1z exp1 ax-mp fsum1 1nn
      jctil eqidd fsump1i simprd addcomd subadd23d eqtr4d )
      ENOZAHOZBHOZPZABCQRSTQUAUBUCZUDQZAXRBDQZFQZGUEZUFUDQZUGQZUBUHZSUIQABFQ
      ZGUEZUFUDQZARUJZBDQZFQZGUEZUFUDQZUKQZUAAUABDQZFQZGUEZUFUDQZAUAUJZBDQZF
      QZGUEZUFUDQZUKQZUGQZULQZSUIQABCDEUBFGHIJKLMUMXPYDUUESUIXPUAYQUGQZYHYLU
      GQZULQZYRUUBUGQZULQZRARBDQZFQZGUEZUFUDQZUGQZULQZUUDYLUKQZYGULQZYDUUEXP
      UUJUUQUUOYGULXPUUFYLUKQZUAUUBUGQZUJZULQUUSUUTUKQZUUJUUQXPUUSUUTXPUUFYL
      XPUAUNOZYQUNOZUUFUNOZUOXPUVCUVDUOABUADEFGHIJKLUPUQZUAYQURUSZXPYHUNOYLU
      NOUTABYHDEFGHIJKLUPUQZVAXPUVCUUBUNOZUUTUNOUOXPYRUNOUVIVBABYRDEFGHIJKLU
      PUQZUAUUBURUSZVCXPUUHUUSUUIUVAULXPUUHUUFYLUJZULQUUSXPUUGUVLUUFULXPYLUV
      HVDVEXPUUFYLUVGUVHVCVFXPUVCUVIUUIUVAVGUOUVJUAUUBVHUSVIXPUUQUUFUUTUKQZY
      LUKQUVBXPUUDUVMYLUKXPUVDUVIUUDUVMVGZUVFUVJUVCUVDUVIUVNUOUAYQUUBVJVKVLV
      MXPUUFUUTYLUVGUVKUVHVNVFVOXPUUORYGUGQYGXPUUNYGRUGXMXOUUNYGVGXNXMXOVPZU
      UMYFUFUDUVOUULYEGUVOUUKBAFBDEHIKVQVEVRVMVSVEXPYGXPYGABDEFGHIJKLVTWAZWB
      VFVIXPSWCOYDUUPVGXPYCUUOUUJUUPUBWDRSWCWEWFXQSVGZXRRYBUUNUGUVQXRUASUDQR
      XQSUAUDWGWHWIZUVQYAUUMUFUDUVQXTUULGUVQXSUUKAFUVQXRRBDUVRVMVEVRVMVIXPXQ
      WCOZVPXRYBUVSXRUNOZXPUVSUVCXQWJOUVTUOXQWKUAXQWLUSZWMUVSXPUVTYBUNOUWAAB
      XRDEFGHIJKLUPWNWOZXPYCUUIUUHUUJUBUFRWDWCWEWPXQWDVGZXRYRYBUUBUGUWCXRUAW
      DUDQYRXQWDUAUDWGWQWIZUWCYAUUAUFUDUWCXTYTGUWCXSYSAFUWCXRYRBDUWDVMVEVRVM
      VIUWBXPYCUUGUUFUUHUBRRUFWCWEWRXQUFVGZXRYHYBYLUGUWEXRUAUFUDQYHXQUFUAUDW
      GWSWIZUWEYAYKUFUDUWEXTYJGUWEXSYIAFUWEXRYHBDUWFVMVEVRVMVIUWBXPRRTQYCUBU
      HUUFVGZRWCOXPRWTOUVEUWGXAUVGYCUUFUBRXQRVGZXRUAYBYQUGUWHXRUARUDQZUAXQRU
      AUDWGUVCUWIUAVGUOUAXBXCWIZUWHYAYPUFUDUWHXTYOGUWHXSYNAFUWHXRUABDUWJVMVE
      VRVMVIXDUSXEXFXPUUHXGXHXPUUJXGXHXPUUPXGXHXIXPUUEUUDYMULQUURXPYMUUDXPYG
      YLUVPUVHVAXPUVCUUCUNOUUDUNOUOXPYQUUBUVFUVJVAUAUUCURUSZXJXPUUDYLYGUWKUV
      HUVPXKXLVOVMVF $.
  $}

  ${
    xc4ipval2.1 $e |- X = ( Base ` U ) $.
    xc4ipval2.2 $e |- G = ( +g ` U ) $.
    xc4ipval2.3 $e |- S = ( .s ` U ) $.
    xc4ipval2.4 $e |- N = ( norm ` U ) $.
    xc4ipval2.5 $e |- P = ( PolarC ` U ) $.
    $( Four times the polarization formula ~ xcipval3 , useful for simplifying
      certain proofs. (Contributed by NM, 10-Apr-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xc4ipval2 $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( 4 x. ( A P B ) )
      = ( ( ( ( N ` ( A G B ) ) ^ 2 ) - ( ( N ` ( A G ( -u 1 S B ) ) ) ^ 2 ) )
      + ( _i x. ( ( ( N ` ( A G ( _i S B ) ) ) ^ 2 ) - ( ( N ` ( A G ( -u _i S
      B ) ) ) ^ 2 ) ) ) ) ) $=
    ( cxcnvecc wcel w3a c4 co cmul cfv c2 cexp c1 cneg cmin ci caddc cdiv
      xcipval2 oveq2d cc wceq cr simp1 xcnvgcl xcnvcl syl2anc recnd sqcld
      neg1cn xcnvscl mp3an2 3adant2 syld3an3 subcld axicn negicn mulcl sylancr
      addcld cc0 wne 4cn 4ne0 divcan2 mp3an23 syl eqtrd )
      ENOZAHOZBHOZPZQABCRZSRQABFRZGTZUAUBRZAUCUDZBDRZFRZGTZUAUBRZUERZUFAUFBDRZF
      RZGTZUAUBRZAUFUDZBDRZFRZGTZUAUBRZUERZSRZUGRZQUHRZSRZXDWBWCXEQSABCDEFGHIJK
      LMUIUJWBXDUKOZXFXDULZWBWLXCWBWFWKWBWEWBWEWBVSWDHOWEUMOVSVTWAUNZABEFHIJUOW
      DEGHILUPUQURUSWBWJWBWJWBVSWIHOZWJUMOXIVSVTWAWHHOZXJVSWAXKVTVSWGUKOWAXKUTW
      GBDEHIKVAVBVCAWHEFHIJUOVDWIEGHILUPUQURUSVEWBUFUKOZXBUKOXCUKOVFWBWPXAWBWOW
      BWOWBVSWNHOZWOUMOXIVSVTWAWMHOZXMVSWAXNVTVSXLWAXNVFUFBDEHIKVAVBVCAWMEFHIJU
      OVDWNEGHILUPUQURUSWBWTWBWTWBVSWSHOZWTUMOXIVSVTWAWRHOZXOVSWAXPVTVSWQUKOWAX
      PVGWQBDEHIKVAVBVCAWREFHIJUOVDWSEGHILUPUQURUSVEUFXBVHVIVJXGQUKOQVKVLXHVMVN
      XDQVOVPVQVR $.
  $}

  ${
    xcipval3.1 $e |- X = ( Base ` U ) $.
    xcipval3.2 $e |- G = ( +g ` U ) $.
    xcipval3.3 $e |- S = ( .s ` U ) $.
    xcipval3.4 $e |- N = ( norm ` U ) $.
    xcipval3.5 $e |- P = ( PolarC ` U ) $.
    xcipval3.6 $e |- M = ( -g ` U ) $.
    $( Expansion of the polarization formula ~ xcipval . (Contributed by NM,
      17-Nov-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcipval3 $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A P B ) = ( ( ( (
      ( N ` ( A G B ) ) ^ 2 ) - ( ( N ` ( A M B ) ) ^ 2 ) ) + ( _i x. ( ( ( N `
      ( A G ( _i S B ) ) ) ^ 2 ) - ( ( N ` ( A M ( _i S B ) ) ) ^ 2 ) ) ) ) / 4
      ) ) $=
    ( cxcnvecc wcel w3a co cfv c2 cexp c1 cneg cmin ci cmul caddc c4 cdiv
      xcipval2 xcnvmval fveq2d oveq1d oveq2d wceq cc axicn xcnvscl mp3an2
      3adant2 syld3an3 wa neg1cn xcnvsass mp3anr1 mpanr1 mulm1i oveq1i eqtr3di
      eqtrd oveq12d eqtr4d )
      EPQZAIQZBIQZRZABCSABFSHTUAUBSZAUCUDZBDSFSZHTZUAUBSZUESZUFAUFBDSZFSHTUAUBS
      ZAUFUDZBDSZFSZHTZUAUBSZUESZUGSZUHSZUIUJSVRABGSZHTZUAUBSZUESZUFWEAWDGSZHTZ
      UAUBSZUESZUGSZUHSZUIUJSABCDEFHIJKLMNUKVQXCWMUIUJVQWQWCXBWLUHVQWPWBVRUEVQW
      OWAUAUBVQWNVTHABDEFGIJKLOULUMUNUOVQXAWKUFUGVQWTWJWEUEVQWSWIUAUBVQWRWHHVQW
      RAVSWDDSZFSZWHVNVOVPWDIQZWRXEUPVNVPXFVOVNUFUQQZVPXFURUFBDEIJLUSUTVAAWDDEF
      GIJKLOULVBVQXDWGAFVNVPXDWGUPVOVNVPVCVSUFUGSZBDSZXDWGVNXGVPXIXDUPZURVNVSUQ
      QXGVPXJVDVSUFBDEIJLVEVFVGXHWFBDUFURVHVIVJVAUOVKUMUNUOUOVLUNVM $.
  $}

  ${
    xcipidsq.1 $e |- X = ( Base ` U ) $.
    xcipidsq.2 $e |- N = ( norm ` U ) $.
    xcipidsq.3 $e |- P = ( PolarC ` U ) $.
    $( The polarized value of a vector with itself is the square of the
      vector's norm. Equation I4 of [Ponnusamy] p. 362. (Contributed by NM,
      1-Feb-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcipidsq $p |- ( ( U e. NVecC /\ A e. X ) -> ( A P A ) = ( ( N ` A ) ^ 2 )
      ) $=
    ( cxcnvecc wcel wa co cplusg cfv c2 cexp c1 cneg cvsca cmin ci cmul caddc
      c4 cdiv wceq eqid xcipval2 3anidm23 cc0 xcnv2 fveq2d cr cle wbr 2re 0le2
      pm3.2i xcnvsge0 mp3an2 eqtrd oveq1d cc xcnvcl recnd cn0 2cn 2nn0 mulexp
      mp3an13 syl sq2 oveq1i eqtrdi c0g xcnvrinv xcnvz0 adantr sq0id oveq12d
      4cn sqcld mulcl sylancr subid1d cabs csqrt 1re neg1rr absreim mp2an axicn
      recni mulneg2i mulridi negeqi eqtri oveq2i fveq2i sqneg ax-mp 3eqtr3i
      3eqtr2i negicn addcli xcnvs 3eqtr4a xcnvdir mp3anr1 mpanr1 xcnvsid
      3eqtr3d oveq2d w3a xcipval2lem4 mpan2 subidd it0e0 addridd eqtr2d wne
      4ne0 divcan3 mp3an23 3eqtr2d )
      CIJZAEJZKZAABLZAACMNZLZDNZOPLZAQRZACSNZLYJLZDNZOPLZTLZUAAUAAYOLZYJLZDN
      ZOPLZAUARZAYOLZYJLZDNZOPLZTLZUBLZUCLZUDUELZUDADNZOPLZUBLZUDUELZUUNYFYG
      YIUULUFAABYOCYJDEFYJUGZYOUGZGHUHUIYHUUOUUKUDUEYHUUKUUOUJUCLUUOYHYSUUOU
      UJUJUCYHYSUUOUJTLUUOYHYMUUOYRUJTYHYMOUUMUBLZOPLZUUOYHYLUUSOPYHYLOAYOLZ
      DNZUUSYHYKUVADAYOCYJEFUUQUURUKULYFOUMJZUJOUNUOZKYGUVBUUSUFUVCUVDUPUQUR
      OAYOCDEFUURGUSUTVAVBYHUUTOOPLZUUNUBLZUUOYHUUMVCJZUUTUVFUFZYHUUMACDEFGV
      DVEZOVCJUVGOVFJUVHVGVHOUUMOVIVJVKUVEUDUUNUBVLVMVNVAYHYQYHYQCVONZDNZUJY
      HYPUVJDAYOCYJEUVJFUUQUURUVJUGZVPULYFUVKUJUFYGCDUVJUVLGVQVRVAVSVTYHUUOY
      HUDVCJZUUNVCJZUUOVCJWAYHUUMUVIWBZUDUUNWCWDZWEVAYHUUJUAUJUBLUJYHUUIUJUA
      UBYHUUIUUCUUCTLUJYHUUHUUCUUCTYHUUGUUBOPYHQUUDUCLZAYOLZDNZQUAUCLZAYOLZD
      NZUUGUUBYHUVQWFNZUUMUBLZUVTWFNZUUMUBLZUVSUWBUWCUWEUUMUBUWCQOPLZUWGUCLZ
      WGNZQUAQUBLZUCLZWFNZUWEQUAYNUBLZUCLZWFNZUWGYNOPLZUCLZWGNZUWCUWIQUMJZYN
      UMJUWOUWRUFWHWIQYNWJWKUWNUVQWFUWMUUDQUCUWMUWJRUUDUAQWLQWHWMWNUWJUAUAWL
      WOZWPWQWRWSUWQUWHWGUWPUWGUWGUCQVCJZUWPUWGUFQWHWMQWTXAWRWSXBUWSUWSUWLUW
      IUFWHWHQQWJWKUWKUVTWFUWJUAQUCUWTWRWSXCVMYFUVQVCJYGUVSUWDUFQUUDQWHWMXDX
      EUVQAYOCDEFUURGXFUTYFUVTVCJYGUWBUWFUFQUAQWHWMWLXEUVTAYOCDEFUURGXFUTXGY
      HUVRUUFDYHUVRQAYOLZUUEYJLZUUFYFUUDVCJZYGUVRUXCUFZXDYFUXAUXDYGUXEQWHWMQ
      UUDAYOCYJEFUUQUURXHXIXJYHUXBAUUEYJAYOCEFUURXKZVBVAULYHUWAUUADYHUWAUXBY
      TYJLZUUAYFUAVCJZYGUWAUXGUFZWLYFUXAUXHYGUXIQWHWMQUAAYOCYJEFUUQUURXHXIXJ
      YHUXBAYTYJUXFVBVAULXLVBXMYHUUCYFYGUUCVCJZYFYGYGXNUXHUXJWLAAUAYOCYJDEFU
      UQUURGXOXPUIXQVAXMXRVNVTYHUUOUVPXSXTVBYHUVNUUPUUNUFZUVOUVNUVMUDUJYAUXK
      WAYBUUNUDYCYDVKYE $.
  $}

  ${
    xcipnm.1 $e |- X = ( Base ` U ) $.
    xcipnm.2 $e |- N = ( norm ` U ) $.
    xcipnm.3 $e |- P = ( PolarC ` U ) $.
    $( Norm expressed in terms of polarization. (Contributed by NM,
      11-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcipnm $p |- ( ( U e. NVecC /\ A e. X ) -> ( N ` A ) = ( sqrt ` ( A P A ) )
      ) $=
    ( cxcnvecc wcel wa co csqrt cfv c2 cexp xcipidsq fveq2d xcnvcl xcnvge0
      sqrtsqd eqtr2d )
      CIJAEJKZAABLZMNADNZOPLZMNUEUCUDUFMABCDEFGHQRUCUEACDEFGSACDEFGTUAUB $.
  $}

  ${
    $d A k $.
    $d B k $.
    $d U k $.
    $d X k $.
    xcdipcl.1 $e |- X = ( Base ` U ) $.
    xcdipcl.2 $e |- P = ( PolarC ` U ) $.
    $( A polarized value is a complex number. (Contributed by NM, 1-Feb-2007.)
      (Revised by Mario Carneiro, 5-May-2014.) Prepared with AI assistance from
      OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdipcl $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( A P B ) e. CC ) $=
    ( cxcnvecc wcel w3a co c1 c4 cfz ci vk cv cexp cvsca cfv cplusg cnm c2 cmul
      csu cdiv cc eqid xcipval fzfid wa cn0 axicn elfznn nnnn0d expcl sylancr
      adantl xcipval2lem4 sylan2 mulcld fsumcl cc0 wne 4cn 4ne0 divcl mp3an23
      syl eqeltrd )
      DHIAEIBEIJZABCKLMNKZOPQZRKZAVNBDSTZKDUATZKDUBTZTUCRKZUDKZPUEZMUFKZUGAB
      CVODPVPVQEFVPUHZVOUHZVQUHZGUIVKVTUGIZWAUGIZVKVLVSPVKLMUJVKVMVLIZUKVNVR
      WGVNUGIZVKWGOUGIVMULIWHUMWGVMVMMUNUOOVMUPUQZURWGVKWHVRUGIWIABVNVODVPVQ
      EFWBWCWDUSUTVAVBWEMUGIMVCVDWFVEVFVTMVGVHVIVJ $.
  $}

  ${
    $d U k $.
    $d U x $.
    $d U y $.
    $d X x $.
    $d X y $.
    $d k x $.
    $d k y $.
    $d x y $.
    xcipf.1 $e |- X = ( Base ` U ) $.
    xcipf.2 $e |- P = ( PolarC ` U ) $.
    $( Mapping for the polarization operation. (Contributed by NM,
      28-Jan-2008.) (Revised by Mario Carneiro, 16-Nov-2013.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipf $p |- ( U e. NVecC -> P : ( X X. X ) --> CC ) $=
    ( cxcnvecc wcel cxp cc wf vx.wal vy.tru c1 c4 cfz co ci vk cv cexp cvsca
      cfv cplusg cnm c2 cmul csu cdiv cmpo wral w3a eqid xcipval xcdipcl
      eqeltrrd 3expib ralrimivv fmpo sylib xcdipfval feq1d mpbird )
      BFGZCCHZIAJVDIKCCLMNOPQRSTPZKSZVELSZBUAUBZPBUCUBZPBUDUBZUBUETPUFPRUGNUHPZ
      UIZJZVCVKIGZLCUJKCUJVMVCVNKCCLVCVFCGZVGCGZVNVCVOVPUKVFVGAPVKIVFVGAVHBRVIV
      JCDVIULZVHULZVJULZEUMVFVGABCDEUNUOUPUQKCCLVKIVLVLULURUSVCVDIAVLKLAVHBRVIV
      JCDVQVRVSEUTVAVB $.
  $}

  ${
    xcdipcj.1 $e |- X = ( Base ` U ) $.
    xcdipcj.2 $e |- P = ( PolarC ` U ) $.
    $( The complex conjugate of a polarized value reverses its arguments.
      Equation I1 of [Ponnusamy] p. 362. (Contributed by NM, 1-Feb-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcdipcj $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( * ` ( A P B ) ) = (
      B P A ) ) $=
    ( cxcnvecc wcel w3a co ccj cfv cplusg cnm c2 cexp c1 cneg cvsca cmin ci
      cmul caddc c4 cdiv eqid xcipval2 fveq2d wceq 3com23 cc xcipval2lem3 recnd
      neg1cn xcipval2lem4 mpan2 subcld axicn negicn mulcl sylancr addcld cc0
      wne 4cn 4ne0 cjdiv mp3an23 syl cr 4re cjre ax-mp oveq2i xcipval2lem2
      resubcld cjreim syl2anc submul2 mp3an2 xcnvcom oveq1d xcnvdif oveq12d
      negsubdi2d xcnvpi eqcomd eqtrd oveq2d 3eqtrd eqtrid eqtr4d )
      DHIZAEIZBEIZJZABCKZLMABDNMZKZDOMZMZPQKZARSZBDTMZKWSKXAMZPQKZUAKZUBAUBB
      XEKWSKXAMZPQKZAUBSZBXEKWSKXAMZPQKZUAKZUCKZUDKZUEUFKZLMZBACKZWQWRXQLABC
      XEDWSXAEFWSUGZXEUGZXAUGZGUHUIWQXSBAWSKZXAMZPQKZBXDAXEKWSKXAMZPQKZUAKZU
      BBUBAXEKWSKXAMZPQKZBXKAXEKWSKXAMZPQKZUAKZUCKZUDKZUEUFKZXRWNWPWOXSYPUJB
      ACXEDWSXAEFXTYAYBGUHUKWQXRXPLMZUELMZUFKZYPWQXPULIZXRYSUJZWQXHXOWQXCXGW
      QXCABXEDWSXAEFXTYAYBUMZUNWQXDULIZXGULIUOABXDXEDWSXAEFXTYAYBUPUQURZWQUB
      ULIZXNULIZXOULIUSWQXJXMWQUUEXJULIUSABUBXEDWSXAEFXTYAYBUPUQZWQXKULIZXMU
      LIUTABXKXEDWSXAEFXTYAYBUPUQZURZUBXNVAVBVCYTUEULIUEVDVEUUAVFVGXPUEVHVIV
      JWQYSYQUEUFKYPYRUEYQUFUEVKIYRUEUJVLUEVMVNVOWQYQYOUEUFWQYQXHXOUAKZXHUBX
      NSZUCKZUDKZYOWQXHVKIXNVKIYQUUKUJWQXCXGUUBWQUUCXGVKIUOABXDXEDWSXAEFXTYA
      YBVPUQVQWQXJXMWQUUEXJVKIUSABUBXEDWSXAEFXTYAYBVPUQWQUUHXMVKIUTABXKXEDWS
      XAEFXTYAYBVPUQVQXHXNVRVSWQXHULIZUUFUUKUUNUJZUUDUUJUUOUUEUUFUUPUSXHUBXN
      VTWAVSWQXHYHUUMYNUDWQXCYEXGYGUAWQXBYDPQWQWTYCXAABDWSEFXTWBUIWCWQXFYFPQ
      ABXEDWSXAEFXTYAYBWDWCWEWQUULYMUBUCWQUULXMXJUAKYMWQXJXMUUGUUIWFWQXMYJXJ
      YLUAWQXLYIPQWQYIXLWNWPWOYIXLUJBAXEDWSXAEFXTYAYBWGUKWHWCWQXIYKPQABXEDWS
      XAEFXTYAYBWGWCWEWIWJWEWKWCWLWIWMWM $.
  $}

  ${
    xcipipcj.1 $e |- X = ( Base ` U ) $.
    xcipipcj.2 $e |- P = ( PolarC ` U ) $.
    $( A polarized value times its conjugate. (Contributed by NM, 23-Nov-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcipipcj $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( ( A P B ) x. ( B P
      A ) ) = ( ( abs ` ( A P B ) ) ^ 2 ) ) $=
    ( cxcnvecc wcel w3a co cabs cfv c2 cexp ccj cmul xcdipcl absvalsqd xcdipcj
      oveq2d eqtr2d )
      DHIAEIBEIJZABCKZLMNOKUDUDPMZQKUDBACKZQKUCUDABCDEFGRSUCUEUFUDQABCDEFGTUAUB
      $.
  $}

  ${
    xcdiporthcom.1 $e |- X = ( Base ` U ) $.
    xcdiporthcom.2 $e |- P = ( PolarC ` U ) $.
    $( Orthogonality (meaning the polarized value is zero) is commutative.
      (Contributed by NM, 17-Apr-2008.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdiporthcom $p |- ( ( U e. NVecC /\ A e. X /\ B e. X ) -> ( ( A P B ) = 0
      <-> ( B P A ) = 0 ) ) $=
    ( cxcnvecc wcel w3a co cc0 wceq ccj cfv fveq2 cj0 eqtrdi xcdipcj eqeq1d
      imbitrid 3com23 impbid )
      DHIZAEIZBEIZJZABCKZLMZBACKZLMZUIUHNOZLMUGUKUIULLNOZLUHLNPQRUGULUJLABCDEFG
      STUAUKUJNOZLMUGUIUKUNUMLUJLNPQRUGUNUHLUDUFUEUNUHMBACDEFGSUBTUAUC $.
  $}

  ${
    xcdip0r.1 $e |- X = ( Base ` U ) $.
    xcdip0r.2 $e |- Z = ( 0g ` U ) $.
    xcdip0r.3 $e |- P = ( PolarC ` U ) $.
    $( Polarization with a zero second argument. (Contributed by NM,
      5-Feb-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcdip0r $p |- ( ( U e. NVecC /\ A e. X ) -> ( A P Z ) = 0 ) $=
    ( cxcnvecc wcel wa co cplusg cfv cnm c2 cexp c1 cneg cvsca cmin ci cmul
      caddc c4 cdiv cc0 wceq xcnvzcl adantr eqid xcipval2 mpd3an3 cc neg1cn
      xcnvsz mpan2 oveq2d fveq2d oveq1d cr xcipval2lem3 recnd subidd eqtrd
      negicn axicn eqtr4d w3a xcipval2lem4 oveq12d it0e0 oveq2i 00id eqtri
      eqtrdi 4cn 4ne0 div0i )
      CIJZADJZKZAEBLZAECMNZLZCONZNZPQLZARSZECTNZLZWDLZWFNZPQLZUALZUBAUBEWJLZ
      WDLZWFNZPQLZAUBSZEWJLZWDLZWFNZPQLZUALZUCLZUDLZUEUFLZUGVTWAEDJZWCXHUHVT
      XIWACDEFGUIUJZAEBWJCWDWFDFWDUKZWJUKZWFUKZHULUMWBXHUGUEUFLUGWBXGUGUEUFW
      BXGUGUBUGUCLZUDLZUGWBWOUGXFXNUDWBWOWHWHUALUGWBWNWHWHUAWBWMWGPQWBWLWEWF
      WBWKEAWDVTWKEUHZWAVTWIUNJXPUOWIWJCEXLGUPUQUJURUSUTURWBWHWBWHVTWAXIWHVA
      JXJAEWJCWDWFDFXKXLXMVBUMVCVDVEWBXEUGUBUCWBXEWSWSUALUGWBXDWSWSUAWBXCWRP
      QWBXBWQWFWBXAWPAWDVTXAWPUHWAVTXAEWPVTWTUNJXAEUHVFWTWJCEXLGUPUQVTUBUNJZ
      WPEUHVGUBWJCEXLGUPUQVHUJURUSUTURWBWSVTWAXIWSUNJZXJVTWAXIVIXQXRVGAEUBWJ
      CWDWFDFXKXLXMVJUQUMVDVEURVKXOUGUGUDLUGXNUGUGUDVLVMVNVOVPUTUEVQVRVSVPVE $.
  $}

  ${
    xcdip0l.1 $e |- X = ( Base ` U ) $.
    xcdip0l.2 $e |- Z = ( 0g ` U ) $.
    xcdip0l.3 $e |- P = ( PolarC ` U ) $.
    $( Polarization with a zero first argument. Part of proof of Theorem 6.44
      of [Ponnusamy] p. 361. (Contributed by NM, 5-Feb-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdip0l $p |- ( ( U e. NVecC /\ A e. X ) -> ( Z P A ) = 0 ) $=
    ( cxcnvecc wcel wa co ccj cfv cc0 wceq xcnvzcl adantr xcdipcj mpd3an3
      xcdip0r fveq2d cj0 eqtrdi eqtr3d )
      CIJZADJZKZAEBLZMNZEABLZOUFUGEDJZUJUKPUFULUGCDEFGQRAEBCDFHSTUHUJOMNOUHUIOM
      ABCDEFGHUAUBUCUDUE $.
  $}

  ${
    xcipz.1 $e |- X = ( Base ` U ) $.
    xcipz.2 $e |- Z = ( 0g ` U ) $.
    xcipz.3 $e |- P = ( PolarC ` U ) $.
    $( The polarized value of a vector with itself is zero iff the vector is
      zero. Part of Definition 3.1-1 of [Kreyszig] p. 129. (Contributed by NM,
      24-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcipz $p |- ( ( U e. NVecC /\ A e. X ) -> ( ( A P A ) = 0 <-> A = Z ) ) $=
    ( cxcnvecc wcel wa co cc0 wceq cnm cfv c2 cexp eqid xcipidsq eqeq1d cc wb
      xcnvcl recnd sqeq0 syl xcnvz 3bitrd )
      CIJADJKZAABLZMNACOPZPZQRLZMNZUMMNZAENUJUKUNMABCULDFULSZHTUAUJUMUBJUOUPUCU
      JUMACULDFUQUDUEUMUFUGACULDEFGUQUHUI $.
  $}

  ${
    xcscaval.1 $e |- X = ( Base ` U ) $.
    xcscaval.2 $e |- S = ( .sf ` U ) $.
    xcscaval.3 $e |- R = ( .s ` U ) $.
    $( Restricted scalar multiplication agrees with the structure operation on
      complex scalars and vectors. Prepared with AI assistance from OpenAI
      Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcscaval $p |- ( ( U e. NVecC /\ A e. CC /\ B e. X ) -> ( A S B ) = ( A R B
      ) ) $=
    cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel w3a cA.wceq cU csca cfv
      cbs cfv wcel cB.wceq cX wcel cA.wceq cB.wceq cS co cA.wceq cB.wceq cR co
      wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel w3a cA.wceq cU csca
      cfv cbs cfv wcel cA.wceq cc wcel cU cxcnvecc wcel cA.wceq cc wcel cB.wceq
      cX wcel simp2 cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel w3a cU
      csca cfv cbs cfv cc cA.wceq cU cxcnvecc wcel cA.wceq cc wcel cB.wceq cX
      wcel w3a cU cxcnvecc wcel cU csca cfv cbs cfv cc wceq cU cxcnvecc wcel
      cA.wceq cc wcel cB.wceq cX wcel simp1 cU xcnvscabas syl eleq2d mpbird cU
      cxcnvecc wcel cA.wceq cc wcel cB.wceq cX wcel simp3 cX cS cR cU csca cfv
      cU csca cfv cbs cfv cU cA.wceq cB.wceq xcscaval.1 cU csca cfv eqid cU
      csca cfv cbs cfv eqid xcscaval.2 xcscaval.3 scafval syl2anc $.
  $}

  ${
    $d U k $.
    $d U x $.
    $d U y $.
    $d X k $.
    $d X x $.
    $d X y $.
    $d k x $.
    $d k y $.
    $d x y $.
    xcdipfres.1 $e |- X = ( Base ` U ) $.
    xcdipfres.2 $e |- G = ( +f ` U ) $.
    xcdipfres.3 $e |- S = ( .sf ` U ) $.
    xcdipfres.4 $e |- N = ( norm ` U ) $.
    xcdipfres.5 $e |- P = ( PolarC ` U ) $.
    $( Polarization computed with addition and scalar multiplication restricted
      to their natural domains. Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcdipfres $p |- ( U e. NVecC -> P = ( x e. X , y e. X |-> ( sum_ k e. ( 1
      ... 4 ) ( ( _i ^ k ) x. ( ( N ` ( x G ( ( _i ^ k ) S y ) ) ) ^ 2 ) ) / 4
      ) ) ) $=
    cU cxcnvecc wcel cP vx.wal cX cX vy.tru c1 c4 cfz co ci vk cv cexp co
      vx.wal cv ci vk cv cexp co vy.tru cv cU cvsca cfv co cU cplusg cfv co cN
      cfv c2 cexp co cmul co vk csu c4 cdiv co cmpo vx.wal cX cX vy.tru c1 c4
      cfz co ci vk cv cexp co vx.wal cv ci vk cv cexp co vy.tru cv cS co cG co
      cN cfv c2 cexp co cmul co vk csu c4 cdiv co cmpo vx.wal vy.tru cP cU
      cvsca cfv cU vk cU cplusg cfv cN cX xcdipfres.1 cU cplusg cfv eqid cU
      cvsca cfv eqid xcdipfres.4 xcdipfres.5 xcdipfval cU cxcnvecc wcel vx.wal
      cX cX vy.tru c1 c4 cfz co ci vk cv cexp co vx.wal cv ci vk cv cexp co
      vy.tru cv cS co cG co cN cfv c2 cexp co cmul co vk csu c4 cdiv co c1 c4
      cfz co ci vk cv cexp co vx.wal cv ci vk cv cexp co vy.tru cv cU cvsca cfv
      co cU cplusg cfv co cN cfv c2 cexp co cmul co vk csu c4 cdiv co cU
      cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel w3a c1 c4 cfz co ci vk
      cv cexp co vx.wal cv ci vk cv cexp co vy.tru cv cS co cG co cN cfv c2
      cexp co cmul co vk csu c1 c4 cfz co ci vk cv cexp co vx.wal cv ci vk cv
      cexp co vy.tru cv cU cvsca cfv co cU cplusg cfv co cN cfv c2 cexp co cmul
      co vk csu c4 cdiv cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel
      w3a c1 c4 cfz co ci vk cv cexp co vx.wal cv ci vk cv cexp co vy.tru cv cS
      co cG co cN cfv c2 cexp co cmul co ci vk cv cexp co vx.wal cv ci vk cv
      cexp co vy.tru cv cU cvsca cfv co cU cplusg cfv co cN cfv c2 cexp co cmul
      co vk cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel w3a vk cv c1
      c4 cfz co wcel wa vx.wal cv ci vk cv cexp co vy.tru cv cS co cG co cN cfv
      c2 cexp co vx.wal cv ci vk cv cexp co vy.tru cv cU cvsca cfv co cU cplusg
      cfv co cN cfv c2 cexp co ci vk cv cexp co cmul cU cxcnvecc wcel vx.wal cv
      cX wcel vy.tru cv cX wcel w3a vk cv c1 c4 cfz co wcel wa vx.wal cv ci vk
      cv cexp co vy.tru cv cS co cG co cN cfv vx.wal cv ci vk cv cexp co vy.tru
      cv cU cvsca cfv co cU cplusg cfv co cN cfv c2 cexp cU cxcnvecc wcel
      vx.wal cv cX wcel vy.tru cv cX wcel w3a vk cv c1 c4 cfz co wcel wa vx.wal
      cv ci vk cv cexp co vy.tru cv cS co cG co vx.wal cv ci vk cv cexp co
      vy.tru cv cU cvsca cfv co cU cplusg cfv co cN cU cxcnvecc wcel vx.wal cv
      cX wcel vy.tru cv cX wcel w3a vk cv c1 c4 cfz co wcel wa vx.wal cv ci vk
      cv cexp co vy.tru cv cS co cG co vx.wal cv ci vk cv cexp co vy.tru cv cU
      cvsca cfv co cG co vx.wal cv ci vk cv cexp co vy.tru cv cU cvsca cfv co
      cU cplusg cfv co cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel w3a
      vk cv c1 c4 cfz co wcel wa ci vk cv cexp co vy.tru cv cS co ci vk cv cexp
      co vy.tru cv cU cvsca cfv co vx.wal cv cG cU cxcnvecc wcel vx.wal cv cX
      wcel vy.tru cv cX wcel w3a vk cv c1 c4 cfz co wcel wa cU cxcnvecc wcel ci
      vk cv cexp co cc wcel vy.tru cv cX wcel ci vk cv cexp co vy.tru cv cS co
      ci vk cv cexp co vy.tru cv cU cvsca cfv co wceq cU cxcnvecc wcel vx.wal
      cv cX wcel vy.tru cv cX wcel w3a cU cxcnvecc wcel vk cv c1 c4 cfz co wcel
      cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel simp1 adantr vk cv
      c1 c4 cfz co wcel ci vk cv cexp co cc wcel cU cxcnvecc wcel vx.wal cv cX
      wcel vy.tru cv cX wcel w3a vk cv c1 c4 cfz co wcel ci cc wcel vk cv cn0
      wcel ci vk cv cexp co cc wcel ci cc wcel vk cv c1 c4 cfz co wcel axicn
      a1i vk cv c1 c4 cfz co wcel vk cv vk cv c4 elfznn nnnn0d ci vk cv expcl
      syl2anc adantl cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel w3a
      vy.tru cv cX wcel vk cv c1 c4 cfz co wcel cU cxcnvecc wcel vx.wal cv cX
      wcel vy.tru cv cX wcel simp3 adantr ci vk cv cexp co vy.tru cv cU cvsca
      cfv cS cU cX xcdipfres.1 xcdipfres.3 cU cvsca cfv eqid xcscaval syl3anc
      oveq2d cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel w3a vk cv c1
      c4 cfz co wcel wa vx.wal cv cX wcel ci vk cv cexp co vy.tru cv cU cvsca
      cfv co cX wcel vx.wal cv ci vk cv cexp co vy.tru cv cU cvsca cfv co cG co
      vx.wal cv ci vk cv cexp co vy.tru cv cU cvsca cfv co cU cplusg cfv co
      wceq cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel w3a vx.wal cv
      cX wcel vk cv c1 c4 cfz co wcel cU cxcnvecc wcel vx.wal cv cX wcel vy.tru
      cv cX wcel simp2 adantr cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX
      wcel w3a vk cv c1 c4 cfz co wcel wa cU cxcnvecc wcel ci vk cv cexp co cc
      wcel vy.tru cv cX wcel ci vk cv cexp co vy.tru cv cU cvsca cfv co cX wcel
      cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel w3a cU cxcnvecc wcel
      vk cv c1 c4 cfz co wcel cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX
      wcel simp1 adantr vk cv c1 c4 cfz co wcel ci vk cv cexp co cc wcel cU
      cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel w3a vk cv c1 c4 cfz co
      wcel ci cc wcel vk cv cn0 wcel ci vk cv cexp co cc wcel ci cc wcel vk cv
      c1 c4 cfz co wcel axicn a1i vk cv c1 c4 cfz co wcel vk cv vk cv c4 elfznn
      nnnn0d ci vk cv expcl syl2anc adantl cU cxcnvecc wcel vx.wal cv cX wcel
      vy.tru cv cX wcel w3a vy.tru cv cX wcel vk cv c1 c4 cfz co wcel cU
      cxcnvecc wcel vx.wal cv cX wcel vy.tru cv cX wcel simp3 adantr ci vk cv
      cexp co vy.tru cv cU cvsca cfv cU cX xcdipfres.1 cU cvsca cfv eqid
      xcnvscl syl3anc cX cU cplusg cfv cG cU vx.wal cv ci vk cv cexp co vy.tru
      cv cU cvsca cfv co xcdipfres.1 cU cplusg cfv eqid xcdipfres.2 plusfval
      syl2anc eqtrd fveq2d oveq1d oveq2d sumeq2dv oveq1d mpoeq3dva eqtr4d $.
  $}

  ${
    $d J k $.
    $d J x $.
    $d J y $.
    $d J z $.
    $d K k $.
    $d K x $.
    $d K y $.
    $d K z $.
    $d U k $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d k x $.
    $d k y $.
    $d k z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcdipcn.1 $e |- P = ( PolarC ` U ) $.
    xcdipcn.2 $e |- C = ( NDist ` U ) $.
    xcdipcn.3 $e |- J = ( MetOpen ` C ) $.
    xcdipcn.4 $e |- K = ( TopOpen ` CCfld ) $.
    $( Inner product is jointly continuous in both arguments. (Contributed by
      NM, 21-Aug-2007.) (Revised by Mario Carneiro, 10-Sep-2015.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdipcn $p |- ( U e. NVecC -> P e. ( ( J tX J ) Cn K ) ) $=
    ( cxcnvecc wcel vx.wal cbs cfv vy.tru c1 c4 cfz co ci vk cv cexp cscaf
      cplusf cnm c2 cmul csu cdiv cmpo ctx ccn eqid xcdipfres vz cc cxmet
      ctopon xcimsxmet mopntopon syl fzfid wa adantr cnfldtopon a1i cn0 axicn
      cn elfznn adantl nnnn0d expcl sylancr cnmpt2c cnmpt1st cnmpt2nd xcsmcn
      cnmpt22f xcvacn xcnmcnc cnmpt21f cmpt sqcn oveq1 cnmpt21 mulcn fsum2cn
      cc0 wne 4cn 4ne0 divccn mp2an eqeltrd )
      CJKZBLCMNZWROPQRSZTUAUBZUCSZLUBZXAOUBZCUDNZSZCUENZSZCUFNZNZUGUCSZUHSZUAUI
      ZQUJSZUKDDULSZEUMSLOBXDCUAXFXHWRWRUNZXFUNZXDUNZXHUNZFUOWQLXLUPUBZQUJSZOUP
      XMDDEEWRWRUQWQAWRURNKDWRUSNKZACWRXOGUTADWRHVAVBZYBWQLWSXKOUADEDWRWRIYBWQP
      QVCYBWQWTWSKZVDZLXAXJOUHDDEEEWRWRWQYAYCYBVEZYEYDLOXADDEWRWRUQYEYEEUQUSNKZ
      YDEIVFZVGZYDTUQKWTVHKXAUQKVIYDWTYCWTVJKWQWTQVKVLVMTWTVNVOVPZYDLXIXSUGUCSZ
      OUPXJDDEEWRWRUQYEYEYDLXGOXHDDDEWRWRYEYEYDLXBXEOXFDDDDDWRWRYEYEYDLODDWRWRY
      EYEVQYDLXAXCOXDDDEDDWRWRYEYEYIYDLODDWRWRYEYEVRWQXDEDULSDUMSKYCAXDCDEGHXQI
      VSVEVTWQXFXNDUMSKYCACXFDGHXPWAVEVTWQXHDEUMSKYCACDEXHXRGHIWBVEWCYHUPUQYJWD
      EEUMSZKYDUPEIWEVGXSXIUGUCWFWGUHEEULSEUMSKYDEIWHVGVTWIYFWQYGVGUPUQXTWDYKKZ
      WQQUQKQWJWKYLWLWMUPQEIWNWOVGXSXLQUJWFWGWP $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Adjoints for the polarized form
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  $c AdjC $.
    $( Syntax for ` AdjC ` . $)
    cxcadjc $a class AdjC $.
  ${
    $d x y w u t s $.
    $( The adjoint relation for two normed complex spaces, using polarization
      on each space. Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    df-xcadjc $a |- AdjC = ( u e. NVecC , w e. NVecC |-> { <. t , s >. | ( t :
      ( Base ` u ) --> ( Base ` w ) /\ s : ( Base ` w ) --> ( Base ` u ) /\ A.
      x e. ( Base ` u ) A. y e. ( Base ` w ) ( ( t ` x ) ( PolarC ` w ) y ) = (
      x ( PolarC ` u ) ( s ` y ) ) ) } ) $.
  $}

  $c HermC $.
    $( Syntax for ` HermC ` . $)
    cxchermc $a class HermC $.
  ${
    $d u t $.
    $( Self-adjoint maps for the polarized form. Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    df-xchermc $a |- HermC = ( u e. NVecC |-> { t e. dom ( u AdjC u ) | ( ( u
      AdjC u ) ` t ) = t } ) $.
  $}

  ${
    $d P u $.
    $d P w $.
    $d Q u $.
    $d Q w $.
    $d U s $.
    $d U t $.
    $d U u $.
    $d U w $.
    $d U x $.
    $d U y $.
    $d W s $.
    $d W t $.
    $d W u $.
    $d W w $.
    $d W x $.
    $d W y $.
    $d X s $.
    $d X t $.
    $d X u $.
    $d X w $.
    $d Y s $.
    $d Y t $.
    $d Y u $.
    $d Y w $.
    $d s t $.
    $d s u $.
    $d s w $.
    $d s x $.
    $d s y $.
    $d t u $.
    $d t w $.
    $d t x $.
    $d t y $.
    $d u w $.
    $d u x $.
    $d u y $.
    $d w x $.
    $d w y $.
    $d x y $.
    xcajfval.1 $e |- X = ( Base ` U ) $.
    xcajfval.2 $e |- Y = ( Base ` W ) $.
    xcajfval.3 $e |- P = ( PolarC ` U ) $.
    xcajfval.4 $e |- Q = ( PolarC ` W ) $.
    xcajfval.5 $e |- A = ( U AdjC W ) $.
    $( The adjoint function. (Contributed by NM, 25-Jan-2008.) (Revised by
      Mario Carneiro, 16-Nov-2013.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcajfval $p |- ( ( U e. NVecC /\ W e. NVecC ) -> A = { <. t , s >. | ( t :
      X --> Y /\ s : Y --> X /\ A. x e. X A. y e. Y ( ( t ` x ) Q y ) = ( x P (
      s ` y ) ) ) } ) $=
    ( cxcnvecc wcel wa cxcadjc co cv wf cfv wceq wral w3a copab vu vw cbs
      cxcpolarc fveq2 eqtr4di feq2d feq3d oveqd eqeq2d ralbidv raleqbidv
      3anbi123d opabbidv eqeq1d df-xcadjc cmap cxp ovex xpex fvexi elmap
      anbi12i biimpri 3adant3 ssopab2i df-xp sseqtrri ssexi ovmpo eqtrid )
      HQRIQRSBHITUAJKDUBZUCZKJEUBZUCZAUBZVTUDZCUBZGUAZWDWFWBUDZFUAZUEZCKUFZAJUF
      ZUGZDEUHZPUIHIUJQQUIUBZUKUDZUJUBZUKUDZVTUCZWRWPWBUCZWEWFWQULUDZUAZWDWHWOU
      LUDZUAZUEZCWRUFZAWPUFZUGZDEUHWNTJWRVTUCZWRJWBUCZXBWIUEZCWRUFZAJUFZUGZDEUH
      WOHUEZXHXNDEXOWSXIWTXJXGXMXOWPJWRVTXOWPHUKUDJWOHUKUMLUNZUOXOWPJWBWRXPUPXO
      XFXLAWPJXPXOXEXKCWRXOXDWIXBXOXCFWDWHXOXCHULUDFWOHULUMNUNUQURUSUTVAVBWQIUE
      ZXNWMDEXQXIWAXJWCXMWLXQWRKVTJXQWRIUKUDKWQIUKUMMUNZUPXQWRKJWBXRUOXQXLWKAJX
      QXKWJCWRKXRXQXBWGWIXQXAGWEWFXQXAIULUDGWQIULUMOUNUQVCUTUSVAVBACUJUIDEVDWNK
      JVEUAZJKVEUAZVFZXSXTKJVEVGJKVEVGVHWNVTXSRZWBXTRZSZDEUHYAWMYDDEWAWCYDWLYDW
      AWCSYBWAYCWCKJVTKIUKMVIZJHUKLVIZVJJKWBYFYEVJVKVLVMVNDXSXTEVOVPVQVRVS $.
  $}

  ${
    $d A t $.
    $d A u $.
    $d U t $.
    $d U u $.
    $d t u $.
    xchmoval.1 $e |- H = ( HermC ` U ) $.
    xchmoval.2 $e |- A = ( U AdjC U ) $.
    $( The set of Hermitian (self-adjoint) operators on a normed complex vector
      space. (Contributed by NM, 26-Jan-2008.) (Revised by Mario Carneiro,
      16-Nov-2013.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchmoval $p |- ( U e. NVecC -> H = { t e. dom A | ( A ` t ) = t } ) $=
    ( cxcnvecc wcel cxchermc cfv cv wceq cdm crab vu cxcadjc co oveq12 anidms
      eqtr4di dmeqd fveq1d eqeq1d rabeqbidv df-xchermc cvv ovex eqeltri dmex
      rabex fvmpt eqtrid )
      CGHDCIJBKZAJZUMLZBAMZNZEOCUMOKZURPQZJZUMLZBUSMZNUQGIURCLZVAUOBVBUPVCUSAVC
      USCCPQZAVCUSVDLURCURCPRSFTZUAVCUTUNUMVCUMUSAVEUBUCUDOBUEUOBUPAAVDUFFCCPUG
      UHUIUJUKUL $.
  $}

  ${
    $d A t $.
    $d T t $.
    $d U t $.
    xcishmo.1 $e |- H = ( HermC ` U ) $.
    xcishmo.2 $e |- A = ( U AdjC U ) $.
    $( The predicate "is a hermitian operator." (Contributed by NM,
      26-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcishmo $p |- ( U e. NVecC -> ( T e. H <-> ( T e. dom A /\ ( A ` T ) = T )
      ) ) $=
    ( cxcnvecc wcel vt cv cfv wceq cdm crab wa xchmoval eleq2d fveq2 id eqeq12d
      elrab bitrdi )
      CGHZBDHBIJZAKZUDLZIAMZNZHBUGHBAKZBLZOUCDUHBAICDEFPQUFUJIBUGUDBLZUEUIUDBUD
      BARUKSTUAUB $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  The parallelogram criterion for a complex inner product
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $c ParaC $.
    $( Syntax for ` ParaC ` . $)
    cxcparac $a class ParaC $.
  ${
    $d x y u $.
    $( Normed complex spaces satisfying the parallelogram identity. Their norm
      determines the inner product by polarization. Prepared with AI assistance
      from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    df-xcparac $a |- ParaC = { u e. NVecC | A. x e. ( Base ` u ) A. y e. ( Base
      ` u ) ( ( ( ( norm ` u ) ` ( x ( +g ` u ) y ) ) ^ 2 ) + ( ( ( norm ` u )
      ` ( x ( +g ` u ) ( -u 1 ( .s ` u ) y ) ) ) ^ 2 ) ) = ( 2 x. ( ( ( ( norm
      ` u ) ` x ) ^ 2 ) + ( ( ( norm ` u ) ` y ) ^ 2 ) ) ) } $.
  $}

  ${
    $d G u $.
    $d N u $.
    $d S u $.
    $d U u $.
    $d U x $.
    $d U y $.
    $d X u $.
    $d u x $.
    $d u y $.
    $d x y $.
    xcispar.1 $e |- X = ( Base ` U ) $.
    xcispar.2 $e |- G = ( +g ` U ) $.
    xcispar.3 $e |- S = ( .s ` U ) $.
    xcispar.4 $e |- N = ( norm ` U ) $.
    $( The parallelogram law in terms of the vector operations and norm.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xcispar $p |- ( U e. ParaC <-> ( U e. NVecC /\ A. x e. X A. y e. X ( ( ( N
      ` ( x G y ) ) ^ 2 ) + ( ( N ` ( x G ( -u 1 S y ) ) ) ^ 2 ) ) = ( 2 x. ( (
      ( N ` x ) ^ 2 ) + ( ( N ` y ) ^ 2 ) ) ) ) ) $=
    vx.wal cv vy.tru cv vu cv cplusg cfv co vu cv cnm cfv cfv c2 cexp co vx.wal
      cv c1 cneg vy.tru cv vu cv cvsca cfv co vu cv cplusg cfv co vu cv cnm cfv
      cfv c2 cexp co caddc co c2 vx.wal cv vu cv cnm cfv cfv c2 cexp co vy.tru
      cv vu cv cnm cfv cfv c2 cexp co caddc co cmul co wceq vy.tru vu cv cbs
      cfv wral vx.wal vu cv cbs cfv wral vx.wal cv vy.tru cv cG co cN cfv c2
      cexp co vx.wal cv c1 cneg vy.tru cv cS co cG co cN cfv c2 cexp co caddc
      co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co
      cmul co wceq vy.tru cX wral vx.wal cX wral vu cU cxcnvecc cxcparac vu cv
      cU wceq vx.wal cv vy.tru cv cG co cN cfv c2 cexp co vx.wal cv c1 cneg
      vy.tru cv cS co cG co cN cfv c2 cexp co caddc co c2 vx.wal cv cN cfv c2
      cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co wceq vy.tru cX wral
      vx.wal cX wral vx.wal cv vy.tru cv vu cv cplusg cfv co vu cv cnm cfv cfv
      c2 cexp co vx.wal cv c1 cneg vy.tru cv vu cv cvsca cfv co vu cv cplusg
      cfv co vu cv cnm cfv cfv c2 cexp co caddc co c2 vx.wal cv vu cv cnm cfv
      cfv c2 cexp co vy.tru cv vu cv cnm cfv cfv c2 cexp co caddc co cmul co
      wceq vy.tru vu cv cbs cfv wral vx.wal vu cv cbs cfv wral vu cv cU wceq
      vx.wal cv vy.tru cv cG co cN cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv
      cS co cG co cN cfv c2 cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co
      vy.tru cv cN cfv c2 cexp co caddc co cmul co wceq vy.tru cX wral vx.wal
      cv vy.tru cv vu cv cplusg cfv co vu cv cnm cfv cfv c2 cexp co vx.wal cv
      c1 cneg vy.tru cv vu cv cvsca cfv co vu cv cplusg cfv co vu cv cnm cfv
      cfv c2 cexp co caddc co c2 vx.wal cv vu cv cnm cfv cfv c2 cexp co vy.tru
      cv vu cv cnm cfv cfv c2 cexp co caddc co cmul co wceq vy.tru vu cv cbs
      cfv wral vx.wal cX vu cv cbs cfv vu cv cU wceq cX cU cbs cfv vu cv cbs
      cfv xcispar.1 vu cv cU cbs fveq2 eqtr4id vu cv cU wceq vx.wal cv vy.tru
      cv cG co cN cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv cS co cG co cN cfv
      c2 cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2
      cexp co caddc co cmul co wceq vx.wal cv vy.tru cv vu cv cplusg cfv co vu
      cv cnm cfv cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv vu cv cvsca cfv co
      vu cv cplusg cfv co vu cv cnm cfv cfv c2 cexp co caddc co c2 vx.wal cv vu
      cv cnm cfv cfv c2 cexp co vy.tru cv vu cv cnm cfv cfv c2 cexp co caddc co
      cmul co wceq vy.tru cX vu cv cbs cfv vu cv cU wceq cX cU cbs cfv vu cv
      cbs cfv xcispar.1 vu cv cU cbs fveq2 eqtr4id vu cv cU wceq vx.wal cv
      vy.tru cv cG co cN cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv cS co cG co
      cN cfv c2 cexp co caddc co vx.wal cv vy.tru cv vu cv cplusg cfv co vu cv
      cnm cfv cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv vu cv cvsca cfv co vu
      cv cplusg cfv co vu cv cnm cfv cfv c2 cexp co caddc co c2 vx.wal cv cN
      cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co c2 vx.wal cv
      vu cv cnm cfv cfv c2 cexp co vy.tru cv vu cv cnm cfv cfv c2 cexp co caddc
      co cmul co vu cv cU wceq vx.wal cv vy.tru cv cG co cN cfv c2 cexp co
      vx.wal cv vy.tru cv vu cv cplusg cfv co vu cv cnm cfv cfv c2 cexp co
      vx.wal cv c1 cneg vy.tru cv cS co cG co cN cfv c2 cexp co vx.wal cv c1
      cneg vy.tru cv vu cv cvsca cfv co vu cv cplusg cfv co vu cv cnm cfv cfv
      c2 cexp co caddc caddc vu cv cU wceq caddc eqidd vu cv cU wceq vx.wal cv
      vy.tru cv cG co cN cfv vx.wal cv vy.tru cv vu cv cplusg cfv co vu cv cnm
      cfv cfv c2 c2 cexp cexp vu cv cU wceq cexp eqidd vu cv cU wceq vx.wal cv
      vy.tru cv cG co vx.wal cv vy.tru cv vu cv cplusg cfv co cN vu cv cnm cfv
      vu cv cU wceq cN cU cnm cfv vu cv cnm cfv xcispar.4 vu cv cU cnm fveq2
      eqtr4id vu cv cU wceq vx.wal cv vx.wal cv vy.tru cv vy.tru cv cG vu cv
      cplusg cfv vu cv cU wceq cG cU cplusg cfv vu cv cplusg cfv xcispar.2 vu
      cv cU cplusg fveq2 eqtr4id vu cv cU wceq vx.wal cv eqidd vu cv cU wceq
      vy.tru cv eqidd oveq123d fveq12d vu cv cU wceq c2 eqidd oveq123d vu cv cU
      wceq vx.wal cv c1 cneg vy.tru cv cS co cG co cN cfv vx.wal cv c1 cneg
      vy.tru cv vu cv cvsca cfv co vu cv cplusg cfv co vu cv cnm cfv cfv c2 c2
      cexp cexp vu cv cU wceq cexp eqidd vu cv cU wceq vx.wal cv c1 cneg vy.tru
      cv cS co cG co vx.wal cv c1 cneg vy.tru cv vu cv cvsca cfv co vu cv
      cplusg cfv co cN vu cv cnm cfv vu cv cU wceq cN cU cnm cfv vu cv cnm cfv
      xcispar.4 vu cv cU cnm fveq2 eqtr4id vu cv cU wceq vx.wal cv vx.wal cv c1
      cneg vy.tru cv cS co c1 cneg vy.tru cv vu cv cvsca cfv co cG vu cv cplusg
      cfv vu cv cU wceq cG cU cplusg cfv vu cv cplusg cfv xcispar.2 vu cv cU
      cplusg fveq2 eqtr4id vu cv cU wceq vx.wal cv eqidd vu cv cU wceq c1 cneg
      c1 cneg vy.tru cv vy.tru cv cS vu cv cvsca cfv vu cv cU wceq cS cU cvsca
      cfv vu cv cvsca cfv xcispar.3 vu cv cU cvsca fveq2 eqtr4id vu cv cU wceq
      c1 cneg eqidd vu cv cU wceq vy.tru cv eqidd oveq123d oveq123d fveq12d vu
      cv cU wceq c2 eqidd oveq123d oveq123d vu cv cU wceq c2 c2 vx.wal cv cN
      cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co vx.wal cv vu cv cnm
      cfv cfv c2 cexp co vy.tru cv vu cv cnm cfv cfv c2 cexp co caddc co cmul
      cmul vu cv cU wceq cmul eqidd vu cv cU wceq c2 eqidd vu cv cU wceq vx.wal
      cv cN cfv c2 cexp co vx.wal cv vu cv cnm cfv cfv c2 cexp co vy.tru cv cN
      cfv c2 cexp co vy.tru cv vu cv cnm cfv cfv c2 cexp co caddc caddc vu cv
      cU wceq caddc eqidd vu cv cU wceq vx.wal cv cN cfv vx.wal cv vu cv cnm
      cfv cfv c2 c2 cexp cexp vu cv cU wceq cexp eqidd vu cv cU wceq vx.wal cv
      vx.wal cv cN vu cv cnm cfv vu cv cU wceq cN cU cnm cfv vu cv cnm cfv
      xcispar.4 vu cv cU cnm fveq2 eqtr4id vu cv cU wceq vx.wal cv eqidd
      fveq12d vu cv cU wceq c2 eqidd oveq123d vu cv cU wceq vy.tru cv cN cfv
      vy.tru cv vu cv cnm cfv cfv c2 c2 cexp cexp vu cv cU wceq cexp eqidd vu
      cv cU wceq vy.tru cv vy.tru cv cN vu cv cnm cfv vu cv cU wceq cN cU cnm
      cfv vu cv cnm cfv xcispar.4 vu cv cU cnm fveq2 eqtr4id vu cv cU wceq
      vy.tru cv eqidd fveq12d vu cv cU wceq c2 eqidd oveq123d oveq123d oveq123d
      eqeq12d raleqbidv raleqbidv bicomd vx.wal vy.tru vu df-xcparac elrab2 $.
  $}

  ${
    $d U x $.
    $d U y $.
    $d x y $.
    $( A complex space satisfying the parallelogram law is normed. Prepared
      with AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xcphnv $p |- ( U e. ParaC -> U e. NVecC ) $=
    cU cxcparac wcel cU cxcnvecc wcel vx.wal cv vy.tru cv cU cplusg cfv co cU
      cnm cfv cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv cU cvsca cfv co cU
      cplusg cfv co cU cnm cfv cfv c2 cexp co caddc co c2 vx.wal cv cU cnm cfv
      cfv c2 cexp co vy.tru cv cU cnm cfv cfv c2 cexp co caddc co cmul co wceq
      vy.tru cU cbs cfv wral vx.wal cU cbs cfv wral vx.wal vy.tru cU cvsca cfv
      cU cU cplusg cfv cU cnm cfv cU cbs cfv cU cbs cfv eqid cU cplusg cfv eqid
      cU cvsca cfv eqid cU cnm cfv eqid xcispar simplbi $.
  $}

  ${
    $d A x $.
    $d A y $.
    $d B y $.
    $d G x $.
    $d G y $.
    $d N x $.
    $d N y $.
    $d S x $.
    $d S y $.
    $d U x $.
    $d U y $.
    $d X x $.
    $d X y $.
    $d x y $.
    xcphpar.1 $e |- X = ( Base ` U ) $.
    xcphpar.2 $e |- G = ( +g ` U ) $.
    xcphpar.3 $e |- S = ( .s ` U ) $.
    xcphpar.4 $e |- N = ( norm ` U ) $.
    $( Parallelogram identity for two vectors. Prepared with AI assistance from
      OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcphpar $p |- ( ( U e. ParaC /\ A e. X /\ B e. X ) -> ( ( ( N ` ( A G B ) )
      ^ 2 ) + ( ( N ` ( A G ( -u 1 S B ) ) ) ^ 2 ) ) = ( 2 x. ( ( ( N ` A ) ^ 2
      ) + ( ( N ` B ) ^ 2 ) ) ) ) $=
    cU cxcparac wcel cA.wceq cX wcel cB.wceq cX wcel cA.wceq cB.wceq cG co cN
      cfv c2 cexp co cA.wceq c1 cneg cB.wceq cS co cG co cN cfv c2 cexp co
      caddc co c2 cA.wceq cN cfv c2 cexp co cB.wceq cN cfv c2 cexp co caddc co
      cmul co wceq cA.wceq cX wcel cB.wceq cX wcel wa cA.wceq cX wcel cB.wceq
      cX wcel wa vx.wal cv vy.tru cv cG co cN cfv c2 cexp co vx.wal cv c1 cneg
      vy.tru cv cS co cG co cN cfv c2 cexp co caddc co c2 vx.wal cv cN cfv c2
      cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co wceq vy.tru cX wral
      vx.wal cX wral cA.wceq cB.wceq cG co cN cfv c2 cexp co cA.wceq c1 cneg
      cB.wceq cS co cG co cN cfv c2 cexp co caddc co c2 cA.wceq cN cfv c2 cexp
      co cB.wceq cN cfv c2 cexp co caddc co cmul co wceq cU cxcparac wcel
      cA.wceq cX wcel cB.wceq cX wcel wa id cU cxcparac wcel cU cxcnvecc wcel
      vx.wal cv vy.tru cv cG co cN cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv
      cS co cG co cN cfv c2 cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co
      vy.tru cv cN cfv c2 cexp co caddc co cmul co wceq vy.tru cX wral vx.wal
      cX wral vx.wal vy.tru cS cU cG cN cX xcphpar.1 xcphpar.2 xcphpar.3
      xcphpar.4 xcispar simprbi vx.wal cv vy.tru cv cG co cN cfv c2 cexp co
      vx.wal cv c1 cneg vy.tru cv cS co cG co cN cfv c2 cexp co caddc co c2
      vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co
      wceq cA.wceq cB.wceq cG co cN cfv c2 cexp co cA.wceq c1 cneg cB.wceq cS
      co cG co cN cfv c2 cexp co caddc co c2 cA.wceq cN cfv c2 cexp co cB.wceq
      cN cfv c2 cexp co caddc co cmul co wceq cA.wceq vy.tru cv cG co cN cfv c2
      cexp co cA.wceq c1 cneg vy.tru cv cS co cG co cN cfv c2 cexp co caddc co
      c2 cA.wceq cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co
      wceq vx.wal cA.wceq cB.wceq vy.tru cX cX vx.wal cv cA.wceq wceq vx.wal cv
      vy.tru cv cG co cN cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv cS co cG co
      cN cfv c2 cexp co caddc co cA.wceq vy.tru cv cG co cN cfv c2 cexp co
      cA.wceq c1 cneg vy.tru cv cS co cG co cN cfv c2 cexp co caddc co c2
      vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co
      c2 cA.wceq cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co
      vx.wal cv cA.wceq wceq vx.wal cv vy.tru cv cG co cN cfv c2 cexp co
      cA.wceq vy.tru cv cG co cN cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv cS
      co cG co cN cfv c2 cexp co cA.wceq c1 cneg vy.tru cv cS co cG co cN cfv
      c2 cexp co caddc caddc vx.wal cv cA.wceq wceq caddc eqidd vx.wal cv
      cA.wceq wceq vx.wal cv vy.tru cv cG co cN cfv cA.wceq vy.tru cv cG co cN
      cfv c2 c2 cexp cexp vx.wal cv cA.wceq wceq cexp eqidd vx.wal cv cA.wceq
      wceq vx.wal cv vy.tru cv cG co cA.wceq vy.tru cv cG co cN cN vx.wal cv
      cA.wceq wceq cN eqidd vx.wal cv cA.wceq wceq vx.wal cv cA.wceq vy.tru cv
      vy.tru cv cG cG vx.wal cv cA.wceq wceq cG eqidd vx.wal cv cA.wceq wceq id
      vx.wal cv cA.wceq wceq vy.tru cv eqidd oveq123d fveq12d vx.wal cv cA.wceq
      wceq c2 eqidd oveq123d vx.wal cv cA.wceq wceq vx.wal cv c1 cneg vy.tru cv
      cS co cG co cN cfv cA.wceq c1 cneg vy.tru cv cS co cG co cN cfv c2 c2
      cexp cexp vx.wal cv cA.wceq wceq cexp eqidd vx.wal cv cA.wceq wceq vx.wal
      cv c1 cneg vy.tru cv cS co cG co cA.wceq c1 cneg vy.tru cv cS co cG co cN
      cN vx.wal cv cA.wceq wceq cN eqidd vx.wal cv cA.wceq wceq vx.wal cv
      cA.wceq c1 cneg vy.tru cv cS co c1 cneg vy.tru cv cS co cG cG vx.wal cv
      cA.wceq wceq cG eqidd vx.wal cv cA.wceq wceq id vx.wal cv cA.wceq wceq c1
      cneg vy.tru cv cS co eqidd oveq123d fveq12d vx.wal cv cA.wceq wceq c2
      eqidd oveq123d oveq123d vx.wal cv cA.wceq wceq c2 c2 vx.wal cv cN cfv c2
      cexp co vy.tru cv cN cfv c2 cexp co caddc co cA.wceq cN cfv c2 cexp co
      vy.tru cv cN cfv c2 cexp co caddc co cmul cmul vx.wal cv cA.wceq wceq
      cmul eqidd vx.wal cv cA.wceq wceq c2 eqidd vx.wal cv cA.wceq wceq vx.wal
      cv cN cfv c2 cexp co cA.wceq cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp
      co vy.tru cv cN cfv c2 cexp co caddc caddc vx.wal cv cA.wceq wceq caddc
      eqidd vx.wal cv cA.wceq wceq vx.wal cv cN cfv cA.wceq cN cfv c2 c2 cexp
      cexp vx.wal cv cA.wceq wceq cexp eqidd vx.wal cv cA.wceq wceq vx.wal cv
      cA.wceq cN cN vx.wal cv cA.wceq wceq cN eqidd vx.wal cv cA.wceq wceq id
      fveq12d vx.wal cv cA.wceq wceq c2 eqidd oveq123d vx.wal cv cA.wceq wceq
      vy.tru cv cN cfv c2 cexp co eqidd oveq123d oveq123d eqeq12d vy.tru cv
      cB.wceq wceq cA.wceq vy.tru cv cG co cN cfv c2 cexp co cA.wceq c1 cneg
      vy.tru cv cS co cG co cN cfv c2 cexp co caddc co cA.wceq cB.wceq cG co cN
      cfv c2 cexp co cA.wceq c1 cneg cB.wceq cS co cG co cN cfv c2 cexp co
      caddc co c2 cA.wceq cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc
      co cmul co c2 cA.wceq cN cfv c2 cexp co cB.wceq cN cfv c2 cexp co caddc
      co cmul co vy.tru cv cB.wceq wceq cA.wceq vy.tru cv cG co cN cfv c2 cexp
      co cA.wceq cB.wceq cG co cN cfv c2 cexp co cA.wceq c1 cneg vy.tru cv cS
      co cG co cN cfv c2 cexp co cA.wceq c1 cneg cB.wceq cS co cG co cN cfv c2
      cexp co caddc caddc vy.tru cv cB.wceq wceq caddc eqidd vy.tru cv cB.wceq
      wceq cA.wceq vy.tru cv cG co cN cfv cA.wceq cB.wceq cG co cN cfv c2 c2
      cexp cexp vy.tru cv cB.wceq wceq cexp eqidd vy.tru cv cB.wceq wceq
      cA.wceq vy.tru cv cG co cA.wceq cB.wceq cG co cN cN vy.tru cv cB.wceq
      wceq cN eqidd vy.tru cv cB.wceq wceq cA.wceq cA.wceq vy.tru cv cB.wceq cG
      cG vy.tru cv cB.wceq wceq cG eqidd vy.tru cv cB.wceq wceq cA.wceq eqidd
      vy.tru cv cB.wceq wceq id oveq123d fveq12d vy.tru cv cB.wceq wceq c2
      eqidd oveq123d vy.tru cv cB.wceq wceq cA.wceq c1 cneg vy.tru cv cS co cG
      co cN cfv cA.wceq c1 cneg cB.wceq cS co cG co cN cfv c2 c2 cexp cexp
      vy.tru cv cB.wceq wceq cexp eqidd vy.tru cv cB.wceq wceq cA.wceq c1 cneg
      vy.tru cv cS co cG co cA.wceq c1 cneg cB.wceq cS co cG co cN cN vy.tru cv
      cB.wceq wceq cN eqidd vy.tru cv cB.wceq wceq cA.wceq cA.wceq c1 cneg
      vy.tru cv cS co c1 cneg cB.wceq cS co cG cG vy.tru cv cB.wceq wceq cG
      eqidd vy.tru cv cB.wceq wceq cA.wceq eqidd vy.tru cv cB.wceq wceq c1 cneg
      c1 cneg vy.tru cv cB.wceq cS cS vy.tru cv cB.wceq wceq cS eqidd vy.tru cv
      cB.wceq wceq c1 cneg eqidd vy.tru cv cB.wceq wceq id oveq123d oveq123d
      fveq12d vy.tru cv cB.wceq wceq c2 eqidd oveq123d oveq123d vy.tru cv
      cB.wceq wceq c2 c2 cA.wceq cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co
      caddc co cA.wceq cN cfv c2 cexp co cB.wceq cN cfv c2 cexp co caddc co
      cmul cmul vy.tru cv cB.wceq wceq cmul eqidd vy.tru cv cB.wceq wceq c2
      eqidd vy.tru cv cB.wceq wceq cA.wceq cN cfv c2 cexp co cA.wceq cN cfv c2
      cexp co vy.tru cv cN cfv c2 cexp co cB.wceq cN cfv c2 cexp co caddc caddc
      vy.tru cv cB.wceq wceq caddc eqidd vy.tru cv cB.wceq wceq cA.wceq cN cfv
      c2 cexp co eqidd vy.tru cv cB.wceq wceq vy.tru cv cN cfv cB.wceq cN cfv
      c2 c2 cexp cexp vy.tru cv cB.wceq wceq cexp eqidd vy.tru cv cB.wceq wceq
      vy.tru cv cB.wceq cN cN vy.tru cv cB.wceq wceq cN eqidd vy.tru cv cB.wceq
      wceq id fveq12d vy.tru cv cB.wceq wceq c2 eqidd oveq123d oveq123d
      oveq123d eqeq12d rspc2va syl2anr 3impb $.
  $}

  ${
    $d U x $.
    $d U y $.
    $d X y $.
    $d x y $.
    xcisph.1 $e |- X = ( Base ` U ) $.
    xcisph.2 $e |- G = ( +g ` U ) $.
    xcisph.3 $e |- M = ( -g ` U ) $.
    xcisph.4 $e |- N = ( norm ` U ) $.
    $( A normed complex module satisfies the parallelogram criterion exactly
      when the norm squares of the sum and difference add to twice the sum of
      the norm squares. Prepared with AI assistance from OpenAI Codex.
      (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcisph $p |- ( U e. ParaC <-> ( U e. NVecC /\ A. x e. X A. y e. X ( ( ( N `
      ( x G y ) ) ^ 2 ) + ( ( N ` ( x M y ) ) ^ 2 ) ) = ( 2 x. ( ( ( N ` x ) ^
      2 ) + ( ( N ` y ) ^ 2 ) ) ) ) ) $=
    cU cxcparac wcel cU cxcnvecc wcel vx.wal cv vy.tru cv cG co cN cfv c2 cexp
      co vx.wal cv c1 cneg vy.tru cv cU cvsca cfv co cG co cN cfv c2 cexp co
      caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc
      co cmul co wceq vy.tru cX wral vx.wal cX wral wa cU cxcnvecc wcel vx.wal
      cv vy.tru cv cG co cN cfv c2 cexp co vx.wal cv vy.tru cv cM co cN cfv c2
      cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp
      co caddc co cmul co wceq vy.tru cX wral vx.wal cX wral wa vx.wal vy.tru
      cU cvsca cfv cU cG cN cX xcisph.1 xcisph.2 cU cvsca cfv eqid xcisph.4
      xcispar cU cxcnvecc wcel vx.wal cv vy.tru cv cG co cN cfv c2 cexp co
      vx.wal cv vy.tru cv cM co cN cfv c2 cexp co caddc co c2 vx.wal cv cN cfv
      c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co wceq vy.tru cX
      wral vx.wal cX wral vx.wal cv vy.tru cv cG co cN cfv c2 cexp co vx.wal cv
      c1 cneg vy.tru cv cU cvsca cfv co cG co cN cfv c2 cexp co caddc co c2
      vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul co
      wceq vy.tru cX wral vx.wal cX wral cU cxcnvecc wcel vx.wal cv vy.tru cv
      cG co cN cfv c2 cexp co vx.wal cv vy.tru cv cM co cN cfv c2 cexp co caddc
      co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co
      cmul co wceq vy.tru cX wral vx.wal cv vy.tru cv cG co cN cfv c2 cexp co
      vx.wal cv c1 cneg vy.tru cv cU cvsca cfv co cG co cN cfv c2 cexp co caddc
      co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co
      cmul co wceq vy.tru cX wral vx.wal cX cU cxcnvecc wcel vx.wal cv cX wcel
      wa vx.wal cv vy.tru cv cG co cN cfv c2 cexp co vx.wal cv vy.tru cv cM co
      cN cfv c2 cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN
      cfv c2 cexp co caddc co cmul co wceq vx.wal cv vy.tru cv cG co cN cfv c2
      cexp co vx.wal cv c1 cneg vy.tru cv cU cvsca cfv co cG co cN cfv c2 cexp
      co caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co
      caddc co cmul co wceq vy.tru cX cU cxcnvecc wcel vx.wal cv cX wcel vy.tru
      cv cX wcel vx.wal cv vy.tru cv cG co cN cfv c2 cexp co vx.wal cv vy.tru
      cv cM co cN cfv c2 cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru
      cv cN cfv c2 cexp co caddc co cmul co wceq vx.wal cv vy.tru cv cG co cN
      cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv cU cvsca cfv co cG co cN cfv
      c2 cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2
      cexp co caddc co cmul co wceq wb cU cxcnvecc wcel vx.wal cv cX wcel
      vy.tru cv cX wcel w3a vx.wal cv vy.tru cv cG co cN cfv c2 cexp co vx.wal
      cv vy.tru cv cM co cN cfv c2 cexp co caddc co vx.wal cv vy.tru cv cG co
      cN cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv cU cvsca cfv co cG co cN
      cfv c2 cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv
      c2 cexp co caddc co cmul co cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv
      cX wcel w3a vx.wal cv vy.tru cv cM co cN cfv c2 cexp co vx.wal cv c1 cneg
      vy.tru cv cU cvsca cfv co cG co cN cfv c2 cexp co vx.wal cv vy.tru cv cG
      co cN cfv c2 cexp co caddc cU cxcnvecc wcel vx.wal cv cX wcel vy.tru cv
      cX wcel w3a vx.wal cv vy.tru cv cM co cN cfv vx.wal cv c1 cneg vy.tru cv
      cU cvsca cfv co cG co cN cfv c2 cexp cU cxcnvecc wcel vx.wal cv cX wcel
      vy.tru cv cX wcel w3a vx.wal cv vy.tru cv cM co vx.wal cv c1 cneg vy.tru
      cv cU cvsca cfv co cG co cN vx.wal cv vy.tru cv cU cvsca cfv cU cG cM cX
      xcisph.1 xcisph.2 cU cvsca cfv eqid xcisph.3 xcnvmval fveq2d oveq1d
      oveq2d eqeq1d 3expa ralbidva ralbidva pm5.32i bitr4i $.
  $}

  ${
    $d A x $.
    $d A y $.
    $d B y $.
    $d G x $.
    $d G y $.
    $d M x $.
    $d M y $.
    $d N x $.
    $d N y $.
    $d U x $.
    $d U y $.
    $d X x $.
    $d X y $.
    $d x y $.
    xcphpar2.1 $e |- X = ( Base ` U ) $.
    xcphpar2.2 $e |- G = ( +g ` U ) $.
    xcphpar2.3 $e |- M = ( -g ` U ) $.
    xcphpar2.4 $e |- N = ( norm ` U ) $.
    $( The parallelogram law for an inner product space. (Contributed by NM,
      2-Apr-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcphpar2 $p |- ( ( U e. ParaC /\ A e. X /\ B e. X ) -> ( ( ( N ` ( A G B )
      ) ^ 2 ) + ( ( N ` ( A M B ) ) ^ 2 ) ) = ( 2 x. ( ( ( N ` A ) ^ 2 ) + ( (
      N ` B ) ^ 2 ) ) ) ) $=
    ( cxcparac wcel w3a vx.wal cv vy.tru co cfv c2 cexp caddc cmul wceq wral
      cxcnvecc xcisph simprbi 3ad2ant1 wi fvoveq1 oveq1d oveq12d fveq2 oveq2d
      eqeq12d oveq2 fveq2d rspc2v 3adant1 mpd )
      CLMZAGMZBGMZNOPZQPZDRFSZTUARZVEVFERFSZTUARZUBRZTVEFSZTUARZVFFSZTUARZUBRZU
      CRZUDZQGUEOGUEZABDRZFSZTUARZABERZFSZTUARZUBRZTAFSZTUARZBFSZTUARZUBRZUCRZU
      DZVBVCVSVDVBCUFMVSOQCDEFGHIJKUGUHUIVCVDVSWMUJVBVRWMAVFDRZFSZTUARZAVFERZFS
      ZTUARZUBRZTWHVOUBRZUCRZUDOABQGGVEAUDZVKWTVQXBXCVHWPVJWSUBXCVGWOTUAVEAVFFD
      UKULXCVIWRTUAVEAVFFEUKULUMXCVPXATUCXCVMWHVOUBXCVLWGTUAVEAFUNULULUOUPVFBUD
      ZWTWFXBWLXDWPWBWSWEUBXDWOWATUAXDWNVTFVFBADUQURULXDWRWDTUAXDWQWCFVFBAEUQUR
      ULUMXDXAWKTUCXDVOWJWHUBXDVNWITUAVFBFUNULUOUOUPUSUTVA $.
  $}


  ${
    xcphnvi.1 $e |- U e. ParaC $.
    $( Every complex inner product space is a normed complex vector space.
      (Contributed by NM, 20-Nov-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcphnvi $p |- U e. NVecC $=
    ( cxcparac wcel cxcnvecc xcphnv ax-mp )
      ACDAEDBAFG $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  The complex line and the parallelogram law
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)


  ${
    $d x y $.
    xccncph.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The set of complex numbers is an inner product (pre-Hilbert) space.
      (Contributed by Steve Rodriguez, 28-Apr-2007.) (Revised by Mario
      Carneiro, 7-Nov-2013.) Prepared with AI assistance from OpenAI Codex.
      (Revised by Owen Orger, 12-Dec-2026.) $)
    xccncph $p |- U e. ParaC $=
    ( ccnfld crglmod cfv cxcparac wcel cxcnvecc vx.wal cv vy.tru caddc co cabs
      c2 cexp c1 cneg cmul wceq cc wral eqid xccnnv wa cmin mulm1 adantl oveq2d
      negsub eqtrd fveq2d oveq1d ccj cre sqabsadd sqabssub oveq12d abscl recnd
      sqcld addcl syl2an 2cn cjcl mulcl sylan2 recl syl sylancr ppncand 2times
      eqcomd rgen2 xccnnvba xccnnvg xccnnvs xccnnvnm xcispar mpbir2an eqeltri )
      ACDEZFBWBFGWBHGIJZKJZLMNEOPMZWCQRWDSMZLMZNEZOPMZLMZOWCNEZOPMZWDNEZOPMZLMZ
      SMZTZKUAUBIUAUBWBWBUCUDWQIUAUAKWCUAGZWDUAGZUEZWJWEWCWDUFMZNEZOPMZLMZWPWTW
      IXCWELWTWHXBOPWTWGXANWTWGWCWDRZLMXAWTWFXEWCLWSWFXETWRWDUGUHUIWCWDUJUKULUM
      UIWTXDWOWOLMZWPWTXDWOOWCWDUNEZSMZUOEZSMZLMZWOXJUFMZLMXFWTWEXKXCXLLWCWDUPW
      CWDUQURWTWOXJWOWRWLUAGWNUAGWOUAGZWSWRWKWRWKWCUSUTVAWSWMWSWMWDUSUTVAWLWNVB
      VCZWTOUAGXIUAGZXJUAGVDWTXHUAGZXOWSWRXGUAGXPWDVEWCXGVFVGXPXIXHVHUTVIOXIVFV
      JXNVKUKWTXMXFWPTXNXMWPXFWOVLVMVIUKUKVNIKSWBLNUAWBWBUCVOWBWBUCVPWBWBUCVQWB
      WBUCVRVSVTWA $.
  $}

  ${
    xcelimph.1 $e |- X = ( Base ` U ) $.
    xcelimph.2 $e |- Z = ( 0g ` U ) $.
    xcelimph.3 $e |- U e. ParaC $.
    $( Hypothesis elimination lemma for complex inner product spaces to assist
      weak deduction theorem. (Contributed by NM, 27-Apr-2007.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcelimph $p |- if ( A e. X , A , Z ) e. X $=
    ( xcphnvi xcelimnv )
      ABCDEFBGHI $.
  $}

  ${
    $( Hypothesis elimination lemma for complex inner product spaces to assist
      weak deduction theorem. (Contributed by NM, 6-May-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcelimphu $p |- if ( U e. ParaC , U , ( ringLMod ` CCfld ) ) e. ParaC $=
    ( ccnfld crglmod cfv cxcparac eqid xccncph elimel )
      ABCDZEIIFGH $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Additivity of the polarized form
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    xcip0i.1 $e |- X = ( Base ` U ) $.
    xcip0i.2 $e |- G = ( +g ` U ) $.
    xcip0i.3 $e |- S = ( .s ` U ) $.
    xcip0i.5 $e |- U e. ParaC $.
    xcip0i.6 $e |- A e. X $.
    xcip0i.7 $e |- B e. X $.
    xcip0i.8 $e |- C e. X $.
    xcip0i.9 $e |- N = ( norm ` U ) $.
    xcip0i.10 $e |- J e. CC $.
    $( A slight variant of Equation 6.46 of [Ponnusamy] p. 362, where ` J ` is
      either 1 or -1 to represent +-1. (Contributed by NM, 23-Apr-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcip0i $p |- ( ( ( ( N ` ( ( A G B ) G ( J S C ) ) ) ^ 2 ) - ( ( N ` ( ( A
      G B ) G ( -u J S C ) ) ) ^ 2 ) ) + ( ( ( N ` ( ( A G ( -u 1 S B ) ) G ( J
      S C ) ) ) ^ 2 ) - ( ( N ` ( ( A G ( -u 1 S B ) ) G ( -u J S C ) ) ) ^ 2 )
      ) ) = ( 2 x. ( ( ( N ` ( A G ( J S C ) ) ) ^ 2 ) - ( ( N ` ( A G ( -u J S
      C ) ) ) ^ 2 ) ) ) $=
    ( c2 co cfv cexp cneg cmin cmul caddc c1 2cn xcphnvi cxcnvecc wcel cc
      xcnvscl mp3an xcnvgcl xcnvcli recni sqcli negcli subdii wceq mulcli
      pnpcan2 eqtr4i w3a 3pm3.2i xcnvadd32 mp2an fveq2i oveq1i neg1cn oveq12i
      cxcparac xcphpar adddii 3eqtri addsub4i 3eqtr2ri )
      SAGCDTZFTZHUAZSUBTZAGUCZCDTZFTZHUAZSUBTZUDTUETZSWBUETZSBHUAZSUBTZUETZU
      FTZSWGUETZWLUFTZUDTZABFTZVSFTZHUAZSUBTZAUGUCZBDTZFTZVSFTZHUAZSUBTZUFTZ
      WQWDFTZHUAZSUBTZXCWDFTZHUAZSUBTZUFTZUDTWTXJUDTXFXMUDTUFTWHWIWNUDTZWPSW
      BWGUHWAWAVTEHIJQEMUIZEUJUKZAIUKZVSIUKZVTIUKZXPNXQGULUKCIUKZXSXPRPGCDEI
      JLUMUNZAVSEFIJKUOUNZUPUQURZWFWFWEEHIJQXPXQXRWDIUKZWEIUKZXPNXQWCULUKYAY
      EXPGRUSPWCCDEIJLUMUNZAWDEFIJKUOUNZUPUQURZUTWIULUKWNULUKWLULUKWPXOVASWB
      UHYDVBSWGUHYIVBSWKUHWJWJBEHIJQXPOUPUQURZVBWIWNWLVCUNVDXGWMXNWOUDXGVTBF
      TZHUAZSUBTZVTXBFTZHUAZSUBTZUFTZSWBWKUFTUETZWMWTYMXFYPUFWSYLSUBWRYKHEUJ
      UKZXRBIUKZXSVEWRYKVAEMUIZXRYTXSNOYBVFABVSEFIJKVGVHVIVJXEYOSUBXDYNHYSXR
      XBIUKZXSVEXDYNVAUUAXRUUBXSNXQXAULUKYTUUBXPVKOXABDEIJLUMUNZYBVFAXBVSEFI
      JKVGVHVIVJVLEVMUKZXTYTYQYRVAMYCOVTBDEFHIJKLQVNUNSWBWKUHYDYJVOVPXNWEBFT
      ZHUAZSUBTZWEXBFTZHUAZSUBTZUFTZSWGWKUFTUETZWOXJUUGXMUUJUFXIUUFSUBXHUUEH
      YSXRYTYEVEXHUUEVAUUAXRYTYENOYGVFABWDEFIJKVGVHVIVJXLUUISUBXKUUHHYSXRUUB
      YEVEXKUUHVAUUAXRUUBYENUUCYGVFAXBWDEFIJKVGVHVIVJVLUUDYFYTUUKUULVAMYHOWE
      BDEFHIJKLQVNUNSWGWKUHYIYJVOVPVLWTXFXJXMWSWSWREHIJQXPXQWQIUKZXSWRIUKXPX
      QXRYTUUMXPNOABEFIJKUOUNZYBWQVSEFIJKUOUNUPUQURXEXEXDEHIJQXPXQXCIUKZXSXD
      IUKXPXQXRUUBUUOXPNUUCAXBEFIJKUOUNZYBXCVSEFIJKUOUNUPUQURXIXIXHEHIJQXPXQ
      UUMYEXHIUKXPUUNYGWQWDEFIJKUOUNUPUQURXLXLXKEHIJQXPXQUUOYEXKIUKXPUUPYGXC
      WDEFIJKUOUNUPUQURVQVR $.
  $}

  ${
    xcip1ilem.1 $e |- X = ( Base ` U ) $.
    xcip1ilem.2 $e |- G = ( +g ` U ) $.
    xcip1ilem.3 $e |- S = ( .s ` U ) $.
    xcip1ilem.4 $e |- P = ( PolarC ` U ) $.
    xcip1ilem.5 $e |- U e. ParaC $.
    xcip1ilem.6 $e |- A e. X $.
    xcip1ilem.7 $e |- B e. X $.
    xcip1ilem.8 $e |- C e. X $.
    xcip1ilem.9 $e |- N = ( norm ` U ) $.
    $( Lemma for ~ xcip1i . (Contributed by NM, 21-Apr-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcip1ilem $p |- ( ( ( A G B ) P C ) + ( ( A G ( -u 1 S B ) ) P C ) ) = ( 2
      x. ( A P C ) ) $=
    ( c4 co c1 cneg caddc cmul cdiv c2 cfv cexp cmin ci cxcnvecc wcel wceq
      xcphnvi xc4ipval2 mp3an oveq2i 2cn 4cn cc xcdipcl mul12i xcnvgcl xcnvcli
      resqcli recni 1re negcli xcnvscl subcli axicn mulcli adddii xcip0i
      xcnvsid mp2an fveq2i oveq1i oveq12i 3eqtr3i eqtr4i add4i eqtr2i 3eqtri
      3eqtr3ri addcli 4ne0 divcan3i )
      SABGTZCDTZAUAUBZBETZGTZCDTZUCTZUDTZSUETSUFACDTZUDTZUDTZSUETWOWRWPWSSUE
      UFSWQUDTZUDTUFACGTZHUGZUFUHTZAWKCETZGTZHUGZUFUHTZUITZUJAUJCETZGTZHUGZU
      FUHTZAUJUBZCETZGTZHUGZUFUHTZUITZUDTZUCTZUDTZWSWPWTXTUFUDFUKULZAIULZCIU
      LZWTXTUMFNUNZOQACDEFGHIJKLRMUOUPUQUFSWQURUSYBYCYDWQUTULYEOQACDFIJMVAUP
      ZVBYAWICGTZHUGZUFUHTZWIXDGTZHUGZUFUHTZUITZWMCGTZHUGZUFUHTZWMXDGTZHUGZU
      FUHTZUITZUCTZUJWIXIGTZHUGZUFUHTZWIXNGTZHUGZUFUHTZUITZUDTZUJWMXIGTZHUGZ
      UFUHTZWMXNGTZHUGZUFUHTZUITZUDTZUCTZUCTZYMUUIUCTZYTUUQUCTZUCTZWPYAUFXHU
      DTZUFXSUDTZUCTUUSUFXHXSURXCXGXCXBXAFHIJRYEYBYCYDXAIULYEOQACFGIJKVCUPVD
      VEVFXGXFXEFHIJRYEYBYCXDIULZXEIULYEOYBWKUTULZYDUVEYEUAUAVGVFVHZQWKCEFIJ
      LVIUPZAXDFGIJKVCUPVDVEVFVJUJXRVKXLXQXLXKXJFHIJRYEYBYCXIIULZXJIULYEOYBU
      JUTULYDUVIYEVKQUJCEFIJLVIUPZAXIFGIJKVCUPVDVEVFXQXPXOFHIJRYEYBYCXNIULZX
      OIULYEOYBXMUTULYDUVKYEUJVKVHQXMCEFIJLVIUPZAXNFGIJKVCUPVDVEVFVJZVLVMUUA
      UVCUURUVDUCWIUACETZGTZHUGZUFUHTZYLUITZWMUVNGTZHUGZUFUHTZYSUITZUCTUFAUV
      NGTZHUGZUFUHTZXGUITZUDTUUAUVCABCEFGUAHIJKLNOPQRUAVGVFVNUVRYMUWBYTUCUVQ
      YIYLUIUVPYHUFUHUVOYGHUVNCWIGYBYDUVNCUMYEQCEFIJLVOVPZUQVQVRVRUWAYPYSUIU
      VTYOUFUHUVSYNHUVNCWMGUWGUQVQVRVRVSUWFXHUFUDUWEXCXGUIUWDXBUFUHUWCXAHUVN
      CAGUWGUQVQVRVRUQVTUJUUHUUPUCTZUDTUJUFXRUDTZUDTUURUVDUWHUWIUJUDABCEFGUJ
      HIJKLNOPQRVKVNUQUJUUHUUPVKUUDUUGUUDUUCUUBFHIJRYEYBWIIULZUVIUUBIULYEYBY
      CBIULZUWJYEOPABFGIJKVCUPZUVJWIXIFGIJKVCUPVDVEVFUUGUUFUUEFHIJRYEYBUWJUV
      KUUEIULYEUWLUVLWIXNFGIJKVCUPVDVEVFVJZUULUUOUULUUKUUJFHIJRYEYBWMIULZUVI
      UUJIULYEYBYCWLIULZUWNYEOYBUVFUWKUWOYEUVGPWKBEFIJLVIUPAWLFGIJKVCUPZUVJW
      MXIFGIJKVCUPVDVEVFUUOUUNUUMFHIJRYEYBUWNUVKUUMIULYEUWPUVLWMXNFGIJKVCUPV
      DVEVFVJZVMUJUFXRVKURUVMVBVTVSWAYMYTUUIUUQYIYLYIYHYGFHIJRYEYBUWJYDYGIUL
      YEUWLQWICFGIJKVCUPVDVEVFYLYKYJFHIJRYEYBUWJUVEYJIULYEUWLUVHWIXDFGIJKVCU
      PVDVEVFVJYPYSYPYOYNFHIJRYEYBUWNYDYNIULYEUWPQWMCFGIJKVCUPVDVEVFYSYRYQFH
      IJRYEYBUWNUVEYQIULYEUWPUVHWMXDFGIJKVCUPVDVEVFVJUJUUHVKUWMVLUJUUPVKUWQV
      LWBWPSWJUDTZSWNUDTZUCTUVBSWJWNUSYBUWJYDWJUTULYEUWLQWICDFIJMVAUPZYBUWNY
      DWNUTULYEUWPQWMCDFIJMVAUPZVMUWRUUTUWSUVAUCYBUWJYDUWRUUTUMYEUWLQWICDEFG
      HIJKLRMUOUPYBUWNYDUWSUVAUMYEUWPQWMCDEFGHIJKLRMUOUPVSWCWDWEVRWOSWJWNUWT
      UXAWFUSWGWHWRSUFWQURYFVLUSWGWHVT $.
  $}

  ${
    xcip1i.1 $e |- X = ( Base ` U ) $.
    xcip1i.2 $e |- G = ( +g ` U ) $.
    xcip1i.3 $e |- S = ( .s ` U ) $.
    xcip1i.4 $e |- P = ( PolarC ` U ) $.
    xcip1i.5 $e |- U e. ParaC $.
    xcip1i.6 $e |- A e. X $.
    xcip1i.7 $e |- B e. X $.
    xcip1i.8 $e |- C e. X $.
    $( Equation 6.47 of [Ponnusamy] p. 362. (Contributed by NM, 27-Apr-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcip1i $p |- ( ( ( A G B ) P C ) + ( ( A G ( -u 1 S B ) ) P C ) ) = ( 2 x.
      ( A P C ) ) $=
    ( cnm cfv eqid xcip1ilem )
      ABCDEFGFQRZHIJKLMNOPUAST $.
  $}

  ${
    xcip2i.1 $e |- X = ( Base ` U ) $.
    xcip2i.2 $e |- G = ( +g ` U ) $.
    xcip2i.3 $e |- S = ( .s ` U ) $.
    xcip2i.4 $e |- P = ( PolarC ` U ) $.
    xcip2i.5 $e |- U e. ParaC $.
    xcip2i.6 $e |- A e. X $.
    xcip2i.7 $e |- B e. X $.
    $( Equation 6.48 of [Ponnusamy] p. 362. (Contributed by NM, 26-Apr-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcip2i $p |- ( ( 2 S A ) P B ) = ( 2 x. ( A P B ) ) $=
    ( c2 co c1 cneg caddc cmul cc0 cxcnvecc wcel cc xcphnvi xcnvgcl mp3an
      xcdipcl addridi c0g cfv wceq eqid xcnvrinv mp2an oveq1i xcdip0l eqtri
      oveq2i df-2 w3a 1re recni 3pm3.2i xcnvdir xcnvsid oveq12i 3eqtr4ri xcip1i
      )
      OADPZBCPZAAFPZBCPZAQRADPFPZBCPZSPZOABCPTPVMUASPVMVPVKVMEUBUCZVLGUCZBGU
      CZVMUDUCELUEZVQAGUCZWAVRVTMMAAEFGHIUFUGNVLBCEGHKUHUGUIVOUAVMSVOEUJUKZB
      CPZUAVNWBBCVQWAVNWBULVTMADEFGWBHIJWBUMZUNUOUPVQVSWCUAULVTNBCEGWBHWDKUQ
      UOURUSVJVLBCVJQQSPZADPZVLOWEADUTUPWFQADPZWGFPZVLVQQUDUCZWIWAVAWFWHULVT
      WIWIWAQVBVCQVBVCMVDQQADEFGHIJVEUOWGAWGAFVQWAWGAULVTMADEGHJVFUOZWJVGURU
      RUPVHAABCDEFGHIJKLMMNVIUR $.
  $}

  ${
    xcipdirilem.1 $e |- X = ( Base ` U ) $.
    xcipdirilem.2 $e |- G = ( +g ` U ) $.
    xcipdirilem.3 $e |- S = ( .s ` U ) $.
    xcipdirilem.4 $e |- P = ( PolarC ` U ) $.
    xcipdirilem.5 $e |- U e. ParaC $.
    xcipdirilem.6 $e |- A e. X $.
    xcipdirilem.7 $e |- B e. X $.
    xcipdirilem.8 $e |- C e. X $.
    $( Lemma for ~ xcipdiri . (Contributed by NM, 26-Apr-2007.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipdirilem $p |- ( ( A G B ) P C ) = ( ( A P C ) + ( B P C ) ) $=
    ( co c2 c1 cdiv cmul cneg caddc 2thalfe1 oveq1i cxcnvecc wcel cc w3a wceq
      xcphnvi 2cn halfcn xcnvgcl mp3an 3pm3.2i xcnvsass mp2an xcnvsid 3eqtr3i
      xcnvscl xcip2i eqtr3i neg1cn xcip1i c0g cfv wa pm3.2i xcnvadd4 xcnv2 eqid
      xcnvrinv oveq12i xcnv0rid 3eqtri oveq2i eqtr4i xcnvdi 1re recni 2ne0
      divcan1i eqtri mulcomi neg1mulneg1e1 xcnv0lid 3eqtr2i )
      ABGQZCDQZRSRTQZWIEQZCDQUAQZWLWKASUBZBEQZGQZEQZGQZCDQZWLWNWQEQZGQZCDQZU
      CQACDQZBCDQZUCQRWLEQZCDQWJWMXEWICDRWKUAQZWIEQZSWIEQZXEWIXFSWIEUDUEFUFU
      GZRUHUGZWKUHUGZWIHUGZUIXGXEUJFMUKZXJXKXLULUMXIAHUGZBHUGZXLXMNOABFGHIJU
      NUOZUPRWKWIEFHIKUQURXIXLXHWIUJXMXPWIEFHIKUSURUTUEWLCDEFGHIJKLMXIXKXLWL
      HUGXMUMXPWKWIEFHIKVAUOZPVBVCWLWQCDEFGHIJKLMXQXIXKWPHUGZWQHUGXMUMXIXNWO
      HUGZXRXMNXIWNUHUGZXOXSXMVDOWNBEFHIKVAUOZAWOFGHIJUNUOZWKWPEFHIKVAUOPVEW
      SXCXBXDUCWRACDWKWIWPGQZEQZWKRUAQZAEQZWRAYDWKRAEQZEQZYFYCYGWKEYCAAGQZBW
      OGQZGQZYGFVFVGZGQZYGFUFUGZXNXOVHZXNXSVHYCYKUJFMUKZXNXONOVIZXNXSNYAVIAB
      AWOFGHIJVJUOYIYGYJYLGFUFUGZXNYIYGUJFMUKZNAEFGHIJKVKURXIXOYJYLUJXMOBEFG
      HYLIJKYLVLZVMURVNXIYGHUGZYMYGUJXMXIXJXNUUAXMULNRAEFHIKVAUOYGFGHYLIJYTV
      OURVPVQXIXKXJXNUIYFYHUJXMXKXJXNUMULNUPWKRAEFHIKUQURVRXIXKXLXRUIYDWRUJX
      MXKXLXRUMXPYBUPWKWIWPEFGHIJKVSURYFSAEQZAYESAESRSVTWAULWBWCZUEXIXNUUBAU
      JXMNAEFHIKUSURWDUTUEXABCDXAWKWIWNAEQZBGQZGQZEQZSBEQZBXAWLWKUUEEQZGQZUU
      GWTUUIWLGWNWKUAQZWPEQZWKWNUAQZWPEQZWTUUIUUKUUMWPEWNWKVDUMWEUEXIXTXKXRU
      IUULWTUJXMXTXKXRVDUMYBUPWNWKWPEFHIKUQURUUNWKWNWPEQZEQZUUIXIXKXTXRUIUUN
      UUPUJXMXKXTXRUMVDYBUPWKWNWPEFHIKUQURUUOUUEWKEUUOUUDWNWOEQZGQZUUEXIXTXN
      XSUIUUOUURUJXMXTXNXSVDNYAUPWNAWOEFGHIJKVSURUUQBUUDGWNWNUAQZBEQZUUHUUQB
      UUSSBEWFUEXIXTXTXOUIUUTUUQUJXMXTXTXOVDVDOUPWNWNBEFHIKUQURXIXOUUHBUJXMO
      BEFHIKUSURZUTVQWDVQWDUTVQXIXKXLUUEHUGZUIUUGUUJUJXMXKXLUVBUMXPXIUUDHUGZ
      XOUVBXMXIXTXNUVCXMVDNWNAEFHIKVAUOZOUUDBFGHIJUNUOUPWKWIUUEEFGHIJKVSURVR
      UUGWKRBEQZEQZYEBEQZUUHUUFUVEWKEUUFAUUDGQZBBGQZGQZUVIUVEYNYOUVCXOVHUUFU
      VJUJYPYQUVCXOUVDOVIABUUDBFGHIJVJUOUVJYLUVIGQZUVIUVHYLUVIGXIXNUVHYLUJXM
      NAEFGHYLIJKYTVMURUEXIUVIHUGZUVKUVIUJXMXIXOXOUVLXMOOBBFGHIJUNUOUVIFGHYL
      IJYTWGURWDYRXOUVIUVEUJYSOBEFGHIJKVKURVPVQXIXKXJXOUIUVGUVFUJXMXKXJXOUMU
      LOUPWKRBEFHIKUQURYESBEUUCUEWHUVAVPUEVNWH $.
  $}

  ${
    xcipdiri.1 $e |- X = ( Base ` U ) $.
    xcipdiri.2 $e |- G = ( +g ` U ) $.
    xcipdiri.3 $e |- S = ( .s ` U ) $.
    xcipdiri.4 $e |- P = ( PolarC ` U ) $.
    xcipdiri.5 $e |- U e. ParaC $.
    $( Distributive law for inner product. Equation I3 of [Ponnusamy] p. 362.
      (Contributed by NM, 27-Apr-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipdiri $p |- ( ( A e. X /\ B e. X /\ C e. X ) -> ( ( A G B ) P C ) = ( (
      A P C ) + ( B P C ) ) ) $=
    ( wcel co caddc wceq c0g cfv cif oveq1 oveq1d eqeq12d oveq2 oveq2d oveq12d
      eqid xcelimph xcipdirilem dedth3h )
      AHNZBHNZCHNZABGOZCDOZACDOZBCDOZPOZQUKAFRSZTZBGOZCDOZUTCDOZUQPOZQUTULBUSTZ
      GOZCDOZVCVECDOZPOZQVFUMCUSTZDOZUTVJDOZVEVJDOZPOZQABCUSUSUSAUTQZUOVBURVDVO
      UNVACDAUTBGUAUBVOUPVCUQPAUTCDUAUBUCBVEQZVBVGVDVIVPVAVFCDBVEUTGUDUBVPUQVHV
      CPBVECDUAUEUCCVJQZVGVKVIVNCVJVFDUDVQVCVLVHVMPCVJUTDUDCVJVEDUDUFUCUTVEVJDE
      FGHIJKLMAFHUSIUSUGZMUHBFHUSIVRMUHCFHUSIVRMUHUIUJ $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Homogeneity of the polarized form
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d A j $.
    $d A k $.
    $d B j $.
    $d B k $.
    $d N j $.
    $d P j $.
    $d P k $.
    $d S j $.
    $d S k $.
    $d X j $.
    $d X k $.
    $d j k $.
    xcipasslem1.1 $e |- X = ( Base ` U ) $.
    xcipasslem1.2 $e |- G = ( +g ` U ) $.
    xcipasslem1.3 $e |- S = ( .s ` U ) $.
    xcipasslem1.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem1.5 $e |- U e. ParaC $.
    xcipasslem1.6 $e |- B e. X $.
    $( Lemma for ~ xcipassi . Show the homogeneity of the inner product for
      nonnegative integers. (Contributed by NM, 27-Apr-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipasslem1 $p |- ( ( N e. NN0 /\ A e. X ) -> ( ( N S A ) P B ) = ( N x. (
      A P B ) ) ) $=
    ( cn0 wcel co cmul wceq vj cv wi cc0 vk c1 caddc oveq1 oveq1d eqeq12d
      imbi2d c0g cfv cxcnvecc xcphnvi eqid xcdip0l mp2an xcnv0 mpan cc xcdipcl
      mp3an13 mul02d 3eqtr4a wa nn0cn 1re recni w3a xcnvdir mp3an2 sylan
      xcnvsid adantl oveq2d eqtrd mullidd xcnvscl mp3an1 xcipdiri mp3an3
      sylancom eqtr4d sylan9eq adddir syl2an adantr exp31 a2d nn0ind imp )
      GOPAHPZGADQZBCQZGABCQZRQZSZWLTUAZADQZBCQZWRWORQZSZUBWLUCADQZBCQZUCWORQ
      ZSZUBWLUDUAZADQZBCQZXGWORQZSZUBWLXGUEUFQZADQZBCQZXLWORQZSZUBWLWQUBTGUD
      WRUCSZXBXFWLXQWTXDXAXEXQWSXCBCWRUCADUGUHWRUCWORUGUIUJWRXGSZXBXKWLXRWTX
      IXAXJXRWSXHBCWRXGADUGUHWRXGWORUGUIUJWRXLSZXBXPWLXSWTXNXAXOXSWSXMBCWRXL
      ADUGUHWRXLWORUGUIUJWRGSZXBWQWLXTWTWNXAWPXTWSWMBCWRGADUGUHWRGWORUGUIUJW
      LEUKULZBCQZUCXDXEEUMPZBHPZYBUCSEMUNZNBCEHYAIYAUOZLUPUQWLXCYABCYCWLXCYA
      SYEADEHYAIKYFURUSUHWLWOYCWLYDWOUTPZYENABCEHILVAVBZVCVDXGOPZWLXKXPYIWLX
      KXPYIWLVEZXKVEXNXJUEWORQZUFQZXOYJXKXNXIYKUFQZYLYJXNXHAFQZBCQZYMYJXMYNB
      CYJXMXHUEADQZFQZYNYIXGUTPZWLXMYQSZXGVFZYRUEUTPZWLYSUEVGVHYCYRUUAWLVIYS
      YEXGUEADEFHIJKVJUSVKVLYJYPAXHFWLYPASZYIYCWLUUBYEADEHIKVMUSVNVOVPUHYJYM
      XIWOUFQZYOYJYKWOXIUFWLYKWOSYIWLWOYHVQVNVOYIWLXHHPZYOUUCSZYIYRWLUUDYTYC
      YRWLUUDYEXGADEHIKVRVSVLUUDWLYDUUENXHABCDEFHIJKLMVTWAWBWCWCXIXJYKUFUGWD
      YJXOYLSZXKYIYRYGUUFWLYTYHYRUUAYGUUFUEVGVHXGUEWOWEVKWFWGWCWHWIWJWK $.
  $}

  ${
    xcipasslem2.1 $e |- X = ( Base ` U ) $.
    xcipasslem2.2 $e |- G = ( +g ` U ) $.
    xcipasslem2.3 $e |- S = ( .s ` U ) $.
    xcipasslem2.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem2.5 $e |- U e. ParaC $.
    xcipasslem2.6 $e |- B e. X $.
    $( Lemma for ~ xcipassi . Show the homogeneity of the inner product for
      nonpositive integers. (Contributed by NM, 27-Apr-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipasslem2 $p |- ( ( N e. NN0 /\ A e. X ) -> ( ( -u N S A ) P B ) = ( -u N
      x. ( A P B ) ) ) $=
    ( cn0 wcel wa cneg co cmul cc nn0cn negcld cxcnvecc xcphnvi xcdipcl mp3an13
      mulcl syl2an xcnvscl mp3an1 sylan syl cmin c1 caddc cc0 wceq 1re recni
      mulneg2 mpan2 mulrid negeqd eqtr2d adantr oveq1d neg1cn w3a xcnvsass mpan
      mp3an2 eqtrd mp3an12 xcipasslem1 sylan2 oveq2d negsubd mulneg1 adantl
      adddid xcipdiri mp3an3 mpdan c0g cfv eqid xcnvrinv xcdip0l mp2an eqtrdi
      eqtr3d mul01d sylan9eqr 3eqtr2d subeq0d eqcomd )
      GOPZAHPZQZGRZABCSZTSZXAADSZBCSZWTXCXEWRXAUAPZXBUAPZXCUAPWSWRGGUBZUCZEU
      DPZWSBHPZXGEMUEZNABCEHILUFUGZXAXBUHUIZWTXDHPZXEUAPZWRXFWSXOXIXJXFWSXOX
      LXAADEHIKUJUKULXJXOXKXPXLNXDBCEHILUFUGUMWTXCXEUNSXCGUORZADSZBCSZTSZUNS
      XCXTRZUPSZUQWTXEXTXCUNWTXEGXRDSZBCSZXTWTXDYCBCWRGUAPZWSXDYCURXHYEWSQZX
      DGXQTSZADSZYCYFXAYGADYEXAYGURWSYEYGGUOTSZRZXAYEUOUAPYGYJURUOUSUTGUOVAV
      BYEYIGGVCVDVEVFVGYEXQUAPZWSYHYCURZVHXJYEYKWSVIYLXLGXQADEHIKVJVKVLVMULV
      GWSWRXRHPZYDXTURXJYKWSYMXLVHXQADEHIKUJVNZXRBCDEFGHIJKLMNVOVPVMVQWTXCXT
      XNWRYEXSUAPZXTUAPWSXHWSYMYOYNXJYMXKYOXLNXRBCEHILUFUGUMZGXSUHUIVRWTXCXA
      XSTSZUPSZYBUQWTYQYAXCUPWRYEYOYQYAURWSXHYPGXSVSUIVQWTXAXBXSUPSZTSZYRUQW
      TXAXBXSWRXFWSXIVFWSXGWRXMVTWSYOWRYPVTWAWSWRYTXAUQTSUQWSYSUQXATWSAXRFSZ
      BCSZYSUQWSYMUUBYSURZYNWSYMXKUUCNAXRBCDEFHIJKLMWBWCWDWSUUBEWEWFZBCSZUQW
      SUUAUUDBCXJWSUUAUUDURXLADEFHUUDIJKUUDWGZWHVKVGXJXKUUEUQURXLNBCEHUUDIUU
      FLWIWJWKWLVQWRXAXIWMWNWLWLWOWPWQ $.
  $}

  ${
    xcipasslem3.1 $e |- X = ( Base ` U ) $.
    xcipasslem3.2 $e |- G = ( +g ` U ) $.
    xcipasslem3.3 $e |- S = ( .s ` U ) $.
    xcipasslem3.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem3.5 $e |- U e. ParaC $.
    xcipasslem3.6 $e |- B e. X $.
    $( Lemma for ~ xcipassi . Show the homogeneity of the inner product for all
      integers. (Contributed by NM, 27-Apr-2007.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipasslem3 $p |- ( ( N e. ZZ /\ A e. X ) -> ( ( N S A ) P B ) = ( N x. ( A
      P B ) ) ) $=
    ( cz wcel cn0 cr cneg cn wa wo co cmul wceq elznn0nn xcipasslem1 nnnn0
      xcipasslem2 sylan adantll recn negnegd oveq1d ad2antrr 3eqtr3d jaoian
      sylanb )
      GOPGQPZGRPZGSZTPZUAZUBAHPZGADUCZBCUCZGABCUCZUDUCZUEZGUFUSVDVIVCABCDEFGHIJ
      KLMNUGVCVDUAVASZADUCZBCUCZVJVGUDUCZVFVHVBVDVLVMUEZUTVBVAQPVDVNVAUHABCDEFV
      AHIJKLMNUIUJUKUTVLVFUEVBVDUTVKVEBCUTVJGADUTGGULUMZUNUNUOUTVMVHUEVBVDUTVJG
      VGUDVOUNUOUPUQUR $.
  $}

  ${
    xcipasslem4.1 $e |- X = ( Base ` U ) $.
    xcipasslem4.2 $e |- G = ( +g ` U ) $.
    xcipasslem4.3 $e |- S = ( .s ` U ) $.
    xcipasslem4.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem4.5 $e |- U e. ParaC $.
    xcipasslem4.6 $e |- B e. X $.
    $( Lemma for ~ xcipassi . Show the homogeneity of the inner product for
      positive integer reciprocals. (Contributed by NM, 27-Apr-2007.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcipasslem4 $p |- ( ( N e. NN /\ A e. X ) -> ( ( ( 1 / N ) S A ) P B ) = (
      ( 1 / N ) x. ( A P B ) ) ) $=
    ( cn wcel wa c1 cdiv co cmul cc nnrecre recnd cxcnvecc xcphnvi xcnvscl
      mp3an1 sylan xcdipcl mp3an13 syl mulcl syl2an nncn adantr cc0 wne nnne0
      recidd oveq1d mullidd sylan9eq wceq xcnvsid mpan simpr w3a xcnvsass
      syl3anc eqtr3d cn0 nnnn0 xcipasslem1 syl2anc 3eqtrd adantl mulassd
      mulcanad )
      GOPZAHPZQZRGSTZADTZBCTZWCABCTZUATZGWBWDHPZWEUBPZVTWCUBPZWAWHVTWCGUCUDZEUE
      PZWJWAWHEMUFZWCADEHIKUGUHUIZWLWHBHPZWIWMNWDBCEHILUJUKULVTWJWFUBPZWGUBPWAW
      KWLWAWOWPWMNABCEHILUJUKZWCWFUMUNVTGUBPZWAGUOZUPZVTGUQURWAGUSZUPWBGWCUATZW
      FUATZGWEUATZGWGUATWBXCWFGWDDTZBCTZXDVTWAXCRWFUATWFVTXBRWFUAVTGWSXAUTZVAWA
      WFWQVBVCWBAXEBCWBXBADTZAXEVTWAXHRADTZAVTXBRADXGVAWLWAXIAVDWMADEHIKVEVFVCW
      BWRWJWAXHXEVDZWTVTWJWAWKUPZVTWAVGWLWRWJWAVHXJWMGWCADEHIKVIVFVJVKVAWBGVLPZ
      WHXFXDVDVTXLWAGVMUPWNWDBCDEFGHIJKLMNVNVOVPWBGWCWFWTXKWAWPVTWQVQVRVKVS $.
  $}

  ${
    $d A j $.
    $d A k $.
    $d B j $.
    $d B k $.
    $d C j $.
    $d C k $.
    $d P j $.
    $d P k $.
    $d S j $.
    $d S k $.
    $d X j $.
    $d X k $.
    $d j k $.
    xcipasslem5.1 $e |- X = ( Base ` U ) $.
    xcipasslem5.2 $e |- G = ( +g ` U ) $.
    xcipasslem5.3 $e |- S = ( .s ` U ) $.
    xcipasslem5.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem5.5 $e |- U e. ParaC $.
    xcipasslem5.6 $e |- B e. X $.
    $( Lemma for ~ xcipassi . Show the homogeneity of the inner product for
      rational numbers. (Contributed by NM, 27-Apr-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipasslem5 $p |- ( ( C e. QQ /\ A e. X ) -> ( ( C S A ) P B ) = ( C x. ( A
      P B ) ) ) $=
    ( cq wcel co cmul wceq vj cv vk cdiv cn wrex cz wi elq wa w3a c1 cc zcn
      nnrecre recnd cxcnvecc xcphnvi xcdipcl mp3an13 mulass syl3an adantr nncn
      adantl cc0 wne nnne0 divrecd 3adant3 oveq1d id xcnvsass mpan eqtrd
      xcnvscl mp3an1 sylan xcipasslem3 sylan2 3impb xcipasslem4 3adant1 oveq2d
      3eqtrd 3eqtr4rd oveq1 eqeq12d syl5ibrcom 3expia com23 rexlimivv sylbi imp
      )
      COPZAHPZCAEQZBDQZCABDQZRQZSZWNCTUAZUBUAZUCQZSZUBUDUETUFUEWOWTUGZTCUBUHXDX
      ETUFUDUBXAUFPZXBUDPZUIZWOXDWTXFXGWOXDWTUGXFXGWOUJZWTXDXCAEQZBDQZXCWRRQZSX
      IXAUKXBUCQZRQZWRRQZXAXMWRRQZRQZXLXKXFXAULPZXGXMULPZWOWRULPZXOXQSXAUMZXGXM
      XBUNUOZFUPPZWOBHPXTFMUQZNABDFHILURUSXAXMWRUTVAXIXCXNWRRXFXGXCXNSWOXHXAXBX
      FXRXGYAVBXGXBULPXFXBVCVDXGXBVEVFXFXBVGVDVHVIZVJXIXKXAXMAEQZEQZBDQZXAYFBDQ
      ZRQZXQXIXJYGBDXIXJXNAEQZYGXIXCXNAEYEVJXFXRXGXSWOWOYKYGSZYAYBWOVKYCXRXSWOU
      JYLYDXAXMAEFHIKVLVMVAVNVJXFXGWOYHYJSZXGWOUIXFYFHPZYMXGXSWOYNYBYCXSWOYNYDX
      MAEFHIKVOVPVQYFBDEFGXAHIJKLMNVRVSVTXIYIXPXARXGWOYIXPSXFABDEFGXBHIJKLMNWAW
      BWCWDWEXDWQXKWSXLXDWPXJBDCXCAEWFVJCXCWRRWFWGWHWIWJWKWLWM $.
  $}

  ${
    xcipsf.1 $e |- X = ( Base ` U ) $.
    xcipsf.2 $e |- S = ( .s ` U ) $.
    xcipsf.3 $e |- U e. NVecC $.
    xcipsf.4 $e |- A e. X $.
    xcipsf.5 $e |- F = ( w e. RR |-> ( ( ( w S A ) P B ) - ( w x. ( A P B ) ) )
      ) $.
    $( The defect of real homogeneity is unchanged by restricting scalar
      multiplication to its domain. Prepared with AI assistance from OpenAI
      Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcipsf $p |- F = ( w e. RR |-> ( ( ( w ( .sf ` U ) A ) P B ) - ( w x. ( A P
      B ) ) ) ) $=
    cF vw cr vw cv cA.wceq cS co cB.wceq cP co vw cv cA.wceq cB.wceq cP co cmul
      co cmin co cmpt vw cr vw cv cA.wceq cU cscaf cfv co cB.wceq cP co vw cv
      cA.wceq cB.wceq cP co cmul co cmin co cmpt xcipsf.5 vw cr vw cv cA.wceq
      cU cscaf cfv co cB.wceq cP co vw cv cA.wceq cB.wceq cP co cmul co cmin co
      vw cv cA.wceq cS co cB.wceq cP co vw cv cA.wceq cB.wceq cP co cmul co
      cmin co vw cv cr wcel vw cv cA.wceq cU cscaf cfv co cB.wceq cP co vw cv
      cA.wceq cS co cB.wceq cP co vw cv cA.wceq cB.wceq cP co cmul co cmin vw
      cv cr wcel vw cv cA.wceq cU cscaf cfv co vw cv cA.wceq cS co cB.wceq cP
      vw cv cr wcel vw cv cc wcel vw cv cA.wceq cU cscaf cfv co vw cv cA.wceq
      cS co wceq vw cv recn cU cxcnvecc wcel vw cv cc wcel cA.wceq cX wcel vw
      cv cA.wceq cU cscaf cfv co vw cv cA.wceq cS co wceq xcipsf.3 xcipsf.4 vw
      cv cA.wceq cS cU cscaf cfv cU cX xcipsf.1 cU cscaf cfv eqid xcipsf.2
      xcscaval mp3an13 syl oveq1d oveq1d mpteq2ia eqtr4i $.
  $}

  ${
    $d A w $.
    $d B w $.
    $d K w $.
    $d P w $.
    $d U w $.
    $d X w $.
    xcipasslem7.1 $e |- X = ( Base ` U ) $.
    xcipasslem7.3 $e |- S = ( .s ` U ) $.
    xcipasslem7.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem7.5 $e |- U e. ParaC $.
    xcipasslem7.6 $e |- A e. X $.
    xcipasslem7.7 $e |- B e. X $.
    xcipasslem7.8 $e |- F = ( w e. RR |-> ( ( ( w S A ) P B ) - ( w x. ( A P B
      ) ) ) ) $.
    xcipasslem7.9 $e |- J = ( topGen ` ran (,) ) $.
    xcipasslem7.10 $e |- K = ( TopOpen ` CCfld ) $.
    $( Lemma for ~ xcipassi . Show that ` ( ( w S A ) P B ) - ( w x. ( A P B )
      ) ` is continuous on ` RR ` . (Contributed by NM, 23-Aug-2007.) (Revised
      by Mario Carneiro, 6-May-2014.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipasslem7 $p |- F e. ( J Cn K ) $=
    ( cr cv cscaf cfv co cmul cmin cmpt ccn xcphnvi xcipsf wcel wtru cc cioo
      crn ctg crest tgioo2 eqtri ctopon cnfldtopon a1i wss axresscn cxcndist
      cmopn cnmptid cxmet cxcnvecc eqid xcimsxmet ax-mp mopntopon mp1i cnmptc
      ctx xcsmcn cnmpt12f xcdipcn xcdipcl mp3an mulcn subcn cnmpt1res mptru
      eqeltri )
      GCTCUAZAFUBUCUDZBDUDZWGABDUDZUEUDZUFUDZUGZHIUHUDZABCDEFGJKLFNUIOQUJWMW
      NUKULCWLIHIUMTHUNUOUPUCITUQUDRISURUSIUMUTUCUKULISVAVBZTUMVCULVDVBULCWI
      WKUFIIIIUMWOULCWHBDIFVEUCZVFUCZWQIUMWOULCWGAFUBUCIIWQWQUMWOULCIUMWOVGZ
      ULCAIWQUMJWOWPJVHUCUKZWQJUTUCUKULFVIUKZWSFNUIZWPFJKWPVJZVKVLWPWQJWQVJZ
      VMVNZAJUKZULOVBVOWTFUBUCIWQVPUDWQUHUDUKULXAWPFUBUCFWQIXBXCFUBUCVJSVQVN
      VRULCBIWQUMJWOXDBJUKZULPVBVOWTDWQWQVPUDIUHUDUKULXAWPDFWQIMXBXCSVSVNVRU
      LCWGWJUEIIIIUMWOWRULCWJIIUMUMWOWOWJUMUKZULWTXEXFXGXAOPABDFJKMVTWAVBVOU
      EIIVPUDIUHUDZUKULISWBVBVRUFXHUKULISWCVBVRWDWEWF $.
  $}

  ${
    $d A w $.
    $d B w $.
    $d F x $.
    $d P w $.
    $d S w $.
    $d U w $.
    $d X w $.
    $d w x $.
    xcipasslem8.1 $e |- X = ( Base ` U ) $.
    xcipasslem8.2 $e |- G = ( +g ` U ) $.
    xcipasslem8.3 $e |- S = ( .s ` U ) $.
    xcipasslem8.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem8.5 $e |- U e. ParaC $.
    xcipasslem8.6 $e |- A e. X $.
    xcipasslem8.7 $e |- B e. X $.
    xcipasslem8.8 $e |- F = ( w e. RR |-> ( ( ( w S A ) P B ) - ( w x. ( A P B
      ) ) ) ) $.
    $( Lemma for ~ xcipassi . By ~ xcipasslem5 , ` F ` is 0 for all ` QQ ` ;
      since it is continuous and ` QQ ` is dense in ` RR ` by ~ qdensere2 , we
      conclude ` F ` is 0 for all ` RR ` . (Contributed by NM, 24-Aug-2007.)
      (Revised by Mario Carneiro, 6-May-2014.) Prepared with AI assistance from
      OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipasslem8 $p |- F : RR --> { 0 } $=
    ( cc0 cc wcel cq ccnv csn cima wss cioo crn ctg cfv ccl cr wceq wf 0cn
      vx.wal cv wral co cmul cmin qre oveq1 oveq1d oveq12d ovex fvmpt syl wa
      qcn cxcnvecc xcphnvi xcnvscl mp3an1 sylan xcdipcl mp3an13 xcipasslem5
      subeq0bd mpan2 eqtrd rgen wfun cdm wb funmpt2 qssre dmmpti sseqtrri
      funconstss mp2an mpbi qdensere ccnfld ctopn ct1 ccn w3a cha eqid
      cnfldhaus haust1 ax-mp xcipasslem7 uniretop cnfldtopon toponunii dnsconst
      mpanl12 mp3an )
      RSTZUAGUBRUCZUDUEZUAUFUGUHUIZUJUIUIUKULZUKXKGUMZUNUOUPZGUIZRULZUOUAUQZ
      XLXRUOUAXPUATZXQXPAEURZBDURZXPABDURZUSURZUTURZRXTXPUKTXQYEULXPVACXPCUP
      ZAEURZBDURZYFYCUSURZUTURZYEUKGYFXPULZYHYBYIYDUTYKYGYABDYFXPAEVBVCYFXPY
      CUSVBVDQYBYDUTVEVFVGXTAITZYERULOXTYLVHZYBYDYMYAITZYBSTZXTXPSTZYLYNXPVI
      FVJTZYPYLYNFNVKZXPAEFIJLVLVMVNYQYNBITYOYRPYABDFIJMVOVPVGABXPDEFHIJKLMN
      PVQVRVSVTWAGWBUAGWCZUEXSXLWDCUKYJGQWEUAUKYSWFCUKYJGYHYIUTVEQWGWHUOUARG
      WIWJWKWLWMWNUIZWOTZGXMYTWPURTXJXLXNWQXOYTWRTUUAYTYTWSZWTYTXAXBABCDEFGX
      MYTIJLMNOPQXMWSUUBXCUARGXMYTUKSXDSYTYTUUBXEXFXGXHXI $.
  $}

  ${
    $d A w $.
    $d B w $.
    $d C w $.
    $d P w $.
    $d S w $.
    $d U w $.
    $d X w $.
    xcipasslem9.1 $e |- X = ( Base ` U ) $.
    xcipasslem9.2 $e |- G = ( +g ` U ) $.
    xcipasslem9.3 $e |- S = ( .s ` U ) $.
    xcipasslem9.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem9.5 $e |- U e. ParaC $.
    xcipasslem9.6 $e |- A e. X $.
    xcipasslem9.7 $e |- B e. X $.
    $( Lemma for ~ xcipassi . Conclude from ~ xcipasslem8 the homogeneity of
      the inner product for real numbers. (Contributed by NM, 24-Aug-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcipasslem9 $p |- ( C e. RR -> ( ( C S A ) P B ) = ( C x. ( A P B ) ) ) $=
    ( cr wcel co cmul cmin cc0 wceq vw cv cmpt cfv oveq1 oveq1d oveq12d eqid
      ovex fvmpt csn wf xcipasslem8 fvconst mpan eqtr3d cc wb recn cxcnvecc
      xcphnvi xcnvscl mp3an13 xcdipcl syl mp3an mulcl mpan2 subeq0ad mpbid )
      CPQZCAERZBDRZCABDRZSRZTRZUAUBZVOVQUBZVMCUCPUCUDZAERZBDRZWAVPSRZTRZUEZUFZV
      RUAUCCWEVRPWFWACUBZWCVOWDVQTWHWBVNBDWACAEUGUHWACVPSUGUIWFUJZVOVQTUKULPUAU
      MWFUNVMWGUAUBABUCDEFWFGHIJKLMNOWIUOPUACWFUPUQURVMCUSQZVSVTUTCVAWJVOVQWJVN
      HQZVOUSQZFVBQZWJAHQZWKFMVCZNCAEFHIKVDVEWMWKBHQZWLWOOVNBDFHILVFVEVGWJVPUSQ
      ZVQUSQWMWNWPWQWONOABDFHILVFVHCVPVIVJVKVGVL $.
  $}

  ${
    xcipasslem10.1 $e |- X = ( Base ` U ) $.
    xcipasslem10.2 $e |- G = ( +g ` U ) $.
    xcipasslem10.3 $e |- S = ( .s ` U ) $.
    xcipasslem10.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem10.5 $e |- U e. ParaC $.
    xcipasslem10.6 $e |- A e. X $.
    xcipasslem10.7 $e |- B e. X $.
    xcipasslem10.8 $e |- N = ( norm ` U ) $.
    $( Lemma for ~ xcipassi . Show the homogeneity of the inner product for the
      imaginary number ` _i ` . (Contributed by NM, 24-Aug-2007.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipasslem10 $p |- ( ( _i S A ) P B ) = ( _i x. ( A P B ) ) $=
    ( ci co ccj cfv cneg cmul c4 wceq c2 cexp c1 cmin caddc cxcnvecc wcel
      xcphnvi cc axicn xcnvscl mp3an xc4ipval2 4cn negicn xcdipcl mul12i
      xcnvgcl xcnvcli recni sqcli neg1cn subcli mulcli addcomi adddii w3a
      3pm3.2i xcnvsass mp2an ixi oveq1i eqtr3i oveq2i fveq2i mulneg1i negeqi
      negneg1e1 3eqtri xcnvsid 3eqtr3i oveq12i mulm1i negsubdi2i eqtr2i mulassi
      eqtr4i mulcomli mullidi eqtri 4ne0 mulcani mpbi xcdipcj cjmuli cr neg1rr
      cjrebi cji 1re mul2negi )
      BQADRZCRZSTZQUAZBACRZUBRZSTZXFBCRZQABCRZUBRZXGXKSUCXGUBRZUCXKUBRZUDXGX
      KUDXPBXFFRZGTZUEUFRZBUGUAZXFDRZFRZGTZUEUFRZUHRZQBQXFDRZFRZGTZUEUFRZBXI
      XFDRZFRZGTZUEUFRZUHRZUBRZUIRZXQEUJUKZBHUKZXFHUKZXPYQUDEMULZOYRQUMUKZAH
      UKZYTUUAUNNQADEHIKUOUPZBXFCDEFGHIJKPLUQUPXQXIUCXJUBRZUBRZYQUCXIXJURUSY
      RYSUUCXJUMUKUUAONBACEHILUTUPZVAYQXIBAFRZGTZUEUFRZBYAADRZFRZGTZUEUFRZUH
      RZQXTBXIADRZFRZGTZUEUFRZUHRZUBRZUIRZUBRZUUFYQYPYFUIRZUVCYFYPXTYEXSXSXR
      EGHIPUUAYRYSYTXRHUKUUAOUUDBXFEFHIJVBUPVCVDVEZYDYDYCEGHIPUUAYRYSYBHUKZY
      CHUKUUAOYRYAUMUKZYTUVFUUAVFUUDYAXFDEHIKUOUPBYBEFHIJVBUPVCVDVEVGQYOUNYJ
      YNYIYIYHEGHIPUUAYRYSYGHUKZYHHUKUUAOYRUUBYTUVHUUAUNUUDQXFDEHIKUOUPBYGEF
      HIJVBUPVCVDVEYMYMYLEGHIPUUAYRYSYKHUKZYLHUKUUAOYRXIUMUKZYTUVIUUAUSUUDXI
      XFDEHIKUOUPBYKEFHIJVBUPVCVDVEVGVHVIUVCXIUUOUBRZXIUVAUBRZUIRUVDXIUUOUVA
      USUUJUUNUUIUUIUUHEGHIPUUAYRYSUUCUUHHUKUUAONBAEFHIJVBUPVCVDVEZUUMUUMUUL
      EGHIPUUAYRYSUUKHUKZUULHUKUUAOYRUVGUUCUVNUUAVFNYAADEHIKUOUPBUUKEFHIJVBU
      PVCVDVEZVGZQUUTUNXTUUSUVEUURUURUUQEGHIPUUAYRYSUUPHUKZUUQHUKUUAOYRUVJUU
      CUVQUUAUSNXIADEHIKUOUPBUUPEFHIJVBUPVCVDVEVGZVHVJYPUVKYFUVLUIYPQUUNUUJU
      HRZUBRZQYAUBRZUUOUBRZUVKYOUVSQUBYJUUNYNUUJUHYIUUMUEUFYHUULGYGUUKBFQQUB
      RZADRZYGUUKYRUUBUUBUUCVKUWDYGUDUUAUUBUUBUUCUNUNNVLQQADEHIKVMVNUWCYAADV
      OVPVQVRVSVPYMUUIUEUFYLUUHGYKABFXIQUBRZADRZUGADRZYKAUWEUGADUWEUWCUAYAUA
      UGQQUNUNVTUWCYAVOWAWBWCZVPYRUVJUUBUUCVKUWFYKUDUUAUVJUUBUUCUSUNNVLXIQAD
      EHIKVMVNYRUUCUWGAUDUUANADEHIKWDVNWEVRVSVPWFVRUVTQYAUUOUBRZUBRUWBUVSUWI
      QUBUWIUUOUAUVSUUOUVPWGUUJUUNUVMUVOWHWIVRQYAUUOUNVFUVPWJWKUWAXIUUOUBYAQ
      XIVFUNQUNWGZWLVPWCYFUWEUUTUBRZUVLYFUGUUTUBRZUWKYFUUTUWLYEUUSXTUHYDUURU
      EUFYCUUQGYBUUPBFYAQUBRZADRZYBUUPYRUVGUUBUUCVKUWNYBUDUUAUVGUUBUUCVFUNNV
      LYAQADEHIKVMVNUWMXIADUWJVPVQVRVSVPVRUUTUVRWMWKUWEUGUUTUBUWHVPWKXIQUUTU
      SUNUVRWJWNWFWKWKUUEUVBXIUBYRYSUUCUUEUVBUDUUAONBACDEFGHIJKPLUQUPVRWKWKW
      KXGXKUCYRYSYTXGUMUKUUAOUUDBXFCEHILUTUPXIXJUSUUGVHURWOWPWQVSYRYSYTXHXMU
      DUUAOUUDBXFCEHILWRUPXLXISTZXJSTZUBRXOXIXJUSUUGWSUWOQUWPXNUBUWMSTYASTZQ
      STZUBRZUWOQYAQVFUNWSUWMXISUWJVSUWSYAXIUBRUGQUBRQUWQYAUWRXIUBYAWTUKUWQY
      AUDXAYAVFXBWQXCWFUGQUGXDVDUNXEQUNWMWCWEYRYSUUCUWPXNUDUUAONBACEHILWRUPW
      FWNWE $.
  $}

  ${
    $d A x $.
    $d A y $.
    $d B x $.
    $d B y $.
    $d C x $.
    $d C y $.
    $d P x $.
    $d P y $.
    $d S x $.
    $d S y $.
    $d x y $.
    xcipasslem11.1 $e |- X = ( Base ` U ) $.
    xcipasslem11.2 $e |- G = ( +g ` U ) $.
    xcipasslem11.3 $e |- S = ( .s ` U ) $.
    xcipasslem11.4 $e |- P = ( PolarC ` U ) $.
    xcipasslem11.5 $e |- U e. ParaC $.
    xcipasslem11.6 $e |- A e. X $.
    xcipasslem11.7 $e |- B e. X $.
    $( Lemma for ~ xcipassi . Show the homogeneity of the inner product for all
      complex numbers. (Contributed by NM, 25-Aug-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipasslem11 $p |- ( C e. CC -> ( ( C S A ) P B ) = ( C x. ( A P B ) ) ) $=
    ( cc wcel vx.wal cv ci vy.tru cmul co caddc wceq cr wrex cnre wa axicn recn
      mulcom sylancr adantl oveq2d eqeq2d cxcnvecc xcphnvi xcnvscl mp3an13 syl
      mulcl sylancl xcipdiri mp3an3 syl2an xcipasslem9 mp3an w3a xcnvsass mpan
      mp3an23 oveq1d xcdipcl mulass cnm cfv eqid xcipasslem10 oveq2i eqtr4di
      3eqtr4d oveqan12d eqtrd xcnvdir adddir oveq1 eqeq12d syl5ibrcom sylbid
      rexlimivv )
      CPQCRSZTUASZUBUCZUDUCZUEZUAUFUGRUFUGCAEUCZBDUCZCABDUCZUBUCZUEZRCUAUHWPXAR
      UFUFUAWLUFQZWMUFQZUIZWPCWLWMTUBUCZUDUCZUEZXAXDWOXFCXDWNXEWLUDXCWNXEUEZXBX
      CTPQZWMPQZXHUJWMUKZTWMULUMUNUOUPXDXAXGXFAEUCZBDUCZXFWSUBUCZUEXDWLAEUCZXEA
      EUCZGUCZBDUCZWLWSUBUCZXEWSUBUCZUDUCZXMXNXDXRXOBDUCZXPBDUCZUDUCZYAXBXOHQZX
      PHQZXRYDUEZXCXBWLPQZYEWLUKZFUQQZYHAHQZYEFMURZNWLAEFHIKUSUTVAXCXEPQZYFXCXJ
      XIYMXKUJWMTVBVCZYJYMYKYFYLNXEAEFHIKUSUTVAYEYFBHQZYGOXOXPBDEFGHIJKLMVDVEVF
      XBXCYBXSYCXTUDABWLDEFGHIJKLMNOVGXCWMTAEUCZEUCZBDUCWMYPBDUCZUBUCZYCXTYPBWM
      DEFGHIJKLMYJXIYKYPHQYLUJNTAEFHIKUSVHOVGXCXPYQBDXCXJXPYQUEZXKXJXIYKYTUJNYJ
      XJXIYKVIYTYLWMTAEFHIKVJVKVLVAVMXCXTWMTWSUBUCZUBUCZYSXCXJXTUUBUEZXKXJXIWSP
      QZUUCUJYJYKYOUUDYLNOABDFHILVNVHZWMTWSVOVLVAYRUUAWMUBABDEFGFVPVQZHIJKLMNOU
      UFVRVSVTWAWBWCWDXDXLXQBDXBYHYMXLXQUEZXCYIYNYHYMYKUUGNYJYHYMYKVIUUGYLWLXEA
      EFGHIJKWEVKVEVFVMXBYHYMXNYAUEZXCYIYNYHYMUUDUUHUUEWLXEWSWFVEVFWBXGWRXMWTXN
      XGWQXLBDCXFAEWGVMCXFWSUBWGWHWIWJWKVA $.
  $}

  ${
    xcipassi.1 $e |- X = ( Base ` U ) $.
    xcipassi.2 $e |- G = ( +g ` U ) $.
    xcipassi.3 $e |- S = ( .s ` U ) $.
    xcipassi.4 $e |- P = ( PolarC ` U ) $.
    xcipassi.5 $e |- U e. ParaC $.
    $( Associative law for inner product. Equation I2 of [Ponnusamy] p. 363.
      (Contributed by NM, 25-Aug-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcipassi $p |- ( ( A e. CC /\ B e. X /\ C e. X ) -> ( ( A S B ) P C ) = ( A
      x. ( B P C ) ) ) $=
    ( cc wcel co cmul wceq wa wi c0g cfv cif oveq2 oveq1d oveq1 oveq2d eqeq12d
      imbi2d eqid xcelimph xcipasslem11 dedth2h com12 3impib )
      ANOZBHOZCHOZABEPZCDPZABCDPZQPZRZUQURSUPVCUQURUPVCTUPAUQBFUAUBZUCZEPZCDPZA
      VECDPZQPZRZTUPVFURCVDUCZDPZAVEVKDPZQPZRZTBCVDVDBVERZVCVJUPVPUTVGVBVIVPUSV
      FCDBVEAEUDUEVPVAVHAQBVECDUFUGUHUICVKRZVJVOUPVQVGVLVIVNCVKVFDUDVQVHVMAQCVK
      VEDUDUGUHUIVEVKADEFGHIJKLMBFHVDIVDUJZMUKCFHVDIVRMUKULUMUNUO $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Linearity and conjugate linearity of the polarized form
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    xcdipdir.1 $e |- X = ( Base ` U ) $.
    xcdipdir.2 $e |- G = ( +g ` U ) $.
    xcdipdir.3 $e |- P = ( PolarC ` U ) $.
    $( Distributive law for inner product. Equation I3 of [Ponnusamy] p. 362.
      (Contributed by NM, 25-Aug-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdipdir $p |- ( ( U e. ParaC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( ( A
      G B ) P C ) = ( ( A P C ) + ( B P C ) ) ) $=
    ( cxcparac wcel w3a co caddc wceq wi ccnfld crglmod cfv cif cbs cplusg
      cxcpolarc fveq2 eqtrid eleq2d 3anbi123d oveqd oveq1d eqtrd oveq12d
      eqeq12d imbi12d cvsca eqid xcelimphu xcipdiri dedth imp )
      EKLZAGLZBGLZCGLZMZABFNZCDNZACDNZBCDNZONZPZVAVEVKQAVAERSTZUAZUBTZLZBVNLZCV
      NLZMZABVMUCTZNZCVMUDTZNZACWANZBCWANZONZPZQEVLEVMPZVEVRVKWFWGVBVOVCVPVDVQW
      GGVNAWGGEUBTVNHEVMUBUEUFZUGWGGVNBWHUGWGGVNCWHUGUHWGVGWBVJWEWGVGVTCDNWBWGV
      FVTCDWGFVSABWGFEUCTVSIEVMUCUEUFUIUJWGDWAVTCWGDEUDTWAJEVMUDUEUFZUIUKWGVHWC
      VIWDOWGDWAACWIUIWGDWABCWIUIULUMUNABCWAVMUOTZVMVSVNVNUPVSUPWJUPWAUPEUQURUS
      UT $.
  $}

  ${
    xcdipdi.1 $e |- X = ( Base ` U ) $.
    xcdipdi.2 $e |- G = ( +g ` U ) $.
    xcdipdi.3 $e |- P = ( PolarC ` U ) $.
    $( Distributive law for inner product. (Contributed by NM, 20-Nov-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcdipdi $p |- ( ( U e. ParaC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( A P (
      B G C ) ) = ( ( A P B ) + ( A P C ) ) ) $=
    ( wcel w3a cxcparac co caddc wceq id 3com13 wa ccj cfv 3com12 xcdipdir
      sylan2 fveq2d cxcnvecc xcphnv simpl xcnvgcl 3com23 3adant3r3 simpr3
      xcdipcj syl3anc sylan cc xcdipcl 3adant3r1 3adant3r2 cjaddd oveq12d eqtrd
      3eqtr3d )
      AGKZBGKZCGKZLEMKZVFVEVDLZABCFNZDNZABDNZACDNZONZPVFVEVDVHVHQRVGVHSZVIADNZT
      UAZBADNZCADNZONZTUAZVJVMVNVOVSTVHVGVEVFVDLZVOVSPVEVFVDWAWAQUBBCADEFGHIJUC
      UDUEVGEUFKZVHVPVJPZEUGZWBVHSZWBVIGKZVDWCWBVHUHWBVFVEWFVDWBVEVFWFBCEFGHIUI
      UJUKWBVFVEVDULVIADEGHJUMUNUOVGWBVHVTVMPWDWEVTVQTUAZVRTUAZONVMWEVQVRWBVEVD
      VQUPKVFBADEGHJUQURWBVFVDVRUPKVECADEGHJUQUSUTWEWGVKWHVLOWBVEVDWGVKPVFBADEG
      HJUMURWBVFVDWHVLPVECADEGHJUMUSVAVBUOVCUD $.
  $}

  ${
    xcip2dii.1 $e |- X = ( Base ` U ) $.
    xcip2dii.2 $e |- G = ( +g ` U ) $.
    xcip2dii.3 $e |- P = ( PolarC ` U ) $.
    xcip2dii.4 $e |- U e. ParaC $.
    xcip2dii.5 $e |- A e. X $.
    xcip2dii.6 $e |- B e. X $.
    xcip2dii.7 $e |- C e. X $.
    xcip2dii.8 $e |- D e. X $.
    $( Inner product of two sums. (Contributed by NM, 17-Apr-2008.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcip2dii $p |- ( ( A G B ) P ( C G D ) ) = ( ( ( A P C ) + ( B P D ) ) + (
      ( A P D ) + ( B P C ) ) ) $=
    ( co caddc cxcparac wcel w3a wceq 3pm3.2i xcdipdi mp2an oveq12i cxcnvecc
      xcphnvi xcnvgcl mp3an xcdipdir cc xcdipcl add42i 3eqtr4i )
      ACDGQZEQZBUPEQZRQZACEQZADEQZRQZBCEQZBDEQZRQZRQABGQUPEQZUTVDRQVAVCRQRQUQVB
      URVERFSTZAHTZCHTZDHTZUAUQVBUBLVHVIVJMOPUCACDEFGHIJKUDUEVGBHTZVIVJUAURVEUB
      LVKVIVJNOPUCBCDEFGHIJKUDUEUFVGVHVKUPHTZUAVFUSUBLVHVKVLMNFUGTZVIVJVLFLUHZO
      PCDFGHIJUIUJUCABUPEFGHIJKUKUEUTVDVAVCVMVHVIUTULTVNMOACEFHIKUMUJVMVKVJVDUL
      TVNNPBDEFHIKUMUJVMVHVJVAULTVNMPADEFHIKUMUJVMVKVIVCULTVNNOBCEFHIKUMUJUNUO
      $.
  $}

  ${
    xcdipass.1 $e |- X = ( Base ` U ) $.
    xcdipass.2 $e |- S = ( .s ` U ) $.
    xcdipass.3 $e |- P = ( PolarC ` U ) $.
    $( Associative law for inner product. Equation I2 of [Ponnusamy] p. 363.
      (Contributed by NM, 25-Aug-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdipass $p |- ( ( U e. ParaC /\ ( A e. CC /\ B e. X /\ C e. X ) ) -> ( ( A
      S B ) P C ) = ( A x. ( B P C ) ) ) $=
    ( cxcparac wcel cc w3a co cmul wceq wi ccnfld crglmod cfv cif cbs cvsca
      cxcpolarc fveq2 eqtrid eleq2d 3anbi23d oveqd oveq1d eqtrd oveq2d eqeq12d
      imbi12d cplusg eqid xcelimphu xcipassi dedth imp )
      FKLZAMLZBGLZCGLZNZABEOZCDOZABCDOZPOZQZVBVFVKRVCBVBFSTUAZUBZUCUAZLZCVNLZNZ
      ABVMUDUAZOZCVMUEUAZOZABCVTOZPOZQZRFVLFVMQZVFVQVKWDWEVDVOVEVPVCWEGVNBWEGFU
      CUAVNHFVMUCUFUGZUHWEGVNCWFUHUIWEVHWAVJWCWEVHVSCDOWAWEVGVSCDWEEVRABWEEFUDU
      AVRIFVMUDUFUGUJUKWEDVTVSCWEDFUEUAVTJFVMUEUFUGZUJULWEVIWBAPWEDVTBCWGUJUMUN
      UOABCVTVRVMVMUPUAZVNVNUQWHUQVRUQVTUQFURUSUTVA $.
  $}

  ${
    xcdipassr.1 $e |- X = ( Base ` U ) $.
    xcdipassr.2 $e |- S = ( .s ` U ) $.
    xcdipassr.3 $e |- P = ( PolarC ` U ) $.
    $( "Associative" law for second argument of inner product (compare ~
      xcdipass ). (Contributed by NM, 22-Nov-2007.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdipassr $p |- ( ( U e. ParaC /\ ( A e. X /\ B e. CC /\ C e. X ) ) -> ( A
      P ( B S C ) ) = ( ( * ` B ) x. ( A P C ) ) ) $=
    ( cxcparac wcel cc w3a wa co ccj cfv cmul wceq 3anrot xcdipass sylan2b
      fveq2d cxcnvecc xcphnv simpl xcnvscl 3adant3r1 simpr1 xcdipcj syl3anc
      sylan simpr2 xcdipcl 3com23 3adant3r2 cjmuld oveq2d eqtrd 3eqtr3d )
      FKLZAGLZBMLZCGLZNZOZBCEPZADPZQRZBCADPZSPZQRZAVHDPZBQRZACDPZSPZVGVIVLQVFVB
      VDVEVCNVIVLTVCVDVEUABCADEFGHIJUBUCUDVBFUELZVFVJVNTZFUFZVRVFOZVRVHGLZVCVSV
      RVFUGVRVDVEWBVCBCEFGHIUHUIVRVCVDVEUJVHADFGHJUKULUMVBVRVFVMVQTVTWAVMVOVKQR
      ZSPVQWABVKVRVCVDVEUNVRVCVEVKMLZVDVRVEVCWDCADFGHJUOUPUQURWAWCVPVOSVRVCVEWC
      VPTZVDVRVEVCWECADFGHJUKUPUQUSUTUMVA $.
  $}

  ${
    xcdipassr2.1 $e |- X = ( Base ` U ) $.
    xcdipassr2.2 $e |- S = ( .s ` U ) $.
    xcdipassr2.3 $e |- P = ( PolarC ` U ) $.
    $( "Associative" law for inner product. Conjugate version of ~ xcdipassr .
      (Contributed by NM, 23-Nov-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcdipassr2 $p |- ( ( U e. ParaC /\ ( A e. X /\ B e. CC /\ C e. X ) ) -> ( A
      P ( ( * ` B ) S C ) ) = ( B x. ( A P C ) ) ) $=
    ( cxcparac wcel cc w3a wa ccj cfv co cmul wceq cjcl xcdipassr syl3anr2 cjcj
      3ad2ant2 adantl oveq1d eqtrd )
      FKLZAGLZBMLZCGLZNZOZABPQZCERDRZUOPQZACDRZSRZBURSRUKUJUIUOMLULUPUSTBUAAUOC
      DEFGHIJUBUCUNUQBURSUMUQBTZUIUKUJUTULBUDUEUFUGUH $.
  $}

  ${
    xcdipsubdir.1 $e |- X = ( Base ` U ) $.
    xcdipsubdir.2 $e |- M = ( -g ` U ) $.
    xcdipsubdir.3 $e |- P = ( PolarC ` U ) $.
    $( Distributive law for inner product subtraction. (Contributed by NM,
      20-Nov-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcdipsubdir $p |- ( ( U e. ParaC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( (
      A M B ) P C ) = ( ( A P C ) - ( B P C ) ) ) $=
    ( cxcparac wcel w3a wa c1 cneg cvsca cfv co cplusg caddc cmin wceq idd
      cxcnvecc xcphnv cc neg1cn eqid xcnvscl mp3an2 sylan ex 3anim123d imp
      xcdipdir syldan xcnvmval syl3an1 3adant3r3 oveq1d cmul xcdipass mp3anr1
      xcdipcl 3expb mulm1d eqtrd 3adantr1 oveq2d 3adant3r2 3adant3r1 negsubd
      eqtr2d 3eqtr4d )
      EKLZAGLZBGLZCGLZMZNZAOPZBEQRZSZETRZSZCDSZACDSZWDCDSZUASZABFSZCDSWHBCDSZUB
      SZVPVTVQWDGLZVSMZWGWJUCVPVTWOVPVQVQVRWNVSVSVPVQUDVPVRWNVPEUELZVRWNEUFZWPW
      BUGLZVRWNUHWBBWCEGHWCUIZUJUKULUMVPVSUDUNUOAWDCDEWEGHWEUIZJUPUQWAWKWFCDVPV
      QVRWKWFUCZVSVPWPVQVRXAWQABWCEWEFGHWTWSIURUSUTVAWAWJWHWLPZUASZWMWAWIXBWHUA
      VPVRVSWIXBUCVQVPVRVSNZNZWIWBWLVBSZXBVPWRVRVSWIXFUCUHWBBCDWCEGHWSJVCVDXEWL
      VPWPXDWLUGLZWQWPVRVSXGBCDEGHJVEZVFULVGVHVIVJVPWPVTXCWMUCWQWPVTNWHWLWPVQVS
      WHUGLVRACDEGHJVEVKWPVRVSXGVQXHVLVMULVNVO $.
  $}

  ${
    xcdipsubdi.1 $e |- X = ( Base ` U ) $.
    xcdipsubdi.2 $e |- M = ( -g ` U ) $.
    xcdipsubdi.3 $e |- P = ( PolarC ` U ) $.
    $( Distributive law for inner product subtraction. (Contributed by NM,
      20-Nov-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcdipsubdi $p |- ( ( U e. ParaC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( A
      P ( B M C ) ) = ( ( A P B ) - ( A P C ) ) ) $=
    ( wcel w3a cxcparac co cmin wceq id 3com13 wa ccj cfv 3com12 xcdipsubdir
      sylan2 fveq2d cxcnvecc xcphnv simpl xcnvmcl 3com23 3adant3r3 simpr3
      xcdipcj syl3anc sylan cc xcdipcl 3adant3r1 3adant3r2 cjsub syl2anc
      oveq12d eqtrd 3eqtr3d )
      AGKZBGKZCGKZLEMKZVGVFVELZABCFNZDNZABDNZACDNZONZPVGVFVEVIVIQRVHVISZVJADNZT
      UAZBADNZCADNZONZTUAZVKVNVOVPVTTVIVHVFVGVELZVPVTPVFVGVEWBWBQUBBCADEFGHIJUC
      UDUEVHEUFKZVIVQVKPZEUGZWCVISZWCVJGKZVEWDWCVIUHWCVGVFWGVEWCVFVGWGBCEFGHIUI
      UJUKWCVGVFVEULVJADEGHJUMUNUOVHWCVIWAVNPWEWFWAVRTUAZVSTUAZONZVNWFVRUPKZVSU
      PKZWAWJPWCVFVEWKVGBADEGHJUQURWCVGVEWLVFCADEGHJUQUSVRVSUTVAWFWHVLWIVMOWCVF
      VEWHVLPVGBADEGHJUMURWCVGVEWIVMPVFCADEGHJUMUSVBVCUOVDUD $.
  $}

  ${
    xcpythi.1 $e |- X = ( Base ` U ) $.
    xcpythi.2 $e |- G = ( +g ` U ) $.
    xcpythi.3 $e |- N = ( norm ` U ) $.
    xcpythi.4 $e |- P = ( PolarC ` U ) $.
    xcpythi.5 $e |- U e. ParaC $.
    xcpythi.6 $e |- A e. X $.
    xcpythi.7 $e |- B e. X $.
    $( The Pythagorean theorem for an arbitrary complex inner product
      (pre-Hilbert) space ` U ` . The square of the norm of the sum of two
      orthogonal vectors (i.e. whose inner product is 0) is the sum of the
      squares of their norms. Problem 2 in [Kreyszig] p. 135. (Contributed by
      NM, 17-Apr-2008.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xcpythi $p |- ( ( A P B ) = 0 -> ( ( N ` ( A G B ) ) ^ 2 ) = ( ( ( N ` A )
      ^ 2 ) + ( ( N ` B ) ^ 2 ) ) ) $=
    ( co cc0 wceq caddc cfv c2 cexp xcip2dii id cxcnvecc wcel wb xcphnvi
      xcdiporthcom mp3an biimpi oveq12d 00id eqtrdi oveq2d cc xcdipcl addcli
      addridi eqtrid xcnvgcl xcipidsq mp2an oveq12i 3eqtr3g )
      ABCOZPQZABEOZVGCOZAACOZBBCOZROZVGFSTUAOZAFSTUAOZBFSTUAOZROVFVHVKVEBACOZRO
      ZROZVKABABCDEGHIKLMNMNUBVFVQVKPROVKVFVPPVKRVFVPPPROPVFVEPVOPRVFUCVFVOPQZD
      UDUEZAGUEZBGUEZVFVRUFDLUGZMNABCDGHKUHUIUJUKULUMUNVKVIVJVSVTVTVIUOUEWBMMAA
      CDGHKUPUIVSWAWAVJUOUEWBNNBBCDGHKUPUIUQURUMUSVSVGGUEZVHVLQWBVSVTWAWCWBMNAB
      DEGHIUTUIVGCDFGHJKVAVBVIVMVJVNRVSVTVIVMQWBMACDFGHJKVAVBVSWAVJVNQWBNBCDFGH
      JKVAVBVCVD $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Schwarz inequality for the polarized form
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    xcsiilem1.1 $e |- X = ( Base ` U ) $.
    xcsiilem1.2 $e |- N = ( norm ` U ) $.
    xcsiilem1.3 $e |- P = ( PolarC ` U ) $.
    xcsiilem1.4 $e |- U e. ParaC $.
    xcsiilem1.5 $e |- A e. X $.
    xcsiilem1.6 $e |- B e. X $.
    xcsiilem1.7 $e |- M = ( -g ` U ) $.
    xcsiilem1.8 $e |- S = ( .s ` U ) $.
    xcsiilem1.9 $e |- C e. CC $.
    xcsiilem1.10 $e |- ( C x. ( A P B ) ) e. RR $.
    xcsiilem1.11 $e |- 0 <_ ( C x. ( A P B ) ) $.
    $( Lemma for ~ xcsii . (Contributed by NM, 23-Nov-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcsiilem1 $p |- ( ( B P A ) = ( C x. ( ( N ` B ) ^ 2 ) ) -> ( sqrt ` ( ( A
      P B ) x. ( C x. ( ( N ` B ) ^ 2 ) ) ) ) <_ ( ( N ` A ) x. ( N ` B ) ) )
      $=
    ( co cfv c2 cexp cmul wceq csqrt cle wbr cc0 cmin ccj xcphnvi cxcnvecc wcel
      cc cjcli xcnvscl mp3an xcnvmcl xcnvcli sqge0i cxcparac w3a 3pm3.2i
      xcdipsubdi mp2an xcipidsq xcdipass xcdipassr2 oveq2i eqtri recni sqcli
      xcdipcl mulcli sub4 mp4an xcdipsubdir oveq12i oveq1i subdii 3eqtr4i
      3eqtr3i breqtri subeq0i oveq2 mul01i eqtrdi sylbir oveq2d resqcli subcli
      subid1i breqtrid subge0i sylib cr wa pm3.2i lemul1a mpan syl sqmuli
      breqtrrdi wb mulge0i remulcli sqrtlei mulcomi mulassi fveq2i xcnvge0
      sqrtsqi ax-mp 3brtr3g )
      BADUAZCBHUBZUCUDUAZUEUAZUFZCABDUAZUEUAZXSUEUAZUGUBZAHUBZXRUEUAZUCUDUAZUGU
      BZYBXTUEUAZUGUBYGUHYAYDYHUHUIZYEYIUHUIZYAYDYFUCUDUAZXSUEUAZYHUHYAYCYMUHUI
      ZYDYNUHUIZYAUJYMYCUKUAZUHUIYOYAUJYQCULUBZXQXTUKUAZUEUAZUKUAZYQUHUJAYRBEUA
      ZGUAZHUBZUCUDUAZUUAUHUUDUUCFHIJKFMUMZFUNUOZAIUOZUUBIUOZUUCIUOZUUFNUUGYRUP
      UOZBIUOZUUIUUFCRUQZOYRBEFIJQURUSZAUUBFGIJPUTUSZVAVBUUCUUCDUAZUUCADUAZUUCU
      UBDUAZUKUAZUUEUUAFVCUOZUUJUUHUUIVDUUPUUSUFMUUJUUHUUIUUONUUNVEUUCAUUBDFGIJ
      PLVFVGUUGUUJUUPUUEUFUUFUUOUUCDFHIJKLVHVGYMYRXQUEUAZUKUAZYCUUBUUBDUAZUKUAZ
      UKUAZYQUVAYRXTUEUAZUKUAZUKUAZUUSUUAUVEUVBYCUVFUKUAZUKUAZUVHUVDUVIUVBUKUVC
      UVFYCUKUVCYRBUUBDUAZUEUAZUVFUUTUUKUULUUIVDUVCUVLUFMUUKUULUUIUUMOUUNVEYRBU
      UBDEFIJQLVIVGUVKXTYRUEUVKCBBDUAZUEUAZXTUUTUULCUPUOZUULVDUVKUVNUFMUULUVOUU
      LOROVEBCBDEFIJQLVJVGUVMXSCUEUUGUULUVMXSUFUUFOBDFHIJKLVHVGVKVLVKVLVKVKYMUP
      UOUVAUPUOYCUPUOUVFUPUOUVJUVHUFYFYFAFHIJKUUFNVAZVMZVNYRXQUUMUUGUULUUHXQUPU
      OUUFONBADFIJLVOUSZVPYCSVMZYRXTUUMCXSRXRXRBFHIJKUUFOVAZVMZVNVPZVPYMUVAYCUV
      FVQVRVLUUQUVBUURUVDUKUUQAADUAZUUBADUAZUKUAZUVBUUTUUHUUIUUHVDUUQUWEUFMUUHU
      UIUUHNUUNNVEAUUBADFGIJPLVSVGUWCYMUWDUVAUKUUGUUHUWCYMUFUUFNADFHIJKLVHVGUUT
      UUKUULUUHVDUWDUVAUFMUUKUULUUHUUMONVEYRBADEFIJQLVIVGVTVLUURAUUBDUAZUVCUKUA
      ZUVDUUTUUHUUIUUIVDUURUWGUFMUUHUUIUUINUUNUUNVEAUUBUUBDFGIJPLVSVGUWFYCUVCUK
      UUTUUHUVOUULVDUWFYCUFMUUHUVOUULNROVEACBDEFIJQLVJVGWAVLVTYTUVGYQUKYRXQXTUU
      MUVRUWBWBVKWCWDWEYAUUAYQUJUKUAYQYAYTUJYQUKYAYSUJUFZYTUJUFXQXTUVRUWBWFUWHY
      TYRUJUEUAUJYSUJYRUEWGYRUUMWHWIWJWKYQYMYCYMYFUVPWLZVMUVSWMWNWIWOYMYCUWISWP
      WQYCWRUOZYMWRUOZXSWRUOZUJXSUHUIZWSZVDYOYPUWJUWKUWNSUWIUWLUWMXRUVTWLZXRUVT
      VBZWTVEYCYMXSXAXBXCYFXRUVQUWAXDXEUJYDUHUIZUJYHUHUIYKYLXFUJYCUHUIUWMUWQTUW
      PYCXSSUWOXGVGYGYFXRUVPUVTXHZVBYDYHYCXSSUWOXHYGUWRWLXIVGWQYDYJUGYDYBCUEUAZ
      XSUEUAYJYCUWSXSUECYBRUUGUUHUULYBUPUOUUFNOABDFIJLVOUSZXJWAYBCXSUWTRXSUWOVM
      XKVLXLUJYGUHUIZYIYGUFUJYFUHUIZUJXRUHUIZUXAUUGUUHUXBUUFNAFHIJKXMVGUUGUULUX
      CUUFOBFHIJKXMVGYFXRUVPUVTXGVGYGUWRXNXOXP $.
  $}

  ${
    xcsiilem2.1 $e |- X = ( Base ` U ) $.
    xcsiilem2.2 $e |- N = ( norm ` U ) $.
    xcsiilem2.3 $e |- P = ( PolarC ` U ) $.
    xcsiilem2.4 $e |- U e. ParaC $.
    xcsiilem2.5 $e |- A e. X $.
    xcsiilem2.6 $e |- B e. X $.
    xcsiilem2.7 $e |- M = ( -g ` U ) $.
    xcsiilem2.8 $e |- S = ( .s ` U ) $.
    $( Lemma for ~ xcsii . (Contributed by NM, 24-Nov-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcsiilem2 $p |- ( ( C e. CC /\ ( C x. ( A P B ) ) e. RR /\ 0 <_ ( C x. ( A
      P B ) ) ) -> ( ( B P A ) = ( C x. ( ( N ` B ) ^ 2 ) ) -> ( sqrt ` ( ( A P
      B ) x. ( C x. ( ( N ` B ) ^ 2 ) ) ) ) <_ ( ( N ` A ) x. ( N ` B ) ) ) )
      $=
    ( cc wcel co cmul cr cc0 cle wbr w3a cfv c2 cexp wceq csqrt wi cif oveq1
      eqeq2d oveq2d fveq2d breq1d imbi12d eleq1 eleq1d breq2d 3anbi123d 0cn
      cxcnvecc xcphnvi xcdipcl mp3an mul02i 0re eqeltri 0le0 breqtrri 3pm3.2i
      elimhyp simp1i simp2i simp3i xcsiilem1 dedth )
      CRSZCABDTZUATZUBSZUCWCUDUEZUFZBADTZCBHUGZUHUITZUATZUJZWBWJUATZUKUGZAHUGWH
      UATZUDUEZULWGWFCUCUMZWIUATZUJZWBWQUATZUKUGZWNUDUEZULCUCCWPUJZWKWRWOXAXBWJ
      WQWGCWPWIUAUNZUOXBWMWTWNUDXBWLWSUKXBWJWQWBUAXCUPUQURUSABWPDEFGHIJKLMNOPQW
      PRSZWPWBUATZUBSZUCXEUDUEZWFXDXFXGUFUCRSZUCWBUATZUBSZUCXIUDUEZUFCUCXBWAXDW
      DXFWEXGCWPRUTXBWCXEUBCWPWBUAUNZVAXBWCXEUCUDXLVBVCUCWPUJZXHXDXJXFXKXGUCWPR
      UTXMXIXEUBUCWPWBUAUNZVAXMXIXEUCUDXNVBVCXHXJXKVDXIUCUBWBFVESAISBISWBRSFMVF
      NOABDFIJLVGVHVIZVJVKUCUCXIUDVLXOVMVNVOZVPXDXFXGXPVQXDXFXGXPVRVSVT $.
  $}

  ${
    xcsiii.1 $e |- X = ( Base ` U ) $.
    xcsiii.2 $e |- N = ( norm ` U ) $.
    xcsiii.3 $e |- P = ( PolarC ` U ) $.
    xcsiii.4 $e |- U e. ParaC $.
    xcsiii.5 $e |- A e. X $.
    xcsiii.6 $e |- B e. X $.
    $( Inference from ~ xcsii . (Contributed by NM, 20-Nov-2007.) Prepared with
      AI assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcsiii $p |- ( abs ` ( A P B ) ) <_ ( ( N ` A ) x. ( N ` B ) ) $=
    ( co cabs cfv cmul cle wbr c0g wceq cc0 oveq2 cxcnvecc wcel xcphnvi eqid
      xcdip0r mp2an eqtrdi abs00bd xcnvge0 xcnvcli mulge0i eqbrtrdi wne c2 cexp
      cdiv csqrt ccj cc xcdipcl mp3an absval ax-mp recni sqeq0i wb xcnvz bitri
      necon3bii resqcli divcan1zi sylbir xcdipcj eqtr4di oveq2d fveq2d eqtr4id
      eqcomd cr wi divclzi wa div23 mp3an12 mpan xcipipcj mulcomli oveq1i
      eqtr3di abscli redivclzi eqeltrd clt sqgt0i sqge0i divge0 mpanl12 sylancr
      breqtrrd cvsca csg xcsiilem2 syl3anc mpd eqbrtrd pm2.61ine )
      ABCMZNOZAEOZBEOZPMZQRBDSOZBXNTZXJUAXMQXOXIXOXIAXNCMZUABXNACUBDUCUDZAFUDZX
      PUATDJUEZKACDFXNGXNUFZIUGUHUIUJUAXKQRZUAXLQRZUAXMQRXQXRYAXSKADEFGHUKUHXQB
      FUDZYBXSLBDEFGHUKUHXKXLADEFGHXSKULBDEFGHXSLULZUMUHUNBXNUOZXJXIBACMZXLUPUQ
      MZURMZYGPMZPMZUSOZXMQYEXJXIXIUTOZPMZUSOZYKXIVAUDZXJYNTXQXRYCYOXSKLABCDFGI
      VBVCZXIVDVEYEYJYMUSYEYIYLXIPYEYIYFYLYEYGUAUOZYIYFTYGUABXNYGUATXLUATZXOXLX
      LYDVFVGXQYCYRXOVHXSLBDEFXNGXTHVIUHZVJVKZYFYGXQYCXRYFVAUDZXSLKBACDFGIVBVCZ
      YGXLYDVLZVFZVMVNZXQXRYCYLYFTXSKLABCDFGIVOVCVPVQVRVSYEYFYITZYKXMQRZYEYIYFU
      UEVTYEYHVAUDZYHXIPMZWAUDUAUUIQRUUFUUGWBYEYQUUHYTYFYGUUBUUDWCVNYEUUIXJUPUQ
      MZYGURMZWAYEYFXIPMZYGURMZUUIUUKYEYQUUMUUITZYTYGVAUDZYQUUNUUDUUAYOUUOYQWDU
      UNUUBYPYFXIYGWEWFWGVNUULUUJYGURXIYFUUJYPUUBXQXRYCXIYFPMUUJTXSKLABCDFGIWHV
      CWIWJWKZYEYQUUKWAUDYTUUJYGXJXIYPWLZVLZUUCWMVNWNYEUAUUKUUIQYEYGWAUDZUAYGWO
      RZUAUUKQRZUUCYEXLUAUOUUTXLUABXNYSVKXLYDWPVNUUJWAUDUAUUJQRUUSUUTWDUVAUURXJ
      UUQWQUUJYGWRWSWTUUPXAABYHCDXBOZDDXCOZEFGHIJKLUVCUFUVBUFXDXEXFXGXH $.
  $}

  ${
    xcsii.1 $e |- X = ( Base ` U ) $.
    xcsii.2 $e |- N = ( norm ` U ) $.
    xcsii.3 $e |- P = ( PolarC ` U ) $.
    xcsii.4 $e |- U e. ParaC $.
    $( Schwarz inequality for the inner product recovered from the norm. Part
      of Lemma 3-2.1(a) of [Kreyszig] p. 137. (Contributed by NM, 12-Jan-2008.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcsii $p |- ( ( A e. X /\ B e. X ) -> ( abs ` ( A P B ) ) <_ ( ( N ` A ) x.
      ( N ` B ) ) ) $=
    ( wcel co cabs cfv cmul cle wbr c0g cif wceq fvoveq1 fveq2 oveq1d breq12d
      oveq2 fveq2d oveq2d eqid xcelimph xcsiii dedth2h )
      AFKZBFKZABCLMNZAENZBENZOLZPQULADRNZSZBCLZMNZUSENZUPOLZPQUSUMBURSZCLZMNZVB
      VDENZOLZPQABURURAUSTZUNVAUQVCPAUSBMCUAVIUOVBUPOAUSEUBUCUDBVDTZVAVFVCVHPVJ
      UTVEMBVDUSCUEUFVJUPVGVBOBVDEUBUGUDUSVDCDEFGHIJADFURGURUHZJUIBDFURGVKJUIUJ
      UK $.
  $}

  ${
    $d A w $.
    $d A x $.
    $d A y $.
    $d A z $.
    $d B z $.
    $d C w $.
    $d C y $.
    $d C z $.
    $d F w $.
    $d F y $.
    $d F z $.
    $d P x $.
    $d U w $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d X w $.
    $d X x $.
    $d X y $.
    $d X z $.
    $d w x $.
    $d w y $.
    $d w z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcipblnfi.1 $e |- X = ( Base ` U ) $.
    xcipblnfi.2 $e |- P = ( PolarC ` U ) $.
    xcipblnfi.3 $e |- U e. ParaC $.
    xcipblnfi.4 $e |- C = ( ringLMod ` CCfld ) $.
    xcipblnfi.5 $e |- B = ( U BLinC C ) $.
    xcipblnfi.6 $e |- F = ( x e. X |-> ( x P A ) ) $.
    $( A function ` F ` generated by varying the first argument of an inner
      product (with its second argument a fixed vector ` A ` ) is a bounded
      linear functional, i.e. a bounded linear operator from the vector space
      to ` CC ` . (Contributed by NM, 12-Jan-2008.) (Revised by Mario Carneiro,
      19-Nov-2013.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcipblnfi $p |- ( A e. X -> F e. B ) $=
    ( wcel cxclinc co cnm cfv cr vz cv cabs cmul cle wbr wral cc wf vy.tru
      cvsca vw cplusg caddc wceq cxcnvecc xcphnvi xcdipcl mp3an1 ancoms fmptd
      wa eqid xcnvscl ad2ant2lr simprr simpll cxcparac w3a xcdipdir mpan
      syl3anc simplr simprl xcipassi oveq1d eqtrd adantll xcnvgcl sylan anasss
      oveq1 ovex fvmpt syl ad2antrl oveq2d ad2antll oveq12d 3eqtr4d ralrimivva
      ralrimiva wb xccnnv xccnnvba xccnnvg xccnnvs xcislno mp2an sylanbrc
      xcnvcl xcsii adantl fveq2d recnd mulcom syl2an 3brtr4d xccnnvnm xcblo3i )
      BHOZGFDPQZOZBFRSZSZTOZUAUBZGSZUCSZXOXQXNSZUDQZUEUFZUAHUGGCOXKHUHGUIZUJUBZ
      XQFUKSZQZULUBZFUMSZQZGSZYDXRUDQZYGGSZUNQZUOZULHUGUAHUGZUJUHUGZXMXKAHAUBZB
      EQZUHGYQHOZXKYRUHOZFUPOZYSXKYTFKUQZYQBEFHIJURUSUTNVAXKYOUJUHXKYDUHOZVBZYN
      UAHHULUUDXQHOZYGHOZVBZVBZYIBEQZYDXQBEQZUDQZYGBEQZUNQZYJYMUUHUUIYFBEQZUULU
      NQZUUMUUHYFHOZUUFXKUUIUUOUOZUUCUUEUUPXKUUFUUAUUCUUEUUPUUBYDXQYEFHIYEVCZVD
      USZVEUUDUUEUUFVFXKUUCUUGVGZFVHOUUPUUFXKVIUUQKYFYGBEFYHHIYHVCZJVJVKVLUUHUU
      NUUKUULUNUUHUUCUUEXKUUNUUKUOXKUUCUUGVMUUDUUEUUFVNUUTYDXQBEYEFYHHIUVAUURJK
      VOVLVPVQUUHYIHOZYJUUIUOUUDUUEUUFUVBUUDUUEVBUUPUUFUVBUUCUUEUUPXKUUSVRUUAUU
      PUUFUVBUUBYFYGFYHHIUVAVSUSVTWAAYIYRUUIHGYQYIBEWBNYIBEWCWDWEUUHYKUUKYLUULU
      NUUHXRUUJYDUDUUEXRUUJUOZUUDUUFAXQYRUUJHGYQXQBEWBNXQBEWCWDZWFWGUUFYLUULUOU
      UDUUEAYGYRUULHGYQYGBEWBNYGBEWCWDWHWIWJWKWLUUADUPOXMYCYPVBWMUUBDLWNZUJUAUL
      YEUDGFYHUNXLDHUHIDLWOUVADLWPUURDLWQXLVCZWRWSWTUUAXKXPUUBBFXNHIXNVCZXAVKZX
      KYBUAHXKUUEVBZUUJUCSZXTXOUDQZXSYAUEUUEXKUVJUVKUEUFXQBEFXNHIUVGJKXBUTUVIXR
      UUJUCUUEUVCXKUVDXCXDXKXOUHOXTUHOYAUVKUOUUEXKXOUVHXEUUEXTUUAUUEXTTOUUBXQFX
      NHIUVGXAVKXEXOXTXFXGXHWLXOCUAGFXLXNUCDHIUVGDLXIUVFMUUBUVEXJVL $.
  $}

  ${
    $d A x $.
    $d B x $.
    $d P x $.
    $d U x $.
    $d X x $.
    xcip2eqi.1 $e |- X = ( Base ` U ) $.
    xcip2eqi.2 $e |- P = ( PolarC ` U ) $.
    xcip2eqi.3 $e |- U e. ParaC $.
    $( Two vectors are equal iff their inner products with all other vectors
      are equal. (Contributed by NM, 24-Jan-2008.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcip2eqi $p |- ( ( A e. X /\ B e. X ) -> ( A. x e. X ( x P A ) = ( x P B )
      <-> A = B ) ) $=
    ( wcel wa cv co wceq wral csg cfv wi cxcnvecc xcphnvi eqid xcnvmcl mp3an1
      oveq1 eqeq12d rspcv syl cmin cc0 c0g simpl simpr cxcparac w3a xcdipsubdi
      mpan syl3anc eqeq1d wb xcipz bitr3d cc xcdipcl syl2anc sylancom subeq0ad
      xcnvmeq0 3bitr3d sylibd oveq2 ralrimivw impbid1 )
      BFJZCFJZKZALZBDMZVPCDMZNZAFOZBCNZVOVTBCEPQZMZBDMZWCCDMZNZWAVOWCFJZVTWFRES
      JZVMVNWGEITZBCEWBFGWBUAZUBUCZVSWFAWCFVPWCNVQWDVRWEVPWCBDUDVPWCCDUDUEUFUGV
      OWDWEUHMZUINZWCEUJQZNZWFWAVOWCWCDMZUINZWMWOVOWPWLUIVOWGVMVNWPWLNZWKVMVNUK
      ZVMVNULEUMJWGVMVNUNWRIWCBCDEWBFGWJHUOUPUQURVOWGWQWOUSZWKWHWGWTWIWCDEFWNGW
      NUAZHUTUPUGVAVOWDWEVOWGVMWDVBJZWKWSWHWGVMXBWIWCBDEFGHVCUCVDVMVNWGWEVBJZWK
      WHWGVNXCWIWCCDEFGHVCUCVEVFWHVMVNWOWAUSWIBCEWBFWNGWJXAVGUCVHVIWAVSAFBCVPDV
      JVKVL $.
  $}

  ${
    $d P x $.
    $d S x $.
    $d S y $.
    $d T x $.
    $d T y $.
    $d U x $.
    $d X x $.
    $d X y $.
    $d Y x $.
    $d Y y $.
    $d x y $.
    xcphoeqi.1 $e |- X = ( Base ` U ) $.
    xcphoeqi.2 $e |- P = ( PolarC ` U ) $.
    xcphoeqi.3 $e |- U e. ParaC $.
    $( A condition implying that two operators are equal. (Contributed by NM,
      25-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcphoeqi $p |- ( ( S : Y --> X /\ T : Y --> X ) -> ( A. x e. X A. y e. Y (
      x P ( S ` y ) ) = ( x P ( T ` y ) ) <-> S = T ) ) $=
    ( cv cfv co wceq wral wf wa ralcom wcel wb ffvelcdm xcip2eqi syl2an
      anandirs ralbidva wfn ffn eqfnfv bitr4d bitrid )
      ALZBLZDMZCNULUMEMZCNOZBHPAGPUPAGPZBHPZHGDQZHGEQZRZDEOZUPAGHBSVAURUNUOOZBH
      PZVBVAUQVCBHUSUTUMHTZUQVCUAZUSVERUNGTUOGTVFUTVERHGUMDUBHGUMEUBAUNUOCFGIJK
      UCUDUEUFUSDHUGEHUGVBVDUAUTHGDUHHGEUHBHDEUIUDUJUK $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Adjoint operators on complex inner product spaces
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d P s $.
    $d P t $.
    $d P x $.
    $d Q s $.
    $d Q t $.
    $d T s $.
    $d T t $.
    $d U x $.
    $d X s $.
    $d X t $.
    $d X x $.
    $d X y $.
    $d Y s $.
    $d Y t $.
    $d Y x $.
    $d Y y $.
    $d s t $.
    $d s x $.
    $d s y $.
    $d t x $.
    $d t y $.
    $d x y $.
    xcajmoi.1 $e |- X = ( Base ` U ) $.
    xcajmoi.2 $e |- P = ( PolarC ` U ) $.
    xcajmoi.3 $e |- U e. ParaC $.
    $( Every operator has at most one adjoint. (Contributed by NM,
      25-Jan-2008.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xcajmoi $p |- E* s ( s : Y --> X /\ A. x e. X A. y e. Y ( ( T ` x ) Q y ) =
      ( x P ( s ` y ) ) ) $=
    ( cv wf cfv co wceq wral wa wmo vt wi wal r19.26-2 eqtr2 2ralimi sylbir
      xcphoeqi biimpa sylan2 an4s gen2 feq1 fveq1 oveq2d eqeq2d 2ralbidv
      anbi12d mo4 mpbir )
      IHCMZNZAMZFOBMZEPZVCVDVAOZDPZQZBIRAHRZSZCTVJIHUAMZNZVEVCVDVKOZDPZQZBIRAHR
      ZSZSVAVKQZUBZUAUCCUCVSCUAVBVLVIVPVRVIVPSZVBVLSZVGVNQZBIRAHRZVRVTVHVOSZBIR
      AHRWCVHVOAHIBUDWDWBAHIBVEVGVNUEUFUGWAWCVRABDVAVKGHIJKLUHUIUJUKULVJVQCUAVR
      VBVLVIVPIHVAVKUMVRVHVOAHIBVRVGVNVEVRVFVMVCDVDVAVKUNUOUPUQURUSUT $.
  $}

  ${
    $d U s $.
    $d U t $.
    $d U x $.
    $d U y $.
    $d W s $.
    $d W t $.
    $d W x $.
    $d W y $.
    $d s t $.
    $d s x $.
    $d s y $.
    $d t x $.
    $d t y $.
    $d x y $.
    xcajfuni.1 $e |- A = ( U AdjC W ) $.
    xcajfuni.2 $e |- U e. ParaC $.
    xcajfuni.3 $e |- W e. NVecC $.
    $( The adjoint function is a function. (Contributed by NM, 25-Jan-2008.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcajfuni $p |- Fun A $=
    ( wfun cbs cfv vt cv wf v.vs vx.wal vy.tru cxcpolarc co wceq wral w3a copab
      wmo funopab wa eqid xcajmoi 3simpc moimi ax-mp mpgbir cxcnvecc wcel
      xcphnvi xcajfval mp2an funeqi mpbir )
      AGBHIZCHIZJKZLZUSURMKZLZNKZUTIOKZCPIZQVDVEVBIBPIZQROUSSNURSZTZJMUAZGZVKVI
      MUBZJVIJMUCVCVHUDZMUBVLNOMVGVFUTBURUSURUEZVGUEZEUFVIVMMVAVCVHUGUHUIUJAVJB
      UKULCUKULAVJRBEUMFNAOJMVGVFBCURUSVNUSUEVOVFUEDUNUOUPUQ $.
  $}

  ${
    xcajfun.1 $e |- A = ( U AdjC W ) $.
    $( The adjoint function is a function. This is not immediately apparent
      from ~ df-xcadjc but results from the uniqueness shown by ~ xcajmoi .
      (Contributed by NM, 26-Jan-2008.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcajfun $p |- ( ( U e. ParaC /\ W e. NVecC ) -> Fun A ) $=
    ( cxcparac wcel cxcnvecc wfun ccnfld crglmod cfv cif cxcadjc co wceq oveq1
      eqtrid funeqd oveq2 eqid xcelimphu xcelimnvu xcajfuni dedth2h )
      BEFZCGFZAHUEBIJKZLZCMNZHUHUFCUGLZMNZHBCUGUGBUHOZAUIULABCMNUIDBUHCMPQRCUJO
      UIUKCUJUHMSRUKUHUJUKTBUACUBUCUD $.
  $}

  ${
    $d P t $.
    $d Q t $.
    $d T s $.
    $d T t $.
    $d T x $.
    $d T y $.
    $d U s $.
    $d U t $.
    $d U x $.
    $d U y $.
    $d W s $.
    $d W t $.
    $d W x $.
    $d W y $.
    $d X s $.
    $d X t $.
    $d Y s $.
    $d Y t $.
    $d s t $.
    $d s x $.
    $d s y $.
    $d t x $.
    $d t y $.
    $d x y $.
    xcajval.1 $e |- X = ( Base ` U ) $.
    xcajval.2 $e |- Y = ( Base ` W ) $.
    xcajval.3 $e |- P = ( PolarC ` U ) $.
    xcajval.4 $e |- Q = ( PolarC ` W ) $.
    xcajval.5 $e |- A = ( U AdjC W ) $.
    $( Value of the adjoint function. (Contributed by NM, 25-Jan-2008.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcajval $p |- ( ( U e. ParaC /\ W e. NVecC /\ T : X --> Y ) -> ( A ` T ) =
      ( iota s ( s : Y --> X /\ A. x e. X A. y e. Y ( ( T ` x ) Q y ) = ( x P (
      s ` y ) ) ) ) ) $=
    ( cxcparac wcel cxcnvecc wf w3a cfv vt cv co wceq wral copab wa cio xcphnv
      xcajfval sylan fveq1d 3adant3 cvv cbs fvexi fex mpan2 eqid feq1 fveq1
      oveq1d eqeq1d 2ralbidv 3anbi13d fvopab5 syl 3anass baib iotabidv eqtrd
      3ad2ant3 )
      HQRZISRZJKGTZUAGBUBZGJKUCUDZTZKJDUDZTZAUDZVSUBZCUDZFUEZWCWEWAUBEUEZUFZCKU
      GAJUGZUAZUCDUHZUBZWBWCGUBZWEFUEZWGUFZCKUGAJUGZUIZDUJZVOVPVRWLUFVQVOVPUIGB
      WKVOHSRVPBWKUFHUKABCUCDEFHIJKLMNOPULUMUNUOVQVOWLWRUFVPVQWLVQWBWPUAZDUJZWR
      VQGUPRZWLWTUFVQJUPRXAJHUQLURJKUPGUSUTWJWSUCGDWKUPWKVAVSGUFZVTVQWIWPWBJKVS
      GVBXBWHWOAJKCXBWFWNWGXBWDWMWEFWCVSGVCVDVEVFVGVHVIVQWSWQDWSVQWQVQWBWPVJVKV
      LVMVNVM $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Complex Banach spaces
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    xbncmet.1 $e |- W e. Ban $.
    xbncmet.2 $e |- X = ( Base ` W ) $.
    xbncmet.3 $e |- D = ( ( dist ` W ) |` ( X X. X ) ) $.
    $( The metric of a Banach space is complete. See ~ cmscmet . Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xbncmet $p |- D e. ( CMet ` X ) $=
    cW ccms wcel cD cX ccmet cfv wcel cW cbn wcel cW ccms wcel xbncmet.1 cW
      bncms ax-mp cD cW cX xbncmet.2 xbncmet.3 cmscmet ax-mp $.
  $}

  $c BanC $.
    $( Syntax for ` BanC ` . $)
    cxcbanc $a class BanC $.
  ${
    $( Normed complex modules complete for their induced metric. Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    df-xcbanc $a |- BanC = { u e. NVecC | ( NDist ` u ) e. ( CMet ` ( Base ` u
      ) ) } $.
  $}

  ${
    $d D u $.
    $d U u $.
    $d X u $.
    xciscbn.1 $e |- X = ( Base ` U ) $.
    xciscbn.2 $e |- D = ( NDist ` U ) $.
    $( A complex Banach space is a normed complex vector space with a complete
      induced metric. (Contributed by NM, 5-Dec-2006.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xciscbn $p |- ( U e. BanC <-> ( U e. NVecC /\ D e. ( CMet ` X ) ) ) $=
    ( vu cv cxcndist cfv cbs ccmet wcel cxcnvecc cxcbanc wceq fveq2 eqtr4di
      fveq2d eleq12d df-xcbanc elrab2 )
      FGZHIZUBJIZKIZLACKIZLFBMNUBBOZUCAUEUFUGUCBHIAUBBHPEQUGUDCKUGUDBJICUBBJPDQ
      RSFTUA $.
  $}

  ${
    xccbncms.1 $e |- X = ( Base ` U ) $.
    xccbncms.2 $e |- D = ( NDist ` U ) $.
    $( The induced metric on complex Banach space is complete. (Contributed by
      NM, 8-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xccbncms $p |- ( U e. BanC -> D e. ( CMet ` X ) ) $=
    ( cxcbanc wcel cxcnvecc ccmet cfv xciscbn simprbi )
      BFGBHGACIJGABCDEKL $.
  $}

  ${
    $( Every complex Banach space is a normed complex vector space.
      (Contributed by NM, 17-Mar-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcbnnv $p |- ( U e. BanC -> U e. NVecC ) $=
    ( cxcbanc wcel cxcnvecc cxcndist cfv cbs ccmet eqid xciscbn simplbi )
      ABCADCAEFZAGFZHFCLAMMILIJK $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Closed subspaces of a complex Banach space
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xcsubban.1 $e |- W e. BanC $.
    xcsubban.2 $e |- S = ( LSubSp ` W ) $.
    xcsubban.3 $e |- U e. S $.
    xcsubban.4 $e |- X = ( W |`s U ) $.
    xcsubban.5 $e |- D = ( NDist ` W ) $.
    xcsubban.6 $e |- J = ( MetOpen ` D ) $.
    xcsubban.7 $e |- V = ( Base ` W ) $.
    $( A linear subspace of a complex Banach space is complete for its induced
      norm if and only if it is closed. Prepared with AI assistance from OpenAI
      Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    xcsubban $p |- ( X e. BanC <-> U e. ( Clsd ` J ) ) $=
    ( cxcbanc wcel cxp cres ccmet cfv ccld cxcnvecc wb xcbnnv ax-mp xcsubnv
      xcsubbase cxcndist eqid xcsubmetric eqcomi xciscbn baib xccbncms cmetss
      bitri )
      GOPACCQRCSTPCDUATPGUBPGOPACCQRCSTPUCBCFGFOPFUBPHFUDUEIJKUFGOPGUBPACCQR
      CSTPACCQRGCBCEFGIJKNUGGUHTACCQRABCGUHTEFGFOPFUBPHFUDUEIJKNLGUHTUIUJUKU
      LUMUEAESTPACCQRCSTPCDUATPUCFOPAESTPHAFENLUNUEADECMUOUEUP $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  The complex numbers as a Banach space
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)


  ${
    xccnbn.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The set of complex numbers is a complex Banach space. (Contributed by
      Steve Rodriguez, 4-Jan-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xccnbn $p |- U e. BanC $=
    ( cxcbanc wcel cxcnvecc ccnfld crglmod cfv cxcndist cc ccmet xccnnv cabs
      cmin ccom eqid xccnims eqcomi cncmet xccnnvba fveq2i xciscbn mpbir2an )
      ACDAEDFGHZIHZJKHDABLUEMNOZUEUFUDUDPUFPQRSUEAJABTAIHUEAUDIBUARUBUC $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Uniform boundedness for complex Banach spaces
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d A c $.
    $d A k $.
    $d A n $.
    $d A r $.
    $d A x $.
    $d A y $.
    $d D n $.
    $d D r $.
    $d D x $.
    $d D z $.
    $d J k $.
    $d J n $.
    $d J t $.
    $d J x $.
    $d J y $.
    $d N k $.
    $d N x $.
    $d N y $.
    $d N z $.
    $d T k $.
    $d T t $.
    $d T x $.
    $d T z $.
    $d W x $.
    $d W y $.
    $d X c $.
    $d X k $.
    $d X n $.
    $d X r $.
    $d X t $.
    $d X x $.
    $d X z $.
    $d c k $.
    $d c ph $.
    $d c t $.
    $d c x $.
    $d k ph $.
    $d k t $.
    $d k x $.
    $d k y $.
    $d k z $.
    $d n ph $.
    $d n r $.
    $d n x $.
    $d n y $.
    $d ph t $.
    $d ph x $.
    $d ph y $.
    $d r x $.
    $d r y $.
    $d r z $.
    $d t x $.
    $d t y $.
    $d t z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcubthlem1.1 $e |- X = ( Base ` U ) $.
    xcubthlem1.2 $e |- N = ( norm ` W ) $.
    xcubthlem1.3 $e |- D = ( NDist ` U ) $.
    xcubthlem1.4 $e |- J = ( MetOpen ` D ) $.
    xcubthlem1.5 $e |- U e. BanC $.
    xcubthlem1.6 $e |- W e. NVecC $.
    xcubthlem1.7 $e |- ( ph -> T C_ ( U BLinC W ) ) $.
    xcubthlem1.8 $e |- ( ph -> A. x e. X E. c e. RR A. t e. T ( N ` ( t ` x ) )
      <_ c ) $.
    xcubthlem1.9 $e |- A = ( k e. NN |-> { z e. X | A. t e. T ( N ` ( t ` z ) )
      <_ k } ) $.
    $( Lemma for ~ xcubth . The function ` A ` exhibits a countable collection
      of sets that are closed, being the inverse image under ` t ` of the
      closed ball of radius ` k ` , and by assumption they cover ` X ` . Thus,
      by the Baire Category theorem ~ bcth2 , for some ` n ` the set ` A `` n `
      has an interior, meaning that there is a closed ball ` { z e. X | ( y D z
      ) <_ r } ` in the set. (Contributed by Mario Carneiro, 11-Jan-2014.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcubthlem1 $p |- ( ph -> E. n e. NN E. y e. X E. r e. RR+ { z e. X | ( y D
      z ) <_ r } C_ ( A ` n ) ) $=
    ( cv cfv cnt c0 wne cn wrex co cle wbr crab wss crp ccld wf crn cuni wceq
      wral wcel wa rzal ralrimivw rabid2 sylibr eqcomd eleq1d ciin iinrab
      adantl id ccnv cbs cima cxcndist cmopn cxcblinc sselda ccn eqid cxcbanc
      cxcnvecc xcbnnv ax-mp xcblocn2 ctopon wb cxmet ccmet cmet xccbncms
      cmetmet metxmet mp2b mopntopon xcimsxmet iscncl mp2an sylib syl simpld
      adantlr ffvelcdmda biantrurd fveq2 breq1d elrab bitr4di pm5.32da 2fveq3
      a1i wfn ffn elpreima 3syl 3bitr4d eqrdv imaeq2 simprd cxr cr nnre
      ad2antlr rexrd c0g xcnvzcl xcnvnd mpan xmetsym mp3an12 eqtr4d rabbiia
      blcld rspcdva eqeltrd ralrimiva iincld syl2anr eqeltrrd ctop mopntop
      toponunii topcld pm2.61ne fmptd cpw frnd cldss2 sstrdi sspwuni clt wi
      arch simpr ltle syl2an impr adantr an32s xcnvcl sylancr simpllr simplrl
      letr syl3anc mpan2d ralimdva expr cvv fvexi rabex fvmpt2 mpan2 eleq2d
      ralbidv bitrdi bicomd sylan9bbr ffnd fnfvelrn elssuni sseld sylan sylbird
      syl6d rexlimdva mpd dfss3 eqssd ne0i bcth2 mpanl12 syl2anc wex ffvelcdm
      sselid elpwid ntrss3 cbl ntropn mopni2 mp3an1 sseqtrrdi c2 cdiv ntrss2
      sstr2 syl5com ad2antrr w3a jctil rphalfcl rpxrd rpxr rphalflt 3jca
      blsscls2 breq2 rabbidv sseq1d rspcev ex 3syld syldan jcad eximdv n0
      df-rex 3imtr4g reximdva )
      AKUGZCUHZLUIUHUHZUJUKZKULUMZDUGZEUGZGUNZPUGZUOUPZEOUQZUYRURZPUSUMZDOUMZKU
      LUMAULLUTUHZCVAZCVBZVCZOVDZVUAAJULVUCFUGZUHMUHZJUGZUOUPZFHVEZEOUQZVUKCAVU
      RULVFZVGZVVAVUKVFOVUKVFZHUJHUJVDZVVAOVUKVVEOVVAVVEVUTEOVEOVVAVDVVEVUTEOVU
      SFHVHVIVUTEOVJVKVLVMVVCHUJUKZVGFHVUSEOUQZVNZVVAVUKVVFVVHVVAVDVVCVUSFHOEVO
      VPVVFVVFVVGVUKVFZFHVEVVHVUKVFVVCVVFVQVVCVVIFHVVCVUPHVFZVGZVVGVUPVRZVUBMUH
      ZVURUOUPZDNVSUHZUQZVTZVUKVVKBVVGVVQVVKBUGZOVFZVVRVUPUHZMUHZVURUOUPZVGZVVS
      VVTVVPVFZVGZVVRVVGVFZVVRVVQVFZVVKVVSVWBVWDVVKVVSVGZVWBVVTVVOVFZVWBVGVWDVW
      HVWIVWBVVKOVVOVVRVUPAVVJOVVOVUPVAZVVBAVVJVGZVWJVVLVVRVTZVUKVFZBNWAUHZWBUH
      ZUTUHZVEZVWKVUPINWCUNZVFZVWJVWQVGZAHVWRVUPUDWDVWSVUPLVWOWEUNVFZVWTVWRGVWN
      VUPILVWONTVWNWFZUAVWOWFZVWRWFIWGVFZIWHVFZUBIWIWJZUCWKLOWLUHVFZVWOVVOWLUHV
      FZVXAVWTWMGOWNUHVFZVXGGOWOUHVFZGOWPUHVFVXIVXDVXJUBGIORTWQWJZGOWRGOWSWTZGL
      OUAXAWJZVWNVVOWNUHVFZVXHNWHVFZVXNUCVWNNVVOVVOWFZVXBXBWJZVWNVWOVVOVXCXAWJB
      VUPLVWOOVVOXCXDXEXFZXGZXHZXIXJVVNVWBDVVTVVOVUBVVTVDVVMVWAVURUOVUBVVTMXKXL
      XMXNXOVWFVWCWMVVKVUSVWBEVVROVUCVVRVDZVUQVWAVURUOVUCVVRMVUPXPXLZXMXQVVKVWJ
      VUPOXRVWGVWEWMVXTOVVOVUPXSOVVRVVPVUPXTYAYBYCVVKVWMVVQVUKVFBVWPVVPVVRVVPVD
      VWLVVQVUKVVRVVPVVLYDVMAVVJVWQVVBVWKVWJVWQVXRYEXHVVKVURYFVFZVVPVWPVFZVVKVU
      RVVBVURYGVFZAVVJVURYHZYIYJVXNNYKUHZVVOVFZVYCVYDVXQVXOVYHUCNVVOVYGVXPVYGWF
      ZYLWJZDVWNVYGVURVVPVWOVVOVXCVVNVYGVUBVWNUNZVURUOUPDVVOVUBVVOVFZVVMVYKVURU
      OVYLVVMVUBVYGVWNUNZVYKVXOVYLVVMVYMVDUCVUBVWNNMVVOVYGVXPVYISVXBYMYNVXNVYHV
      YLVYKVYMVDVXQVYJVYGVUBVWNVVOYOYPYQXLYRYSYPXFYTUUAUUBFHVVGLUUCUUDUUEVVDVVC
      LUUFVFZVVDVXIVYNVXLGLOUAUUGWJZLOOLVXMUUHZUUIWJXQUUJUFUUKZAVUNOAVUMOUULZUR
      VUNOURAVUMVUKVYRAULVUKCVYQUUMLOVYPUUNZUUOVUMOUUPXEAVVRVUNVFZBOVEZOVUNURAV
      WAQUGZUOUPZFHVEZQYGUMZBOVEWUAUEAWUEVYTBOAVVSVGZWUDVYTQYGWUFWUBYGVFZVGZWUB
      VURUUQUPZJULUMZWUDVYTUURZWUGWUJWUFWUBJUUSVPWUHWUIWUKJULWUHVVBVGWUIWUDVWBF
      HVEZVYTWUHVVBWUIWUDWULUURWUHVVBWUIVGZVGZWUCVWBFHWUNVVJVGZWUCWUBVURUOUPZVW
      BWUNWUPVVJWUHVVBWUIWUPWUHWUGVYEWUIWUPUURVVBWUFWUGUUTVYFWUBVURUVAUVBUVCUVD
      WUOVWAYGVFZWUGVYEWUCWUPVGVWBUURWUHVVJWUQWUMWUFVVJWUQWUGWUFVVJVGVXOVWIWUQU
      CAVVJVVSVWIVWKOVVOVVRVUPVXSXIUVEVVTNMVVOVXPSUVFUVGXHXHWUFWUGWUMVVJUVHWUOV
      VBVYEWUHVVBWUIVVJUVIVYFXFVWAWUBVURUVJUVKUVLUVMUVNWUFVVBWULVYTUURWUGWUFVVB
      VGWULVVRVURCUHZVFZVYTVVBWUSVVSWULVGZWUFWULVVBWUSVVRVVAVFWUTVVBWURVVAVVRVV
      BVVAUVOVFWURVVAVDVUTEOOIVSRUVPUVQJULVVAUVOCUFUVRUVSUVTVUTWULEVVROVYAVUSVW
      BFHVYBUWAXMUWBWUFWULWUTWUFVVSWULAVVSUUTXJUWCUWDWUFCULXRZVVBWUSVYTUURAWVAV
      VSAULVUKCVYQUWEUVDWVAVVBVGZWURVUNVVRWVBWURVUMVFWURVUNURULVURCUWFWURVUMUWG
      XFUWHUWIUWJXHUWKUWLUWMUWLUVMUWMBOVUNUWNVKUWOVXJOUJUKZVULVUOVGVUAVXKVXEIYK
      UHZOVFWVCVXFIOWVDRWVDWFYLOWVDUWPWTGKLCOUAUWQUWRUWSAUYTVUJKULAUYQULVFZVGZV
      UBUYSVFZDUWTVUBOVFZVUIVGZDUWTUYTVUJWVFWVGWVIDWVFWVGWVHVUIWVFUYSOVUBWVFVYN
      UYROURZUYSOURZVYOAVULWVEWVJVYQVULWVEVGZUYROWVLVUKVYRUYRVYSULVUKUYQCUXAUXB
      UXCUWIZUYRLOVYPUXDUVGUWHWVFWVGVUIWVFWVGVGVUBVVRGUXEUHUNZUYSURZBUSUMZVUIWV
      FUYSLVFZWVGWVPWVFVYNWVJWVQVYOWVMUYRLOVYPUXFUVGZVXIWVQWVGWVPVXLBUYSGVUBLOU
      AUXGUXHUWIWVFWVGWVHWVPVUIUURWVFUYSOVUBWVFWVQWVKWVRWVQUYSLVCOUYSLUWGVYPUXI
      XFWDWVFWVHVGZWVOVUIBUSWVSVVRUSVFZVGZWVOWVNUYRURZVUDVVRUXJUXKUNZUOUPZEOUQZ
      UYRURZVUIWVFWVOWWBUURWVHWVTWVFUYSUYRURZWVOWWBWVFVYNWVJWWGVYOWVMUYRLOVYPUX
      LUVGWVNUYSUYRUXMUXNUXOWWAWWEWVNURZWWBWWFUURWVSVXIWVHVGWWCYFVFZVVRYFVFZWWC
      VVRUUQUPZUXPWWHWVTWVSWVHVXIWVFWVHUUTVXLUXQWVTWWIWWJWWKWVTWWCVVRUXRZUXSVVR
      UXTVVRUYAUYBEGVUBWWCWWEVVRLOUAWWEWFUYCUVBWWEWVNUYRUXMXFWWAWWCUSVFZWWFVUIU
      URWVTWWMWVSWWLVPWWMWWFVUIVUHWWFPWWCUSVUEWWCVDZVUGWWEUYRWWNVUFWWDEOVUEWWCV
      UDUOUYDUYEUYFUYGUYHXFUYIUWLUYJUWMUYHUYKUYLDUYSUYMVUIDOUYNUYOUYPUWM $.
  $}

  ${
    $d A z $.
    $d D z $.
    $d J x $.
    $d K d $.
    $d K k $.
    $d K t $.
    $d K x $.
    $d K z $.
    $d N k $.
    $d N z $.
    $d P t $.
    $d P z $.
    $d R d $.
    $d R t $.
    $d R x $.
    $d R z $.
    $d T d $.
    $d T k $.
    $d T x $.
    $d T z $.
    $d U d $.
    $d U t $.
    $d U x $.
    $d U z $.
    $d W d $.
    $d W x $.
    $d X k $.
    $d X x $.
    $d X z $.
    $d d t $.
    $d k t $.
    $d k z $.
    $d ph t $.
    $d ph x $.
    $d t x $.
    $d t z $.
    $d x z $.
    xcubthlem2.1 $e |- X = ( Base ` U ) $.
    xcubthlem2.2 $e |- N = ( norm ` W ) $.
    xcubthlem2.3 $e |- D = ( NDist ` U ) $.
    xcubthlem2.4 $e |- J = ( MetOpen ` D ) $.
    xcubthlem2.5 $e |- U e. BanC $.
    xcubthlem2.6 $e |- W e. NVecC $.
    xcubthlem2.7 $e |- ( ph -> T C_ ( U BLinC W ) ) $.
    xcubthlem2.9 $e |- A = ( k e. NN |-> { z e. X | A. t e. T ( N ` ( t ` z ) )
      <_ k } ) $.
    xcubthlem2.10 $e |- ( ph -> K e. NN ) $.
    xcubthlem2.11 $e |- ( ph -> P e. X ) $.
    xcubthlem2.12 $e |- ( ph -> R e. RR+ ) $.
    xcubthlem2.13 $e |- ( ph -> { z e. X | ( P D z ) <_ R } C_ ( A ` K ) ) $.
    $( Lemma for ~ xcubth . Given that there is a closed ball ` B ( P , R ) `
      in ` A `` K ` , for any ` x e. B ( 0 , 1 ) ` , we have ` P + R x. x e. B
      ( P , R ) ` and ` P e. B ( P , R ) ` , so both of these have ` norm ( t (
      z ) ) <_ K ` and so ` norm ( t ( x ` ` ) ) <_ ( norm ( t ( P ) ) + norm (
      t ( P + R x. x ) ) ) / R <_ ( ` ` K + K ) / R ` , which is our desired
      uniform bound. (Contributed by Mario Carneiro, 11-Jan-2014.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcubthlem2 $p |- ( ph -> E. d e. RR A. t e. T ( ( U BallNorm W ) ` t ) <_ d
      ) $=
    ( caddc co cdiv cr wcel cv cxcballnorm cfv cle wbr wral wrex nnrpd rpaddcld
      rpdivcld rpred wa vx.wal cnm c1 wi cvsca cplusg wceq oveq2 breq1d eleq1
      imbi12d crab wss rabss sylib ad2antrr cxcnvecc cxcbanc xcbnnv ax-mp a1i
      cc crp rpcnd simpr eqid xcnvscl syl3anc xcnvgcl rspcdva cmul csg cxmet
      ccmet cmet xccbncms cmetmet metxmet mp2b xmetsym xcimsdval xcnvpncan2
      fveq2d 3eqtrd cc0 rprege0d xcnvsge0 eqtrd mulridd eqcomd breq12d xcnvcl
      mpan adantl 1red lemul2d bitr4d wb cn breq2 ralbidv rabbidv cbs fvexi
      rabex fvmpt syl eleq2d 2fveq3 elrab bitrdi 3imtr3d rsp com12 ad2antlr
      xmet0 sylancr rpge0d eqbrtrd sylanbrc sseldd eleqtrd simprd r19.21bi
      adantr wf ccnv cima ccld cxcndist cmopn cxcblinc sselda ccn xcblocn2
      ctopon mopntopon xcimsxmet iscncl mp2an simpld ffvelcdmd nnred le2add
      syl22anc mpan2d cxclinc xcbloln mp3an12 xclnosub syl32anc xclnomul
      3eqtr3d ffvelcdmda xcnvmtri eqbrtrrd remulcld readdcld letr mpand syld
      lemuldiv2d sylibd adantld ralrimiva cxr rpxrd xcnmoubi syl2anc mpbird
      brralrspcev )
      ALLUIUJZGUKUJZULUMDUNZINUOUJZUPZUWRUQURZDHUSUXAPUNUQURDHUSPULUTAUWRAUW
      QGALLALUEVAZUXCVBZUGVCZVDAUXBDHAUWSHUMZVEZUXBVFUNZIVGUPZUPZVHUQURZUXHU
      WSUPZMUPZUWRUQURZVIZVFOUSZUXGUXOVFOUXGUXHOUMZVEZUXKFGUXHIVJUPZUJZIVKUP
      ZUJZOUMZUYBUWSUPZMUPZLUQURZDHUSZVEZUXNUXRFUYBEUJZGUQURZUYBLBUPZUMZUXKU
      YHUXRFCUNZEUJZGUQURZUYMUYKUMZVIZUYJUYLVICOUYBUYMUYBVLZUYOUYJUYPUYLUYRU
      YNUYIGUQUYMUYBFEVMVNUYMUYBUYKVOVPAUYQCOUSZUXFUXQAUYOCOVQZUYKVRUYSUHUYO
      COUYKVSVTWAUXRIWBUMZFOUMZUXTOUMZUYCVUAUXRIWCUMZVUAUAIWDWEZWFZAVUBUXFUX
      QUFWAZUXRVUAGWGUMZUXQVUCVUFUXRGAGWHUMUXFUXQUGWAZWIZUXGUXQWJZGUXHUXSIOQ
      UXSWKZWLWMZFUXTIUYAOQUYAWKZWNWMZWOUXRUYJGUXJWPUJZGVHWPUJZUQURUXKUXRUYI
      VUPGVUQUQUXRUYIUXTUXIUPZVUPUXRUYIUYBFEUJZUYBFIWQUPZUJZUXIUPZVURUXREOWR
      UPUMZVUBUYCUYIVUSVLVVCUXREOWSUPUMZEOWTUPUMVVCVUDVVDUAEIOQSXAWEEOXBEOXC
      XDZWFVUGVUOFUYBEOXEWMUXRVUAUYCVUBVUSVVBVLVUFVUOVUGUYBFEIVUTUXIOQVUTWKZ
      UXIWKZSXFWMUXRVVAUXTUXIUXRVUAVUBVUCVVAUXTVLVUFVUGVUMFUXTIUYAVUTOQVUNVV
      FXGWMZXHXIUXRVUAGULUMXJGUQURVEZUXQVURVUPVLVUFUXRGVUIXKZVUKGUXHUXSIUXIO
      QVULVVGXLWMXMUXRVUQGUXRGVUJXNXOXPUXRUXJVHGUXQUXJULUMZUXGVUAUXQVVKVUEUX
      HIUXIOQVVGXQXRXSUXRXTVUIYAYBAUYLUYHYCUXFUXQAUYLUYBUYMUWSUPMUPZLUQURZDH
      USZCOVQZUMUYHAUYKVVOUYBALYDUMUYKVVOVLUEJLVVLJUNZUQURZDHUSZCOVQVVOYDBVV
      PLVLZVVRVVNCOVVSVVQVVMDHVVPLVVLUQYEYFYGUDVVNCOOIYHQYIYJYKYLZYMVVNUYGCU
      YBOUYRVVMUYFDHUYRVVLUYELUQUYMUYBMUWSYNVNYFYOYPWAYQUXRUYGUXNUYCUXRUYGUY
      FUXNUXFUYGUYFVIAUXQUYGUXFUYFUYFDHYRYSYTUXRUYFGUXMWPUJZUWQUQURZUXNUXRUY
      FUYEFUWSUPZMUPZUIUJZUWQUQURZVWBUXRUYFVWDLUQURZVWFUXGVWGUXQAVWGDHAVUBVW
      GDHUSZAFVVOUMVUBVWHVEAFUYKVVOAUYTUYKFUHAVUBFFEUJZGUQURZFUYTUMUFAVWIXJG
      UQAVVCVUBVWIXJVLVVEUFFEOUUAUUBAGUGUUCUUDUYOVWJCFOUYMFVLZUYNVWIGUQUYMFF
      EVMVNYOUUEUUFVVTUUGVVNVWHCFOVWKVVMVWGDHVWKVVLVWDLUQUYMFMUWSYNVNYFYOVTU
      UHUUIUUJUXRUYEULUMZVWDULUMZLULUMZVWNUYFVWGVEVWFVIUXRNWBUMZUYDNYHUPZUMZ
      VWLUBUXROVWPUYBUWSUXGOVWPUWSUUKZUXQUXGVWRUWSUULUXHUUMKUUNUPUMVFNUUOUPZ
      UUPUPZUUNUPUSZUXGUWSINUUQUJZUMZVWRVXAVEZAHVXBUWSUCUURZVXCUWSKVWTUUSUJU
      MZVXDVXBEVWSUWSIKVWTNSVWSWKZTVWTWKZVXBWKZVUEUBUUTKOUVAUPUMZVWTVWPUVAUP
      UMZVXFVXDYCVVCVXJVVEEKOTUVBWEVWOVWSVWPWRUPUMVXKUBVWSNVWPVWPWKZVXGUVCVW
      SVWTVWPVXHUVBXDVFUWSKVWTOVWPUVDUVEVTYLUVFZUUJZVUOUVGZUYDNMVWPVXLRXQUUB
      ZUXRVWOVWCVWPUMZVWMUBUXROVWPFUWSVXNVUGUVGZVWCNMVWPVXLRXQUUBZAVWNUXFUXQ
      ALUEUVHWAZVXTUYEVWDLLUVIUVJUVKUXRVWAVWEUQURZVWFVWBUXRUYDVWCNWQUPZUJZMU
      PZVWAVWEUQUXRVYDGUXLNVJUPZUJZMUPZVWAUXRVYCVYFMUXRVVAUWSUPZUXTUWSUPZVYC
      VYFUXRVVAUXTUWSVVHXHUXRVUAVWOUWSINUVLUJZUMZUYCVUBVYHVYCVLVUFVWOUXRUBWF
      ZUXGVYKUXQUXGVXCVYKVXEVUAVWOVXCVYKVUEUBVXBUWSIVYJNVYJWKZVXIUVMUVNYLUUJ
      ZVUOVUGUYBFUWSIVYJVUTVYBNOQVVFVYBWKZVYMUVOUVPUXRVUAVWOVYKVUHUXQVYIVYFV
      LVUFVYLVYNVUJVUKGUXHUXSVYEUWSIVYJNOQVULVYEWKZVYMUVQUVPUVRXHUXRVWOVVIUX
      LVWPUMZVYGVWAVLVYLVVJUXGOVWPUXHUWSVXMUVSZGUXLVYENMVWPVXLVYPRXLWMXMUXRV
      WOVWQVXQVYDVWEUQURVYLVXOVXRUYDVWCNVYBMVWPVXLVYORUVTWMUWAUXRVWAULUMVWEU
      LUMUWQULUMZVYAVWFVEVWBVIUXRGUXMUXRGVUIVDUXRVWOVYQUXMULUMUBVYRUXLNMVWPV
      XLRXQUUBZUWBUXRUYEVWDVXPVXSUWCAVYSUXFUXQAUWQUXDVDWAZVWAVWEUWQUWDWMUWEU
      WFUXRUXMUWQGVYTWUAVUIUWGUWHUWFUWIUWFUWJUXGVWRUWRUWKUMZUXBUXPYCVXMAWUBU
      XFAUWRUXEUWLUUJVFUWRUWSIUXIMUWTNOVWPQVXLVVGRUWTWKVUEUBUWMUWNUWOUWJPUXA
      UWRDUQULHUWPUWN $.
  $}

  ${
    $d D n $.
    $d D r $.
    $d D t $.
    $d D x $.
    $d D z $.
    $d J k $.
    $d J n $.
    $d J t $.
    $d J x $.
    $d J y $.
    $d N c $.
    $d N d $.
    $d N k $.
    $d N m $.
    $d N n $.
    $d N r $.
    $d N t $.
    $d N u $.
    $d N x $.
    $d N y $.
    $d N z $.
    $d T c $.
    $d T d $.
    $d T k $.
    $d T m $.
    $d T n $.
    $d T r $.
    $d T t $.
    $d T u $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U c $.
    $d U d $.
    $d U n $.
    $d U r $.
    $d U t $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d W d $.
    $d W n $.
    $d W r $.
    $d W x $.
    $d W y $.
    $d X c $.
    $d X d $.
    $d X k $.
    $d X m $.
    $d X n $.
    $d X r $.
    $d X t $.
    $d X x $.
    $d X y $.
    $d X z $.
    $d c d $.
    $d c k $.
    $d c m $.
    $d c ph $.
    $d c t $.
    $d c u $.
    $d c x $.
    $d c z $.
    $d d k $.
    $d d m $.
    $d d n $.
    $d d ph $.
    $d d r $.
    $d d t $.
    $d d u $.
    $d d x $.
    $d d y $.
    $d d z $.
    $d k m $.
    $d k n $.
    $d k ph $.
    $d k t $.
    $d k u $.
    $d k x $.
    $d k y $.
    $d k z $.
    $d m n $.
    $d m r $.
    $d m t $.
    $d m u $.
    $d m x $.
    $d m y $.
    $d m z $.
    $d n ph $.
    $d n r $.
    $d n t $.
    $d n u $.
    $d n x $.
    $d n y $.
    $d n z $.
    $d ph r $.
    $d ph t $.
    $d ph x $.
    $d ph y $.
    $d r t $.
    $d r u $.
    $d r x $.
    $d r y $.
    $d r z $.
    $d t u $.
    $d t x $.
    $d t y $.
    $d t z $.
    $d u x $.
    $d u y $.
    $d u z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xcubthlem3.1 $e |- X = ( Base ` U ) $.
    xcubthlem3.2 $e |- N = ( norm ` W ) $.
    xcubthlem3.3 $e |- D = ( NDist ` U ) $.
    xcubthlem3.4 $e |- J = ( MetOpen ` D ) $.
    xcubthlem3.5 $e |- U e. BanC $.
    xcubthlem3.6 $e |- W e. NVecC $.
    xcubthlem3.7 $e |- ( ph -> T C_ ( U BLinC W ) ) $.
    $( Lemma for ~ xcubth . Prove the reverse implication, using ~ xcnmblolbi .
      (Contributed by Mario Carneiro, 11-Jan-2014.) Prepared with AI assistance
      from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xcubthlem3 $p |- ( ph -> ( A. x e. X E. c e. RR A. t e. T ( N ` ( t ` x ) )
      <_ c <-> E. d e. RR A. t e. T ( ( U BallNorm W ) ` t ) <_ d ) ) $=
    ( cv cfv cle wbr wral cr wrex cxcballnorm co vz vu wceq fveq1 fveq2d breq1d
      cbvralvw breq2 ralbidv bitrid cbvrexvw 2fveq3 rexralbidv wa vy.tru vr
      crab vn vm cn cmpt wss crp vk cxcblinc adantr bilani cbvrabv rabbidv
      eqtrid cbvmptv xcubthlem1 wcel ad3antrrr simplrl simplrr simprl simprr
      xcubthlem2 expr rexlimdva rexlimdvva mpd ex biimtrrid cnm cmul simpr
      cxcnvecc cxcbanc xcbnnv ax-mp eqid xcnvcl mpan remulcl syl2an cbs wf
      sselda adantlr ad2ant2r xcblof mp3an12 syl simplr ffvelcdmd cxr cmnf clt
      xcnmoxr simpllr xcnmogtmnf xrre syl22anc ad2antlr syl2anc xcnmblolbi cc0
      xcnvge0 jca lemul1a syl31anc letrd ralimdva brralrspcev syl6an ralrimdva
      impbid )
      ABTZCTZUAZHUAZKTZUBUCZCEUDKUEUFZBJUDZYSFIUGUHZUAZLTZUBUCZCEUDZLUEUFZUU
      EUITZUJTZUAZHUAZUUHUBUCZUJEUDZLUEUFZUIJUDZAUUKUURUUDUIJBUURUULYSUAZHUA
      ZUUBUBUCZCEUDZKUEUFUULYRUKZUUDUUQUVCLUEKUUQUVAUUHUBUCZCEUDUUHUUBUKZUVC
      UUPUVEUJECUUMYSUKZUUOUVAUUHUBUVGUUNUUTHUULUUMYSULUMUNUOUVFUVEUVBCEUUHU
      UBUVAUBUPUQURUSUVDUVBUUCKUEECUVDUVAUUAUUBUBUULYRHYSUTUNVAURUOZAUUSUUKA
      UUSVBZVCTZUULDUHVDTZUBUCUIJVEVFTZVGVHUUHUUMUAZHUAZVGTZUBUCZUJEUDZLJVEZ
      VIZUAVJZVDVKUFZVCJUFVFVHUFUUKUVIBUVSVCUICDEFVLVFGHIJVDKMNOPQRAEFIVMUHZ
      VJZUUSSVNUUSUUEAUVHVOVGVHUVRVLUVAVLTZUBUCZCEUDZUIJVEZUVOUWDUKZUVRUVAUV
      OUBUCZCEUDZUIJVEUWGUVQUWJLJUIUVQUUHYSUAZHUAZUVOUBUCZCEUDUUHUULUKZUWJUV
      PUWMUJECUVGUVNUWLUVOUBUVGUVMUWKHUUHUUMYSULUMUNUOUWNUWMUWICEUWNUWLUVAUV
      OUBUUHUULHYSUTUNUQURVPUWHUWJUWFUIJUWHUWIUWECEUVOUWDUVAUBUPUQVQVRVSZVTU
      VIUWAUUKVFVHJVCUVIUVLVHWAZUVJJWAZVBZVBZUVTUUKVDVKUWSUVKVKWAZUVTUUKUWSU
      WTUVTVBZVBUVSUICDUVJUVKEFVLGUVLHIJLMNOPQRAUWCUUSUWRUXASWBUWOUVIUWPUWQU
      XAWCUVIUWPUWQUXAWDUWSUWTUVTWEUWSUWTUVTWFWGWHWIWJWKWLWMAUUJUUELUEAUUHUE
      WAZVBZUUJUUDBJUXCYRJWAZVBZUUHYRFWNUAZUAZWOUHZUEWAZUUJUUAUXHUBUCZCEUDUU
      DUXCUXBUXGUEWAZUXIUXDAUXBWPFWQWAZUXDUXKFWRWAUXLQFWSWTZYRFUXFJMUXFXAZXB
      XCZUUHUXGXDXEZUXEUUIUXJCEUXEYSEWAZUUIUXJUXEUXQUUIVBZVBZUUAUUGUXGWOUHZU
      XHUXSYTIXFUAZWAZUUAUEWAZUXSJUYAYRYSUXSYSUWBWAZJUYAYSXGZUXCUXQUYDUXDUUI
      AUXQUYDUXBAEUWBYSSXHXIXJZUXLIWQWAZUYDUYEUXMRUWBYSFIJUYAMUYAXAZUWBXAZXK
      XLXMZUXCUXDUXRXNZXOUYGUYBUYCRYTIHUYAUYHNXBXCXMUXSUUGUEWAZUXKUXTUEWAUXS
      UUGXPWAZUXBXQUUGXRUCZUUIUYLUXSUYEUYMUYJUXLUYGUYEUYMUXMRYSFUUFIJUYAMUYH
      UUFXAZXSXLXMAUXBUXDUXRXTZUXSUYEUYNUYJUXLUYGUYEUYNUXMRYSFUUFIJUYAMUYHUY
      OYAXLXMUXEUXQUUIWFZUUGUUHYBYCZUXDUXKUXCUXRUXOYDUUGUXGXDYEUXEUXIUXRUXPV
      NUXSUYDUXDUUAUXTUBUCUYFUYKYRUWBYSFUXFHUUFIJMUXNNUYOUYIUXMRYFYEUXSUYLUX
      BUXKYGUXGUBUCZVBZUUIUXTUXHUBUCUYRUYPUXDUYTUXCUXRUXDUXKUYSUXOUXLUXDUYSU
      XMYRFUXFJMUXNYHXCYIYDUYQUUGUUHUXGYJYKYLWHYMKUUAUXHCUBUEEYNYOYPWIYQ $.
  $}

  ${
    $d T c $.
    $d T d $.
    $d T t $.
    $d T x $.
    $d U c $.
    $d U d $.
    $d U t $.
    $d U x $.
    $d W c $.
    $d W d $.
    $d W t $.
    $d W x $.
    $d X x $.
    $d c d $.
    $d c t $.
    $d c x $.
    $d d t $.
    $d d x $.
    $d t x $.
    xcubth.1 $e |- X = ( Base ` U ) $.
    xcubth.2 $e |- N = ( norm ` W ) $.
    xcubth.3 $e |- M = ( U BallNorm W ) $.
    $( Uniform Boundedness Theorem, also called the Banach-Steinhaus Theorem.
      Let ` T ` be a collection of bounded linear operators on a Banach space.
      If, for every vector ` x ` , the norms of the operators' values are
      bounded, then the operators' norms are also bounded. Theorem 4.7-3 of
      [Kreyszig] p. 249. See also ~
      http://en.wikipedia.org/wiki/Uniform_boundedness_principle . (Contributed
      by NM, 7-Nov-2007.) (Proof shortened by Mario Carneiro, 11-Jan-2014.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcubth $p |- ( ( U e. BanC /\ W e. NVecC /\ T C_ ( U BLinC W ) ) -> ( A. x
      e. X E. c e. RR A. t e. T ( N ` ( t ` x ) ) <_ c <-> E. d e. RR A. t e. T
      ( M ` t ) <_ d ) ) $=
    ( cxcbanc wcel cxcnvecc cxcblinc co wss cv cfv cle wbr wral cr wrex wb wi
      ccnfld crglmod cif cbs cxcballnorm cnm wceq oveq1 sseq2d fveq2 eqtrid
      raleqdv fveq1d breq1d rexralbidv bibi12d imbi12d oveq2 ralbidv cxcndist
      cmopn eqid xccnbn elimel xcelimnvu id xcubthlem3 dedth2h 3impia )
      DNOZGPOZCDGQRZSZATBTZUAZFUAZITZUBUCZBCUDIUEUFZAHUDZWBEUAZJTZUBUCZBCUDJUEU
      FZUGZVRVSWAWMUHCVRDUIUJUAZUKZGQRZSZWGAWOULUAZUDZWBWOGUMRZUAZWJUBUCZBCUDJU
      EUFZUGZUHCWOVSGWNUKZQRZSZWCXEUNUAZUAZWEUBUCZBCUDIUEUFZAWRUDZWBWOXEUMRZUAZ
      WJUBUCZBCUDJUEUFZUGZUHDGWNWNDWOUOZWAWQWMXDXRVTWPCDWOGQUPUQXRWHWSWLXCXRWGA
      HWRXRHDULUAWRKDWOULURUSUTXRWKXBJUECBXRWIXAWJUBXRWBEWTXREDGUMRWTMDWOGUMUPU
      SVAVBVCVDVEGXEUOZWQXGXDXQXSWPXFCGXEWOQVFUQXSWSXLXCXPXSWGXKAWRXSWFXJIUECBX
      SWDXIWEUBXSWCFXHXSFGUNUAXHLGXEUNURUSVAVBVCVGXSXBXOJUECBXSXAXNWJUBXSWBWTXM
      GXEWOUMVFVAVBVCVDVEXGABWOVHUAZCWOXTVIUAZXHXEWRIJWRVJXHVJXTVJYAVJDWNNWNWNV
      JVKVLGVMXGVNVOVPVQ $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Nearest vectors in complete linear subspaces
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d .- x $.
    $d .- y $.
    $d A x $.
    $d A y $.
    $d N x $.
    $d N y $.
    $d U x $.
    $d U y $.
    $d X x $.
    $d X y $.
    $d Y x $.
    $d Y y $.
    $d ph x $.
    $d ph y $.
    $d x y $.
    xcminvec.1 $e |- X = ( Base ` U ) $.
    xcminvec.2 $e |- .- = ( -g ` U ) $.
    xcminvec.3 $e |- N = ( norm ` U ) $.
    xcminvec.4 $e |- ( ph -> U e. CPreHil ) $.
    xcminvec.5 $e |- ( ph -> Y e. ( LSubSp ` U ) ) $.
    xcminvec.6 $e |- ( ph -> ( U |`s Y ) e. Ban ) $.
    xcminvec.7 $e |- ( ph -> A e. X ) $.
    $( Every vector has a unique nearest point in a linear subspace whose
      induced structure is Banach. Apply ~ minvec using ~ bncms . Prepared with
      AI assistance from OpenAI Codex. (Contributed by Owen Orger,
      12-Dec-2026.) $)
    xcminvec $p |- ( ph -> E! x e. Y A. y e. Y ( N ` ( A .- x ) ) <_ ( N ` ( A
      .- y ) ) ) $=
    wph vx.wal cA.wceq vy.tru cU c.mi cN cX cY xcminvec.1 xcminvec.2 xcminvec.3
      xcminvec.4 xcminvec.5 wph cU cY cress co cbn wcel cU cY cress co ccms
      wcel xcminvec.6 cU cY cress co bncms syl xcminvec.7 minvec $.
  $}


$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Complex Hilbert spaces
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    xhlscal.1 $e |- W e. CHil $.
    xhlscal.2 $e |- F = ( Scalar ` W ) $.
    xhlscal.3 $e |- K = ( Base ` F ) $.
    $( The scalar carrier is either the real or the complex numbers. See ~ hlpr
      . Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xhlscal $p |- K e. { RR , CC } $=
    cW chl wcel cK cr cc cpr wcel xhlscal.1 cF cK cW xhlscal.2 xhlscal.3 hlpr
      ax-mp $.
  $}

  ${
    xhlhil.1 $e |- W e. CHil $.
    $( A complete subcomplex inner product space has the projection property.
      See ~ hlhil . Prepared with AI assistance from OpenAI Codex. (Contributed
      by Owen Orger, 12-Dec-2026.) $)
    xhlhil $p |- W e. Hil $=
    cW chl wcel cW chil wcel xhlhil.1 cW hlhil ax-mp $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Completeness and the parallelogram law
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $c HilC $.
    $( Syntax for ` HilC ` . $)
    cxchilc $a class HilC $.
  ${
    $( Complete normed complex modules satisfying the parallelogram law, with
      inner product determined by the norm. Prepared with AI assistance from
      OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.) $)
    df-xchilc $a |- HilC = ( BanC i^i ParaC ) $.
  $}

  ${
    $( The predicate "is a complex Hilbert space." A Hilbert space is a Banach
      space which is also an inner product space, i.e. whose norm satisfies the
      parallelogram law. (Contributed by Steve Rodriguez, 28-Apr-2007.)
      Prepared with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xcishlo $p |- ( U e. HilC <-> ( U e. BanC /\ U e. ParaC ) ) $=
    ( cxcbanc cxcparac cxchilc df-xchilc elin2 )
      ABCDEF $.
  $}

  ${
    $( Every complex Hilbert space is a complex Banach space. (Contributed by
      Steve Rodriguez, 28-Apr-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlobn $p |- ( U e. HilC -> U e. BanC ) $=
    ( cxchilc wcel cxcbanc cxcparac xcishlo simplbi )
      ABCADCAECAFG $.
  $}

  ${
    $( Every complex Hilbert space is an inner product space (also called a
      pre-Hilbert space). (Contributed by NM, 28-Apr-2007.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlph $p |- ( U e. HilC -> U e. ParaC ) $=
    ( cxchilc wcel cxcbanc cxcparac xcishlo simprbi )
      ABCADCAECAFG $.
  $}

  ${
    $( Every complex Hilbert space is a normed complex vector space.
      (Contributed by NM, 17-Mar-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlnv $p |- ( U e. HilC -> U e. NVecC ) $=
    ( cxchilc wcel cxcbanc cxcnvecc xchlobn xcbnnv syl )
      ABCADCAECAFAGH $.
  $}

  ${
    $( Every complex Hilbert space is a complex vector space. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xchlvc $p |- ( U e. HilC -> U e. CVec ) $=
    cU cxchilc wcel cU cxcnvecc wcel cU ccvs wcel cU xchlnv cU xcnvvc syl $.
  $}


  ${
    xchlnvi.1 $e |- U e. HilC $.
    $( Every complex Hilbert space is a normed complex vector space.
      (Contributed by NM, 6-Jun-2008.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlnvi $p |- U e. NVecC $=
    ( cxchilc wcel cxcnvecc xchlnv ax-mp )
      ACDAEDBAFG $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Hilbert space laws derived from the norm characterization
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xchlcmet.1 $e |- X = ( Base ` U ) $.
    xchlcmet.2 $e |- D = ( NDist ` U ) $.
    $( The induced metric on a complex Hilbert space is complete. (Contributed
      by NM, 8-Sep-2007.) Prepared with AI assistance from OpenAI Codex.
      (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlcmet $p |- ( U e. HilC -> D e. ( CMet ` X ) ) $=
    ( cxchilc wcel cxcbanc ccmet cfv xchlobn xccbncms syl )
      BFGBHGACIJGBKABCDELM $.
  $}

  ${
    xchlmet.1 $e |- X = ( Base ` U ) $.
    xchlmet.2 $e |- D = ( NDist ` U ) $.
    $( The induced metric on a complex Hilbert space. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlmet $p |- ( U e. HilC -> D e. ( Met ` X ) ) $=
    ( cxchilc wcel ccmet cfv cmet xchlcmet cmetmet syl )
      BFGACHIGACJIGABCDEKACLM $.
  $}

  ${
    xchlpar2.1 $e |- X = ( Base ` U ) $.
    xchlpar2.2 $e |- G = ( +g ` U ) $.
    xchlpar2.3 $e |- M = ( -g ` U ) $.
    xchlpar2.4 $e |- N = ( norm ` U ) $.
    $( The parallelogram law satisfied by Hilbert space vectors. (Contributed
      by Steve Rodriguez, 28-Apr-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlpar2 $p |- ( ( U e. HilC /\ A e. X /\ B e. X ) -> ( ( ( N ` ( A G B ) )
      ^ 2 ) + ( ( N ` ( A M B ) ) ^ 2 ) ) = ( 2 x. ( ( ( N ` A ) ^ 2 ) + ( ( N
      ` B ) ^ 2 ) ) ) ) $=
    ( cxchilc wcel cxcparac co cfv c2 cexp caddc cmul wceq xchlph xcphpar2
      syl3an1 )
      CLMCNMAGMBGMABDOFPQROABEOFPQROSOQAFPQROBFPQROSOTOUACUBABCDEFGHIJKUCUD $.
  $}

  ${
    xchlpar.1 $e |- X = ( Base ` U ) $.
    xchlpar.2 $e |- G = ( +g ` U ) $.
    xchlpar.3 $e |- S = ( .s ` U ) $.
    xchlpar.4 $e |- N = ( norm ` U ) $.
    $( The parallelogram law satisfied by Hilbert space vectors. (Contributed
      by Steve Rodriguez, 28-Apr-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlpar $p |- ( ( U e. HilC /\ A e. X /\ B e. X ) -> ( ( ( N ` ( A G B ) )
      ^ 2 ) + ( ( N ` ( A G ( -u 1 S B ) ) ) ^ 2 ) ) = ( 2 x. ( ( ( N ` A ) ^ 2
      ) + ( ( N ` B ) ^ 2 ) ) ) ) $=
    ( cxchilc wcel cxcparac co cfv c2 cexp c1 cneg caddc cmul wceq xchlph
      xcphpar syl3an1 )
      DLMDNMAGMBGMABEOFPQROASTBCOEOFPQROUAOQAFPQROBFPQROUAOUBOUCDUDABCDEFGHIJKU
      EUF $.
  $}

  ${
    xchladdf.1 $e |- X = ( Base ` U ) $.
    xchladdf.2 $e |- G = ( +f ` U ) $.
    $( Mapping for Hilbert space vector addition. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchladdf $p |- ( U e. HilC -> G : ( X X. X ) --> X ) $=
    ( cxchilc wcel cxcnvecc cxp wf xchlnv xcnvgf syl )
      AFGAHGCCICBJAKABCDELM $.
  $}

  ${
    xchlcom.1 $e |- X = ( Base ` U ) $.
    xchlcom.2 $e |- G = ( +g ` U ) $.
    $( Hilbert space vector addition is commutative. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlcom $p |- ( ( U e. HilC /\ A e. X /\ B e. X ) -> ( A G B ) = ( B G A )
      ) $=
    ( cxchilc wcel cxcnvecc co wceq xchlnv xcnvcom syl3an1 )
      CHICJIAEIBEIABDKBADKLCMABCDEFGNO $.
  $}

  ${
    xchlass.1 $e |- X = ( Base ` U ) $.
    xchlass.2 $e |- G = ( +g ` U ) $.
    $( Hilbert space vector addition is associative. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlass $p |- ( ( U e. HilC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( ( A G
      B ) G C ) = ( A G ( B G C ) ) ) $=
    ( cxchilc wcel cxcnvecc w3a co wceq xchlnv xcnvass sylan )
      DIJDKJAFJBFJCFJLABEMCEMABCEMEMNDOABCDEFGHPQ $.
  $}

  ${
    xchl0cl.1 $e |- X = ( Base ` U ) $.
    xchl0cl.2 $e |- Z = ( 0g ` U ) $.
    $( The Hilbert space zero vector. (Contributed by NM, 7-Sep-2007.) Prepared
      with AI assistance from OpenAI Codex. (Revised by Owen Orger,
      12-Dec-2026.) $)
    xchl0cl $p |- ( U e. HilC -> Z e. X ) $=
    ( cxchilc wcel cxcnvecc xchlnv xcnvzcl syl )
      AFGAHGCBGAIABCDEJK $.
  $}

  ${
    xchladdid.1 $e |- X = ( Base ` U ) $.
    xchladdid.2 $e |- G = ( +g ` U ) $.
    xchladdid.3 $e |- Z = ( 0g ` U ) $.
    $( Hilbert space addition with the zero vector. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchladdid $p |- ( ( U e. HilC /\ A e. X ) -> ( A G Z ) = A ) $=
    ( cxchilc wcel cxcnvecc co wceq xchlnv xcnv0rid sylan )
      BIJBKJADJAECLAMBNABCDEFGHOP $.
  $}

  ${
    xchlmulf.1 $e |- X = ( Base ` U ) $.
    xchlmulf.2 $e |- S = ( .sf ` U ) $.
    $( Mapping for Hilbert space scalar multiplication. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlmulf $p |- ( U e. HilC -> S : ( CC X. X ) --> X ) $=
    ( cxchilc wcel cxcnvecc cc cxp wf xchlnv xcnvsf syl )
      BFGBHGICJCAKBLABCDEMN $.
  $}

  ${
    xchlmulid.1 $e |- X = ( Base ` U ) $.
    xchlmulid.2 $e |- S = ( .s ` U ) $.
    $( Hilbert space scalar multiplication by one. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlmulid $p |- ( ( U e. HilC /\ A e. X ) -> ( 1 S A ) = A ) $=
    ( cxchilc wcel cxcnvecc c1 co wceq xchlnv xcnvsid sylan )
      CGHCIHADHJABKALCMABCDEFNO $.
  $}

  ${
    xchlmulass.1 $e |- X = ( Base ` U ) $.
    xchlmulass.2 $e |- S = ( .s ` U ) $.
    $( Hilbert space scalar multiplication associative law. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlmulass $p |- ( ( U e. HilC /\ ( A e. CC /\ B e. CC /\ C e. X ) ) -> ( (
      A x. B ) S C ) = ( A S ( B S C ) ) ) $=
    ( cxchilc wcel cxcnvecc cc w3a cmul co wceq xchlnv xcnvsass sylan )
      EIJEKJALJBLJCFJMABNOCDOABCDODOPEQABCDEFGHRS $.
  $}

  ${
    xchldi.1 $e |- X = ( Base ` U ) $.
    xchldi.2 $e |- G = ( +g ` U ) $.
    xchldi.3 $e |- S = ( .s ` U ) $.
    $( Hilbert space scalar multiplication distributive law. (Contributed by
      NM, 7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xchldi $p |- ( ( U e. HilC /\ ( A e. CC /\ B e. X /\ C e. X ) ) -> ( A S (
      B G C ) ) = ( ( A S B ) G ( A S C ) ) ) $=
    ( cxchilc wcel cxcnvecc cc w3a co wceq xchlnv xcnvdi sylan )
      EKLEMLANLBGLCGLOABCFPDPABDPACDPFPQERABCDEFGHIJST $.
  $}

  ${
    xchldir.1 $e |- X = ( Base ` U ) $.
    xchldir.2 $e |- G = ( +g ` U ) $.
    xchldir.3 $e |- S = ( .s ` U ) $.
    $( Hilbert space scalar multiplication distributive law. (Contributed by
      NM, 7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised
      by Owen Orger, 12-Dec-2026.) $)
    xchldir $p |- ( ( U e. HilC /\ ( A e. CC /\ B e. CC /\ C e. X ) ) -> ( ( A
      + B ) S C ) = ( ( A S C ) G ( B S C ) ) ) $=
    ( cxchilc wcel cxcnvecc cc w3a caddc co wceq xchlnv xcnvdir sylan )
      EKLEMLANLBNLCGLOABPQCDQACDQBCDQFQRESABCDEFGHIJTUA $.
  $}

  ${
    xchlmul0.1 $e |- X = ( Base ` U ) $.
    xchlmul0.2 $e |- S = ( .s ` U ) $.
    xchlmul0.3 $e |- Z = ( 0g ` U ) $.
    $( Hilbert space scalar multiplication by zero. (Contributed by NM,
      7-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlmul0 $p |- ( ( U e. HilC /\ A e. X ) -> ( 0 S A ) = Z ) $=
    ( cxchilc wcel cxcnvecc cc0 co wceq xchlnv xcnv0 sylan )
      CIJCKJADJLABMENCOABCDEFGHPQ $.
  $}

  ${
    xchlipf.1 $e |- X = ( Base ` U ) $.
    xchlipf.2 $e |- P = ( PolarC ` U ) $.
    $( Mapping for Hilbert space inner product. (Contributed by NM,
      19-Nov-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlipf $p |- ( U e. HilC -> P : ( X X. X ) --> CC ) $=
    ( cxchilc wcel cxcnvecc cxp cc wf xchlnv xcipf syl )
      BFGBHGCCIJAKBLABCDEMN $.
  $}

  ${
    xchlipcj.1 $e |- X = ( Base ` U ) $.
    xchlipcj.2 $e |- P = ( PolarC ` U ) $.
    $( Conjugate law for Hilbert space inner product. (Contributed by NM,
      8-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlipcj $p |- ( ( U e. HilC /\ A e. X /\ B e. X ) -> ( A P B ) = ( * ` ( B
      P A ) ) ) $=
    ( cxchilc wcel w3a co ccj cfv wceq cxcnvecc xchlnv xcdipcj syl3an1 3com23
      eqcomd )
      DHIZAEIZBEIZJBACKLMZABCKZUAUCUBUDUENZUADOIUCUBUFDPBACDEFGQRST $.
  $}

  ${
    xchlipdir.1 $e |- X = ( Base ` U ) $.
    xchlipdir.2 $e |- G = ( +g ` U ) $.
    xchlipdir.3 $e |- P = ( PolarC ` U ) $.
    $( Distributive law for Hilbert space inner product. (Contributed by NM,
      8-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlipdir $p |- ( ( U e. HilC /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( ( A
      G B ) P C ) = ( ( A P C ) + ( B P C ) ) ) $=
    ( cxchilc wcel cxcparac w3a co caddc wceq xchlph xcdipdir sylan )
      EKLEMLAGLBGLCGLNABFOCDOACDOBCDOPOQERABCDEFGHIJST $.
  $}

  ${
    xchlipass.1 $e |- X = ( Base ` U ) $.
    xchlipass.2 $e |- S = ( .s ` U ) $.
    xchlipass.3 $e |- P = ( PolarC ` U ) $.
    $( Associative law for Hilbert space inner product. (Contributed by NM,
      8-Sep-2007.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchlipass $p |- ( ( U e. HilC /\ ( A e. CC /\ B e. X /\ C e. X ) ) -> ( ( A
      S B ) P C ) = ( A x. ( B P C ) ) ) $=
    ( cxchilc wcel cxcparac cc w3a co cmul wceq xchlph xcdipass sylan )
      FKLFMLANLBGLCGLOABEPCDPABCDPQPRFSABCDEFGHIJTUA $.
  $}

  ${
    xchlipgt0.1 $e |- X = ( Base ` U ) $.
    xchlipgt0.2 $e |- Z = ( 0g ` U ) $.
    xchlipgt0.3 $e |- P = ( PolarC ` U ) $.
    $( The inner product of a Hilbert space vector by itself is positive.
      (Contributed by NM, 8-Sep-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlipgt0 $p |- ( ( U e. HilC /\ A e. X /\ A =/= Z ) -> 0 < ( A P A ) ) $=
    ( cxchilc wcel cxcnvecc wne cc0 co clt wbr xchlnv w3a cnm cfv c2 cexp cr
      eqid xcnvcl 3adant3 wa wceq xcnvz biimpd necon3d 3impia sqgt0d xcipidsq
      breqtrrd syl3an1 )
      CIJCKJZADJZAELZMAABNZOPCQUQURUSRZMACSTZTZUAUBNZUTOVAVCUQURVCUCJUSACVBDFVB
      UDZUEUFUQURUSVCMLUQURUGZVCMAEVFVCMUHAEUHACVBDEFGVEUIUJUKULUMUQURUTVDUHUSA
      BCVBDFVEHUNUFUOUP $.
  $}

  ${
    xchlcompl.1 $e |- D = ( NDist ` U ) $.
    xchlcompl.2 $e |- J = ( MetOpen ` D ) $.
    $( Completeness of a Hilbert space. (Contributed by NM, 8-Sep-2007.)
      (Revised by Mario Carneiro, 9-May-2014.) Prepared with AI assistance from
      OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchlcompl $p |- ( ( U e. HilC /\ F e. ( Cau ` D ) ) -> F e. dom ( ~~>t ` J
      ) ) $=
    ( cxchilc wcel cbs cfv ccmet ccau clm cdm eqid xchlcmet cmetcau sylan )
      BGHABIJZKJHCALJHCDMJNHABSSOEPACDSFQR $.
  $}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Complex Hilbert spaces with a specified inner product
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    xhfullnv.1 $e |- W e. CHil $.
    xhfullnv.2 $e |- F = ( Scalar ` W ) $.
    xhfullnv.3 $e |- CC = ( Base ` F ) $.
    $( A Hilbert space with all complex scalars is a normed complex module.
      Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xhfullnv $p |- W e. NVecC $=
    cW cxcnvecc wcel cW cnlm cclm cin wcel cW csca cfv ccnfld wceq cW cnlm cclm
      cin wcel cW cnlm wcel cW cclm wcel cW ccph wcel cW cnlm wcel cW chl wcel
      cW ccph wcel xhfullnv.1 cW hlcph ax-mp cW cphnlm ax-mp cW ccph wcel cW
      cclm wcel cW chl wcel cW ccph wcel xhfullnv.1 cW hlcph ax-mp cW cphclm
      ax-mp cW cnlm cclm elin mpbir2an cW csca cfv cF ccnfld cF cW csca cfv
      xhfullnv.2 eqcomi cF ccnfld cc cress co ccnfld cW cclm wcel cF ccnfld cc
      cress co wceq cW ccph wcel cW cclm wcel cW chl wcel cW ccph wcel
      xhfullnv.1 cW hlcph ax-mp cW cphclm ax-mp cF cc cW xhfullnv.2 xhfullnv.3
      clmsca ax-mp ccnfld crg wcel ccnfld cc cress co ccnfld wceq cnring cc
      ccnfld crg cnfldbas ressid ax-mp eqtri eqtri cW xcisnv mpbir2an $.
  $}

  ${
    $d V y $.
    $d W x $.
    $d W y $.
    $d x y $.
    xhfullpar.1 $e |- W e. CHil $.
    xhfullpar.2 $e |- F = ( Scalar ` W ) $.
    xhfullpar.3 $e |- CC = ( Base ` F ) $.
    xhfullpar.4 $e |- V = ( Base ` W ) $.
    xhfullpar.5 $e |- .+ = ( +g ` W ) $.
    xhfullpar.6 $e |- .x. = ( .s ` W ) $.
    xhfullpar.7 $e |- .- = ( -g ` W ) $.
    xhfullpar.8 $e |- N = ( norm ` W ) $.
    $( The norm of a complex Hilbert space satisfies the parallelogram
      criterion. Prepared with AI assistance from OpenAI Codex. (Contributed by
      Owen Orger, 12-Dec-2026.) $)
    xhfullpar $p |- W e. ParaC $=
    cW cxcparac wcel cW cxcnvecc wcel vx.wal cv vy.tru cv c.pl co cN cfv c2
      cexp co vx.wal cv c1 cneg vy.tru cv c.x co c.pl co cN cfv c2 cexp co
      caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc
      co cmul co wceq vy.tru cV wral vx.wal cV wral cF cW xhfullpar.1
      xhfullpar.2 xhfullpar.3 xhfullnv vx.wal cv vy.tru cv c.pl co cN cfv c2
      cexp co vx.wal cv c1 cneg vy.tru cv c.x co c.pl co cN cfv c2 cexp co
      caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc
      co cmul co wceq vx.wal cV cV vy.tru vx.wal cv cV wcel vy.tru cv cV wcel
      wa vx.wal cv vy.tru cv c.pl co cN cfv c2 cexp co vx.wal cv vy.tru cv c.mi
      co cN cfv c2 cexp co caddc co vx.wal cv vy.tru cv c.pl co cN cfv c2 cexp
      co vx.wal cv c1 cneg vy.tru cv c.x co c.pl co cN cfv c2 cexp co caddc co
      c2 vx.wal cv cN cfv c2 cexp co vy.tru cv cN cfv c2 cexp co caddc co cmul
      co vx.wal cv cV wcel vy.tru cv cV wcel wa vx.wal cv vy.tru cv c.mi co cN
      cfv c2 cexp co vx.wal cv c1 cneg vy.tru cv c.x co c.pl co cN cfv c2 cexp
      co vx.wal cv vy.tru cv c.pl co cN cfv c2 cexp co caddc vx.wal cv cV wcel
      vy.tru cv cV wcel wa vx.wal cv vy.tru cv c.mi co cN cfv vx.wal cv c1 cneg
      vy.tru cv c.x co c.pl co cN cfv c2 cexp vx.wal cv cV wcel vy.tru cv cV
      wcel wa vx.wal cv vy.tru cv c.mi co vx.wal cv c1 cneg vy.tru cv c.x co
      c.pl co cN cW cxcnvecc wcel vx.wal cv cV wcel vy.tru cv cV wcel vx.wal cv
      vy.tru cv c.mi co vx.wal cv c1 cneg vy.tru cv c.x co c.pl co wceq cF cW
      xhfullpar.1 xhfullpar.2 xhfullpar.3 xhfullnv vx.wal cv vy.tru cv c.x cW
      c.pl c.mi cV xhfullpar.4 xhfullpar.5 xhfullpar.6 xhfullpar.7 xcnvmval
      mp3an1 fveq2d oveq1d oveq2d cW ccph wcel vx.wal cv cV wcel vy.tru cv cV
      wcel vx.wal cv vy.tru cv c.pl co cN cfv c2 cexp co vx.wal cv vy.tru cv
      c.mi co cN cfv c2 cexp co caddc co c2 vx.wal cv cN cfv c2 cexp co vy.tru
      cv cN cfv c2 cexp co caddc co cmul co wceq cW chl wcel cW ccph wcel
      xhfullpar.1 cW hlcph ax-mp vx.wal cv vy.tru cv c.pl c.mi cN cV cW
      xhfullpar.4 xhfullpar.5 xhfullpar.7 xhfullpar.8 nmpar mp3an1 eqtr3d rgen2
      vx.wal vy.tru c.x cW c.pl cN cV xhfullpar.4 xhfullpar.5 xhfullpar.6
      xhfullpar.8 xcispar mpbir2an $.
  $}

  ${
    xhfullbn.1 $e |- W e. CHil $.
    xhfullbn.2 $e |- F = ( Scalar ` W ) $.
    xhfullbn.3 $e |- CC = ( Base ` F ) $.
    xhfullbn.4 $e |- V = ( Base ` W ) $.
    $( The norm metric of a complex Hilbert space is complete. Prepared with AI
      assistance from OpenAI Codex. (Contributed by Owen Orger, 12-Dec-2026.)
      $)
    xhfullbn $p |- W e. BanC $=
    cW cxcbanc wcel cW cxcnvecc wcel cW cxcndist cfv cV ccmet cfv wcel cF cW
      xhfullbn.1 xhfullbn.2 xhfullbn.3 xhfullnv cW ccms wcel cW cxcndist cfv cV
      ccmet cfv wcel cW chl wcel cW ccms wcel xhfullbn.1 cW hlcms ax-mp cW
      cxcndist cfv cW cV xhfullbn.4 cW cxcnvecc wcel cW cxcndist cfv cW cds cfv
      cV cV cxp cres wceq cF cW xhfullbn.1 xhfullbn.2 xhfullbn.3 xhfullnv cW
      cxcndist cfv cW cV xhfullbn.4 cW cxcndist cfv eqid xcimsres ax-mp cmscmet
      ax-mp cW cxcndist cfv cW cV xhfullbn.4 cW cxcndist cfv eqid xciscbn
      mpbir2an $.
  $}

  ${
    xhfull.1 $e |- W e. CHil $.
    xhfull.2 $e |- F = ( Scalar ` W ) $.
    xhfull.3 $e |- CC = ( Base ` F ) $.
    $( A complex Hilbert space satisfies the norm characterization of ~ xcishlo
      . Prepared with AI assistance from OpenAI Codex. (Contributed by Owen
      Orger, 12-Dec-2026.) $)
    xhfull $p |- W e. HilC $=
    cW cxchilc wcel cW cxcbanc wcel cW cxcparac wcel cF cW cbs cfv cW xhfull.1
      xhfull.2 xhfull.3 cW cbs cfv eqid xhfullbn cW cplusg cfv cW cvsca cfv cF
      cW csg cfv cW cnm cfv cW cbs cfv cW xhfull.1 xhfull.2 xhfull.3 cW cbs cfv
      eqid cW cplusg cfv eqid cW cvsca cfv eqid cW csg cfv eqid cW cnm cfv eqid
      xhfullpar cW xcishlo mpbir2an $.
  $}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  The complex line as a Hilbert space
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)


  ${
    xccnchl.1 $e |- U = ( ringLMod ` CCfld ) $.
    $( The set of complex numbers is a complex Hilbert space. (Contributed by
      Steve Rodriguez, 28-Apr-2007.) Prepared with AI assistance from OpenAI
      Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xccnchl $p |- U e. HilC $=
    ( cxchilc wcel cxcbanc cxcparac xccnbn xccncph xcishlo mpbir2an )
      ACDAEDAFDABGABHAIJ $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  The Hellinger-Toeplitz theorem
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d F w $.
    $d F y $.
    $d K w $.
    $d K x $.
    $d K y $.
    $d K z $.
    $d N w $.
    $d N y $.
    $d N z $.
    $d P w $.
    $d P z $.
    $d T w $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U w $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d W w $.
    $d W x $.
    $d W y $.
    $d W z $.
    $d X w $.
    $d X x $.
    $d X y $.
    $d X z $.
    $d ph w $.
    $d ph x $.
    $d ph y $.
    $d ph z $.
    $d w x $.
    $d w y $.
    $d w z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xchtthlem.1 $e |- X = ( Base ` U ) $.
    xchtthlem.2 $e |- P = ( PolarC ` U ) $.
    xchtthlem.3 $e |- L = ( U LinC U ) $.
    xchtthlem.4 $e |- B = ( U BLinC U ) $.
    xchtthlem.5 $e |- N = ( norm ` U ) $.
    xchtthlem.6 $e |- U e. HilC $.
    xchtthlem.7 $e |- W = ( ringLMod ` CCfld ) $.
    xchtthlem.8 $e |- ( ph -> T e. L ) $.
    xchtthlem.9 $e |- ( ph -> A. x e. X A. y e. X ( x P ( T ` y ) ) = ( ( T ` x
      ) P y ) ) $.
    xchtthlem.10 $e |- F = ( z e. X |-> ( w e. X |-> ( w P ( T ` z ) ) ) ) $.
    xchtthlem.11 $e |- K = ( F " { z e. X | ( N ` z ) <_ 1 } ) $.
    $( Lemma for ~ xchtth . The collection ` K ` , which consists of functions
      ` F ( z ) ( w ) = <. w | T ( z ) >. = <. T ( w ) | z >. ` for each ` z `
      in the unit ball, is a collection of bounded linear functions by ~
      xcipblnfi , so by the Uniform Boundedness theorem ~ xcubth , there is a
      uniform bound ` y ` on ` || F ( x ) || ` for all ` x ` in the unit ball.
      Then ` | T ( x ) | ^ 2 = <. T ( x ) | T ( x ) >. = F ( x ) ( ` ` T ( x )
      ) <_ y | T ( x ) | ` , so ` | T ( x ) | <_ y ` and ` T ` is bounded.
      (Contributed by NM, 11-Jan-2008.) (Revised by Mario Carneiro,
      23-Aug-2014.) Prepared with AI assistance from OpenAI Codex. (Revised by
      Owen Orger, 12-Dec-2026.) $)
    xchtthlem $p |- ( ph -> T e. B ) $=
    ( wcel cxcballnorm co cfv cpnf clt wbr cr cv c1 cle wi wral wrex cabs wa
      cxcnvecc xchlnvi wf xclnof mp3an12 syl ffvelcdmda xcnvcl sylancr wceq
      crab wfun cima cxcblinc cmpt cxchilc cxcparac xchlph ax-mp eqid xcipblnfi
      fmptd ffund adantr id eleqtrdi fvelima syl2an ex weq fveq2 breq1d elrab
      cbs oveq2d mpteq2dv mptfvmpt fveq1d oveq1 ovex fvmpt sylan9eqr ad2ant2lr
      rsp2 impl adantrr eqtrd fveq2d cmul cc simpl xcdipcl mp3an1 abscld mpan
      ad2antrl remulcld xcsii cc0 1red xcnvge0 jca simprr lemul2a syl31anc
      recnd mulridd breqtrd letrd eqbrtrd sylan2b fveq1 syl5ibcom rexlimdva
      syld ralrimiv brralrspcev syl2anc ralrimiva wss wb crn imassrn eqsstri
      frnd sstrid cxcbanc xchlobn xccnnv xccnnvnm xcubth mpbid bilanri cdm
      dmmptd eleq2d biimpar funfvima sylan syldan ad2ant2r mpd eleqtrrdi rspcv
      xccnnvba xcnmblore simplr c2 cexp adantl xcipidsq resqcl sqge0 absidd
      sqvald 3eqtrd xcnmblolbi eqbrtrrd lemul1ad w3a lemul1 biimprd 3expia
      expdimp syl21anc mpid 0red xcblof xcnmooge0 breq1 wo 0re leloe mpjaod
      expr com23 ralrimdva reximdva xcnmobndi mpbird ltpnf xcisblo mp2an
      sylanbrc )
      AHLUGZHIIUHUIZUJZUKULUMZHCUGZUCAUXIUNUGZUXJAUXLBUOZMUJZUPUQUMZUXMHUJZMUJZ
      DUOZUQUMZURZBOUSZDUNUTZAFUOZINUHUIZUJZUXRUQUMZFKUSZDUNUTZUYBAUXMUYCUJZVAU
      JZEUOZUQUMFKUSEUNUTZBOUSZUYHAUYLBOAUXMOUGZVBZUXQUNUGZUYJUXQUQUMZFKUSUYLUY
      OIVCUGZUXPOUGZUYPIUAVDZAOOUXMHAUXGOOHVEZUCUYRUYRUXGVUAUYTUYTHILIOOPPRVFVG
      VHZVIZUXPIMOPTVJVKZUYOUYQFKUYOUYCKUGZUXRJUJZUYCVLZDUYKMUJZUPUQUMZEOVMZUTZ
      UYQUYOVUEVUKUYOJVNZUYCJVUJVOZUGVUKVUEAVULUYNAOINVPUIZJAEOFOUYCUYKHUJZGUIZ
      VQZVUNJAUYKOUGVBVUOOUGVUQVUNUGAOOUYKHVUBVIFVUOVUNNGIVUQOPQIVRUGZIVSUGUAIV
      TWAZUBVUNWBZVUQWBWCVHZUEWDZWEZWFVUEUYCKVUMVUEWGUFWHDUYCVUJJWIWJWKUYOVUGUY
      QDVUJUYOUXRVUJUGZVBUXMVUFUJZVAUJZUXQUQUMZVUGUYQVVDUYOUXROUGZUXRMUJZUPUQUM
      ZVBZVVGVUIVVJEUXROEDWLZVUHVVIUPUQUYKUXRMWMWNWOUYOVVKVBZVVFUXPUXRGUIZVAUJZ
      UXQUQVVMVVEVVNVAVVMVVEUXMUXRHUJZGUIZVVNUYNVVHVVEVVQVLAVVJVVHUYNVVEUXMFOUY
      CVVPGUIZVQZUJVVQVVHUXMVUFVVSFVVREWPJVUQOOIUXRVVLFOVUPVVRVVLVUOVVPUYCGUYKU
      XRHWMWQWRUEPWSWTFUXMVVRVVQOVVSUYCUXMVVPGXAVVSWBUXMVVPGXBXCXDXEUYOVVHVVQVV
      NVLZVVJAUYNVVHVVTAVVTDOUSBOUSUYNVVHVBVVTURUDVVTBOODXFVHXGXHXIXJVVMVVOUXQV
      VIXKUIZUXQVVMVVNUYOUYSVVHVVNXLUGZVVKVUCVVHVVJXMZUYRUYSVVHVWBUYTUXPUXRGIOP
      QXNXOWJXPVVMUXQVVIUYOUYPVVKVUDWFZVVHVVIUNUGZUYOVVJUYRVVHVWEUYTUXRIMOPTVJX
      QXRZXSVWDUYOUYSVVHVVOVWAUQUMVVKVUCVWCUXPUXRGIMOPTQVUSXTWJVVMVWAUXQUPXKUIZ
      UXQUQVVMVWEUPUNUGUYPYAUXQUQUMZVBZVVJVWAVWGUQUMVWFVVMYBUYOVWIVVKUYOUYPVWHV
      UDUYOUYRUYSVWHUYTVUCUXPIMOPTYCZVKYDWFUYOVVHVVJYEVVIUPUXQYFYGVVMUXQVVMUXQV
      WDYHYIYJYKYLYMVUGVVFUYJUXQUQVUGVVEUYIVAUXMVUFUYCYNXJWNYOYPYQYREUYJUXQFUQU
      NKYSYTUUAAKVUNUUBZUYMUYHUUCZAKJUUDZVUNKVUMVWMUFJVUJUUEUUFAOVUNJVVBUUGUUHI
      UUIUGZNVCUGZVWKVWLVURVWNUAIUUJWANUBUUKZBFKIUYDVANOEDPNUBUULZUYDWBZUUMVGVH
      UUNAUYGUYADUNAUXRUNUGZVBZUYGUXTBOVWTUYNVBUXOUYGUXSVWTUYNUXOUYGUXSURVWTUYN
      UXOVBZVBZUYGUXMJUJZUYDUJZUXRUQUMZUXSVXBVXCKUGUYGVXEURVXBVXCVUMKVXBUXMVUJU
      GZVXCVUMUGZVXFVXAVWTVUIUXOEUXMOEBWLZVUHUXNUPUQUYKUXMMWMWNWOUUOAUYNVXFVXGU
      RZVWSUXOAUYNUXMJUUPZUGZVXIAVXKUYNAVXJOUXMAEJOVUQVUNUEVVAUUQUURUUSAVULVXKV
      XIVVCVUJUXMJUUTUVAUVBUVCUVDUFUVEUYFVXEFVXCKUYCVXCVLUYEVXDUXRUQUYCVXCUYDWM
      WNUVFVHVWTUYNVXEUXSURUXOVWTUYNVXEUXSVWTUYNVXEVBZVBZYAUXQULUMZUXSYAUXQVLZV
      XMVXNUXQUXQXKUIZUXRUXQXKUIZUQUMZUXSVXMVXPVXDUXQXKUIZVXQVXMUXQUXQAUYNUYPVW
      SVXEVUDUVCZVXTXSVXMVXDUXQAUYNVXDUNUGZVWSVXEUYOVXCVUNUGZVYAAOVUNUXMJVVBVIZ
      UYRVWOVYBVYAUYTVWPVUNVXCIUYDNOXLPNUBUVGZVWRVUTUVHVGVHUVCZVXTXSVXMUXRUXQAV
      WSVXLUVIZVXTXSVXMUXPVXCUJZVAUJZVXPVXSUQVXMVYHUXQUVJUVKUIZVAUJZVYIVXPVXMVY
      GVYIVAVXMVYGUXPUXPGUIZVYIAUYNVYGVYKVLVWSVXEUYOVYGUXPFOUYCUXPGUIZVQZUJZVYK
      UYOUXPVXCVYMUYNVXCVYMVLAFVYLEWPJVUQOOIUXMVXHFOVUPVYLVXHVUOUXPUYCGUYKUXMHW
      MWQWRUEPWSUVLWTUYOUYSVYNVYKVLVUCFUXPVYLVYKOVYMUYCUXPUXPGXAVYMWBUXPUXPGXBX
      CVHXIUVCVXMUYRUYSVYKVYIVLUYTAUYNUYSVWSVXEVUCUVCZUXPGIMOPTQUVMVKXIXJVXMUYP
      VYJVYIVLVXTUYPVYIUXQUVNUXQUVOUVPVHVXMUXQVXMUXQVXTYHUVQUVRVXMVYBUYSVYHVXSU
      QUMAUYNVYBVWSVXEVYCUVCVYOUXPVUNVXCIMVAUYDNOPTVWQVWRVUTUYTVWPUVSYTUVTVXMVX
      DUXRUXQVYEVYFVXTVXMUYRUYSVWHUYTVYOVWJVKZVWTUYNVXEYEZUWAYKVXMUYPVWSUYPVXNV
      XRUXSURZURVXTVYFVXTUYPVWSVBUYPVXNVYRUYPVWSUYPVXNVBZVYRUYPVWSVYSUWBUXSVXRU
      XQUXRUXQUWCUWDUWEUWFUWGUWHVXMYAUXRUQUMVXOUXSVXMYAVXDUXRVXMUWIVYEVYFVXMOXL
      VXCVEZYAVXDUQUMZAUYNVYTVWSVXEUYOVYBVYTVYCUYRVWOVYBVYTUYTVWPVUNVXCINOXLPVY
      DVUTUWJVGVHUVCUYRVWOVYTWUAUYTVWPVXCIUYDNOXLPVYDVWRUWKVGVHVYQYKYAUXQUXRUQU
      WLYOVXMVWHVXNVXOUWMZVYPVXMYAUNUGUYPVWHWUBUUCUWNVXTYAUXQUWOVKUUNUWPUWQXHYQ
      UWQUWRUWSUWTUVDAVUAUXLUYBUUCVUBBHIMMUXHIOODPPTTUXHWBZUYTUYTUXAVHUXBUXIUXC
      VHUYRUYRUXKUXGUXJVBUUCUYTUYTCHILUXHIWUCRSUXDUXEUXF $.
  $}

  ${
    $d T u $.
    $d T v $.
    $d T w $.
    $d T x $.
    $d T y $.
    $d T z $.
    $d U u $.
    $d U v $.
    $d U w $.
    $d U x $.
    $d U y $.
    $d U z $.
    $d u v $.
    $d u w $.
    $d u x $.
    $d u y $.
    $d u z $.
    $d v w $.
    $d v x $.
    $d v y $.
    $d v z $.
    $d w x $.
    $d w y $.
    $d w z $.
    $d x y $.
    $d x z $.
    $d y z $.
    xchtth.1 $e |- X = ( Base ` U ) $.
    xchtth.2 $e |- P = ( PolarC ` U ) $.
    xchtth.3 $e |- L = ( U LinC U ) $.
    xchtth.4 $e |- B = ( U BLinC U ) $.
    $( Hellinger-Toeplitz theorem. Every symmetric linear operator defined on
      the entire complex Hilbert space is bounded. Theorem 10.1-1 of [Kreyszig]
      p. 525. Discovered by E. Hellinger and O. Toeplitz in 1910, "it aroused
      both admiration and puzzlement since the theorem establishes a relation
      between properties of two different kinds, namely, the properties of
      being defined everywhere and being bounded." (Contributed by NM,
      11-Jan-2008.) (Revised by Mario Carneiro, 23-Aug-2014.) Prepared with AI
      assistance from OpenAI Codex. (Revised by Owen Orger, 12-Dec-2026.) $)
    xchtth $p |- ( ( U e. HilC /\ T e. L /\ A. x e. X A. y e. X ( x P ( T ` y )
      ) = ( ( T ` x ) P y ) ) -> T e. B ) $=
    ( cxchilc wcel cv cfv co wceq wral wa wi ccnfld crglmod cif cxclinc
      cxcpolarc cbs cxcblinc oveq12 anidms eqtrid eleq2d fveq2 oveqd eqeq12d
      raleqbidv anbi12d imbi12d vu vv vz vw cmpt cnm c1 cle wbr crab cima eqid
      xccnchl elimel simpl oveq1 oveq1d oveq2d oveq2 cbvral2vw bilani cbvmptv
      mpteq2dv breq1d cbvrabv imaeq2i xchtthlem dedth 3impib )
      FMNZEGNZAOZCOZEPZDQZWJEPZWKDQZRZCHSZAHSZEBNZWHWIWRTZWSUAEWHFUBUCPZUDZXBUE
      QZNZWJWLXBUFPZQZWNWKXEQZRZCXBUGPZSZAXISZTZEXBXBUHQZNZUAFXAFXBRZWTXLWSXNXO
      WIXDWRXKXOGXCEXOGFFUEQZXCKXOXPXCRFXBFXBUEUIUJUKULXOWQXJAHXIXOHFUGPXIIFXBU
      GUMUKZXOWPXHCHXIXQXOWMXFWOXGXODXEWJWLXODFUFPXEJFXBUFUMUKZUNXODXEWNWKXRUNU
      OUPUPUQXOBXMEXOBFFUHQZXMLXOXSXMRFXBFXBUHUIUJUKULURXLUSXMUTVAVBXEEXBAXICXI
      WKWNXEQZVCZVCZYBWJXBVDPZPZVEVFVGZAXIVHZVIXCYCXAXIXIVJXEVJXCVJXMVJYCVJFXAM
      XAXAVJZVKVLYGXDXKVMXKUSOZUTOZEPZXEQZYHEPZYIXEQZRZUTXISUSXISXDXHYNYHWLXEQZ
      YLWKXEQZRAXIXICUSUTWJYHRZXFYOXGYPWJYHWLXEVNYQWNYLWKXEWJYHEUMVOUOWKYIRZYOY
      KYPYMYRWLYJYHXEWKYIEUMVPWKYIYLXEVQUOVRVSAXIYAVAVBXIVBOZVAOZEPZXEQZVCZWJYT
      RZYAVBXIYSWNXEQZVCUUCCXIXTVBUUEWKYSWNXEVNVTUUDVBXIUUEUUBUUDWNUUAYSXEWJYTE
      UMVPWAUKVTYFYTYCPZVEVFVGZVAXIVHYBYEUUGAXIVAUUDYDUUFVEVFWJYTYCUMWBWCWDWEWF
      WG $.
  $}


