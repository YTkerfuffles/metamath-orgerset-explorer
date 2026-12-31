$(
###############################################################################
  BASIC ORDER THEORY
###############################################################################
$)


$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Dual of an order structure
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    $( Class function defining dual orders. $)
    codu $a class ODual $.
  $}

  ${
    $( Define the dual of an ordered structure, which replaces the order
       component of the structure with its reverse.  See ~ odubas ,
       ~ oduleval , and ~ oduleg for its principal properties.

       _EDITORIAL_: likely usable to simplify many lattice proofs, as it
       allows for duality arguments to be formalized; for instance
       ~ latmass .  (Contributed by Stefan O'Rear, 29-Jan-2015.) $)
    df-odu $a |- ODual = ( w e. _V |-> ( w sSet <. ( le ` ndx ) , `' ( le ` w )
  >. ) ) $.
  $}

  ${
    $d .<_ a $.  $d D a $.  $d O a $.
    oduval.h1 $e |- D = ( ODual ` O ) $.
    oduval.h2 $e |- .<_ = ( le ` O ) $.
    $( Value of an order dual structure.  (Contributed by Stefan O'Rear,
       29-Jan-2015.) $)
    oduval $p |- D = ( O sSet <. ( le ` ndx ) , `' .<_ >. ) $=
    ( va codu cfv cnx cple ccnv cop csts co cvv wcel wceq cv id fveq2 fvmpt
    cnveqd opeq2d oveq12d df-odu ovex wn c0 reldmsets ovprc1 eqtr4d pm2.61i
    fvprc cnveqi opeq2i oveq2i 3eqtr4i ) CGHZCIJHZCJHZKZLZMNZACUSBKZLZMNCOP
    ZURVCQFCFRZUSVGJHZKZLZMNVCOGVGCQZVGCVJVBMVKSVKVIVAUSVKVHUTVGCJTUBUCUDFU
    ECVBMUFUAVFUGURUHVCCGUMCVBMUIUJUKULDVEVBCMVDVAUSBUTEUNUOUPUQ $.
  $}

  ${
    oduleval.h1 $e |- D = ( ODual ` O ) $.
    oduleval.h2 $e |- .<_ = ( le ` O ) $.
    $( Value of the less-equal relation in an order dual structure.
       (Contributed by Stefan O'Rear, 29-Jan-2015.) $)
    oduleval $p |- `' .<_ = ( le ` D ) $=
    ( cple cfv ccnv cnx cop csts co cvv wcel wceq fvex cnvex pleid setsid
    c0 mpan2 str0 fvprc cnveqd cnv0 eqtrdi reldmsets ovprc1 3eqtr4a pm2.61i
    wn fveq2d cnveqi eqid oduval fveq2i 3eqtr4i ) CFGZHZCIFGZUSJZKLZFGZBHAF
    GCMNZUSVCOZVDUSMNVEURCFPQMUSFMCRSUAVDUKZTTFGUSVCFUTRUBVFUSTHTVFURTCFUCU
    DUEUFVFVBTFCVAKUGUHULUIUJBUREUMAVBFAURCDURUNUOUPUQ $.
  $}

  ${
    oduleg.h1 $e |- D = ( ODual ` O ) $.
    oduleg.h2 $e |- .<_ = ( le ` O ) $.
    oduleg.h3 $e |- G = ( le ` D ) $.
    $( Truth of the less-equal relation in an order dual structure.
       (Contributed by Stefan O'Rear, 29-Jan-2015.) $)
    oduleg $p |- ( ( A e. V /\ B e. W ) -> ( A G B <-> B .<_ A ) ) $=
    ( wbr ccnv wcel wa cple cfv oduleval eqtr4i breqi brcnvg bitrid ) ABDLA
    BEMZLAGNBHNOBAELABDUCDCPQUCKCEFIJRSTABGHEUAUB $.
  $}

  ${
    odubas.h1 $e |- D = ( ODual ` O ) $.
    odubas.h2 $e |- B = ( Base ` O ) $.
    $( Base set of an order dual structure.  (Contributed by Stefan O'Rear,
       29-Jan-2015.)  (Proof shortened by AV, 12-Nov-2024.) $)
    odubas $p |- B = ( Base ` D ) $=
    ( cbs cfv cnx cple ccnv cop csts co baseid plendxnbasendx necomi oduval
    setsnid eqid fveq2i 3eqtr4i ) CFGCHIGZCIGZJZKLMZFGABFGUDUBFCNUBHFGOPREB
    UEFBUCCDUCSQTUA $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Preordered sets and directed sets
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    $( Extend class notation with the class of all prosets. $)
    cproset $a class Proset $.
  $}

  ${
    $( Extend class notation with the class of all directed sets. $)
    cdrs $a class Dirset $.
  $}

  ${
    $d b f $.  $d b r $.  $d b x $.  $d b y $.  $d b z $.  $d f r $.
    $d f x $.  $d f y $.  $d f z $.  $d r x $.  $d r y $.  $d r z $.
    $d x y $.  $d x z $.  $d y z $.
    $( Define the class of preordered sets, or prosets.  A proset is a set
       equipped with a preorder, that is, a transitive and reflexive
       relation.

       Preorders are a natural generalization of partial orders which need
       not be antisymmetric: there may be pairs of elements such that each
       is "less than or equal to" the other, so that both elements have the
       same order-theoretic properties (in some sense, there is a "tie"
       among them).

       If a preorder is required to be antisymmetric, that is, there is no
       such "tie", then one obtains a partial order.  If a preorder is
       required to be symmetric, that is, all comparable elements are tied,
       then one obtains an equivalence relation.

       Every preorder naturally factors into these two notions: the "tie"
       relation on a proset is an equivalence relation, and the quotient
       under that equivalence relation is a partial order.  (Contributed by
       FL, 17-Nov-2014.)  (Revised by Stefan O'Rear, 31-Jan-2015.) $)
    df-proset $a |- Proset = { f | [. ( Base ` f ) / b ]. [. ( le ` f ) / r ].
      A.
  x e. b A. y e. b A. z e. b ( x r x /\ ( ( x r y /\ y r z ) -> x r z ) ) } $.
  $}

  ${
    $d b f $.  $d b r $.  $d b x $.  $d b y $.  $d b z $.  $d f r $.
    $d f x $.  $d f y $.  $d f z $.  $d r x $.  $d r y $.  $d r z $.
    $d x y $.  $d x z $.  $d y z $.
    $( Define the class of directed sets.  A directed set is a nonempty
       preordered set where every pair of elements have some upper bound.
       Note that it is not required that there exist a _least_ upper bound.

       There is no consensus in the literature over whether directed sets
       are allowed to be empty.  It is slightly more convenient for us if
       they are not.  (Contributed by Stefan O'Rear, 1-Feb-2015.) $)
    df-drs $a |- Dirset = { f e. Proset | [. ( Base ` f ) / b ]. [. ( le ` f )
      /
  r ]. ( b =/= (/) /\ A. x e. b A. y e. b E. z e. b ( x r z /\ y r z ) ) } $.
  $}

  ${
    $d .<_ b $.  $d .<_ f $.  $d .<_ r $.  $d .<_ x $.  $d .<_ y $.
    $d .<_ z $.  $d B b $.  $d B f $.  $d B r $.  $d B x $.  $d B y $.
    $d B z $.  $d K b $.  $d K f $.  $d K r $.  $d K x $.  $d K y $.
    $d K z $.  $d b f $.  $d b r $.  $d b x $.  $d b y $.  $d b z $.
    $d f r $.  $d f x $.  $d f y $.  $d f z $.  $d r x $.  $d r y $.
    $d r z $.  $d x y $.  $d x z $.  $d y z $.
    isprs.h1 $e |- B = ( Base ` K ) $.
    isprs.h2 $e |- .<_ = ( le ` K ) $.
    $( Property of being a preordered set.  (Contributed by Stefan O'Rear,
       31-Jan-2015.) $)
    isprs $p |- ( K e. Proset <-> ( K e. _V /\ A. x e. B A. y e. B A. z e. B (
      x
  .<_ x /\ ( ( x .<_ y /\ y .<_ z ) -> x .<_ z ) ) ) ) $=
    ( vr vb cv wbr wa wral cple cfv wsbc cbs wceq breq cbvex4vw.vf wi fveq2
    cproset sbceq1d sbceqbid fvex wb eqtr3 mpan2 raleqbi1dv anbi12d imbi12d
    raleq syl ralbidv 2ralbidv sylan9bb sbc2ie bitrdi df-proset elab4g ) AK
    ZVCIKZLZVCCKZVDLZVFDKZVDLZMZVCVHVDLZUBZMZDJKZNZCVNNZAVNNZIUAKZOPZQZJVRR
    PZQZVCVCFLZVCVFFLZVFVHFLZMZVCVHFLZUBZMZDBNZCBNABNZUAEUDVRESZWBVQIEOPZQZ
    JERPZQWKWLVTWNJWAWOVRERUCWLVQIVSWMVREOUCUEUFVQWKJWOWMIERUGEOUGVNWOSZVQV
    MDBNZCBNZABNZVDWMSZWKWPVNBSZVQWSUHWPBWOSXAGVNBWOUIUJVPWRAVNBVOWQCVNBVMD
    VNBUNUKUKUOWTVDFSZWSWKUHWTFWMSXBHVDFWMUIUJXBWQWJABBCXBVMWIDBXBVEWCVLWHV
    CVCVDFTXBVJWFVKWGXBVGWDVIWEVCVFVDFTVFVHVDFTULVCVHVDFTUMULUPUQUOURUSUTAC
    DUAIJVAVB $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.
    $d Y x $.  $d Y y $.  $d Y z $.  $d Z x $.  $d Z y $.  $d Z z $.
    $d x y $.  $d x z $.  $d y z $.
    prslem.h1 $e |- B = ( Base ` K ) $.
    prslem.h2 $e |- .<_ = ( le ` K ) $.
    $( Lemma for ~ prsref and ~ prstr .  (Contributed by Mario Carneiro,
       1-Feb-2015.) $)
    prslem $p |- ( ( K e. Proset /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .<_
      X
  /\ ( ( X .<_ Y /\ Y .<_ Z ) -> X .<_ Z ) ) ) $=
    ( vx.wal vy.tru vz wcel cv wbr wa wi wral wceq breq1 breq2 w3a isprs wb
    cproset simprbi breq12 anidms anbi1d imbi12d imbi1d anbi2d rspc3v mpan9
    cvv anbi12d ) BUDLZIMZUQCNZUQJMZCNZUSKMZCNZOZUQVACNZPZOZKAQJAQIAQZDALEA
    LFALUADDCNZDECNZEFCNZOZDFCNZPZOZUPBUNLVGIAJKBCGHUBUEVFVNVHDUSCNZVBOZDVA
    CNZPZOVHVIEVACNZOZVQPZOIDEJKFAAAUQDRZURVHVEVRWBURVHUCUQDUQDCUFUGWBVCVPV
    DVQWBUTVOVBUQDUSCSUHUQDVACSUIUOUSERZVRWAVHWCVPVTVQWCVOVIVBVSUSEDCTUSEVA
    CSUOUJUKVAFRZWAVMVHWDVTVKVQVLWDVSVJVIVAFECTUKVAFDCTUIUKULUM $.
  $}

  ${
    prsref.h1 $e |- B = ( Base ` K ) $.
    prsref.h2 $e |- .<_ = ( le ` K ) $.
    $( "Less than or equal to" is reflexive in a proset.  (Contributed by
       Stefan O'Rear, 1-Feb-2015.) $)
    prsref $p |- ( ( K e. Proset /\ X e. B ) -> X .<_ X ) $=
    ( cproset wcel wa wbr wi w3a id 3jca prslem sylan2 simpld ) BGHZDAHZIDD
    CJZTTITKZSRSSSLTUAISSSSSMZUBUBNABCDDDEFOPQ $.
  $}

  ${
    prstr.h1 $e |- B = ( Base ` K ) $.
    prstr.h2 $e |- .<_ = ( le ` K ) $.
    $( "Less than or equal to" is transitive in a proset.  (Contributed by
       Stefan O'Rear, 1-Feb-2015.) $)
    prstr $p |- ( ( K e. Proset /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ ( X .<_ Y
      /\
  Y .<_ Z ) ) -> X .<_ Z ) $=
    ( cproset wcel w3a wbr wa wi prslem simprd 3impia ) BIJZDAJEAJFAJKZDECL
    EFCLMZDFCLZRSMDDCLTUANABCDEFGHOPQ $.
  $}

  ${
    $d D x $.  $d D y $.  $d D z $.  $d K x $.  $d K y $.  $d K z $.
    $d x y $.  $d x z $.  $d y z $.
    oduprs.h1 $e |- D = ( ODual ` K ) $.
    $( Being a proset is a self-dual property.  (Contributed by Thierry
       Arnoux, 13-Sep-2018.) $)
    oduprs $p |- ( K e. Proset -> D e. Proset ) $=
    ( vx.wal vy.tru vz cproset wcel cvv cv wbr wa wral isprs r19.21bi brcnv
    wi vex an32s ralrimiva cple cfv ccnv cbs eqid simprbi simpld sylibr imp
    simprd ex anbi12ci 3imtr4g jca codu fvexi jctil odubas oduleval ) BGHZA
    IHZDJZVBBUAUBZUCZKZVBEJZVDKZVFFJZVDKZLZVBVHVDKZQZLZFBUDUBZMZEVNMZDVNMZL
    AGHUTVQVAUTVPDVNUTVBVNHZLZVOEVNVSVFVNHZLZVMFVNWAVHVNHZLZVEVLWCVBVBVCKZV
    EWCWDVBVFVCKVFVHVCKLVBVHVCKQZWAWDWELZFVNVSWFFVNMZEVNUTWGEVNMZDVNUTBIHZW
    HDVNMDVNEFBVCVNUEZVCUEZNUFOOOUGVBVBVCDRZWLPUHWCVHVFVCKZVFVBVCKZLZVHVBVC
    KZVJVKVSWBVTWOWPQZVSWBLVTWQUTWBVRVTWQQUTWBLZVRLVTWQWRVTVRWQWRVTLZVRLVHV
    HVCKZWQWSWTWQLZDVNWRXADVNMZEVNUTXBEVNMZFVNUTWIXCFVNMFVNEDBVCWJWKNUFOOOU
    JSUKSUISVGWNVIWMVBVFVCWLERZPVFVHVCXDFRZPULVBVHVCWLXEPUMUNTTTABUOCUPUQDV
    NEFAVDVNABCWJURAVCBCWKUSNUH $.
  $}

  ${
    $d .<_ b $.  $d .<_ f $.  $d .<_ r $.  $d .<_ x $.  $d .<_ y $.
    $d .<_ z $.  $d B b $.  $d B f $.  $d B r $.  $d B x $.  $d B y $.
    $d B z $.  $d K b $.  $d K f $.  $d K r $.  $d K x $.  $d K y $.
    $d K z $.  $d b f $.  $d b r $.  $d b x $.  $d b y $.  $d b z $.
    $d f r $.  $d f x $.  $d f y $.  $d f z $.  $d r x $.  $d r y $.
    $d r z $.  $d x y $.  $d x z $.  $d y z $.
    isdrs.h1 $e |- B = ( Base ` K ) $.
    isdrs.h2 $e |- .<_ = ( le ` K ) $.
    $( Property of being a directed set.  (Contributed by Stefan O'Rear,
       1-Feb-2015.) $)
    isdrs $p |- ( K e. Dirset <-> ( K e. Proset /\ B =/= (/) /\ A. x e. B A. y
      e.
  B E. z e. B ( x .<_ z /\ y .<_ z ) ) ) $=
    ( vb vr cbvex4vw.vf c0 cv wbr wa wral cple cfv wsbc cbs cproset wne w3a
    cdrs wcel wrex wceq fveq2 eqtr4di sbceq1d sbceqbid fvexi wb neeq1 rexeq
    adantr raleqbi1dv anbi12d 2ralbidv sylan9bb sbc2ie bitrdi df-drs elrab2
    breq rexbidv 3anass bitr4i ) EUDUEEUAUEZBLUBZAMZDMZFNZCMZVLFNZOZDBUFZCB
    PABPZOZOVIVJVRUCIMZLUBZVKVLJMZNZVNVLWBNZOZDVTUFZCVTPZAVTPZOZJKMZQRZSZIW
    JTRZSZVSKEUAUDWJEUGZWNWIJFSZIBSVSWOWLWPIWMBWOWMETRBWJETUHGUIWOWIJWKFWOW
    KEQRFWJEQUHHUIUJUKWIVSIBFJBETGULFEQHULVTBUGZWBFUGZOWAVJWHVRWQWAVJUMWRVT
    BLUNUPWQWHWEDBUFZCBPZABPWRVRWGWTAVTBWFWSCVTBWEDVTBUOUQUQWRWSVQABBCWRWEV
    PDBWRWCVMWDVOVKVLWBFVEVNVLWBFVEURVFUSUTURVAVBACDKJIVCVDVIVJVRVGVH $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.
    $d Y x $.  $d Y y $.  $d Y z $.  $d x y $.  $d x z $.  $d y z $.
    drsdir.h1 $e |- B = ( Base ` K ) $.
    drsdir.h2 $e |- .<_ = ( le ` K ) $.
    $( Direction of a directed set.  (Contributed by Stefan O'Rear,
       1-Feb-2015.) $)
    drsdir $p |- ( ( K e. Dirset /\ X e. B /\ Y e. B ) -> E. z e. B ( X .<_ z
      /\
  Y .<_ z ) ) $=
    ( vx.wal vy.tru cdrs wcel cv wbr wa wrex wral wceq breq1 rexbidv c0 wne
    cproset isdrs simp3bi anbi1d anbi2d rspc2v syl5com 3impib ) CKLZEALZFAL
    ZEBMZDNZFUNDNZOZBAPZUKIMZUNDNZJMZUNDNZOZBAPZJAQIAQZULUMOURUKCUCLAUAUBVE
    IAJBCDGHUDUEVDURUOVBOZBAPIEFJAAUSERZVCVFBAVGUTUOVBUSEUNDSUFTVAFRZVFUQBA
    VHVBUPUOVAFUNDSUGTUHUIUJ $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.  $d y z $.
    $( A directed set is a proset.  (Contributed by Stefan O'Rear,
       1-Feb-2015.) $)
    drsprs $p |- ( K e. Dirset -> K e. Proset ) $=
    ( vx.wal vz vy.tru cdrs wcel cproset cbs cfv c0 wne cv cple wbr wa wrex
    wral eqid isdrs simp1bi ) AEFAGFAHIZJKBLCLZAMIZNDLUBUCNOCUAPDUAQBUAQBUA
    DCAUCUARUCRST $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.
    $d x y $.  $d x z $.  $d y z $.
    drsbn0.h1 $e |- B = ( Base ` K ) $.
    $( The base of a directed set is not empty.  (Contributed by Stefan
       O'Rear, 1-Feb-2015.) $)
    drsbn0 $p |- ( K e. Dirset -> B =/= (/) ) $=
    ( vx.wal vz vy.tru cdrs wcel cproset c0 wne cple cfv wbr wrex wral eqid
    cv wa isdrs simp2bi ) BGHBIHAJKDRERZBLMZNFRUBUCNSEAOFAPDAPDAFEBUCCUCQTU
    A $.
  $}

  ${
    $d .<_ a $.  $d .<_ b $.  $d .<_ c $.  $d .<_ y $.  $d .<_ z $.
    $d B a $.  $d B b $.  $d B c $.  $d B y $.  $d B z $.  $d K a $.
    $d K b $.  $d K c $.  $d K y $.  $d K z $.  $d X a $.  $d X b $.
    $d X c $.  $d X y $.  $d X z $.  $d a b $.  $d a c $.  $d a y $.
    $d a z $.  $d b c $.  $d b y $.  $d b z $.  $d c y $.  $d c z $.
    $d y z $.
    drsdirfi.h1 $e |- B = ( Base ` K ) $.
    drsdirfi.h2 $e |- .<_ = ( le ` K ) $.
    $( Any _finite_ number of elements in a directed set have a common
       upper bound.  Here is where the nonemptiness constraint in ~ df-drs
       first comes into play; without it we would need an additional
       constraint that ` X ` not be empty.  (Contributed by Stefan O'Rear,
       1-Feb-2015.) $)
    drsdirfi $p |- ( ( K e. Dirset /\ X C_ B /\ X e. Fin ) -> E. y e. B A. z e.
      X
  z .<_ y ) $=
    ( va wcel wss cv wbr wral wrex wa wi c0 wceq sseq1 vb vc cfn csn anbi2d
    cdrs cun raleq rexbidv imbi12d wne drsbn0 wex ral0 jctr eximi n0 df-rex
    3imtr4i syl adantr ssun1 sstr mpan anim2i breq2 ralbidv simplrr cproset
    cbvrexvw drsprs ad5antr ad2antlr sselda simp-4r simprl ad2antrr simprrl
    simpr prstr syl132anc ex ralimdva adantlrr mpd simprrr vex breq1 sylibr
    ralsn ralun syl2anc simpll ssun2 snss drsdir syl3anc rexlimdvaa embantd
    reximddv biimtrid com12 a1i findcard2 3impia ) DUFJZFAKZFUCJZCLZBLZEMZC
    FNZBAOZXHXFXGPZXMXFILZAKZPZXKCXONZBAOZQXFRAKZPZXKCRNZBAOZQXFUALZAKZPZXK
    CYDNZBAOZQZXFYDUBLZUDZUGZAKZPZXKCYLNZBAOZQZXNXMQIFUAUBXORSZXQYAXSYCYRXP
    XTXFXORATUEYRXRYBBAXKCXORUHUIUJXOYDSZXQYFXSYHYSXPYEXFXOYDATUEYSXRYGBAXK
    CXOYDUHUIUJXOYLSZXQYNXSYPYTXPYMXFXOYLATUEYTXRYOBAXKCXOYLUHUIUJXOFSZXQXN
    XSXMUUAXPXGXFXOFATUEUUAXRXLBAXKCXOFUHUIUJXFYCXTXFARUKZYCADGULXJAJZBUMUU
    CYBPZBUMUUBYCUUCUUDBUUCYBXKCUNUOUPBAUQYBBAURUSUTVAYIYQQYDUCJYNYIYPYNYFY
    HYPYMYEXFYDYLKYMYEYDYKVBYDYLAVCVDZVEYHXIXOEMZCYDNZIAOYNYPYGUUGBAIXJXOSX
    KUUFCYDXJXOXIEVFVGVJYNUUGYPIAYNXOAJZUUGPZPZXOXJEMZYJXJEMZPZYOBAUUJUUCUU
    MPZPZYGXKCYKNZYOUUOUUGYGYNUUHUUGUUNVHYNUUHUUNUUGYGQUUGYNUUHPZUUNPZUUFXK
    CYDUURXIYDJZPZUUFXKUUTUUFPDVIJZXIAJZUUHUUCUUFUUKXKXFUVAYMUUHUUNUUSUUFDV
    KVLUUTUVBUUFUURYDAXIUUQYEUUNYMYEXFUUHUUEVMVAVNVAYNUUHUUNUUSUUFVOUURUUCU
    USUUFUUQUUCUUMVPVQUUTUUFVSUURUUKUUSUUFUUQUUCUUKUULVRVQADEXIXOXJGHVTWAWB
    WCWDWEUUOUULUUPUUJUUCUUKUULWFXKUULCYJUBWGZXIYJXJEWHWJWIXKCYDYKWKWLUUJXF
    UUHYJAJZUUMBAOXFYMUUIWMYNUUHUUGVPYMUVDXFUUIYMYKAKZUVDYKYLKYMUVEYKYDWNYK
    YLAVCVDYJAUVCWOWIVMABDEXOYJGHWPWQWTWRXAWSXBXCXDXBXE $.
  $}

  ${
    $d .<_ a $.  $d .<_ b $.  $d .<_ x $.  $d .<_ y $.  $d .<_ z $.
    $d B a $.  $d B b $.  $d B x $.  $d B y $.  $d B z $.  $d K a $.
    $d K b $.  $d K x $.  $d K y $.  $d K z $.  $d a b $.  $d a x $.
    $d a y $.  $d a z $.  $d b x $.  $d b y $.  $d b z $.  $d x y $.
    $d x z $.  $d y z $.
    isdrs2.h1 $e |- B = ( Base ` K ) $.
    isdrs2.h2 $e |- .<_ = ( le ` K ) $.
    $( Directed sets may be defined in terms of finite subsets.  Again,
       without nonemptiness we would need to restrict to nonempty subsets
       here.  (Contributed by Stefan O'Rear, 1-Feb-2015.) $)
    isdrs2 $p |- ( K e. Dirset <-> ( K e. Proset /\ A. x e. ( ~P B i^i Fin ) E.
      y
  e. B A. z e. x z .<_ y ) ) $=
    ( va vb wcel cv wbr wral wrex cfn wa simpl adantl c0 cproset cpw drsprs
    cin wss elinel1 elpwid elinel2 drsdirfi syl3anc ralrimiva jca wne 0elpw
    cdrs wi 0fi elini wceq raleq rexbidv rspcv ax-mp syl cpr simplr prelpwi
    rexn0 prfi a1i elind rspcdva vex breq1 ralpr sylib ralrimivva syl3anbrc
    rexbii isdrs impbii ) EUOKZEUAKZDLZCLZFMZDALZNZCBOZABUBZPUDZNZQZWBWCWLE
    UCWBWIAWKWBWGWKKZQWBWGBUEZWGPKZWIWBWNRWNWOWBWNWGBWGWJPUFUGSWNWPWBWGWJPU
    HSBCDEFWGGHUIUJUKULWMWCBTUMZILZWEFMZJLZWEFMZQZCBOZJBNIBNWBWCWLRWLWQWCWL
    WFDTNZCBOZWQTWKKWLXEUPTWJPBUNUQURWIXEATWKWGTUSWHXDCBWFDWGTUTVAVBVCXDCBV
    HVDSWMXCIBBJWMWRBKWTBKQZQZWFDWRWTVEZNZCBOZXCXGWIXJAWKXHWGXHUSWHXICBWFDW
    GXHUTVAWCWLXFVFXFXHWKKWMXFWJPXHWRWTBVGXHPKXFWRWTVIVJVKSVLXIXBCBWFWSXADW
    RWTIVMJVMWDWRWEFVNWDWTWEFVNVOVSVPVQIBJCEFGHVTVRWA $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d ph x $.  $d ph y $.  $d ph z $.
    $d x y $.  $d x z $.  $d y z $.
    isprsd.h1 $e |- ( ph -> B = ( Base ` K ) ) $.
    isprsd.h2 $e |- ( ph -> .<_ = ( le ` K ) ) $.
    isprsd.h3 $e |- ( ph -> K e. V ) $.
    $( Property of being a preordered set (deduction form).  (Contributed
       by Zhi Wang, 18-Sep-2024.) $)
    isprsd $p |- ( ph -> ( K e. Proset <-> A. x e. B A. y e. B A. z e. B ( x
      .<_
  x /\ ( ( x .<_ y /\ y .<_ z ) -> x .<_ z ) ) ) ) $=
    ( wcel cv cfv wbr wa wi wral breqd raleqbidv cproset cple cbs cvv elexd
    wb eqid isprs baib syl anbi12d imbi12d bitr4d ) AFUALZBMZUOFUBNZOZUODMZ
    UPOZUREMZUPOZPZUOUTUPOZQZPZEFUCNZRZDVFRZBVFRZUOUOGOZUOURGOZURUTGOZPZUOU
    TGOZQZPZECRZDCRZBCRAFUDLZUNVIUFAFHKUEUNVSVIBVFDEFUPVFUGUPUGUHUIUJAVRVHB
    CVFIAVQVGDCVFIAVPVEECVFIAVJUQVOVDAGUPUOUOJSAVMVBVNVCAVKUSVLVAAGUPUOURJS
    AGUPURUTJSUKAGUPUOUTJSULUKTTTUM $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.  $d y z $.
    ressprs.h1 $e |- B = ( Base ` K ) $.
    $( The restriction of a proset is a proset.  (Contributed by Thierry
       Arnoux, 11-Sep-2015.) $)
    ressprs $p |- ( ( K e. Proset /\ A C_ B ) -> ( K |`s A ) e. Proset ) $=
    ( vx.wal vy.tru vz wcel cvv cfv wbr wral sseldd eqid r19.21bi ralrimiva
    wa cv breqd raleqbidv cproset wss cress co wi cbs ovexd simp-4l simp-4r
    cple simpllr jca simplr simpr isprs syl21anc wceq ressbas2 adantl fvexi
    simprbi ssex ressle syl anbi12d imbi12d anbi2d mpbi2and sylibr ) CUAHZA
    BUBZQZCAUCUDZIHZERZVOVMUJJZKZVOFRZVPKZVRGRZVPKZQZVOVTVPKZUEZQZGVMUFJZLZ
    FWFLZEWFLZQZVMUAHVLVNVOVOCUJJZKZVOVRWKKZVRVTWKKZQZVOVTWKKZUEZQZGALZFALZ
    EALZWJVLCAUCUGVLWTEAVLVOAHZQZWSFAXCVRAHZQZWRGAXEVTAHZQZVJVOBHZQZVRBHZVT
    BHWRXGVJXHVJVKXBXDXFUHXGABVOVJVKXBXDXFUIZVLXBXDXFUKMULXGABVRXKXCXDXFUMM
    XGABVTXKXEXFUNMXIXJQWRGBXIWRGBLZFBVJXLFBLZEBVJCIHXMEBLEBFGCWKDWKNZUOVAO
    OOUPPPPVLXAWIVNVLWTWHEAWFVKAWFUQVJABVMCVMNZDURUSZVLWSWGFAWFXPVLWRWEGAWF
    XPVLWLVQWQWDVLWKVPVOVOVKWKVPUQZVJVKAIHXQABBCUFDUTVBACWKIVMXOXNVCVDUSZSV
    LWOWBWPWCVLWMVSWNWAVLWKVPVOVRXRSVLWKVPVRVTXRSVEVLWKVPVOVTXRSVFVETTTVGVH
    EWFFGVMVPWFNVPNUOVI $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Partially ordered sets (posets)
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    $( Extend class notation with the class of posets. $)
    cpo $a class Poset $.
  $}

  ${
    $( Extend class notation with less-than for posets. $)
    cplt $a class lt $.
  $}

  ${
    $( Extend class notation with poset least upper bound. $)
    club $a class lub $.
  $}

  ${
    $( Extend class notation with poset greatest lower bound. $)
    cglb $a class glb $.
  $}

  ${
    $( Extend class notation with poset join. $)
    cjn $a class join $.
  $}

  ${
    $( Extend class notation with poset meet. $)
    cmee $a class meet $.
  $}

  ${
    $d b f $.  $d b r $.  $d b x $.  $d b y $.  $d b z $.  $d f r $.
    $d f x $.  $d f y $.  $d f z $.  $d r x $.  $d r y $.  $d r z $.
    $d x y $.  $d x z $.  $d y z $.
    $( Define the class of partially ordered sets (posets).  A poset is a
       set equipped with a partial order, that is, a binary relation which
       is reflexive, antisymmetric, and transitive.  Unlike a total order,
       in a partial order there may be pairs of elements where neither
       precedes the other.  Definition of poset in [Crawley] p. 1.  Note
       that Crawley-Dilworth require that a poset base set be nonempty, but
       we follow the convention of most authors who don't make this a
       requirement.

       In our formalism of extensible structures, the base set of a poset
       ` f ` is denoted by ` ( Base `` f ) ` and its partial order by
       ` ( le `` f ) ` (for "less than or equal to").  The quantifiers
       ` E. b E. r ` provide a notational shorthand to allow to refer to
       the base and ordering relation as ` b ` and ` r ` in the definition
       rather than having to repeat ` ( Base `` f ) ` and ` ( le `` f ) `
       throughout.  These quantifiers can be eliminated with ~ ceqsex2v and
       related theorems.  (Contributed by NM, 18-Oct-2012.) $)
    df-poset $a |- Poset = { f | E. b E. r ( b = ( Base ` f ) /\ r = ( le ` f )
  /\ A. x e. b A. y e. b A. z e. b ( x r x /\ ( ( x r y /\ y r x ) -> x = y )
  /\ ( ( x r y /\ y r z ) -> x r z ) ) ) } $.
  $}

  ${
    $d .<_ b $.  $d .<_ p $.  $d .<_ r $.  $d .<_ x $.  $d .<_ y $.
    $d .<_ z $.  $d B b $.  $d B p $.  $d B r $.  $d B x $.  $d B y $.
    $d B z $.  $d K b $.  $d K p $.  $d K r $.  $d b p $.  $d b r $.
    $d b x $.  $d b y $.  $d b z $.  $d p r $.  $d p x $.  $d p y $.
    $d p z $.  $d r x $.  $d r y $.  $d r z $.  $d x y $.  $d x z $.
    $d y z $.
    ispos.h1 $e |- B = ( Base ` K ) $.
    ispos.h2 $e |- .<_ = ( le ` K ) $.
    $( The predicate "is a poset".  (Contributed by NM, 18-Oct-2012.)
       (Revised by Mario Carneiro, 4-Nov-2013.) $)
    ispos $p |- ( K e. Poset <-> ( K e. _V /\ A. x e. B A. y e. B A. z e. B ( x
  .<_ x /\ ( ( x .<_ y /\ y .<_ x ) -> x = y ) /\ ( ( x .<_ y /\ y .<_ z ) -> x
  .<_ z ) ) ) ) $=
    ( vb vr cv wceq wbr wa wi w3a wral wex cbs breq cpo wcel cvv cple fveq2
    vp cfv eqtr4di eqeq2d 3anbi12d 2exbidv df-poset elab4g fvexi raleqbi1dv
    raleq anbi12d imbi1d imbi12d 3anbi123d ralbidv 2ralbidv ceqsex2v anbi2i
    bitri ) EUAUBEUCUBZIKZBLZJKZFLZAKZVKVIMZVKCKZVIMZVMVKVIMZNZVKVMLZOZVNVM
    DKZVIMZNZVKVSVIMZOZPZDVGQZCVGQZAVGQZPZJRIRZNVFVKVKFMZVKVMFMZVMVKFMZNZVQ
    OZWKVMVSFMZNZVKVSFMZOZPZDBQZCBQABQZNVGUFKZSUGZLZVIXBUDUGZLZWGPZJRIRWIUF
    EUAXBELZXGWHIJXHXDVHXFVJWGXHXCBVGXHXCESUGBXBESUEGUHUIXHXEFVIXHXEEUDUGFX
    BEUDUEHUHUIUJUKACDUFJIULUMWIXAVFWGWDDBQZCBQZABQXAIBFJBESGUNFEUDHUNWFXJA
    VGBWEXICVGBWDDVGBUPUOUOVJXIWTABBCVJWDWSDBVJVLWJVRWNWCWRVKVKVIFTVJVPWMVQ
    VJVNWKVOWLVKVMVIFTZVMVKVIFTUQURVJWAWPWBWQVJVNWKVTWOXKVMVSVIFTUQVKVSVIFT
    USUTVAVBVCVDVE $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.  $d y z $.
    ispos2.h1 $e |- B = ( Base ` K ) $.
    ispos2.h2 $e |- .<_ = ( le ` K ) $.
    $( A poset is an antisymmetric proset.

       _EDITORIAL_: could become the definition of poset.  (Contributed by
       Stefan O'Rear, 1-Feb-2015.) $)
    ispos2 $p |- ( K e. Poset <-> ( K e. Proset /\ A. x e. B A. y e. B ( ( x
      .<_
  y /\ y .<_ x ) -> x = y ) ) ) $=
    ( vz cvv wcel cv wbr wa weq wi w3a wral ralbii bitri anbi2i cpo cproset
    3anan32 r19.26 2ralbii r19.26-2 rr19.3v ispos isprs anbi1i 3bitr4i
    anass ) DIJZAKZUNELZUNCKZELZUPUNELMACNOZUQUPHKZELMUNUSELOZPZHBQZCBQABQZ
    MUMUOUTMZHBQZCBQABQZURCBQZABQZMZMZDUAJDUBJZVHMZVCVIUMVCVEURHBQZMZCBQABQ
    ZVIVBVNABBCVBVDURMZHBQVNVAVPHBUOURUTUCRVDURHBUDSUEVOVFVMCBQZABQZMVIVEVM
    ABBCUFVRVHVFVQVGABURCBHUGRTSSTABCHDEFGUHVLUMVFMZVHMVJVKVSVHABCHDEFGUIUJ
    UMVFVHULSUK $.
  $}

  ${
    $d K x $.  $d K y $.  $d x y $.
    $( A poset is a proset.  (Contributed by Stefan O'Rear, 1-Feb-2015.) $)
    posprs $p |- ( K e. Poset -> K e. Proset ) $=
    ( vx.wal vy.tru cpo wcel cproset cv cple cfv wbr wa weq cbs wral ispos2
    wi eqid simplbi ) ADEAFEBGZCGZAHIZJTSUAJKBCLPCAMIZNBUBNBUBCAUAUBQUAQOR
    $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d X x $.  $d X y $.  $d X z $.  $d Y y $.  $d Y z $.  $d Z z $.
    $d x y $.  $d x z $.  $d y z $.
    posi.h1 $e |- B = ( Base ` K ) $.
    posi.h2 $e |- .<_ = ( le ` K ) $.
    $( Lemma for poset properties.  (Contributed by NM, 11-Sep-2011.) $)
    posi $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .<_ X
      /\
  ( ( X .<_ Y /\ Y .<_ X ) -> X = Y ) /\ ( ( X .<_ Y /\ Y .<_ Z ) -> X .<_ Z )
  ) ) $=
    ( vx.wal vy.tru vz wcel wbr wa wceq wi w3a breq1 breq2 imbi12d cpo wral
    cv cvv ispos simprbi bitrd eqeq1 anbi1d 3anbi123d eqeq2 imbi1d 3anbi23d
    anbi12d anbi2d 3anbi3d rspc3v mpan9 ) BUALZIUCZUTCMZUTJUCZCMZVBUTCMZNZU
    TVBOZPZVCVBKUCZCMZNZUTVHCMZPZQZKAUBJAUBIAUBZDALEALFALQDDCMZDECMZEDCMZNZ
    DEOZPZVPEFCMZNZDFCMZPZQZUSBUDLVNIAJKBCGHUEUFVMWEVODVBCMZVBDCMZNZDVBOZPZ
    WFVINZDVHCMZPZQVOVTVPEVHCMZNZWLPZQIDEJKFAAAUTDOZVAVOVGWJVLWMWQVADUTCMVO
    UTDUTCRUTDDCSUGWQVEWHVFWIWQVCWFVDWGUTDVBCRZUTDVBCSUNUTDVBUHTWQVJWKVKWLW
    QVCWFVIWRUIUTDVHCRTUJVBEOZWJVTWMWPVOWSWHVRWIVSWSWFVPWGVQVBEDCSZVBEDCRUN
    VBEDUKTWSWKWOWLWSWFVPVIWNWTVBEVHCRUNULUMVHFOZWPWDVOVTXAWOWBWLWCXAWNWAVP
    VHFECSUOVHFDCSTUPUQUR $.
  $}

  ${
    posref.h1 $e |- B = ( Base ` K ) $.
    posref.h2 $e |- .<_ = ( le ` K ) $.
    $( A poset ordering is reflexive.  (Contributed by NM, 11-Sep-2011.)
       (Proof shortened by OpenAI, 25-Mar-2020.) $)
    posref $p |- ( ( K e. Poset /\ X e. B ) -> X .<_ X ) $=
    ( cpo wcel cproset wbr posprs prsref sylan ) BGHBIHDAHDDCJBKABCDEFLM $.
  $}

  ${
    posasymb.h1 $e |- B = ( Base ` K ) $.
    posasymb.h2 $e |- .<_ = ( le ` K ) $.
    $( A poset ordering is asymmetric.  (Contributed by NM,
       21-Oct-2011.) $)
    posasymb $p |- ( ( K e. Poset /\ X e. B /\ Y e. B ) -> ( ( X .<_ Y /\ Y .<_
      X
  ) <-> X = Y ) ) $=
    ( cpo wcel w3a wbr wa wceq wi simp1 simp2 simp3 posi syl13anc syl5ibcom
    simp2d posref breq2 breq1 jcad 3adant3 impbid ) BHIZDAIZEAIZJZDECKZEDCK
    ZLZDEMZUKDDCKZUNUONZULEECKLULNZUKUHUIUJUJUPUQURJUHUIUJOUHUIUJPUHUIUJQZU
    SABCDEEFGRSUAUHUIUOUNNUJUHUILZUOULUMUTUPUOULABCDFGUBZDEDCUCTUTUPUOUMVAD
    EDCUDTUEUFUG $.
  $}

  ${
    postr.h1 $e |- B = ( Base ` K ) $.
    postr.h2 $e |- .<_ = ( le ` K ) $.
    $( A poset ordering is transitive.  (Contributed by NM,
       11-Sep-2011.) $)
    postr $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .<_
      Y
  /\ Y .<_ Z ) -> X .<_ Z ) ) $=
    ( cpo wcel w3a wa wbr wceq wi posi simp3d ) BIJDAJEAJFAJKLDDCMDECMZEDCM
    LDENOREFCMLDFCMOABCDEFGHPQ $.
  $}

  ${
    $d a b $.  $d a c $.  $d b c $.
    $( Technical lemma to simplify the statement of ~ ipopos .  The empty
       set is (rather pathologically) a poset under our definitions, since
       it has an empty base set ( ~ str0 ) and any relation partially
       orders an empty set.  (Contributed by Stefan O'Rear, 30-Jan-2015.)
       (Proof shortened by AV, 13-Oct-2024.) $)
    0pos $p |- (/) e. Poset $=
    ( va vb vc c0 cpo wcel cvv cv wbr wa weq wi w3a wral 0ex ral0 base0 cnx
    cple cfv pleid str0 ispos mpbir2an ) DEFDGFAHZUEDIUEBHZDIZUFUEDIJABKLUG
    UFCHZDIJUEUHDILMCDNBDNZADNOUIAPADBCDDQSRSTUAUBUCUD $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.
    $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    isposd.h1 $e |- ( ph -> K e. V ) $.
    isposd.h2 $e |- ( ph -> B = ( Base ` K ) ) $.
    isposd.h3 $e |- ( ph -> .<_ = ( le ` K ) ) $.
    isposd.h4 $e |- ( ( ph /\ x e. B ) -> x .<_ x ) $.
    isposd.h5 $e |- ( ( ph /\ x e. B /\ y e. B ) -> ( ( x .<_ y /\ y .<_ x ) ->
      x
  = y ) ) $.
    isposd.h6 $e |- ( ( ph /\ ( x e. B /\ y e. B /\ z e. B ) ) -> ( ( x .<_ y
      /\
  y .<_ z ) -> x .<_ z ) ) $.
    $( Properties that determine a poset (implicit structure version).
       (Contributed by Mario Carneiro, 29-Apr-2014.)  (Revised by AV,
       26-Apr-2024.) $)
    isposd $p |- ( ph -> K e. Poset ) $=
    ( wcel wbr wa wi wral breqd cvv cple cfv wceq w3a cbs cpo elexd adantrr
    cv adantr 3expb 3exp2 imp42 ralrimiva ralrimivva anbi12d imbi1d imbi12d
    3jca 3anbi123d raleqbidv anbi2d mpbi2and eqid ispos sylibr ) AFUAOZBUJZ
    VIFUBUCZPZVIDUJZVJPZVLVIVJPZQZVIVLUDZRZVMVLEUJZVJPZQZVIVRVJPZRZUEZEFUFU
    CZSZDWDSZBWDSZQZFUGOAVHVIVIGPZVIVLGPZVLVIGPZQZVPRZWJVLVRGPZQZVIVRGPZRZU
    EZECSZDCSZBCSZWHAFHIUHAWSBCCDAVICOZVLCOZQQZWRECXDVRCOZQWIWMWQXDWIXEAXBW
    IXCLUIUKXDWMXEAXBXCWMMULUKAXBXCXEWQAXBXCXEWQNUMUNUTUOUPAXAWGVHAWTWFBCWD
    JAWSWEDCWDJAWRWCECWDJAWIVKWMVQWQWBAGVJVIVIKTAWLVOVPAWJVMWKVNAGVJVIVLKTZ
    AGVJVLVIKTUQURAWOVTWPWAAWJVMWNVSXFAGVJVLVRKTUQAGVJVIVRKTUSVAVBVBVBVCVDB
    WDDEFVJWDVEVJVEVFVG $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d x y $.  $d x z $.  $d y z $.
    isposi.h1 $e |- K e. _V $.
    isposi.h2 $e |- B = ( Base ` K ) $.
    isposi.h3 $e |- .<_ = ( le ` K ) $.
    isposi.h4 $e |- ( x e. B -> x .<_ x ) $.
    isposi.h5 $e |- ( ( x e. B /\ y e. B ) -> ( ( x .<_ y /\ y .<_ x ) -> x = y
      )
  ) $.
    isposi.h6 $e |- ( ( x e. B /\ y e. B /\ z e. B ) -> ( ( x .<_ y /\ y .<_ z
      )
  -> x .<_ z ) ) $.
    $( Properties that determine a poset (implicit structure version).
       (Contributed by NM, 11-Sep-2011.) $)
    isposi $p |- K e. Poset $=
    ( cpo wcel cv wbr wa wi w3a wral cvv weq 3ad2ant1 3adant3 3jca mpbir2an
    rgen3 ispos ) EMNEUANAOZUIFPZUICOZFPZUKUIFPQACUBRZULUKDOZFPQUIUNFPRZSZD
    BTCBTABTGUPABBCDBUIBNZUKBNZUNBNZSUJUMUOUQURUJUSJUCUQURUMUSKUDLUEUGABCDE
    FHIUHUF $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d x y $.  $d x z $.  $d y z $.
    isposix.h1 $e |- B e. _V $.
    isposix.h2 $e |- .<_ e. _V $.
    isposix.h3 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( le ` ndx ) , .<_ >.
      }
  $.
    isposix.h4 $e |- ( x e. B -> x .<_ x ) $.
    isposix.h5 $e |- ( ( x e. B /\ y e. B ) -> ( ( x .<_ y /\ y .<_ x ) -> x =
      y
  ) ) $.
    isposix.h6 $e |- ( ( x e. B /\ y e. B /\ z e. B ) -> ( ( x .<_ y /\ y .<_ z
      )
  -> x .<_ z ) ) $.
    $( Properties that determine a poset (explicit structure version).
       Note that the numeric indices of the structure components are not
       mentioned explicitly in either the theorem or its proof.
       (Contributed by NM, 9-Nov-2012.)  (Proof shortened by AV,
       30-Oct-2024.) $)
    isposix $p |- K e. Poset $=
    ( cnx cbs cfv cop cple cvv wcel wceq prex eqeltri basendxltplendx ax-mp
    cpr plendxnn 2strbas pleid 2strop isposi ) ABCDEFEMNOBPZMQOZFPZUERIUKUM
    UAUBBRSBENOTGBFEULRIUCUFUGUDFRSFEQOTHBFQEULRIUCUFUHUIUDJKLUJ $.
  $}

  ${
    $d B a $.  $d B b $.  $d B c $.  $d B x $.  $d B y $.  $d K a $.
    $d K b $.  $d K c $.  $d K x $.  $d K y $.  $d L a $.  $d L b $.
    $d L c $.  $d L x $.  $d L y $.  $d a b $.  $d a c $.  $d a ph $.
    $d a x $.  $d a y $.  $d b c $.  $d b ph $.  $d b x $.  $d b y $.
    $d c ph $.  $d c x $.  $d c y $.  $d ph x $.  $d ph y $.  $d x y $.
    pospropd.h1 $e |- ( ph -> K e. V ) $.
    pospropd.h2 $e |- ( ph -> L e. W ) $.
    pospropd.h3 $e |- ( ph -> B = ( Base ` K ) ) $.
    pospropd.h4 $e |- ( ph -> B = ( Base ` L ) ) $.
    pospropd.h5 $e |- ( ( ph /\ ( x e. B /\ y e. B ) ) -> ( x ( le ` K ) y <->
      x
  ( le ` L ) y ) ) $.
    $( Posethood is determined only by structure components and only by the
       value of the relation within the base set.  (Contributed by Stefan
       O'Rear, 29-Jan-2015.) $)
    pospropd $p |- ( ph -> ( K e. Poset <-> L e. Poset ) ) $=
    ( va vb vc wbr wa wral wb cvv wcel cv cfv weq wi w3a cbs cpo ralrimivva
    cple simp1 jca breq1 bibi12d breq2 rspc2va sylan 3adantl3 3comr anbi12d
    3simpb imbi1d 3adantl1 3anbi123d sylan2 ancoms 3exp2 ralbidva 2ralbidva
    imbi12d imp42 wceq raleq raleqbi1dv syl 3bitr3d elexd biantrurd 3bitr4g
    eqid ispos ) AEUAUBZNUCZWDEUKUDZQZWDOUCZWEQZWGWDWEQZRZNOUEZUFZWHWGPUCZW
    EQZRZWDWMWEQZUFZUGZPEUHUDZSZOWSSZNWSSZRZFUAUBZWDWDFUKUDZQZWDWGXEQZWGWDX
    EQZRZWKUFZXGWGWMXEQZRZWDWMXEQZUFZUGZPFUHUDZSZOXPSZNXPSZRZEUIUBFUIUBAXBX
    SXCXTAWRPCSZOCSZNCSZXOPCSZOCSZNCSZXBXSAYAYDNCCOAWDCUBZWGCUBZRRWRXOPCAYG
    YHWMCUBZWRXOTZAYGYHYIYJYGYHYIUGZAYJAYKBUCZDUCZWEQZYLYMXEQZTZDCSBCSZYJAY
    PBCCDMUJYKYQRZWFXFWLXJWQXNYKYGYGRYQWFXFTZYKYGYGYGYHYIULZYTUMYPYSWDYMWEQ
    ZWDYMXEQZTZBWDWDDCCBNUEYNUUAYOUUBYLWDYMWEUNYLWDYMXEUNUOZDNUEZUUAWFUUBXF
    YMWDWDWEUPYMWDWDXEUPUOUQURYRWJXIWKYRWHXGWIXHYGYHYQWHXGTZYIYPUUFUUCBWDWG
    DCCUUDDOUEUUAWHUUBXGYMWGWDWEUPYMWGWDXEUPUOUQUSZYKYHYGRZYQWIXHTZYHYIYGUU
    HYHYIYGVBUTYPUUIWGYMWEQZWGYMXEQZTZBWGWDDCCBOUEYNUUJYOUUKYLWGYMWEUNYLWGY
    MXEUNUOZUUEUUJWIUUKXHYMWDWGWEUPYMWDWGXEUPUOUQURVAVCYRWOXLWPXMYRWHXGWNXK
    UUGYHYIYQWNXKTZYGYPUUNUULBWGWMDCCUUMDPUEZUUJWNUUKXKYMWMWGWEUPYMWMWGXEUP
    UOUQVDVAYKYGYIRYQWPXMTZYGYHYIVBYPUUPUUCBWDWMDCCUUDUUOUUAWPUUBXMYMWMWDWE
    UPYMWMWDXEUPUOUQURVKVEVFVGVHVLVIVJACWSVMYCXBTKYBXANCWSYAWTOCWSWRPCWSVNV
    OVOVPACXPVMYFXSTLYEXRNCXPYDXQOCXPXOPCXPVNVOVOVPVQAWCXBAEGIVRVSAXDXSAFHJ
    VRVSVQNWSOPEWEWSWAWEWAWBNXPOPFXEXPWAXEWAWBVT $.
  $}

  ${
    $d D a $.  $d D b $.  $d D c $.  $d O a $.  $d O b $.  $d O c $.
    $d a b $.  $d a c $.  $d b c $.
    odupos.h1 $e |- D = ( ODual ` O ) $.
    $( Being a poset is a self-dual property.  (Contributed by Stefan
       O'Rear, 29-Jan-2015.) $)
    odupos $p |- ( O e. Poset -> D e. Poset ) $=
    ( va vb vc wcel cbs cfv cple cvv a1i wceq eqid cv wa wbr vex brcnv w3a
    cpo ccnv codu fvexi odubas oduleval posref sylibr weq anbi12ci posasymb
    biimpd biimtrid wi 3anrev postr sylan2b 3imtr4g isposd ) BUAGZDBHIZEFAB
    JIZUBZKAKGUTABUCCUDLVAAHIMUTVAABCVANZUELVCAJIMUTAVBBCVBNZUFLUTDOZVAGZPV
    FVFVBQVFVFVCQVABVBVFVDVEUGVFVFVBDRZVHSUHVFEOZVCQZVIVFVCQZPVFVIVBQZVIVFV
    BQZPZUTVGVIVAGZTZDEUIZVJVMVKVLVFVIVBVHERZSZVIVFVBVRVHSUJVPVNVQVABVBVFVI
    VDVEUKULUMUTVGVOFOZVAGZTZPVTVIVBQZVMPZVTVFVBQZVJVIVTVCQZPVFVTVCQWBUTWAV
    OVGTWDWEUNVGVOWAUOVABVBVTVIVFVDVEUPUQVJVMWFWCVSVIVTVBVRFRZSUJVFVTVBVHWG
    SURUS $.
  $}

  ${
    $d D a $.  $d D b $.  $d O a $.  $d O b $.  $d V a $.  $d V b $.
    $d a b $.
    oduposb.h1 $e |- D = ( ODual ` O ) $.
    $( Being a poset is a self-dual property.  (Contributed by Stefan
       O'Rear, 29-Jan-2015.) $)
    oduposb $p |- ( O e. V -> ( O e. Poset <-> D e. Poset ) ) $=
    ( va vb wcel cpo odupos codu cfv eqid cbs odubas a1i cv cple wbr ccnv
    wa cvv fvexd id wceq eqidd wb oduleval eqcomi breqi vex 3bitri pospropd
    brcnv imbitrid impbid2 ) BCGZBHGZAHGZABDIURAJKZHGUPUQUSAUSLZIUPEBMKZFUS
    BUACUPAJUBUPUCVAUSMKUDUPVAUSAUTVAABDVALNNOUPVAUEEPZFPZUSQKZRZVBVCBQKZRZ
    UFUPVBVAGVCVAGTTVEVBVCVFSZSZRVCVBVHRVGVBVCVDVIVIVDUSVHAUTAVFBDVFLUGUGUH
    UIVBVCVHEUJZFUJZUMVCVBVFVKVJUMUKOULUNUO $.
  $}

  ${
    $( Define less-than ordering for posets and related structures.  Unlike
       ~ df-base and ~ df-ple , this is a derived component extractor and
       not an extensible structure component extractor that defines the
       poset.  (Contributed by NM, 12-Oct-2011.)  (Revised by Mario
       Carneiro, 8-Feb-2015.) $)
    df-plt $a |- lt = ( p e. _V |-> ( ( le ` p ) \ _I ) ) $.
  $}

  ${
    $d .<_ p $.  $d K p $.
    pltfval.h1 $e |- .<_ = ( le ` K ) $.
    pltfval.h2 $e |- .< = ( lt ` K ) $.
    $( Value of the less-than relation.  (Contributed by Mario Carneiro,
       8-Feb-2015.) $)
    pltfval $p |- ( K e. A -> .< = ( .<_ \ _I ) ) $=
    ( vp wcel cplt cfv cid cdif cvv wceq elex cv cple fveq2 eqtr4di difeq1d
    df-plt fvexi difexi fvmpt syl eqtrid ) CAHZBCIJZDKLZFUGCMHUHUINCAOGCGPZ
    QJZKLUIMIUJCNZUKDKULUKCQJDUJCQRESTGUADKDCQEUBUCUDUEUF $.
  $}

  ${
    pltval.h1 $e |- .<_ = ( le ` K ) $.
    pltval.h2 $e |- .< = ( lt ` K ) $.
    $( Less-than relation.  ( ~ df-pss analog.)  (Contributed by NM,
       12-Oct-2011.) $)
    pltval $p |- ( ( K e. A /\ X e. B /\ Y e. C ) -> ( X .< Y <-> ( X .<_ Y /\
      X
  =/= Y ) ) ) $=
    ( wcel wbr wne wa wb cid cdif pltfval breqd wn necon3bbid adantl anbi2d
    brdif ideqg bitrid sylan9bb 3impb ) EAKZGBKZHCKZGHDLZGHFLZGHMZNZOUIULGH
    FPQZLZUJUKNZUOUIDUPGHADEFIJRSUQUMGHPLZTZNURUOGHFPUDURUTUNUMUKUTUNOUJUKU
    SGHGHCUEUAUBUCUFUGUH $.
  $}

  ${
    pltle.h1 $e |- .<_ = ( le ` K ) $.
    pltle.h2 $e |- .< = ( lt ` K ) $.
    $( "Less than" implies "less than or equal to".  ( ~ pssss analog.)
       (Contributed by NM, 4-Dec-2011.) $)
    pltle $p |- ( ( K e. A /\ X e. B /\ Y e. C ) -> ( X .< Y -> X .<_ Y ) ) $=
    ( wcel w3a wbr wne pltval simprbda ex ) EAKGBKHCKLZGHDMZGHFMZRSTGHNABCD
    EFGHIJOPQ $.
  $}

  ${
    pltne.h1 $e |- .< = ( lt ` K ) $.
    $( The "less than" relation is not reflexive.  ( ~ df-pss analog.)
       (Contributed by NM, 2-Dec-2011.) $)
    pltne $p |- ( ( K e. A /\ X e. B /\ Y e. C ) -> ( X .< Y -> X =/= Y ) ) $=
    ( wcel w3a wbr wne cple cfv eqid pltval simplbda ex ) EAIFBIGCIJZFGDKZF
    GLZSTFGEMNZKUAABCDEUBFGUBOHPQR $.
  $}

  ${
    pltirr.h1 $e |- .< = ( lt ` K ) $.
    $( The "less than" relation is not reflexive.  ( ~ pssirr analog.)
       (Contributed by NM, 7-Feb-2012.) $)
    pltirr $p |- ( ( K e. A /\ X e. B ) -> -. X .< X ) $=
    ( wcel wa wceq wbr wn eqid wne wi pltne 3anidm23 necon2bd mpi ) DAGZEBG
    ZHZEEIEECJZKELUAUBEESTUBEEMNABBCDEEFOPQR $.
  $}

  ${
    pleval2i.h1 $e |- B = ( Base ` K ) $.
    pleval2i.h2 $e |- .<_ = ( le ` K ) $.
    pleval2i.h3 $e |- .< = ( lt ` K ) $.
    $( One direction of ~ pleval2 .  (Contributed by Mario Carneiro,
       8-Feb-2015.) $)
    pleval2i $p |- ( ( X e. B /\ Y e. B ) -> ( X .<_ Y -> ( X .< Y \/ X = Y ) )
      )
  $=
    ( wcel wa wbr wceq wo wne cbs cdm wb cfv elfvdm eleq2s mpancom necon1bd
    adantr pltval 3expb biimpar expr orrd ex ) EAJZFAJZKZEFDLZEFBLZEFMZNUMU
    NKZUOUPUQUOEFUMUNEFOZUOUMUOUNURKZCPQZJZUMUOUSRZUKVAULVAECPSAECPTGUAUDVA
    UKULVBUTAABCDEFHIUEUFUBUGUHUCUIUJ $.
  $}

  ${
    pleval2.h1 $e |- B = ( Base ` K ) $.
    pleval2.h2 $e |- .<_ = ( le ` K ) $.
    pleval2.h3 $e |- .< = ( lt ` K ) $.
    $( "Less than or equal to" in terms of "less than".  ( ~ sspss analog.)
       (Contributed by NM, 17-Oct-2011.)  (Revised by Mario Carneiro,
       8-Feb-2015.) $)
    pleval2 $p |- ( ( K e. Poset /\ X e. B /\ Y e. B ) -> ( X .<_ Y <-> ( X .<
      Y
  \/ X = Y ) ) ) $=
    ( cpo wcel w3a wbr wceq wo wi pleval2i 3adant1 pltle posref jaod impbid
    3adant3 breq2 syl5ibcom ) CJKZEAKZFAKZLZEFDMZEFBMZEFNZOZUGUHUJUMPUFABCD
    EFGHIQRUIUKUJULJAABCDEFHISUIEEDMZULUJUFUGUNUHACDEGHTUCEFEDUDUEUAUB $.
  $}

  ${
    pltnle.h1 $e |- B = ( Base ` K ) $.
    pltnle.h2 $e |- .<_ = ( le ` K ) $.
    pltnle.h3 $e |- .< = ( lt ` K ) $.
    $( "Less than" implies not converse "less than or equal to".
       (Contributed by NM, 18-Oct-2011.) $)
    pltnle $p |- ( ( ( K e. Poset /\ X e. B /\ Y e. B ) /\ X .< Y ) -> -. Y .<_
      X
  ) $=
    ( cpo wcel w3a wbr wn wne wa pltval wceq posasymb biimpd expdimp sylbid
    necon3ad expimpd imp ) CJKEAKFAKLZEFBMZFEDMZNZUFUGEFDMZEFOZPUIJAABCDEFH
    IQUFUJUKUIUFUJPUHEFUFUJUHEFRZUFUJUHPULACDEFGHSTUAUCUDUBUE $.
  $}

  ${
    pltval3.h1 $e |- B = ( Base ` K ) $.
    pltval3.h2 $e |- .<_ = ( le ` K ) $.
    pltval3.h3 $e |- .< = ( lt ` K ) $.
    $( Alternate expression for the "less than" relation.  ( ~ dfpss3
       analog.)  (Contributed by NM, 4-Nov-2011.) $)
    pltval3 $p |- ( ( K e. Poset /\ X e. B /\ Y e. B ) -> ( X .< Y <-> ( X .<_
      Y
  /\ -. Y .<_ X ) ) ) $=
    ( cpo wcel w3a wbr wne wa wn pltval wceq wi posref 3adant3 breq1 adantr
    syl5ibcom posasymb biimpd expdimp impbid necon3abid pm5.32da bitrd ) CJ
    KZEAKZFAKZLZEFBMEFDMZEFNZOUPFEDMZPZOJAABCDEFHIQUOUPUQUSUOUPOZUREFUTEFRZ
    URUOVAURSUPUOEEDMZVAURULUMVBUNACDEGHTUAEFEDUBUDUCUOUPURVAUOUPUROVAACDEF
    GHUEUFUGUHUIUJUK $.
  $}

  ${
    pltnlt.h1 $e |- B = ( Base ` K ) $.
    pltnlt.h2 $e |- .< = ( lt ` K ) $.
    $( The less-than relation implies the negation of its inverse.
       (Contributed by NM, 18-Oct-2011.) $)
    pltnlt $p |- ( ( ( K e. Poset /\ X e. B /\ Y e. B ) /\ X .< Y ) -> -. Y .<
      X
  ) $=
    ( cpo wcel w3a wbr wa cple cfv eqid pltnle wi pltle 3com23 adantr mtod
    ) CHIZDAIZEAIZJZDEBKZLEDBKZEDCMNZKZABCUHDEFUHOZGPUEUGUIQZUFUBUDUCUKHAAB
    CUHEDUJGRSTUA $.
  $}

  ${
    pltn2lp.h1 $e |- B = ( Base ` K ) $.
    pltn2lp.h2 $e |- .< = ( lt ` K ) $.
    $( The less-than relation has no 2-cycle loops.  ( ~ pssn2lp analog.)
       (Contributed by NM, 2-Dec-2011.) $)
    pltn2lp $p |- ( ( K e. Poset /\ X e. B /\ Y e. B ) -> -. ( X .< Y /\ Y .< X
      )
  ) $=
    ( cpo wcel w3a wbr wn wi wa cple cfv eqid pltnle ex pltle 3com23 nsyld
    imnan sylib ) CHIZDAIZEAIZJZDEBKZEDBKZLMUIUJNLUHUIEDCOPZKZUJUHUIULLABCU
    KDEFUKQZGRSUEUGUFUJULMHAABCUKEDUMGTUAUBUIUJUCUD $.
  $}

  ${
    plttr.h1 $e |- B = ( Base ` K ) $.
    plttr.h2 $e |- .< = ( lt ` K ) $.
    $( The less-than relation is transitive.  ( ~ psstr analog.)
       (Contributed by NM, 2-Dec-2011.) $)
    plttr $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .<
      Y
  /\ Y .< Z ) -> X .< Z ) ) $=
    ( cpo wcel w3a wa wbr cple cfv wne wi pltle 3adant3r3 wn eqid 3adant3r1
    postr syl2and wceq pltn2lp anbi2d notbid syl5ibcom necon2ad jcad pltval
    breq2 wb 3adant3r2 sylibrd ) CIJZDAJZEAJZFAJZKLZDEBMZEFBMZLZDFCNOZMZDFP
    ZLZDFBMZVAVDVFVGVAVBDEVEMZVCEFVEMZVFUQURUSVBVJQUTIAABCVEDEVEUAZHRSUQUSU
    TVCVKQURIAABCVEEFVLHRUBACVEDEFGVLUCUDVAVDDFVAVBEDBMZLZTZDFUEZVDTUQURUSV
    OUTABCDEGHUFSVPVNVDVPVMVCVBDFEBUMUGUHUIUJUKUQURUTVIVHUNUSIAABCVEDFVLHUL
    UOUP $.
  $}

  ${
    pltletr.h1 $e |- B = ( Base ` K ) $.
    pltletr.h2 $e |- .<_ = ( le ` K ) $.
    pltletr.h3 $e |- .< = ( lt ` K ) $.
    $( Transitive law for chained "less than" and "less than or equal to".
       ( ~ psssstr analog.)  (Contributed by NM, 2-Dec-2011.) $)
    pltletr $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X
      .<
  Y /\ Y .<_ Z ) -> X .< Z ) ) $=
    ( cpo wcel w3a wa wbr wceq wo wb pleval2 3adant3r1 adantr plttr expdimp
    wi breq2 biimpcd adantl jaod sylbid expimpd ) CKLZEALZFALZGALZMNZEFBOZF
    GDOZEGBOZUOUPNZUQFGBOZFGPZQZURUOUQVBRZUPUKUMUNVCULABCDFGHIJSTUAUSUTURVA
    UOUPUTURABCEFGHJUBUCUPVAURUDUOVAUPURFGEBUEUFUGUHUIUJ $.
  $}

  ${
    plelttr.h1 $e |- B = ( Base ` K ) $.
    plelttr.h2 $e |- .<_ = ( le ` K ) $.
    plelttr.h3 $e |- .< = ( lt ` K ) $.
    $( Transitive law for chained "less than or equal to" and "less than".
       ( ~ sspsstr analog.)  (Contributed by NM, 2-May-2012.) $)
    plelttr $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X
      .<_
  Y /\ Y .< Z ) -> X .< Z ) ) $=
    ( cpo wcel w3a wa wbr wceq wo wi wb pleval2 3adant3r3 plttr biimprd a1i
    expd breq1 jaod sylbid impd ) CKLZEALZFALZGALZMNZEFDOZFGBOZEGBOZUNUOEFB
    OZEFPZQZUPUQRZUJUKULUOUTSUMABCDEFHIJTUAUNURVAUSUNURUPUQABCEFGHJUBUEUSVA
    RUNUSUQUPEFGBUFUCUDUGUHUI $.
  $}

  ${
    $d .< x $.  $d .< y $.  $d .< z $.  $d .<_ x $.  $d .<_ y $.
    $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.  $d K x $.  $d K y $.
    $d K z $.  $d V x $.  $d V y $.  $d V z $.  $d x y $.  $d x z $.
    $d y z $.
    pospo.h1 $e |- B = ( Base ` K ) $.
    pospo.h2 $e |- .<_ = ( le ` K ) $.
    pospo.h3 $e |- .< = ( lt ` K ) $.
    $( Write a poset structure in terms of the proper-class poset predicate
       (strict less than version).  (Contributed by Mario Carneiro,
       8-Feb-2015.) $)
    pospo $p |- ( K e. V -> ( K e. Poset <-> ( .< Po B /\ ( _I |` B ) C_ .<_ )
      )
  ) $=
    ( vx.wal vy.tru vz wcel wa cv a1i wceq wbr simpl syl2anc wi cpo wpo cid
    cres wss pltirr plttr ispod wrel relres cop copab eqcomi eleq2i opabidw
    opabresid bitr3i posref df-br breq2 bitr3id syl5ibrcom expimpd biimtrid
    relssdv jca cbs cfv cple equid wb simpr resieq mpbiri simplrr ssbrd mpd
    wo pleval2i 3adant1 ancoms wn simprl po2nr 3impb syl3an1 pm2.21d ccased
    w3a equcomd syl2and simpr1 simpr2 simpr3 potr sylan simpll syl3anc syld
    pltle breq1 biimpar syl5 biimpac syldan eqtr breq2d syl5ibcom isposd ex
    impbid2 ) CELZCUALZABUBZUCAUDZDUEZMZXMXNXPXMIAJKBUAABCINZHUFABCXRJNZKNZ
    FHUGUHXMIXODJXOUIXMUCAUJOXRXSUKZXOLZXRALZXSXRPZMZXMYADLZYBYAYEIJULZLYEY
    GXOYAXOYGIAJUPUMUNYEIJUOUQXMYCYDYFXMYCMYFYDXRXRDQZACDXRFGURYFXRXSDQZYDY
    HXRXSDUSXSXRXRDUTVAVBVCVDVEVFXLXQXMXLXQMZIAJKCDEXLXQRACVGVHPYJFODCVIVHP
    YJGOYJYCMZXRXRXOQZYHYKYLXRXRPZIVJYKYCYCYLYMVKYJYCVLZYNAXRXRVMSVNYKXODXR
    XRXLXNXPYCVOVPVQZYJYCXSALZWIZYIXRXSBQZXRXSPZVRZXSXRDQZXSXRBQZYDVRZYSYCY
    PYIYTTZYJABCDXRXSFGHVSZVTYCYPUUAUUCTZYJYPYCUUFABCDXSXRFGHVSWAVTYQYRUUBY
    SYDYSYQYRUUBMZYSYJXNYCYPUUGWBZXLXNXPWCZXNYCYPUUHAXRXSBWDWEWFWGYSUUBMYST
    YQYSUUBROYRYDMZYSTYQUUJJIYRYDVLWJOYSYDMYSTYQYSYDROWHWKYJYCYPXTALZWIZMZY
    IYTXSXTDQZXSXTBQZXSXTPZVRZXRXTDQZUUMYCYPUUDYJYCYPUUKWLZYJYCYPUUKWMZUUES
    UUMYPUUKUUNUUQTUUTYJYCYPUUKWNZABCDXSXTFGHVSSUUMYRUUOYSUUPUURUUMYRUUOMZX
    RXTBQZUURYJXNUULUVBUVCTUUIAXRXSXTBWOWPUUMXLYCUUKUVCUURTXLXQUULWQUUSUVAE
    AABCDXRXTGHWTWRZWSYSUUOMUVCUUMUURYSUVCUUOXRXSXTBXAXBUVDXCYRUUPMUVCUUMUU
    RUUPYRUVCXSXTXRBUTXDUVDXCUUMYHYSUUPMZUURYJUULYCYHUUSYOXEUVEXRXTXRDXRXSX
    TXFXGXHWHWKXIXJXK $.
  $}

  ${
    $d p s $.  $d p x $.  $d p y $.  $d p z $.  $d s x $.  $d s y $.
    $d s z $.  $d x y $.  $d x z $.  $d y z $.
    $( Define the least upper bound (LUB) of a set of (poset) elements.
       The domain is restricted to exclude sets ` s ` for which the LUB
       doesn't exist uniquely.  (Contributed by NM, 12-Sep-2011.)  (Revised
       by NM, 6-Sep-2018.) $)
    df-lub $a |- lub = ( p e. _V |-> ( ( s e. ~P ( Base ` p ) |-> ( iota_ x e.
      (
  Base ` p ) ( A. y e. s y ( le ` p ) x /\ A. z e. ( Base ` p ) ( A. y e. s y (
  le ` p ) z -> x ( le ` p ) z ) ) ) ) |` { s | E! x e. ( Base ` p ) ( A. y e.
  s y ( le ` p ) x /\ A. z e. ( Base ` p ) ( A. y e. s y ( le ` p ) z -> x ( le
  ` p ) z ) ) } ) ) $.
  $}

  ${
    $d p s $.  $d p x $.  $d p y $.  $d p z $.  $d s x $.  $d s y $.
    $d s z $.  $d x y $.  $d x z $.  $d y z $.
    $( Define the greatest lower bound (GLB) of a set of (poset) elements.
       The domain is restricted to exclude sets ` s ` for which the GLB
       doesn't exist uniquely.  (Contributed by NM, 12-Sep-2011.)  (Revised
       by NM, 6-Sep-2018.) $)
    df-glb $a |- glb = ( p e. _V |-> ( ( s e. ~P ( Base ` p ) |-> ( iota_ x e.
      (
  Base ` p ) ( A. y e. s x ( le ` p ) y /\ A. z e. ( Base ` p ) ( A. y e. s z (
  le ` p ) y -> z ( le ` p ) x ) ) ) ) |` { s | E! x e. ( Base ` p ) ( A. y e.
  s x ( le ` p ) y /\ A. z e. ( Base ` p ) ( A. y e. s z ( le ` p ) y -> z ( le
  ` p ) x ) ) } ) ) $.
  $}

  ${
    $d p x $.  $d p y $.  $d p z $.  $d x y $.  $d x z $.  $d y z $.
    $( Define poset join.  (Contributed by NM, 12-Sep-2011.)  (Revised by
       Mario Carneiro, 3-Nov-2015.) $)
    df-join $a |- join = ( p e. _V |-> { <. <. x , y >. , z >. | { x , y } (
      lub
  ` p ) z } ) $.
  $}

  ${
    $d p x $.  $d p y $.  $d p z $.  $d x y $.  $d x z $.  $d y z $.
    $( Define poset meet.  (Contributed by NM, 12-Sep-2011.)  (Revised by
       NM, 8-Sep-2018.) $)
    df-meet $a |- meet = ( p e. _V |-> { <. <. x , y >. , z >. | { x , y } (
      glb
  ` p ) z } ) $.
  $}

  ${
    $d .<_ p $.  $d B p $.  $d B s $.  $d B x $.  $d B z $.  $d K p $.
    $d K s $.  $d K x $.  $d K y $.  $d K z $.  $d p s $.  $d p x $.
    $d p y $.  $d p z $.  $d s x $.  $d s y $.  $d s z $.  $d x y $.
    $d x z $.  $d y z $.
    lubfval.h1 $e |- B = ( Base ` K ) $.
    lubfval.h2 $e |- .<_ = ( le ` K ) $.
    lubfval.h3 $e |- U = ( lub ` K ) $.
    lubfval.h4 $e |- ( ps <-> ( A. y e. s y .<_ x /\ A. z e. B ( A. y e. s y
      .<_
  z -> x .<_ z ) ) ) $.
    lubfval.h5 $e |- ( ph -> K e. V ) $.
    $( Value of the least upper bound function of a poset.  (Contributed by
       NM, 12-Sep-2011.)  (Revised by NM, 6-Sep-2018.) $)
    lubfval $p |- ( ph -> U = ( ( s e. ~P B |-> ( iota_ x e. B ps ) ) |` { s |
      E!
  x e. B ps } ) ) $=
    ( cfv cv wbr wral vp wcel cvv cpw crio cmpt wreu cres wceq elex club wi
    cab wa cple fveq2 eqtr4di pweqd breqd ralbidv imbi12d raleqbidv anbi12d
    cbs riotaeqbidv mpteq12dv reubidv wb reueq1 bitrd abbidv reseq12d fvexi
    syl df-lub pwex mptex resex fvmpt a1i riotabiia mpteq2i reubii reseq12i
    abbii 3eqtr4g 3syl ) AIKUBIUCUBZHGDUDZBCDUEZUFZBCDUGZGUMZUHZUIPIKUJWHIU
    KQGWIERZCRZJSZEGRZTZWOFRZJSZEWRTZWPWTJSZULZFDTZUNZCDUEZUFZXFCDUGZGUMZUH
    ZHWNUAIGUARZVDQZUDZWOWPXLUOQZSZEWRTZWOWTXOSZEWRTZWPWTXOSZULZFXMTZUNZCXM
    UEZUFZYCCXMUGZGUMZUHXKUCUKXLIUIZYEXHYGXJYHGXNYDWIXGYHXMDYHXMIVDQDXLIVDU
    PLUQZURYHYCXFCXMDYIYHXQWSYBXEYHXPWQEWRYHXOJWOWPYHXOIUOQJXLIUOUPMUQZUSUT
    YHYAXDFXMDYIYHXSXBXTXCYHXRXAEWRYHXOJWOWTYJUSUTYHXOJWPWTYJUSVAVBVCZVEVFY
    HYFXIGYHYFXFCXMUGZXIYHYCXFCXMYKVGYHXMDUIYLXIVHYIXFCXMDVIVNVJVKVLCEFGUAV
    OXHXJGWIXGDDIVDLVMVPVQVRVSNWKXHWMXJGWIWJXGBXFCDBXFVHWPDUBOVTWAWBWLXIGBX
    FCDOWCWEWDWFWG $.
  $}

  ${
    $d B s $.  $d B x $.  $d B z $.  $d K s $.  $d K x $.  $d K y $.
    $d K z $.  $d s x $.  $d s y $.  $d s z $.  $d x y $.  $d x z $.
    $d y z $.
    lubdm.h1 $e |- B = ( Base ` K ) $.
    lubdm.h2 $e |- .<_ = ( le ` K ) $.
    lubdm.h3 $e |- U = ( lub ` K ) $.
    lubdm.h4 $e |- ( ps <-> ( A. y e. s y .<_ x /\ A. z e. B ( A. y e. s y .<_
      z
  -> x .<_ z ) ) ) $.
    lubdm.h5 $e |- ( ph -> K e. V ) $.
    $( Domain of the least upper bound function of a poset.  (Contributed
       by NM, 6-Sep-2018.) $)
    lubdm $p |- ( ph -> dom U = { s e. ~P B | E! x e. B ps } ) $=
    ( cdm cpw crio cin cmpt wreu cab cres crab lubfval dmeqd riotaex dmmpti
    eqid ineq2i dmres dfrab2 3eqtr4i eqtrdi ) AHQGDRZBCDSZUAZBCDUBZGUCZUDZQ
    ZUSGUPUEZAHVAABCDEFGHIJKLMNOPUFUGUTURQZTUTUPTVBVCVDUPUTGUPUQURBCDUHURUJ
    UIUKURUTULUSGUPUMUNUO $.
  $}

  ${
    $d K s $.  $d K x $.  $d K y $.  $d K z $.  $d s x $.  $d s y $.
    $d s z $.  $d x y $.  $d x z $.  $d y z $.
    lubfun.h1 $e |- U = ( lub ` K ) $.
    $( The LUB is a function.  (Contributed by NM, 9-Sep-2018.) $)
    lubfun $p |- Fun U $=
    ( v.vs vy.tru vx.wal vz cvv wcel wfun cbs cfv cv wbr wral funeqd mpbiri
    eqid c0 club cpw cple wi wa crio cmpt wreu cab cres funmpt funres ax-mp
    biid id lubfval wn fun0 fvprc eqtrid pm2.61i ) BHIZAJZVAVBDBKLZUAZEMZFM
    ZBUBLZNEDMZOVEGMZVGNEVHOVFVIVGNUCGVCOUDZFVCUEZUFZVJFVCUGDUHZUIZJZVLJVOD
    VDVKUJVMVLUKULVAAVNVAVJFVCEGDABVGHVCRVGRCVJUMVAUNUOPQVAUPZVBSJUQVPASVPA
    BTLSCBTURUSPQUT $.
  $}

  ${
    $d B s $.  $d B x $.  $d B z $.  $d K s $.  $d K x $.  $d K y $.
    $d K z $.  $d S s $.  $d S x $.  $d S y $.  $d S z $.  $d ps s $.
    $d s x $.  $d s y $.  $d s z $.  $d x y $.  $d x z $.  $d y z $.
    lubeldm.h1 $e |- B = ( Base ` K ) $.
    lubeldm.h2 $e |- .<_ = ( le ` K ) $.
    lubeldm.h3 $e |- U = ( lub ` K ) $.
    lubeldm.h4 $e |- ( ps <-> ( A. y e. S y .<_ x /\ A. z e. B ( A. y e. S y
      .<_
  z -> x .<_ z ) ) ) $.
    lubeldm.h5 $e |- ( ph -> K e. V ) $.
    $( Member of the domain of the least upper bound function of a poset.
       (Contributed by NM, 7-Sep-2018.) $)
    lubeldm $p |- ( ph -> ( S e. dom U <-> ( S C_ B /\ E! x e. B ps ) ) ) $=
    ( v.vs cv wral wa cdm wcel wbr wreu cpw crab wss biid lubdm eleq2d wceq
    wi raleq imbi1d ralbidv anbi12d reubidv reubii bitr4di elrab cbs anbi1i
    fvexi elpw2 bitri bitrdi ) AGHUAZUBGERZCRZJUCZEQRZSZVHFRZJUCZEVKSZVIVMJ
    UCZULZFDSZTZCDUDZQDUEZUFZUBZGDUGZBCDUDZTZAVGWBGAVSCDEFQHIJKLMNVSUHPUIUJ
    WCGWAUBZWETWFVTWEQGWAVKGUKZVTVJEGSZVNEGSZVPULZFDSZTZCDUDWEWHVSWMCDWHVLW
    IVRWLVJEVKGUMWHVQWKFDWHVOWJVPVNEVKGUMUNUOUPUQBWMCDOURUSUTWGWDWEGDDIVALV
    CVDVBVEVF $.
  $}

  ${
    $d B x $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.  $d S x $.
    $d S y $.  $d S z $.  $d x y $.  $d x z $.  $d y z $.
    lubelss.h1 $e |- B = ( Base ` K ) $.
    lubelss.h2 $e |- .<_ = ( le ` K ) $.
    lubelss.h3 $e |- U = ( lub ` K ) $.
    lubelss.h4 $e |- ( ph -> K e. V ) $.
    lubelss.h5 $e |- ( ph -> S e. dom U ) $.
    $( A member of the domain of the least upper bound function is a subset
       of the base set.  (Contributed by NM, 7-Sep-2018.) $)
    lubelss $p |- ( ph -> S C_ B ) $=
    ( vy.tru vx.wal vz wss cv wbr wral wa wreu cdm wcel biid lubeldm simpld
    wi mpbid ) ACBPZMQZNQZFRMCSUJOQZFRMCSUKULFRUGOBSTZNBUAZACDUBUCUIUNTLAUM
    NBMOCDEFGHIJUMUDKUEUHUF $.
  $}

  ${
    $d B x $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.  $d S x $.
    $d S y $.  $d S z $.  $d x y $.  $d x z $.  $d y z $.
    lubeu.h1 $e |- B = ( Base ` K ) $.
    lubeu.h2 $e |- .<_ = ( le ` K ) $.
    lubeu.h3 $e |- U = ( lub ` K ) $.
    lubeu.h4 $e |- ( ps <-> ( A. y e. S y .<_ x /\ A. z e. B ( A. y e. S y .<_
      z
  -> x .<_ z ) ) ) $.
    lubeu.h5 $e |- ( ph -> K e. V ) $.
    lubeu.h6 $e |- ( ph -> S e. dom U ) $.
    $( Unique existence proper of a member of the domain of the least upper
       bound function of a poset.  (Contributed by NM, 7-Sep-2018.) $)
    lubeu $p |- ( ph -> E! x e. B ps ) $=
    ( wss wreu cdm wcel wa lubeldm mpbid simprd ) AGDRZBCDSZAGHTUAUFUGUBQAB
    CDEFGHIJKLMNOPUCUDUE $.
  $}

  ${
    $d B s $.  $d B x $.  $d B z $.  $d K s $.  $d K x $.  $d K y $.
    $d K z $.  $d S s $.  $d S x $.  $d S y $.  $d S z $.  $d ps s $.
    $d s x $.  $d s y $.  $d s z $.  $d x y $.  $d x z $.  $d y z $.
    lubval.h1 $e |- B = ( Base ` K ) $.
    lubval.h2 $e |- .<_ = ( le ` K ) $.
    lubval.h3 $e |- U = ( lub ` K ) $.
    lubval.h4 $e |- ( ps <-> ( A. y e. S y .<_ x /\ A. z e. B ( A. y e. S y .<_
      z
  -> x .<_ z ) ) ) $.
    lubval.h5 $e |- ( ph -> K e. V ) $.
    lubval.h6 $e |- ( ph -> S C_ B ) $.
    $( Value of the least upper bound function of a poset.  Out-of-domain
       arguments (those not satisfying ` S e. dom U ` ) are allowed for
       convenience, evaluating to the empty set.  (Contributed by NM,
       12-Sep-2011.)  (Revised by NM, 9-Sep-2018.) $)
    lubval $p |- ( ph -> ( U ` S ) = ( iota_ x e. B ps ) ) $=
    ( v.vs wceq wral cdm wcel cfv crio wa cpw cv wbr wi cmpt wreu cres biid
    adantr lubfval fveq1d simpr lubeu raleq ralbidv anbi12d bitr4di reubidv
    cab imbi1d elabd fvresd wss cbs fvexi elpw2 sylibr riotabidv eqid fvmpt
    riotaex syl 3eqtrd wn c0 ndmfv adantl lubeldm biimprd con3dimp riotaund
    mpand eqtr4d pm2.61dan ) AGHUAZUBZGHUCZBCDUDZSAWKUEZWLGRDUFZEUGZCUGZJUH
    ZERUGZTZWPFUGZJUHZEWSTZWQXAJUHZUIZFDTZUEZCDUDZUJZXGCDUKZRVDZULZUCGXIUCZ
    WMWNGHXLWNXGCDEFRHIJKLMNXGUMAIKUBWKPUNZUOUPWNGXKXIWNXJBCDUKZRGWJAWKUQZW
    NBCDEFGHIJKLMNOXNXPURWSGSZXGBCDXQXGWREGTZXBEGTZXDUIZFDTZUEBXQWTXRXFYAWR
    EWSGUSXQXEXTFDXQXCXSXDXBEWSGUSVEUTVAOVBZVCVFVGWNGWOUBZXMWMSWNGDVHZYCAYD
    WKQUNGDDIVILVJVKVLRGXHWMWOXIXQXGBCDYBVMXIVNBCDVPVOVQVRAWKVSZUEZWLVTWMYE
    WLVTSAGHWAWBYFXOVSWMVTSAXOWKAYDXOWKQAWKYDXOUEABCDEFGHIJKLMNOPWCWDWGWEBC
    DWFVQWHWI $.
  $}

  ${
    $d B x $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.  $d S x $.
    $d S y $.  $d S z $.  $d x y $.  $d x z $.  $d y z $.
    lubcl.h1 $e |- B = ( Base ` K ) $.
    lubcl.h2 $e |- U = ( lub ` K ) $.
    lubcl.h3 $e |- ( ph -> K e. V ) $.
    lubcl.h4 $e |- ( ph -> S e. dom U ) $.
    $( The least upper bound function value belongs to the base set.
       (Contributed by NM, 7-Sep-2018.) $)
    lubcl $p |- ( ph -> ( U ` S ) e. B ) $=
    ( vy.tru vx.wal vz cfv cv cple wbr wral wi wa crio lubelss lubval lubeu
    eqid biid wreu wcel riotacl syl eqeltrd ) ACDNKOZLOZEPNZQKCRULMOZUNQKCR
    UMUOUNQSMBRTZLBUAZBAUPLBKMCDEUNFGUNUEZHUPUFZIABCDEUNFGURHIJUBUCAUPLBUGU
    QBUHAUPLBKMCDEUNFGURHUSIJUDUPLBUIUJUK $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d B x $.  $d B z $.  $d K x $.  $d K y $.
    $d K z $.  $d S x $.  $d S y $.  $d S z $.  $d U x $.  $d U y $.
    $d U z $.  $d x y $.  $d x z $.  $d y z $.
    lubprop.h1 $e |- B = ( Base ` K ) $.
    lubprop.h2 $e |- .<_ = ( le ` K ) $.
    lubprop.h3 $e |- U = ( lub ` K ) $.
    lubprop.h4 $e |- ( ph -> K e. V ) $.
    lubprop.h5 $e |- ( ph -> S e. dom U ) $.
    $( Properties of greatest lower bound of a poset.  (Contributed by NM,
       22-Oct-2011.)  (Revised by NM, 7-Sep-2018.) $)
    lubprop $p |- ( ph -> ( A. y e. S y .<_ ( U ` S ) /\ A. z e. B ( A. y e. S
      y
  .<_ z -> ( U ` S ) .<_ z ) ) ) $=
    ( vx.wal cv wbr wral wi wa crio wceq biid lubelss lubval eqcomd wcel wb
    cfv wreu lubcl lubeu breq2 ralbidv imbi2d anbi12d riota2 syl2anc mpbird
    breq1 ) ACPZEFUIZHQZCERZVADPZHQCERZVBVEHQZSZDBRZTZVAOPZHQZCERZVFVKVEHQZ
    SZDBRZTZOBUAZVBUBZAVBVRAVQOBCDEFGHIJKLVQUCZMABEFGHIJKLMNUDUEUFAVBBUGVQO
    BUJVJVSUHABEFGIJLMNUKAVQOBCDEFGHIJKLVTMNULVQVJOBVBVKVBUBZVMVDVPVIWAVLVC
    CEVKVBVAHUMUNWAVOVHDBWAVNVGVFVKVBVEHUTUOUNUPUQURUS $.
  $}

  ${
    $d .<_ y $.  $d B z $.  $d K y $.  $d K z $.  $d S y $.  $d S z $.
    $d U y $.  $d U z $.  $d X y $.  $d y z $.
    luble.h1 $e |- B = ( Base ` K ) $.
    luble.h2 $e |- .<_ = ( le ` K ) $.
    luble.h3 $e |- U = ( lub ` K ) $.
    luble.h4 $e |- ( ph -> K e. V ) $.
    luble.h5 $e |- ( ph -> S e. dom U ) $.
    luble.h6 $e |- ( ph -> X e. S ) $.
    $( The greatest lower bound is the least element.  (Contributed by NM,
       22-Oct-2011.)  (Revised by NM, 7-Sep-2018.) $)
    luble $p |- ( ph -> X .<_ ( U ` S ) ) $=
    ( vy.tru vz cv cfv wbr wral breq1 wi lubprop simpld rspcdva ) AOQZCDRZF
    SZHUGFSOCHUFHUGFUAAUHOCTUFPQZFSOCTUGUIFSUBPBTABOPCDEFGIJKLMUCUDNUE $.
  $}

  ${
    $d .<_ w $.  $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B w $.
    $d B x $.  $d B y $.  $d B z $.  $d K w $.  $d K x $.  $d K z $.
    $d X w $.  $d X x $.  $d X y $.  $d X z $.  $d ph w $.  $d ph x $.
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    lublecllem.h1 $e |- B = ( Base ` K ) $.
    lublecllem.h2 $e |- .<_ = ( le ` K ) $.
    lublecllem.h3 $e |- U = ( lub ` K ) $.
    lublecllem.h4 $e |- ( ph -> K e. Poset ) $.
    lublecllem.h5 $e |- ( ph -> X e. B ) $.
    $( Lemma for ~ lublecl and ~ lubid .  (Contributed by NM,
       8-Sep-2018.) $)
    lublecllem $p |- ( ( ph /\ x e. B ) -> ( ( A. z e. { y e. B | y .<_ X } z
      .<_
  x /\ A. w e. B ( A. z e. { y e. B | y .<_ X } z .<_ w -> x .<_ w ) ) <-> x =
  X ) ) $=
    ( wbr wral wi wa breq1 cv crab wcel ralrab imbi1i ralbii anbi12i posref
    wceq cpo syl2anc imbi12d rspcva syl5com mpand adantr rgen breq2 ralbidv
    idd imbi2d rspcv syl mpii simpr posasymb syl3anc biimpd ancomsd syl2and
    wb biimprd ralrimivw adantl bicomd sylan9bb imbitrid adantlr jca impbid
    pm5.5 ex bitrid ) EUAZBUAZIPZEDUAZJIPZDCUBZQZWDFUAZIPZEWIQZWEWKIPZRZFCQ
    ZSWDJIPZWFRZECQZWQWLRZECQZWNRZFCQZSZAWECUCZSZWEJUIZWJWSWPXCWHWQWFECDWGW
    DJITZUDWOXBFCWMXAWNWHWQWLECDXHUDUEUFUGXFXDXGXFWSJWEIPZXCWEJIPZXGAWSXIRX
    EAJCUCZWSXIOAJJIPZXKWSSXIAHUJUCZXKXLNOCHIJKLUHUKZWRXLXIREJCWDJUIZWQXLWF
    XIWDJJITZWDJWEITULUMUNUOUPAXCXJRXEAXCWQWQRZECQZXJXQECWDCUCWQUTUQAXKXCXR
    XJRZROXBXSFJCWKJUIZXAXRWNXJXTWTXQECXTWLWQWQWKJWDIURVAUSWKJWEIURULVBVCVD
    UPXFXJXIXGXFXJXISZXGXFXMXEXKYAXGVKAXMXENUPAXEVEAXKXEOUPCHIWEJKLVFVGVHVI
    VJXFXGXDXFXGSWSXCXGWSXFXGWRECXGWFWQWEJWDIURVLVMVNAXGXCXEAXGSZXBFCYBXKXA
    WNAXKXGOUPXKXASXLJWKIPZRZYBWNWTYDEJCXOWQXLWLYCXPWDJWKITULUMAYDYCXGWNAXL
    YDYCVKXNXLYCWAVCXGWNYCWEJWKITVOVPVQUOVMVRVSWBVTWC $.
  $}

  ${
    $d .<_ w $.  $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B w $.
    $d B x $.  $d B y $.  $d B z $.  $d K w $.  $d K x $.  $d K z $.
    $d X w $.  $d X x $.  $d X y $.  $d X z $.  $d ph w $.  $d ph x $.
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    lublecl.h1 $e |- B = ( Base ` K ) $.
    lublecl.h2 $e |- .<_ = ( le ` K ) $.
    lublecl.h3 $e |- U = ( lub ` K ) $.
    lublecl.h4 $e |- ( ph -> K e. Poset ) $.
    lublecl.h5 $e |- ( ph -> X e. B ) $.
    $( The set of all elements less than a given element has an LUB.
       (Contributed by NM, 8-Sep-2018.) $)
    lublecl $p |- ( ph -> { y e. B | y .<_ X } e. dom U ) $=
    ( vz vx.wal vw cv wbr crab wcel wral cdm wss wi wa wreu ssrab2 a1i wceq
    wb lublecllem ralrimiva reu6i syl2anc cpo biid lubeldm mpbir2and ) ACPG
    FQZCBRZDUASUSBUBZMPZNPZFQMUSTVAOPZFQMUSTVBVCFQUCOBTUDZNBUEZUTAURCBUFUGA
    GBSVDVBGUHUIZNBTVELAVFNBANBCMODEFGHIJKLUJUKVDNBGULUMAVDNBMOUSDEFUNHIJVD
    UOKUPUQ $.
  $}

  ${
    $d .<_ w $.  $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B w $.
    $d B x $.  $d B y $.  $d B z $.  $d K w $.  $d K x $.  $d K z $.
    $d X w $.  $d X x $.  $d X y $.  $d X z $.  $d ph w $.  $d ph x $.
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    lubid.h1 $e |- B = ( Base ` K ) $.
    lubid.h2 $e |- .<_ = ( le ` K ) $.
    lubid.h3 $e |- U = ( lub ` K ) $.
    lubid.h4 $e |- ( ph -> K e. Poset ) $.
    lubid.h5 $e |- ( ph -> X e. B ) $.
    $( The LUB of elements less than or equal to a fixed value equals that
       value.  (Contributed by NM, 19-Oct-2011.)  (Revised by NM,
       7-Sep-2018.) $)
    lubid $p |- ( ph -> ( U ` { y e. B | y .<_ X } ) = X ) $=
    ( vz vx.wal vw cv wbr crab cfv wral crio cpo biid wss ssrab2 a1i lubval
    wi wa lublecllem riota5 eqtrd ) ACPGFQZCBRZDSMPZNPZFQMUNTUOOPZFQMUNTUPU
    QFQUHOBTUIZNBUAGAURNBMOUNDEFUBHIJURUCKUNBUDAUMCBUEUFUGAURNBGLANBCMODEFG
    HIJKLUJUKUL $.
  $}

  ${
    $d .<_ p $.  $d B p $.  $d B s $.  $d B x $.  $d B z $.  $d K p $.
    $d K s $.  $d K x $.  $d K y $.  $d K z $.  $d p s $.  $d p x $.
    $d p y $.  $d p z $.  $d s x $.  $d s y $.  $d s z $.  $d x y $.
    $d x z $.  $d y z $.
    glbfval.h1 $e |- B = ( Base ` K ) $.
    glbfval.h2 $e |- .<_ = ( le ` K ) $.
    glbfval.h3 $e |- G = ( glb ` K ) $.
    glbfval.h4 $e |- ( ps <-> ( A. y e. s x .<_ y /\ A. z e. B ( A. y e. s z
      .<_
  y -> z .<_ x ) ) ) $.
    glbfval.h5 $e |- ( ph -> K e. V ) $.
    $( Value of the greatest lower function of a poset.  (Contributed by
       NM, 12-Sep-2011.)  (Revised by NM, 6-Sep-2018.) $)
    glbfval $p |- ( ph -> G = ( ( s e. ~P B |-> ( iota_ x e. B ps ) ) |` { s |
      E!
  x e. B ps } ) ) $=
    ( cfv cv wbr wral vp wcel cvv cpw crio cmpt wreu cres wceq elex cglb wi
    cab wa cple fveq2 eqtr4di pweqd breqd ralbidv imbi12d raleqbidv anbi12d
    cbs riotaeqbidv mpteq12dv reubidv wb reueq1 bitrd abbidv reseq12d fvexi
    syl df-glb pwex mptex resex fvmpt a1i riotabiia mpteq2i reubii reseq12i
    abbii 3eqtr4g 3syl ) AIKUBIUCUBZHGDUDZBCDUEZUFZBCDUGZGUMZUHZUIPIKUJWHIU
    KQGWICRZERZJSZEGRZTZFRZWPJSZEWRTZWTWOJSZULZFDTZUNZCDUEZUFZXFCDUGZGUMZUH
    ZHWNUAIGUARZVDQZUDZWOWPXLUOQZSZEWRTZWTWPXOSZEWRTZWTWOXOSZULZFXMTZUNZCXM
    UEZUFZYCCXMUGZGUMZUHXKUCUKXLIUIZYEXHYGXJYHGXNYDWIXGYHXMDYHXMIVDQDXLIVDU
    PLUQZURYHYCXFCXMDYIYHXQWSYBXEYHXPWQEWRYHXOJWOWPYHXOIUOQJXLIUOUPMUQZUSUT
    YHYAXDFXMDYIYHXSXBXTXCYHXRXAEWRYHXOJWTWPYJUSUTYHXOJWTWOYJUSVAVBVCZVEVFY
    HYFXIGYHYFXFCXMUGZXIYHYCXFCXMYKVGYHXMDUIYLXIVHYIXFCXMDVIVNVJVKVLCEFGUAV
    OXHXJGWIXGDDIVDLVMVPVQVRVSNWKXHWMXJGWIWJXGBXFCDBXFVHWODUBOVTWAWBWLXIGBX
    FCDOWCWEWDWFWG $.
  $}

  ${
    $d B s $.  $d B x $.  $d B z $.  $d K s $.  $d K x $.  $d K y $.
    $d K z $.  $d s x $.  $d s y $.  $d s z $.  $d x y $.  $d x z $.
    $d y z $.
    glbdm.h1 $e |- B = ( Base ` K ) $.
    glbdm.h2 $e |- .<_ = ( le ` K ) $.
    glbdm.h3 $e |- G = ( glb ` K ) $.
    glbdm.h4 $e |- ( ps <-> ( A. y e. s x .<_ y /\ A. z e. B ( A. y e. s z .<_
      y
  -> z .<_ x ) ) ) $.
    glbdm.h5 $e |- ( ph -> K e. V ) $.
    $( Domain of the greatest lower bound function of a poset.
       (Contributed by NM, 6-Sep-2018.) $)
    glbdm $p |- ( ph -> dom G = { s e. ~P B | E! x e. B ps } ) $=
    ( cdm cpw crio cin cmpt wreu cab cres crab glbfval dmeqd riotaex dmmpti
    eqid ineq2i dmres dfrab2 3eqtr4i eqtrdi ) AHQGDRZBCDSZUAZBCDUBZGUCZUDZQ
    ZUSGUPUEZAHVAABCDEFGHIJKLMNOPUFUGUTURQZTUTUPTVBVCVDUPUTGUPUQURBCDUHURUJ
    UIUKURUTULUSGUPUMUNUO $.
  $}

  ${
    $d K s $.  $d K x $.  $d K y $.  $d K z $.  $d s x $.  $d s y $.
    $d s z $.  $d x y $.  $d x z $.  $d y z $.
    glbfun.h1 $e |- G = ( glb ` K ) $.
    $( The GLB is a function.  (Contributed by NM, 9-Sep-2018.) $)
    glbfun $p |- Fun G $=
    ( v.vs vx.wal vy.tru vz cvv wcel wfun cbs cfv cv wbr wral funeqd mpbiri
    eqid c0 cglb cpw cple wi wa crio cmpt wreu cab cres funmpt funres ax-mp
    biid id glbfval wn fun0 fvprc eqtrid pm2.61i ) BHIZAJZVAVBDBKLZUAZEMZFM
    ZBUBLZNFDMZOGMZVFVGNFVHOVIVEVGNUCGVCOUDZEVCUEZUFZVJEVCUGDUHZUIZJZVLJVOD
    VDVKUJVMVLUKULVAAVNVAVJEVCFGDABVGHVCRVGRCVJUMVAUNUOPQVAUPZVBSJUQVPASVPA
    BTLSCBTURUSPQUT $.
  $}

  ${
    $d B s $.  $d B x $.  $d B z $.  $d K s $.  $d K x $.  $d K y $.
    $d K z $.  $d S s $.  $d S x $.  $d S y $.  $d S z $.  $d ps s $.
    $d s x $.  $d s y $.  $d s z $.  $d x y $.  $d x z $.  $d y z $.
    glbeldm.h1 $e |- B = ( Base ` K ) $.
    glbeldm.h2 $e |- .<_ = ( le ` K ) $.
    glbeldm.h3 $e |- G = ( glb ` K ) $.
    glbeldm.h4 $e |- ( ps <-> ( A. y e. S x .<_ y /\ A. z e. B ( A. y e. S z
      .<_
  y -> z .<_ x ) ) ) $.
    glbeldm.h5 $e |- ( ph -> K e. V ) $.
    $( Member of the domain of the greatest lower bound function of a
       poset.  (Contributed by NM, 7-Sep-2018.) $)
    glbeldm $p |- ( ph -> ( S e. dom G <-> ( S C_ B /\ E! x e. B ps ) ) ) $=
    ( v.vs cv wral wa cdm wcel wbr wreu cpw crab wss biid glbdm eleq2d wceq
    wi raleq imbi1d ralbidv anbi12d reubidv reubii bitr4di elrab cbs anbi1i
    fvexi elpw2 bitri bitrdi ) AGHUAZUBGCRZERZJUCZEQRZSZFRZVIJUCZEVKSZVMVHJ
    UCZULZFDSZTZCDUDZQDUEZUFZUBZGDUGZBCDUDZTZAVGWBGAVSCDEFQHIJKLMNVSUHPUIUJ
    WCGWAUBZWETWFVTWEQGWAVKGUKZVTVJEGSZVNEGSZVPULZFDSZTZCDUDWEWHVSWMCDWHVLW
    IVRWLVJEVKGUMWHVQWKFDWHVOWJVPVNEVKGUMUNUOUPUQBWMCDOURUSUTWGWDWEGDDIVALV
    CVDVBVEVF $.
  $}

  ${
    $d B x $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.  $d S x $.
    $d S y $.  $d S z $.  $d x y $.  $d x z $.  $d y z $.
    glbelss.h1 $e |- B = ( Base ` K ) $.
    glbelss.h2 $e |- .<_ = ( le ` K ) $.
    glbelss.h3 $e |- G = ( glb ` K ) $.
    glbelss.h4 $e |- ( ph -> K e. V ) $.
    glbelss.h5 $e |- ( ph -> S e. dom G ) $.
    $( A member of the domain of the greatest lower bound function is a
       subset of the base set.  (Contributed by NM, 7-Sep-2018.) $)
    glbelss $p |- ( ph -> S C_ B ) $=
    ( vx.wal vy.tru vz wss cv wbr wral wa wreu cdm wcel biid glbeldm simpld
    wi mpbid ) ACBPZMQZNQZFRNCSOQZUKFRNCSULUJFRUGOBSTZMBUAZACDUBUCUIUNTLAUM
    MBNOCDEFGHIJUMUDKUEUHUF $.
  $}

  ${
    $d B x $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.  $d S x $.
    $d S y $.  $d S z $.  $d x y $.  $d x z $.  $d y z $.
    glbeu.h1 $e |- B = ( Base ` K ) $.
    glbeu.h2 $e |- .<_ = ( le ` K ) $.
    glbeu.h3 $e |- G = ( glb ` K ) $.
    glbeu.h4 $e |- ( ps <-> ( A. y e. S x .<_ y /\ A. z e. B ( A. y e. S z .<_
      y
  -> z .<_ x ) ) ) $.
    glbeu.h5 $e |- ( ph -> K e. V ) $.
    glbeu.h6 $e |- ( ph -> S e. dom G ) $.
    $( Unique existence proper of a member of the domain of the greatest
       lower bound function of a poset.  (Contributed by NM,
       7-Sep-2018.) $)
    glbeu $p |- ( ph -> E! x e. B ps ) $=
    ( wss wreu cdm wcel wa glbeldm mpbid simprd ) AGDRZBCDSZAGHTUAUFUGUBQAB
    CDEFGHIJKLMNOPUCUDUE $.
  $}

  ${
    $d B s $.  $d B x $.  $d B z $.  $d K s $.  $d K x $.  $d K y $.
    $d K z $.  $d S s $.  $d S x $.  $d S y $.  $d S z $.  $d ps s $.
    $d s x $.  $d s y $.  $d s z $.  $d x y $.  $d x z $.  $d y z $.
    glbval.h1 $e |- B = ( Base ` K ) $.
    glbval.h2 $e |- .<_ = ( le ` K ) $.
    glbval.h3 $e |- G = ( glb ` K ) $.
    glbval.h4 $e |- ( ps <-> ( A. y e. S x .<_ y /\ A. z e. B ( A. y e. S z .<_
      y
  -> z .<_ x ) ) ) $.
    glbval.h5 $e |- ( ph -> K e. V ) $.
    glbval.h6 $e |- ( ph -> S C_ B ) $.
    $( Value of the greatest lower bound function of a poset.
       Out-of-domain arguments (those not satisfying ` S e. dom U ` ) are
       allowed for convenience, evaluating to the empty set on both sides
       of the equality.  (Contributed by NM, 12-Sep-2011.)  (Revised by NM,
       9-Sep-2018.) $)
    glbval $p |- ( ph -> ( G ` S ) = ( iota_ x e. B ps ) ) $=
    ( v.vs wceq wral cdm wcel cfv crio wa cpw cv wbr wi cmpt wreu cres biid
    adantr glbfval fveq1d simpr glbeu raleq ralbidv anbi12d bitr4di reubidv
    cab imbi1d elabd fvresd wss cbs fvexi elpw2 sylibr riotabidv eqid fvmpt
    riotaex syl 3eqtrd wn c0 ndmfv adantl glbeldm biimprd con3dimp riotaund
    mpand eqtr4d pm2.61dan ) AGHUAZUBZGHUCZBCDUDZSAWKUEZWLGRDUFZCUGZEUGZJUH
    ZERUGZTZFUGZWQJUHZEWSTZXAWPJUHZUIZFDTZUEZCDUDZUJZXGCDUKZRVDZULZUCGXIUCZ
    WMWNGHXLWNXGCDEFRHIJKLMNXGUMAIKUBWKPUNZUOUPWNGXKXIWNXJBCDUKZRGWJAWKUQZW
    NBCDEFGHIJKLMNOXNXPURWSGSZXGBCDXQXGWREGTZXBEGTZXDUIZFDTZUEBXQWTXRXFYAWR
    EWSGUSXQXEXTFDXQXCXSXDXBEWSGUSVEUTVAOVBZVCVFVGWNGWOUBZXMWMSWNGDVHZYCAYD
    WKQUNGDDIVILVJVKVLRGXHWMWOXIXQXGBCDYBVMXIVNBCDVPVOVQVRAWKVSZUEZWLVTWMYE
    WLVTSAGHWAWBYFXOVSWMVTSAXOWKAYDXOWKQAWKYDXOUEABCDEFGHIJKLMNOPWCWDWGWEBC
    DWFVQWHWI $.
  $}

  ${
    $d B x $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.  $d S x $.
    $d S y $.  $d S z $.  $d x y $.  $d x z $.  $d y z $.
    glbcl.h1 $e |- B = ( Base ` K ) $.
    glbcl.h2 $e |- G = ( glb ` K ) $.
    glbcl.h3 $e |- ( ph -> K e. V ) $.
    glbcl.h4 $e |- ( ph -> S e. dom G ) $.
    $( The least upper bound function value belongs to the base set.
       (Contributed by NM, 7-Sep-2018.) $)
    glbcl $p |- ( ph -> ( G ` S ) e. B ) $=
    ( vx.wal vy.tru vz cfv cv cple wbr wral wi wa crio glbelss glbval glbeu
    eqid biid wreu wcel riotacl syl eqeltrd ) ACDNKOZLOZEPNZQLCRMOZUMUNQLCR
    UOULUNQSMBRTZKBUAZBAUPKBLMCDEUNFGUNUEZHUPUFZIABCDEUNFGURHIJUBUCAUPKBUGU
    QBUHAUPKBLMCDEUNFGURHUSIJUDUPKBUIUJUK $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d B x $.  $d B z $.  $d K x $.  $d K y $.
    $d K z $.  $d S x $.  $d S y $.  $d S z $.  $d U x $.  $d U y $.
    $d U z $.  $d x y $.  $d x z $.  $d y z $.
    glbprop.h1 $e |- B = ( Base ` K ) $.
    glbprop.h2 $e |- .<_ = ( le ` K ) $.
    glbprop.h3 $e |- U = ( glb ` K ) $.
    glbprop.h4 $e |- ( ph -> K e. V ) $.
    glbprop.h5 $e |- ( ph -> S e. dom U ) $.
    $( Properties of greatest lower bound of a poset.  (Contributed by NM,
       7-Sep-2018.) $)
    glbprop $p |- ( ph -> ( A. y e. S ( U ` S ) .<_ y /\ A. z e. B ( A. y e. S
      z
  .<_ y -> z .<_ ( U ` S ) ) ) ) $=
    ( vx.wal cv wbr wral wi wa crio wceq biid glbelss glbval eqcomd wcel wb
    cfv wreu glbcl glbeu breq1 ralbidv imbi2d anbi12d riota2 syl2anc mpbird
    breq2 ) AEFUIZCPZHQZCERZDPZVBHQCERZVEVAHQZSZDBRZTZOPZVBHQZCERZVFVEVKHQZ
    SZDBRZTZOBUAZVAUBZAVAVRAVQOBCDEFGHIJKLVQUCZMABEFGHIJKLMNUDUEUFAVABUGVQO
    BUJVJVSUHABEFGIJLMNUKAVQOBCDEFGHIJKLVTMNULVQVJOBVAVKVAUBZVMVDVPVIWAVLVC
    CEVKVAVBHUMUNWAVOVHDBWAVNVGVFVKVAVEHUTUOUNUPUQURUS $.
  $}

  ${
    $d .<_ y $.  $d B z $.  $d K y $.  $d K z $.  $d S y $.  $d S z $.
    $d U y $.  $d U z $.  $d X y $.  $d y z $.
    glble.h1 $e |- B = ( Base ` K ) $.
    glble.h2 $e |- .<_ = ( le ` K ) $.
    glble.h3 $e |- U = ( glb ` K ) $.
    glble.h4 $e |- ( ph -> K e. V ) $.
    glble.h5 $e |- ( ph -> S e. dom U ) $.
    glble.h6 $e |- ( ph -> X e. S ) $.
    $( The greatest lower bound is the least element.  (Contributed by NM,
       22-Oct-2011.)  (Revised by NM, 7-Sep-2018.) $)
    glble $p |- ( ph -> ( U ` S ) .<_ X ) $=
    ( vy.tru vz cfv cv wbr wral breq2 wi glbprop simpld rspcdva ) ACDQZORZF
    SZUFHFSOCHUGHUFFUAAUHOCTPRZUGFSOCTUIUFFSUBPBTABOPCDEFGIJKLMUCUDNUE $.
  $}

  ${
    $d K p $.  $d K x $.  $d K y $.  $d K z $.  $d U p $.  $d U z $.
    $d p x $.  $d p y $.  $d p z $.  $d x y $.  $d x z $.  $d y z $.
    joinfval.h1 $e |- U = ( lub ` K ) $.
    joinfval.h2 $e |- .\/ = ( join ` K ) $.
    $( Value of join function for a poset.  (Contributed by NM,
       12-Sep-2011.)  (Revised by NM, 9-Sep-2018.)  TODO: prove ~ joinfval2
       first to reduce net proof size (existence part)? $)
    joinfval $p |- ( K e. V -> .\/ = { <. <. x , y >. , z >. | { x , y } U z }
      )
  $=
    ( vp wcel cvv cv coprab wceq cfv wa eqid wal alrimiv cpr elex fvex moeq
    wbr cjn cbs wmo a1i oprabex wi wss cdm wfun lubfun funbrfv2b ax-mp cple
    wb simpl simpr lubelss ex prss imbitrrdi eqcom biimpi anim12d1 biimtrid
    vex ssoprab2 syl ssexd club fveq2 eqtr4di breqd oprabbidv df-join mpdan
    fvmptg eqtrid ) FGKFLKZEAMZBMZUAZCMZDUEZABCNZOFGUBWCEFUFPZWIIWCWILKWJWI
    OWCWIWDFUGPZKWEWKKQZWGWFDPZOZQZABCNZLWPLKWCWNAWKWKBCWPFUGUCZWQWNCUHWLCW
    MUDUIWPRUJUIWCWHWOUKZCSZBSZASWIWPULWCWTAWCWSBWCWRCWHWFDUMKZWMWGOZQZWCWO
    DUNWHXCUSDFHUOWFWGDUPUQWCXAWLXBWNWCXAWFWKULZWLWCXAXDWCXAQWKWFDFFURPZLWK
    RXERHWCXAUTWCXAVAVBVCWDWEWKAVJBVJVDVEXBWNWMWGVFVGVHVITTTWHWOABCVKVLVMJF
    WFWGJMZVNPZUEZABCNWILLUFXFFOZXHWHABCXIXGDWFWGXIXGFVNPDXFFVNVOHVPVQVRABC
    JVSWAVTWBVL $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d U z $.  $d x y $.  $d x z $.
    $d y z $.
    joinfval2.h1 $e |- U = ( lub ` K ) $.
    joinfval2.h2 $e |- .\/ = ( join ` K ) $.
    $( Value of join function for a poset-type structure.  (Contributed by
       NM, 12-Sep-2011.)  (Revised by NM, 9-Sep-2018.) $)
    joinfval2 $p |- ( K e. V -> .\/ = { <. <. x , y >. , z >. | ( { x , y } e.
  dom U /\ z = ( U ` { x , y } ) ) } ) $=
    ( wcel cv cpr wbr coprab cdm cfv wceq wa joinfval wfun lubfun funbrfv2b
    wb ax-mp eqcom anbi2i bitri oprabbii eqtrdi ) FGJEAKBKLZCKZDMZABCNUJDOJ
    ZUKUJDPZQZRZABCNABCDEFGHISULUPABCULUMUNUKQZRZUPDTULURUCDFHUAUJUKDUBUDUQ
    UOUMUNUKUEUFUGUHUI $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d U z $.  $d x y $.  $d x z $.
    $d y z $.
    joindm.h1 $e |- U = ( lub ` K ) $.
    joindm.h2 $e |- .\/ = ( join ` K ) $.
    $( Domain of join function for a poset-type structure.  (Contributed by
       NM, 16-Sep-2018.) $)
    joindm $p |- ( K e. V -> dom .\/ = { <. x , y >. | { x , y } e. dom U } )
      $=
    ( vz wcel cdm cv cpr cfv wceq wa coprab copab joinfval2 wex fvex isseti
    dmeqd dmoprab 19.42v mpbiran2 opabbii eqtri eqtrdi ) EFJZDKALBLMZCKJZIL
    UKCNZOZPZABIQZKZULABRZUJDUPABICDEFGHSUCUQUOITZABRURUOABIUDUSULABUSULUNI
    TIUMUKCUAUBULUNIUEUFUGUHUI $.
  $}

  ${
    $d K x $.  $d K y $.  $d U x $.  $d U y $.  $d X x $.  $d X y $.
    $d Y x $.  $d Y y $.  $d x y $.
    joindef.h1 $e |- U = ( lub ` K ) $.
    joindef.h2 $e |- .\/ = ( join ` K ) $.
    joindef.h3 $e |- ( ph -> K e. V ) $.
    joindef.h4 $e |- ( ph -> X e. W ) $.
    joindef.h5 $e |- ( ph -> Y e. Z ) $.
    $( Two ways to say that a join is defined.  (Contributed by NM,
       9-Sep-2018.) $)
    joindef $p |- ( ph -> ( <. X , Y >. e. dom .\/ <-> { X , Y } e. dom U ) )
      $=
    ( vx.wal vy.tru cdm wcel cv cpr cop copab joindm eleq2d syl wceq eleq1d
    wb preq1 preq2 opelopabg syl2anc bitrd ) AGHUAZCQZRZUNOSZPSZTZBQZRZOPUB
    ZRZGHTZUTRZADERZUPVCUHLVFUOVBUNOPBCDEJKUCUDUEAGFRHIRVCVEUHMNVAGURTZUTRV
    EOGHPFIUQGUFUSVGUTUQGURUIUGURHUFVGVDUTURHGUJUGUKULUM $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d U x $.  $d U y $.  $d U z $.
    $d X x $.  $d X y $.  $d X z $.  $d Y x $.  $d Y y $.  $d Y z $.
    $d x y $.  $d x z $.  $d y z $.
    joinval.h1 $e |- U = ( lub ` K ) $.
    joinval.h2 $e |- .\/ = ( join ` K ) $.
    joinval.h3 $e |- ( ph -> K e. V ) $.
    joinval.h4 $e |- ( ph -> X e. W ) $.
    joinval.h5 $e |- ( ph -> Y e. Z ) $.
    $( Join value.  Since both sides evaluate to ` (/) ` when they don't
       exist, for convenience we drop the ` { X , Y } e. dom U `
       requirement.  (Contributed by NM, 9-Sep-2018.) $)
    joinval $p |- ( ph -> ( X .\/ Y ) = ( U ` { X , Y } ) ) $=
    ( vx.wal vy.tru vz wcel wceq wa cpr cdm cfv coprab joinfval2 syl adantr
    co cv oveqd simpr eqidd wi cvv fvexd w3a wb preq12 eleq1d 3adant3 simp3
    fveq2d eqeq12d anbi12d moeq moani eqid ovigg syl3anc mp2and eqtrd wn c0
    cop joindef notbid df-ov ndmfv eqtrid biimtrrdi adantl eqtr4d pm2.61dan
    imp ) AGHUAZBUBZRZGHCUHZWEBUCZSAWGTZWHGHOUIZPUIZUAZWFRZQUIZWMBUCZSZTZOP
    QUDZUHZWIAWHWTSWGACWSGHADERCWSSLOPQBCDEJKUEUFUJUGWJWGWIWISZWTWISZAWGUKW
    JWIULAWGXATZXBUMZWGAGFRHIRWIUNRXDMNAWEBUOWRXCOGHPQWIWSFIUNWKGSZWLHSZWOW
    ISZUPZWNWGWQXAXEXFWNWGUQXGXEXFTZWMWEWFWKWLGHURZUSUTXHWOWIWPWIXEXFXGVAXE
    XFWPWISXGXIWMWEBXJVBUTVCVDWQWNQQWPVEVFWSVGVHVIUGVJVKAWGVLZTWHVMWIAXKWHV
    MSZAXKGHVNZCUBRZVLZXLAXNWGABCDEFGHIJKLMNVOVPXOWHXMCUCVMGHCVQXMCVRVSVTWD
    XKWIVMSAWEBVRWAWBWC $.
  $}

  ${
    joincl.h1 $e |- B = ( Base ` K ) $.
    joincl.h2 $e |- .\/ = ( join ` K ) $.
    joincl.h3 $e |- ( ph -> K e. V ) $.
    joincl.h4 $e |- ( ph -> X e. B ) $.
    joincl.h5 $e |- ( ph -> Y e. B ) $.
    joincl.h6 $e |- ( ph -> <. X , Y >. e. dom .\/ ) $.
    $( Closure of join of elements in the domain.  (Contributed by NM,
       12-Sep-2018.) $)
    joincl $p |- ( ph -> ( X .\/ Y ) e. B ) $=
    ( co cpr club cfv eqid cdm wcel joinval cop joindef mpbid lubcl eqeltrd
    ) AFGCNFGOZDPQZQBAUHCDEBFGBUHRZIJKLUAABUGUHDEHUIJAFGUBCSTUGUHSTMAUHCDEB
    FGBUIIJKLUCUDUEUF $.
  $}

  ${
    $d .\/ x $.  $d .\/ y $.  $d B x $.  $d B y $.  $d K x $.  $d K y $.
    $d ph x $.  $d ph y $.  $d x y $.
    joindmss.h1 $e |- B = ( Base ` K ) $.
    joindmss.h2 $e |- .\/ = ( join ` K ) $.
    joindmss.h3 $e |- ( ph -> K e. V ) $.
    $( Subset property of domain of join.  (Contributed by NM,
       12-Sep-2018.) $)
    joindmss $p |- ( ph -> dom .\/ C_ ( B X. B ) ) $=
    ( vx.wal vy.tru cdm wrel cv cfv wcel eqid cvv vex a1i wa cxp club copab
    cpr relopab wceq joindm syl releqd mpbiri cop joindef cple adantr simpr
    wss lubelss ex prss opelxpi sylbir syl6 sylbid relssdv ) AICKZBBUAZJAVE
    LIMZJMZUDZDUBNZKOZIJUCZLVKIJUEAVEVLADEOZVEVLUFHIJVJCDEVJPZGUGUHUIUJAVGV
    HUKZVEOVKVOVFOZAVJCDEQVGVHQVNGHVGQOAIRZSVHQOAJRZSULAVKVIBUPZVPAVKVSAVKT
    BVIVJDDUMNZEFVTPVNAVMVKHUNAVKUOUQURVSVGBOVHBOTVPVGVHBVQVRUSVGVHBBUTVAVB
    VCVD $.
  $}

  ${
    $d .<_ y $.  $d .\/ x $.  $d .\/ z $.  $d B x $.  $d B z $.  $d K x $.
    $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.  $d Y x $.
    $d Y y $.  $d Y z $.  $d x y $.  $d x z $.  $d y z $.
    joinval2lem.h1 $e |- B = ( Base ` K ) $.
    joinval2lem.h2 $e |- .<_ = ( le ` K ) $.
    joinval2lem.h3 $e |- .\/ = ( join ` K ) $.
    joinval2lem.h4 $e |- ( ph -> K e. V ) $.
    joinval2lem.h5 $e |- ( ph -> X e. B ) $.
    joinval2lem.h6 $e |- ( ph -> Y e. B ) $.
    $( Lemma for ~ joinval2 and ~ joineu .  (Contributed by NM,
       12-Sep-2018.)  TODO: combine this through ~ joineu into
       ~ joinlem ? $)
    joinval2lem $p |- ( ( X e. B /\ Y e. B ) -> ( ( A. y e. { X , Y } y .<_ x
      /\
  A. z e. B ( A. y e. { X , Y } y .<_ z -> x .<_ z ) ) <-> ( ( X .<_ x /\ Y .<_
  x ) /\ A. z e. B ( ( X .<_ z /\ Y .<_ z ) -> x .<_ z ) ) ) ) $=
    ( wbr wral breq1 wcel wa cv cpr wi ralprg imbi1d ralbidv anbi12d ) JCUA
    KCUAUBZDUCZBUCZHRZDJKUDZSJULHRZKULHRZUBUKEUCZHRZDUNSZULUQHRZUEZECSJUQHR
    ZKUQHRZUBZUTUEZECSUMUOUPDJKCCUKJULHTUKKULHTUFUJVAVEECUJUSVDUTURVBVCDJKC
    CUKJUQHTUKKUQHTUFUGUHUI $.
  $}

  ${
    $d .<_ y $.  $d .\/ x $.  $d .\/ z $.  $d B x $.  $d B z $.  $d K x $.
    $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.  $d Y x $.
    $d Y y $.  $d Y z $.  $d x y $.  $d x z $.  $d y z $.
    joinval2.h1 $e |- B = ( Base ` K ) $.
    joinval2.h2 $e |- .<_ = ( le ` K ) $.
    joinval2.h3 $e |- .\/ = ( join ` K ) $.
    joinval2.h4 $e |- ( ph -> K e. V ) $.
    joinval2.h5 $e |- ( ph -> X e. B ) $.
    joinval2.h6 $e |- ( ph -> Y e. B ) $.
    $( Value of join for a poset with LUB expanded.  (Contributed by NM,
       16-Sep-2011.)  (Revised by NM, 11-Sep-2018.) $)
    joinval2 $p |- ( ph -> ( X .\/ Y ) = ( iota_ x e. B ( ( X .<_ x /\ Y .<_ x
      )
  /\ A. z e. B ( ( X .<_ z /\ Y .<_ z ) -> x .<_ z ) ) ) ) $=
    ( vy.tru wbr wral wa co cpr club cfv cv wi crio eqid joinval biid prssd
    lubval wcel wceq joinval2lem riotabidv syl2anc 3eqtrd ) AIJEUAIJUBZFUCU
    DZUDQUEZBUEZGRQUSSVADUEZGRQUSSVBVCGRZUFDCSTZBCUGZIVBGRJVBGRTIVCGRJVCGRT
    VDUFDCSTZBCUGZAUTEFHCIJCUTUHZMNOPUIAVEBCQDUSUTFGHKLVIVEUJNAIJCOPUKULAIC
    UMZJCUMZVFVHUNOPVJVKTVEVGBCABCQDEFGHIJKLMNOPUOUPUQUR $.
  $}

  ${
    $d .<_ y $.  $d .\/ x $.  $d .\/ z $.  $d B x $.  $d B z $.  $d K x $.
    $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.  $d Y x $.
    $d Y y $.  $d Y z $.  $d ph x $.  $d x y $.  $d x z $.  $d y z $.
    joineu.h1 $e |- B = ( Base ` K ) $.
    joineu.h2 $e |- .<_ = ( le ` K ) $.
    joineu.h3 $e |- .\/ = ( join ` K ) $.
    joineu.h4 $e |- ( ph -> K e. V ) $.
    joineu.h5 $e |- ( ph -> X e. B ) $.
    joineu.h6 $e |- ( ph -> Y e. B ) $.
    joineu.h7 $e |- ( ph -> <. X , Y >. e. dom .\/ ) $.
    $( Uniqueness of join of elements in the domain.  (Contributed by NM,
       12-Sep-2018.) $)
    joineu $p |- ( ph -> E! x e. B ( ( X .<_ x /\ Y .<_ x ) /\ A. z e. B ( ( X
  .<_ z /\ Y .<_ z ) -> x .<_ z ) ) ) $=
    ( vy.tru wcel wbr cop cdm cv wa wi wral wreu cpr club eqid joindef biid
    cfv adantr simpr lubeu ex joinval2lem syl2anc reubidv sylibd sylbid mpd
    wb ) AIJUAEUBSZIBUCZGTJVFGTUDIDUCZGTJVGGTUDVFVGGTZUEDCUFUDZBCUGZQAVEIJU
    HZFUIUMZUBSZVJAVLEFHCIJCVLUJZMNOPUKAVMRUCZVFGTRVKUFVOVGGTRVKUFVHUEDCUFU
    DZBCUGZVJAVMVQAVMUDVPBCRDVKVLFGHKLVNVPULAFHSVMNUNAVMUOUPUQAVPVIBCAICSJC
    SVPVIVDOPABCRDEFGHIJKLMNOPURUSUTVAVBVC $.
  $}

  ${
    $d .<_ x $.  $d .\/ x $.  $d .\/ z $.  $d B x $.  $d B z $.  $d K x $.
    $d K z $.  $d X x $.  $d X z $.  $d Y x $.  $d Y z $.  $d ph x $.
    $d x z $.
    joinlem.h1 $e |- B = ( Base ` K ) $.
    joinlem.h2 $e |- .<_ = ( le ` K ) $.
    joinlem.h3 $e |- .\/ = ( join ` K ) $.
    joinlem.h4 $e |- ( ph -> K e. V ) $.
    joinlem.h5 $e |- ( ph -> X e. B ) $.
    joinlem.h6 $e |- ( ph -> Y e. B ) $.
    joinlem.h7 $e |- ( ph -> <. X , Y >. e. dom .\/ ) $.
    $( Lemma for join properties.  (Contributed by NM, 16-Sep-2011.)
       (Revised by NM, 12-Sep-2018.) $)
    joinlem $p |- ( ph -> ( ( X .<_ ( X .\/ Y ) /\ Y .<_ ( X .\/ Y ) ) /\ A. z
      e.
  B ( ( X .<_ z /\ Y .<_ z ) -> ( X .\/ Y ) .<_ z ) ) ) $=
    ( vx.wal cv wbr wa wral wsbc crio wreu joineu riotasbc joinval2 sbceq1d
    wi syl mpbird ovex wceq breq2 anbi12d breq1 imbi2d ralbidv sbcie sylib
    co ) AHQRZFSZIVBFSZTZHCRZFSIVFFSTZVBVFFSZUIZCBUAZTZQHIDVAZUBZHVLFSZIVLF
    SZTZVGVLVFFSZUIZCBUAZTZAVMVKQVKQBUCZUBZAVKQBUDWBAQBCDEFGHIJKLMNOPUEVKQB
    UFUJAVKQVLWAAQBCDEFGHIJKLMNOUGUHUKVKVTQVLHIDULVBVLUMZVEVPVJVSWCVCVNVDVO
    VBVLHFUNVBVLIFUNUOWCVIVRCBWCVHVQVGVBVLVFFUPUQURUOUSUT $.
  $}

  ${
    $d .\/ z $.  $d B z $.  $d K z $.  $d X z $.  $d Y z $.
    lejoin1.h1 $e |- B = ( Base ` K ) $.
    lejoin1.h2 $e |- .<_ = ( le ` K ) $.
    lejoin1.h3 $e |- .\/ = ( join ` K ) $.
    lejoin1.h4 $e |- ( ph -> K e. V ) $.
    lejoin1.h5 $e |- ( ph -> X e. B ) $.
    lejoin1.h6 $e |- ( ph -> Y e. B ) $.
    lejoin1.h7 $e |- ( ph -> <. X , Y >. e. dom .\/ ) $.
    $( A join's first argument is less than or equal to the join.
       (Contributed by NM, 16-Sep-2011.) $)
    lejoin1 $p |- ( ph -> X .<_ ( X .\/ Y ) ) $=
    ( vz co wbr cv wa wi wral joinlem simplld ) AGGHCQZERHUEERGPSZERHUFERTU
    EUFERUAPBUBABPCDEFGHIJKLMNOUCUD $.
  $}

  ${
    $d .\/ z $.  $d B z $.  $d K z $.  $d X z $.  $d Y z $.
    lejoin2.h1 $e |- B = ( Base ` K ) $.
    lejoin2.h2 $e |- .<_ = ( le ` K ) $.
    lejoin2.h3 $e |- .\/ = ( join ` K ) $.
    lejoin2.h4 $e |- ( ph -> K e. V ) $.
    lejoin2.h5 $e |- ( ph -> X e. B ) $.
    lejoin2.h6 $e |- ( ph -> Y e. B ) $.
    lejoin2.h7 $e |- ( ph -> <. X , Y >. e. dom .\/ ) $.
    $( A join's second argument is less than or equal to the join.
       (Contributed by NM, 16-Sep-2011.) $)
    lejoin2 $p |- ( ph -> Y .<_ ( X .\/ Y ) ) $=
    ( vz co wbr cv wa wi wral joinlem simplrd ) AGGHCQZERHUEERGPSZERHUFERTU
    EUFERUAPBUBABPCDEFGHIJKLMNOUCUD $.
  $}

  ${
    $d .<_ z $.  $d .\/ z $.  $d B z $.  $d K z $.  $d X z $.  $d Y z $.
    $d Z z $.
    joinle.h1 $e |- B = ( Base ` K ) $.
    joinle.h2 $e |- .<_ = ( le ` K ) $.
    joinle.h3 $e |- .\/ = ( join ` K ) $.
    joinle.h4 $e |- ( ph -> K e. Poset ) $.
    joinle.h5 $e |- ( ph -> X e. B ) $.
    joinle.h6 $e |- ( ph -> Y e. B ) $.
    joinle.h7 $e |- ( ph -> Z e. B ) $.
    joinle.h8 $e |- ( ph -> <. X , Y >. e. dom .\/ ) $.
    $( A join is less than or equal to a third value iff each argument is
       less than or equal to the third value.  (Contributed by NM,
       16-Sep-2011.) $)
    joinle $p |- ( ph -> ( ( X .<_ Z /\ Y .<_ Z ) <-> ( X .\/ Y ) .<_ Z ) ) $=
    ( wbr wa cpo wcel vz co cv wi wceq breq2 anbi12d imbi12d joinlem simprd
    wral rspcdva lejoin1 joincl postr syl13anc mpand lejoin2 jcad impbid )
    AFHEQZGHEQZRZFGCUBZHEQZAFUAUCZEQZGVFEQZRZVDVFEQZUDZVCVEUDUABHVFHUEZVIVC
    VJVEVLVGVAVHVBVFHFEUFVFHGEUFUGVFHVDEUFUHAFVDEQZGVDEQZRVKUABUKABUACDESFG
    IJKLMNPUIUJOULAVEVAVBAVMVEVAABCDESFGIJKLMNPUMADSTZFBTVDBTZHBTZVMVERVAUD
    LMABCDSFGIKLMNPUNZOBDEFVDHIJUOUPUQAVNVEVBABCDESFGIJKLMNPURAVOGBTVPVQVNV
    ERVBUDLNVROBDEGVDHIJUOUPUQUSUT $.
  $}

  ${
    $d G p $.  $d G z $.  $d K p $.  $d K x $.  $d K y $.  $d K z $.
    $d p x $.  $d p y $.  $d p z $.  $d x y $.  $d x z $.  $d y z $.
    meetfval.h1 $e |- G = ( glb ` K ) $.
    meetfval.h2 $e |- ./\ = ( meet ` K ) $.
    $( Value of meet function for a poset.  (Contributed by NM,
       12-Sep-2011.)  (Revised by NM, 9-Sep-2018.)  TODO: prove ~ meetfval2
       first to reduce net proof size (existence part)? $)
    meetfval $p |- ( K e. V -> ./\ = { <. <. x , y >. , z >. | { x , y } G z }
      )
  $=
    ( vp wcel cvv cv coprab wceq cfv wa eqid wal alrimiv cpr elex cmee fvex
    wbr cbs wmo moeq a1i oprabex wi wss wfun wb glbfun funbrfv2b ax-mp cple
    cdm simpl simpr glbelss ex vex imbitrrdi eqcom biimpi anim12d1 biimtrid
    prss ssoprab2 syl ssexd cglb fveq2 eqtr4di breqd oprabbidv fvmptg mpdan
    df-meet eqtrid ) EGKELKZFAMZBMZUAZCMZDUEZABCNZOEGUBWCFEUCPZWIIWCWILKWJW
    IOWCWIWDEUFPZKWEWKKQZWGWFDPZOZQZABCNZLWPLKWCWNAWKWKBCWPEUFUDZWQWNCUGWLC
    WMUHUIWPRUJUIWCWHWOUKZCSZBSZASWIWPULWCWTAWCWSBWCWRCWHWFDUSKZWMWGOZQZWCW
    ODUMWHXCUNDEHUOWFWGDUPUQWCXAWLXBWNWCXAWFWKULZWLWCXAXDWCXAQWKWFDEEURPZLW
    KRXERHWCXAUTWCXAVAVBVCWDWEWKAVDBVDVJVEXBWNWMWGVFVGVHVITTTWHWOABCVKVLVMJ
    EWFWGJMZVNPZUEZABCNWILLUCXFEOZXHWHABCXIXGDWFWGXIXGEVNPDXFEVNVOHVPVQVRAB
    CJWAVSVTWBVL $.
  $}

  ${
    $d G z $.  $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.
    $d y z $.
    meetfval2.h1 $e |- G = ( glb ` K ) $.
    meetfval2.h2 $e |- ./\ = ( meet ` K ) $.
    $( Value of meet function for a poset.  (Contributed by NM,
       12-Sep-2011.)  (Revised by NM, 9-Sep-2018.) $)
    meetfval2 $p |- ( K e. V -> ./\ = { <. <. x , y >. , z >. | ( { x , y } e.
  dom G /\ z = ( G ` { x , y } ) ) } ) $=
    ( wcel cv cpr wbr coprab cdm cfv wceq wa meetfval wfun glbfun funbrfv2b
    wb ax-mp eqcom anbi2i bitri oprabbii eqtrdi ) EGJFAKBKLZCKZDMZABCNUJDOJ
    ZUKUJDPZQZRZABCNABCDEFGHISULUPABCULUMUNUKQZRZUPDTULURUCDEHUAUJUKDUBUDUQ
    UOUMUNUKUEUFUGUHUI $.
  $}

  ${
    $d G z $.  $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.
    $d y z $.
    meetdm.h1 $e |- G = ( glb ` K ) $.
    meetdm.h2 $e |- ./\ = ( meet ` K ) $.
    $( Domain of meet function for a poset-type structure.  (Contributed by
       NM, 16-Sep-2018.) $)
    meetdm $p |- ( K e. V -> dom ./\ = { <. x , y >. | { x , y } e. dom G } )
      $=
    ( vz wcel cdm cv cpr cfv wceq wa coprab copab meetfval2 wex fvex isseti
    dmeqd dmoprab 19.42v mpbiran2 opabbii eqtri eqtrdi ) DFJZEKALBLMZCKJZIL
    UKCNZOZPZABIQZKZULABRZUJEUPABICDEFGHSUCUQUOITZABRURUOABIUDUSULABUSULUNI
    TIUMUKCUAUBULUNIUEUFUGUHUI $.
  $}

  ${
    $d G x $.  $d G y $.  $d K x $.  $d K y $.  $d X x $.  $d X y $.
    $d Y x $.  $d Y y $.  $d x y $.
    meetdef.h1 $e |- G = ( glb ` K ) $.
    meetdef.h2 $e |- ./\ = ( meet ` K ) $.
    meetdef.h3 $e |- ( ph -> K e. V ) $.
    meetdef.h4 $e |- ( ph -> X e. W ) $.
    meetdef.h5 $e |- ( ph -> Y e. Z ) $.
    $( Two ways to say that a meet is defined.  (Contributed by NM,
       9-Sep-2018.) $)
    meetdef $p |- ( ph -> ( <. X , Y >. e. dom ./\ <-> { X , Y } e. dom G ) )
      $=
    ( vx.wal vy.tru cdm wcel cv cpr cop copab meetdm eleq2d syl wceq eleq1d
    wb preq1 preq2 opelopabg syl2anc bitrd ) AGHUAZDQZRZUNOSZPSZTZBQZRZOPUB
    ZRZGHTZUTRZACERZUPVCUHLVFUOVBUNOPBCDEJKUCUDUEAGFRHIRVCVEUHMNVAGURTZUTRV
    EOGHPFIUQGUFUSVGUTUQGURUIUGURHUFVGVDUTURHGUJUGUKULUM $.
  $}

  ${
    $d G x $.  $d G y $.  $d G z $.  $d K x $.  $d K y $.  $d K z $.
    $d X x $.  $d X y $.  $d X z $.  $d Y x $.  $d Y y $.  $d Y z $.
    $d x y $.  $d x z $.  $d y z $.
    meetval.h1 $e |- G = ( glb ` K ) $.
    meetval.h2 $e |- ./\ = ( meet ` K ) $.
    meetval.h3 $e |- ( ph -> K e. V ) $.
    meetval.h4 $e |- ( ph -> X e. W ) $.
    meetval.h5 $e |- ( ph -> Y e. Z ) $.
    $( Meet value.  Since both sides evaluate to ` (/) ` when they don't
       exist, for convenience we drop the ` { X , Y } e. dom G `
       requirement.  (Contributed by NM, 9-Sep-2018.) $)
    meetval $p |- ( ph -> ( X ./\ Y ) = ( G ` { X , Y } ) ) $=
    ( vx.wal vy.tru vz wcel wceq wa cpr cdm cfv coprab meetfval2 syl adantr
    co cv oveqd simpr eqidd wi cvv fvexd w3a wb preq12 eleq1d 3adant3 simp3
    fveq2d eqeq12d anbi12d moeq moani eqid ovigg syl3anc mp2and eqtrd wn c0
    cop meetdef notbid df-ov ndmfv eqtrid biimtrrdi adantl eqtr4d pm2.61dan
    imp ) AGHUAZBUBZRZGHDUHZWEBUCZSAWGTZWHGHOUIZPUIZUAZWFRZQUIZWMBUCZSZTZOP
    QUDZUHZWIAWHWTSWGADWSGHACERDWSSLOPQBCDEJKUEUFUJUGWJWGWIWISZWTWISZAWGUKW
    JWIULAWGXATZXBUMZWGAGFRHIRWIUNRXDMNAWEBUOWRXCOGHPQWIWSFIUNWKGSZWLHSZWOW
    ISZUPZWNWGWQXAXEXFWNWGUQXGXEXFTZWMWEWFWKWLGHURZUSUTXHWOWIWPWIXEXFXGVAXE
    XFWPWISXGXIWMWEBXJVBUTVCVDWQWNQQWPVEVFWSVGVHVIUGVJVKAWGVLZTWHVMWIAXKWHV
    MSZAXKGHVNZDUBRZVLZXLAXNWGABCDEFGHIJKLMNVOVPXOWHXMDUCVMGHDVQXMDVRVSVTWD
    XKWIVMSAWEBVRWAWBWC $.
  $}

  ${
    meetcl.h1 $e |- B = ( Base ` K ) $.
    meetcl.h2 $e |- ./\ = ( meet ` K ) $.
    meetcl.h3 $e |- ( ph -> K e. V ) $.
    meetcl.h4 $e |- ( ph -> X e. B ) $.
    meetcl.h5 $e |- ( ph -> Y e. B ) $.
    meetcl.h6 $e |- ( ph -> <. X , Y >. e. dom ./\ ) $.
    $( Closure of meet of elements in the domain.  (Contributed by NM,
       12-Sep-2018.) $)
    meetcl $p |- ( ph -> ( X ./\ Y ) e. B ) $=
    ( co cpr cglb cfv eqid cdm wcel meetval cop meetdef mpbid glbcl eqeltrd
    ) AFGDNFGOZCPQZQBAUHCDEBFGBUHRZIJKLUAABUGUHCEHUIJAFGUBDSTUGUHSTMAUHCDEB
    FGBUIIJKLUCUDUEUF $.
  $}

  ${
    $d ./\ x $.  $d ./\ y $.  $d B x $.  $d B y $.  $d K x $.  $d K y $.
    $d ph x $.  $d ph y $.  $d x y $.
    meetdmss.h1 $e |- B = ( Base ` K ) $.
    meetdmss.h2 $e |- ./\ = ( meet ` K ) $.
    meetdmss.h3 $e |- ( ph -> K e. V ) $.
    $( Subset property of domain of meet.  (Contributed by NM,
       12-Sep-2018.) $)
    meetdmss $p |- ( ph -> dom ./\ C_ ( B X. B ) ) $=
    ( vx.wal vy.tru cdm wrel cv cfv wcel eqid cvv vex a1i wa cxp cglb copab
    cpr relopab wceq meetdm syl releqd mpbiri cop meetdef cple adantr simpr
    wss glbelss ex prss opelxpi sylbir syl6 sylbid relssdv ) AIDKZBBUAZJAVE
    LIMZJMZUDZCUBNZKOZIJUCZLVKIJUEAVEVLACEOZVEVLUFHIJVJCDEVJPZGUGUHUIUJAVGV
    HUKZVEOVKVOVFOZAVJCDEQVGVHQVNGHVGQOAIRZSVHQOAJRZSULAVKVIBUPZVPAVKVSAVKT
    BVIVJCCUMNZEFVTPVNAVMVKHUNAVKUOUQURVSVGBOVHBOTVPVGVHBVQVRUSVGVHBBUTVAVB
    VCVD $.
  $}

  ${
    $d ./\ x $.  $d ./\ z $.  $d .<_ y $.  $d B x $.  $d B z $.  $d K x $.
    $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.  $d Y x $.
    $d Y y $.  $d Y z $.  $d x y $.  $d x z $.  $d y z $.
    meetval2lem.h1 $e |- B = ( Base ` K ) $.
    meetval2lem.h2 $e |- .<_ = ( le ` K ) $.
    meetval2lem.h3 $e |- ./\ = ( meet ` K ) $.
    meetval2lem.h4 $e |- ( ph -> K e. V ) $.
    meetval2lem.h5 $e |- ( ph -> X e. B ) $.
    meetval2lem.h6 $e |- ( ph -> Y e. B ) $.
    $( Lemma for ~ meetval2 and ~ meeteu .  (Contributed by NM,
       12-Sep-2018.)  TODO: combine this through ~ meeteu into
       ~ meetlem ? $)
    meetval2lem $p |- ( ( X e. B /\ Y e. B ) -> ( ( A. y e. { X , Y } x .<_ y
      /\
  A. z e. B ( A. y e. { X , Y } z .<_ y -> z .<_ x ) ) <-> ( ( x .<_ X /\ x .<_
  Y ) /\ A. z e. B ( ( z .<_ X /\ z .<_ Y ) -> z .<_ x ) ) ) ) $=
    ( wbr wral breq2 wcel wa cv cpr wi ralprg imbi1d ralbidv anbi12d ) JCUA
    KCUAUBZBUCZDUCZGRZDJKUDZSUKJGRZUKKGRZUBEUCZULGRZDUNSZUQUKGRZUEZECSUQJGR
    ZUQKGRZUBZUTUEZECSUMUOUPDJKCCULJUKGTULKUKGTUFUJVAVEECUJUSVDUTURVBVCDJKC
    CULJUQGTULKUQGTUFUGUHUI $.
  $}

  ${
    $d ./\ x $.  $d ./\ z $.  $d .<_ y $.  $d B x $.  $d B z $.  $d K x $.
    $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.  $d Y x $.
    $d Y y $.  $d Y z $.  $d x y $.  $d x z $.  $d y z $.
    meetval2.h1 $e |- B = ( Base ` K ) $.
    meetval2.h2 $e |- .<_ = ( le ` K ) $.
    meetval2.h3 $e |- ./\ = ( meet ` K ) $.
    meetval2.h4 $e |- ( ph -> K e. V ) $.
    meetval2.h5 $e |- ( ph -> X e. B ) $.
    meetval2.h6 $e |- ( ph -> Y e. B ) $.
    $( Value of meet for a poset with LUB expanded.  (Contributed by NM,
       16-Sep-2011.)  (Revised by NM, 11-Sep-2018.) $)
    meetval2 $p |- ( ph -> ( X ./\ Y ) = ( iota_ x e. B ( ( x .<_ X /\ x .<_ Y
      )
  /\ A. z e. B ( ( z .<_ X /\ z .<_ Y ) -> z .<_ x ) ) ) ) $=
    ( vy.tru wbr wral wa co cpr cglb cfv cv wi crio eqid meetval biid prssd
    glbval wcel wceq meetval2lem riotabidv syl2anc 3eqtrd ) AIJGUAIJUBZEUCU
    DZUDBUEZQUEZFRQUSSDUEZVBFRQUSSVCVAFRZUFDCSTZBCUGZVAIFRVAJFRTVCIFRVCJFRT
    VDUFDCSTZBCUGZAUTEGHCIJCUTUHZMNOPUIAVEBCQDUSUTEFHKLVIVEUJNAIJCOPUKULAIC
    UMZJCUMZVFVHUNOPVJVKTVEVGBCABCQDEFGHIJKLMNOPUOUPUQUR $.
  $}

  ${
    $d ./\ x $.  $d ./\ z $.  $d .<_ y $.  $d B x $.  $d B z $.  $d K x $.
    $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.  $d Y x $.
    $d Y y $.  $d Y z $.  $d ph x $.  $d x y $.  $d x z $.  $d y z $.
    meeteu.h1 $e |- B = ( Base ` K ) $.
    meeteu.h2 $e |- .<_ = ( le ` K ) $.
    meeteu.h3 $e |- ./\ = ( meet ` K ) $.
    meeteu.h4 $e |- ( ph -> K e. V ) $.
    meeteu.h5 $e |- ( ph -> X e. B ) $.
    meeteu.h6 $e |- ( ph -> Y e. B ) $.
    meeteu.h7 $e |- ( ph -> <. X , Y >. e. dom ./\ ) $.
    $( Uniqueness of meet of elements in the domain.  (Contributed by NM,
       12-Sep-2018.) $)
    meeteu $p |- ( ph -> E! x e. B ( ( x .<_ X /\ x .<_ Y ) /\ A. z e. B ( ( z
  .<_ X /\ z .<_ Y ) -> z .<_ x ) ) ) $=
    ( vy.tru wcel wbr cop cdm cv wa wi wral wreu cpr cglb eqid meetdef biid
    cfv adantr simpr glbeu ex meetval2lem syl2anc reubidv sylibd sylbid mpd
    wb ) AIJUAGUBSZBUCZIFTVFJFTUDDUCZIFTVGJFTUDVGVFFTZUEDCUFUDZBCUGZQAVEIJU
    HZEUIUMZUBSZVJAVLEGHCIJCVLUJZMNOPUKAVMVFRUCZFTRVKUFVGVOFTRVKUFVHUEDCUFU
    DZBCUGZVJAVMVQAVMUDVPBCRDVKVLEFHKLVNVPULAEHSVMNUNAVMUOUPUQAVPVIBCAICSJC
    SVPVIVDOPABCRDEFGHIJKLMNOPURUSUTVAVBVC $.
  $}

  ${
    $d ./\ x $.  $d ./\ z $.  $d .<_ x $.  $d B x $.  $d B z $.  $d K x $.
    $d K z $.  $d X x $.  $d X z $.  $d Y x $.  $d Y z $.  $d ph x $.
    $d x z $.
    meetlem.h1 $e |- B = ( Base ` K ) $.
    meetlem.h2 $e |- .<_ = ( le ` K ) $.
    meetlem.h3 $e |- ./\ = ( meet ` K ) $.
    meetlem.h4 $e |- ( ph -> K e. V ) $.
    meetlem.h5 $e |- ( ph -> X e. B ) $.
    meetlem.h6 $e |- ( ph -> Y e. B ) $.
    meetlem.h7 $e |- ( ph -> <. X , Y >. e. dom ./\ ) $.
    $( Lemma for meet properties.  (Contributed by NM, 16-Sep-2011.)
       (Revised by NM, 12-Sep-2018.) $)
    meetlem $p |- ( ph -> ( ( ( X ./\ Y ) .<_ X /\ ( X ./\ Y ) .<_ Y ) /\ A. z
      e.
  B ( ( z .<_ X /\ z .<_ Y ) -> z .<_ ( X ./\ Y ) ) ) ) $=
    ( vx.wal cv wbr wa wral wsbc crio wreu meeteu riotasbc meetval2 sbceq1d
    wi syl mpbird ovex wceq breq1 anbi12d breq2 imbi2d ralbidv sbcie sylib
    co ) AQRZHESZVBIESZTZCRZHESVFIESTZVFVBESZUIZCBUAZTZQHIFVAZUBZVLHESZVLIE
    SZTZVGVFVLESZUIZCBUAZTZAVMVKQVKQBUCZUBZAVKQBUDWBAQBCDEFGHIJKLMNOPUEVKQB
    UFUJAVKQVLWAAQBCDEFGHIJKLMNOUGUHUKVKVTQVLHIFULVBVLUMZVEVPVJVSWCVCVNVDVO
    VBVLHEUNVBVLIEUNUOWCVIVRCBWCVHVQVGVBVLVFEUPUQURUOUSUT $.
  $}

  ${
    $d ./\ z $.  $d B z $.  $d K z $.  $d X z $.  $d Y z $.
    lemeet1.h1 $e |- B = ( Base ` K ) $.
    lemeet1.h2 $e |- .<_ = ( le ` K ) $.
    lemeet1.h3 $e |- ./\ = ( meet ` K ) $.
    lemeet1.h4 $e |- ( ph -> K e. V ) $.
    lemeet1.h5 $e |- ( ph -> X e. B ) $.
    lemeet1.h6 $e |- ( ph -> Y e. B ) $.
    lemeet1.h7 $e |- ( ph -> <. X , Y >. e. dom ./\ ) $.
    $( A meet's first argument is less than or equal to the meet.
       (Contributed by NM, 16-Sep-2011.)  (Revised by NM, 12-Sep-2018.) $)
    lemeet1 $p |- ( ph -> ( X ./\ Y ) .<_ X ) $=
    ( vz co wbr cv wa wi wral meetlem simplld ) AGHEQZGDRUEHDRPSZGDRUFHDRTU
    FUEDRUAPBUBABPCDEFGHIJKLMNOUCUD $.
  $}

  ${
    $d ./\ z $.  $d B z $.  $d K z $.  $d X z $.  $d Y z $.
    lemeet2.h1 $e |- B = ( Base ` K ) $.
    lemeet2.h2 $e |- .<_ = ( le ` K ) $.
    lemeet2.h3 $e |- ./\ = ( meet ` K ) $.
    lemeet2.h4 $e |- ( ph -> K e. V ) $.
    lemeet2.h5 $e |- ( ph -> X e. B ) $.
    lemeet2.h6 $e |- ( ph -> Y e. B ) $.
    lemeet2.h7 $e |- ( ph -> <. X , Y >. e. dom ./\ ) $.
    $( A meet's second argument is less than or equal to the meet.
       (Contributed by NM, 16-Sep-2011.)  (Revised by NM, 12-Sep-2018.) $)
    lemeet2 $p |- ( ph -> ( X ./\ Y ) .<_ Y ) $=
    ( vz co wbr cv wa wi wral meetlem simplrd ) AGHEQZGDRUEHDRPSZGDRUFHDRTU
    FUEDRUAPBUBABPCDEFGHIJKLMNOUCUD $.
  $}

  ${
    $d ./\ z $.  $d .<_ z $.  $d B z $.  $d K z $.  $d X z $.  $d Y z $.
    $d Z z $.
    meetle.h1 $e |- B = ( Base ` K ) $.
    meetle.h2 $e |- .<_ = ( le ` K ) $.
    meetle.h3 $e |- ./\ = ( meet ` K ) $.
    meetle.h4 $e |- ( ph -> K e. Poset ) $.
    meetle.h5 $e |- ( ph -> X e. B ) $.
    meetle.h6 $e |- ( ph -> Y e. B ) $.
    meetle.h7 $e |- ( ph -> Z e. B ) $.
    meetle.h8 $e |- ( ph -> <. X , Y >. e. dom ./\ ) $.
    $( A meet is less than or equal to a third value iff each argument is
       less than or equal to the third value.  (Contributed by NM,
       16-Sep-2011.)  (Revised by NM, 12-Sep-2018.) $)
    meetle $p |- ( ph -> ( ( Z .<_ X /\ Z .<_ Y ) <-> Z .<_ ( X ./\ Y ) ) ) $=
    ( wbr wa cpo wcel vz co cv wi wceq breq1 anbi12d imbi12d meetlem simprd
    wral rspcdva lemeet1 meetcl postr syl13anc mpan2d lemeet2 jcad impbid )
    AHFDQZHGDQZRZHFGEUBZDQZAUAUCZFDQZVFGDQZRZVFVDDQZUDZVCVEUDUABHVFHUEZVIVC
    VJVEVLVGVAVHVBVFHFDUFVFHGDUFUGVFHVDDUFUHAVDFDQZVDGDQZRVKUABUKABUACDESFG
    IJKLMNPUIUJOULAVEVAVBAVEVMVAABCDESFGIJKLMNPUMACSTZHBTZVDBTZFBTVEVMRVAUD
    LOABCESFGIKLMNPUNZMBCDHVDFIJUOUPUQAVEVNVBABCDESFGIJKLMNPURAVOVPVQGBTVEV
    NRVBUDLOVRNBCDHVDGIJUOUPUQUSUT $.
  $}

  ${
    joincomALT.h1 $e |- B = ( Base ` K ) $.
    joincomALT.h2 $e |- .\/ = ( join ` K ) $.
    $( The join of a poset is commutative.  (This may not be a theorem
       under other definitions of meet.)  (Contributed by NM, 16-Sep-2011.)
       (New usage is discouraged.)  (Proof modification is discouraged.) $)
    joincomALT $p |- ( ( K e. V /\ X e. B /\ Y e. B ) -> ( X .\/ Y ) = ( Y .\/
      X
  ) ) $=
    ( wcel w3a cpr club cfv co wceq prcom fveq2i a1i eqid joinval 3eqtr4rd
    simp1 simp3 simp2 ) CDIZEAIZFAIZJZFEKZCLMZMZEFKZUJMZFEBNEFBNUKUMOUHUIUL
    UJFEPQRUHUJBCDAFEAUJSZHUEUFUGUBZUEUFUGUCZUEUFUGUDZTUHUJBCDAEFAUNHUOUQUP
    TUA $.
  $}

  ${
    joincom.h1 $e |- B = ( Base ` K ) $.
    joincom.h2 $e |- .\/ = ( join ` K ) $.
    $( The join of a poset is commutative.  (The antecedent
       ` <. X , Y >. e. dom .\/ /\ <. Y , X >. e. dom .\/ ` i.e., "the
       joins exist" could be omitted as an artifact of our particular join
       definition, but other definitions may require it.)  (Contributed by
       NM, 16-Sep-2011.)  (Revised by NM, 12-Sep-2018.) $)
    joincom $p |- ( ( ( K e. Poset /\ X e. B /\ Y e. B ) /\ ( <. X , Y >. e.
      dom
  .\/ /\ <. Y , X >. e. dom .\/ ) ) -> ( X .\/ Y ) = ( Y .\/ X ) ) $=
    ( cpo wcel w3a co wceq cop cdm wa joincomALT adantr ) CHIDAIEAIJDEBKEDB
    KLDEMBNZIEDMRIOABCHDEFGPQ $.
  $}

  ${
    meetcomALT.h1 $e |- B = ( Base ` K ) $.
    meetcomALT.h2 $e |- ./\ = ( meet ` K ) $.
    $( The meet of a poset is commutative.  (This may not be a theorem
       under other definitions of meet.)  (Contributed by NM, 17-Sep-2011.)
       (New usage is discouraged.)  (Proof modification is discouraged.) $)
    meetcomALT $p |- ( ( K e. V /\ X e. B /\ Y e. B ) -> ( X ./\ Y ) = ( Y ./\
      X
  ) ) $=
    ( wcel w3a cpr cglb cfv co wceq prcom fveq2i a1i eqid meetval 3eqtr4rd
    simp1 simp3 simp2 ) BDIZEAIZFAIZJZFEKZBLMZMZEFKZUJMZFECNEFCNUKUMOUHUIUL
    UJFEPQRUHUJBCDAFEAUJSZHUEUFUGUBZUEUFUGUCZUEUFUGUDZTUHUJBCDAEFAUNHUOUQUP
    TUA $.
  $}

  ${
    meetcom.h1 $e |- B = ( Base ` K ) $.
    meetcom.h2 $e |- ./\ = ( meet ` K ) $.
    $( The meet of a poset is commutative.  (The antecedent
       ` <. X , Y >. e. dom ./\ /\ <. Y , X >. e. dom ./\ ` i.e., "the
       meets exist" could be omitted as an artifact of our particular join
       definition, but other definitions may require it.)  (Contributed by
       NM, 17-Sep-2011.)  (Revised by NM, 12-Sep-2018.) $)
    meetcom $p |- ( ( ( K e. Poset /\ X e. B /\ Y e. B ) /\ ( <. X , Y >. e.
      dom
  ./\ /\ <. Y , X >. e. dom ./\ ) ) -> ( X ./\ Y ) = ( Y ./\ X ) ) $=
    ( cpo wcel w3a co wceq cop cdm wa meetcomALT adantr ) BHIDAIEAIJDECKEDC
    KLDEMCNZIEDMRIOABCHDEFGPQ $.
  $}

  ${
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Lemma for ~ odumeet .  (Contributed by Stefan O'Rear,
       29-Jan-2015.) $)
    join0 $p |- ( join ` (/) ) = (/) $=
    ( vx.wal vy.tru vz vw c0 cfv cv wbr cvv wceq 0ex eqid ax-mp cop wex cab
    wa wral eqtri nex cjn cpr club coprab wcel joinfval df-oprab br0 cpw wi
    cple crio cmpt wreu cres base0 biid lubfval reu0 abf reseq2i res0 breqi
    id mtbir intnan ) EUAFZAGZBGZUBZCGZEUCFZHZABCUDZEEIUEZVGVNJKABCVLVGEIVL
    LZVGLUFMVNDGZVHVINVKNJZVMQZCOZBOZAOZDPEVMABCDUGWBDWAAVTBVSCVMVRVMVJVKEH
    VJVKUHVJVKVLEVLDEUIVHVKEUKFZHAVQRVHVIWCHAVQRVKVIWCHUJBERQZCEULUMZWDCEUN
    ZDPZUOZEVOVLWHJKVOWDCEABDVLEWCIUPWCLVPWDUQVOVDURMWHWEEUOEWGEWEWFDWDCUSU
    TVAWEVBSSVCVEVFTTTUTSS $.
  $}

  ${
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Lemma for ~ odujoin .  (Contributed by Stefan O'Rear, 29-Jan-2015.)
       TODO ( ~ df-riota update):  This proof increased from 152 bytes to
       547 bytes after the ~ df-riota change.  Any way to shorten it?
       ~ join0 also. $)
    meet0 $p |- ( meet ` (/) ) = (/) $=
    ( vx.wal vy.tru vz vw c0 cfv cv wbr cvv wceq 0ex eqid ax-mp cop wex cab
    wa wral eqtri nex cmee cpr cglb coprab wcel meetfval df-oprab cple crio
    br0 cpw wi cmpt wreu cres base0 biid id glbfval reu0 reseq2i res0 breqi
    abf mtbir intnan ) EUAFZAGZBGZUBZCGZEUCFZHZABCUDZEEIUEZVGVNJKABCVLEVGIV
    LLZVGLUFMVNDGZVHVINVKNJZVMQZCOZBOZAOZDPEVMABCDUGWBDWAAVTBVSCVMVRVMVJVKE
    HVJVKUJVJVKVLEVLAEUKVIVKEUHFZHCVHRVQVKWCHCVHRVQVIWCHULDERQZBEUIUMZWDBEU
    NZAPZUOZEVOVLWHJKVOWDBECDAVLEWCIUPWCLVPWDUQVOURUSMWHWEEUOEWGEWEWFAWDBUT
    VDVAWEVBSSVCVEVFTTTVDSS $.
  $}

  ${
    $d D a $.  $d D b $.  $d D c $.  $d D d $.  $d L a $.  $d L b $.
    $d L c $.  $d L d $.  $d O a $.  $d O b $.  $d O c $.  $d O d $.
    $d V a $.  $d V b $.  $d V c $.  $d V d $.  $d a b $.  $d a c $.
    $d a d $.  $d b c $.  $d b d $.  $d c d $.
    odulub.h1 $e |- D = ( ODual ` O ) $.
    odulub.h2 $e |- L = ( glb ` O ) $.
    $( Least upper bounds in a dual order are greatest lower bounds in the
       original order.  (Contributed by Stefan O'Rear, 29-Jan-2015.) $)
    odulub $p |- ( O e. V -> L = ( lub ` D ) ) $=
    ( va vb vc vd wcel cfv cv wbr wral wi vex brcnv ralbii eqid cglb cbs wa
    club cpw cple crio cmpt wreu cab cres ccnv wb imbi12i anbi12i riotabiia
    a1i mpteq2i reubii abbii reseq12i eqcomi biid id glbfval cvv wceq fvexi
    codu odubas oduleval lubfval mp1i 3eqtr4a eqtrid ) CDKZBCUALZAUDLZFVPGC
    UBLZUEZHMZIMZCUFLZNZIGMZOZJMZWBWCNZIWEOZWGWAWCNZPZJVSOZUCZHVSUGZUHZWMHV
    SUIZGUJZUKZGVTWBWAWCULZNZIWEOZWBWGWSNZIWEOZWAWGWSNZPZJVSOZUCZHVSUGZUHZX
    GHVSUIZGUJZUKZVQVRXLWRXIWOXKWQGVTXHWNXGWMHVSXGWMUMWAVSKXAWFXFWLWTWDIWEW
    BWAWCIQZHQZRSXEWKJVSXCWIXDWJXBWHIWEWBWGWCXMJQZRSWAWGWCXNXORUNSUOZUQUPUR
    XJWPGXGWMHVSXPUSUTVAVBVPWMHVSIJGVQCWCDVSTZWCTZVQTWMVCVPVDVEAVFKZVRXLVGV
    PACVIEVHXSXGHVSIJGVRAWSVFVSACEXQVJAWCCEXRVKVRTXGVCXSVDVLVMVNVO $.
  $}

  ${
    $d ./\ a $.  $d ./\ b $.  $d D a $.  $d D b $.  $d D c $.  $d O a $.
    $d O b $.  $d O c $.  $d a b $.  $d a c $.  $d b c $.
    odujoin.h1 $e |- D = ( ODual ` O ) $.
    odujoin.h2 $e |- ./\ = ( meet ` O ) $.
    $( Joins in a dual order are meets in the original.  (Contributed by
       Stefan O'Rear, 29-Jan-2015.) $)
    odujoin $p |- ./\ = ( join ` D ) $=
    ( va vb vc cmee cfv cjn cvv wcel wceq cv wbr coprab eqid codu c0 odulub
    cglb club breqd oprabbidv meetfval fvexi joinfval mp1i 3eqtr4d wn fvprc
    cpr eqtrid fveq2d join0 eqtrdi eqtr4d pm2.61i eqtri ) BCIJZAKJZECLMZVAV
    BNVCFOGOUMZHOZCUBJZPZFGHQVDVEAUCJZPZFGHQZVAVBVCVGVIFGHVCVFVHVDVEAVFCLDV
    FRZUAUDUEFGHVFCVALVKVARUFALMVBVJNVCACSDUGFGHVHVBALVHRVBRUHUIUJVCUKZVATV
    BCIULVLVBTKJTVLATKVLACSJTDCSULUNUOUPUQURUSUT $.
  $}

  ${
    $d D a $.  $d D b $.  $d D c $.  $d D d $.  $d O a $.  $d O b $.
    $d O c $.  $d O d $.  $d U a $.  $d U b $.  $d U c $.  $d U d $.
    $d V a $.  $d V b $.  $d V c $.  $d V d $.  $d a b $.  $d a c $.
    $d a d $.  $d b c $.  $d b d $.  $d c d $.
    oduglb.h1 $e |- D = ( ODual ` O ) $.
    oduglb.h2 $e |- U = ( lub ` O ) $.
    $( Greatest lower bounds in a dual order are least upper bounds in the
       original order.  (Contributed by Stefan O'Rear, 29-Jan-2015.) $)
    oduglb $p |- ( O e. V -> U = ( glb ` D ) ) $=
    ( va vc vb vd wcel cfv cv wbr wral wi vex brcnv ralbii eqid club cbs wa
    cglb cpw cple crio cmpt wreu cab cres ccnv wb imbi12i anbi12i riotabiia
    a1i mpteq2i reubii abbii reseq12i eqcomi biid id lubfval cvv wceq fvexi
    codu odubas oduleval glbfval mp1i 3eqtr4a eqtrid ) CDKZBCUALZAUDLZFVPGC
    UBLZUEZHMZIMZCUFLZNZHGMZOZWAJMZWCNZHWEOZWBWGWCNZPZJVSOZUCZIVSUGZUHZWMIV
    SUIZGUJZUKZGVTWBWAWCULZNZHWEOZWGWAWSNZHWEOZWGWBWSNZPZJVSOZUCZIVSUGZUHZX
    GIVSUIZGUJZUKZVQVRXLWRXIWOXKWQGVTXHWNXGWMIVSXGWMUMWBVSKXAWFXFWLWTWDHWEW
    BWAWCIQZHQZRSXEWKJVSXCWIXDWJXBWHHWEWGWAWCJQZXNRSWGWBWCXOXMRUNSUOZUQUPUR
    XJWPGXGWMIVSXPUSUTVAVBVPWMIVSHJGVQCWCDVSTZWCTZVQTWMVCVPVDVEAVFKZVRXLVGV
    PACVIEVHXSXGIVSHJGVRAWSVFVSACEXQVJAWCCEXRVKVRTXGVCXSVDVLVMVNVO $.
  $}

  ${
    $d .\/ a $.  $d .\/ b $.  $d D a $.  $d D b $.  $d D c $.  $d O a $.
    $d O b $.  $d O c $.  $d a b $.  $d a c $.  $d b c $.
    odumeet.h1 $e |- D = ( ODual ` O ) $.
    odumeet.h2 $e |- .\/ = ( join ` O ) $.
    $( Meets in a dual order are joins in the original.  (Contributed by
       Stefan O'Rear, 29-Jan-2015.) $)
    odumeet $p |- .\/ = ( meet ` D ) $=
    ( va vb vc cjn cfv cmee cvv wcel wceq cv wbr coprab eqid codu c0 oduglb
    club cglb breqd oprabbidv joinfval fvexi meetfval mp1i 3eqtr4d wn fvprc
    cpr eqtrid fveq2d meet0 eqtrdi eqtr4d pm2.61i eqtri ) BCIJZAKJZECLMZVAV
    BNVCFOGOUMZHOZCUBJZPZFGHQVDVEAUCJZPZFGHQZVAVBVCVGVIFGHVCVFVHVDVEAVFCLDV
    FRZUAUDUEFGHVFVACLVKVARUFALMVBVJNVCACSDUGFGHVHAVBLVHRVBRUHUIUJVCUKZVATV
    BCIULVLVBTKJTVLATKVLACSJTDCSULUNUOUPUQURUSUT $.
  $}

  ${
    $d .<_ w $.  $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B w $.
    $d B x $.  $d B y $.  $d B z $.  $d K w $.  $d K x $.  $d K y $.
    $d K z $.  $d S w $.  $d S x $.  $d S y $.  $d S z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    poslubmo.h1 $e |- .<_ = ( le ` K ) $.
    poslubmo.h2 $e |- B = ( Base ` K ) $.
    $( Least upper bounds in a poset are unique if they exist.
       (Contributed by Stefan O'Rear, 31-Jan-2015.)  (Revised by NM,
       16-Jun-2017.) $)
    poslubmo $p |- ( ( K e. Poset /\ S C_ B ) -> E* x e. B ( A. y e. S y .<_ x
      /\
  A. z e. B ( A. y e. S y .<_ z -> x .<_ z ) ) ) $=
    ( vw wcel wa cv wbr wral wi weq breq2 ralbidv imbi12d cpo wrmo posasymb
    wss simprrl simprlr simplrr rspcdva simprll simprrr simplrl wb ad4ant13
    mpd 3expb mpbi2and ex ralrimivva breq1 imbi2d anbi12d rmo4 sylibr ) FUA
    KZEBUDZLZCMZAMZGNZCEOZVGDMZGNZCEOZVHVKGNZPZDBOZLZVGJMZGNZCEOZVMVRVKGNZP
    ZDBOZLZLZAJQZPZJBOABOVQABUBVFWGABBJVFVHBKZVRBKZLZLZWEWFWKWELZVHVRGNZVRV
    HGNZWFWLVTWMWKVQVTWCUEWLVOVTWMPDBVRDJQZVMVTVNWMWOVLVSCEVKVRVGGRSVKVRVHG
    RTWKVJVPWDUFVFWHWIWEUGUHUNWLVJWNWKVJVPWDUIWLWBVJWNPDBVHDAQZVMVJWAWNWPVL
    VICEVKVHVGGRSVKVHVRGRTWKVQVTWCUJVFWHWIWEUKUHUNVDWJWMWNLWFULZVEWEVDWHWIW
    QBFGVHVRIHUCUOUMUPUQURVQWDABJWFVJVTVPWCWFVIVSCEVHVRVGGRSWFVOWBDBWFVNWAV
    MVHVRVKGUSUTSVAVBVC $.
  $}

  ${
    $d .<_ w $.  $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B w $.
    $d B x $.  $d B y $.  $d B z $.  $d K w $.  $d K x $.  $d K y $.
    $d K z $.  $d S w $.  $d S x $.  $d S y $.  $d S z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    posglbmo.h1 $e |- .<_ = ( le ` K ) $.
    posglbmo.h2 $e |- B = ( Base ` K ) $.
    $( Greatest lower bounds in a poset are unique if they exist.
       (Contributed by NM, 20-Sep-2018.) $)
    posglbmo $p |- ( ( K e. Poset /\ S C_ B ) -> E* x e. B ( A. y e. S x .<_ y
      /\
  A. z e. B ( A. y e. S z .<_ y -> z .<_ x ) ) ) $=
    ( vw wcel wa cv wbr wral wi weq breq1 ralbidv imbi12d cpo simprrl ancom
    wss simprlr simplrr rspcdva mpd simprll simprrr simplrl wb w3a posasymb
    wrmo bitrid 3expb ad4ant13 mpbi2and ex ralrimivva imbi2d anbi12d sylibr
    breq2 rmo4 ) FUAKZEBUDZLZAMZCMZGNZCEOZDMZVKGNZCEOZVNVJGNZPZDBOZLZJMZVKG
    NZCEOZVPVNWAGNZPZDBOZLZLZAJQZPZJBOABOVTABUOVIWJABBJVIVJBKZWABKZLZLZWHWI
    WNWHLZWAVJGNZVJWAGNZWIWOWCWPWNVTWCWFUBWOVRWCWPPDBWADJQZVPWCVQWPWRVOWBCE
    VNWAVKGRSVNWAVJGRTWNVMVSWGUEVIWKWLWHUFUGUHWOVMWQWNVMVSWGUIWOWEVMWQPDBVJ
    DAQZVPVMWDWQWSVOVLCEVNVJVKGRSVNVJWAGRTWNVTWCWFUJVIWKWLWHUKUGUHVGWMWPWQL
    ZWIULZVHWHVGWKWLXAWTWQWPLVGWKWLUMWIWPWQUCBFGVJWAIHUNUPUQURUSUTVAVTWGABJ
    WIVMWCVSWFWIVLWBCEVJWAVKGRSWIVRWEDBWIVQWDVPVJWAVNGVEVBSVCVFVD $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d S x $.  $d S y $.  $d S z $.
    $d T x $.  $d T y $.  $d T z $.  $d U x $.  $d U y $.  $d U z $.
    $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    poslubd.h1 $e |- .<_ = ( le ` K ) $.
    poslubd.h2 $e |- B = ( Base ` K ) $.
    poslubd.h3 $e |- U = ( lub ` K ) $.
    poslubd.h4 $e |- ( ph -> K e. Poset ) $.
    poslubd.h5 $e |- ( ph -> S C_ B ) $.
    poslubd.h6 $e |- ( ph -> T e. B ) $.
    poslubd.h7 $e |- ( ( ph /\ x e. S ) -> x .<_ T ) $.
    poslubd.h8 $e |- ( ( ph /\ y e. B /\ A. x e. S x .<_ y ) -> T .<_ y ) $.
    $( Properties which determine the least upper bound in a poset.
       (Contributed by Stefan O'Rear, 31-Jan-2015.) $)
    poslubd $p |- ( ph -> ( U ` S ) = T ) $=
    ( vz wbr wral cfv cv wi crio cpo biid lubval wceq ralrimiva wcel 3expia
    wa jca wreu wrex wrmo breq2 ralbidv breq1 imbi2d anbi12d rspcev syl2anc
    wb wss poslubmo reu5 sylanbrc riota2 mpbid eqtrd ) AEGUABUBZRUBZISZBETZ
    VLDUBZISBETZVMVPISZUCZDCTZULZRCUDZFAWARCBDEGHIUEKJLWAUFMNUGAVLFISZBETZV
    QFVPISZUCZDCTZULZWBFUHZAWDWGAWCBEPUIAWFDCAVPCUJVQWEQUKUIUMZAFCUJZWARCUN
    ZWHWIVDOAWARCUOZWARCUPZWLAWKWHWMOWJWAWHRFCVMFUHZVOWDVTWGWOVNWCBEVMFVLIU
    QURWOVSWFDCWOVRWEVQVMFVPIUSUTURVAZVBVCAHUEUJECVEWNMNRCBDEHIJKVFVCWARCVG
    VHWAWHRCFWPVIVCVJVK $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d B x $.  $d B y $.  $d K x $.  $d K y $.
    $d S x $.  $d S y $.  $d T x $.  $d T y $.  $d U x $.  $d U y $.
    $d ph x $.  $d ph y $.  $d x y $.
    poslubdg.h1 $e |- .<_ = ( le ` K ) $.
    poslubdg.h2 $e |- ( ph -> B = ( Base ` K ) ) $.
    poslubdg.h3 $e |- ( ph -> U = ( lub ` K ) ) $.
    poslubdg.h4 $e |- ( ph -> K e. Poset ) $.
    poslubdg.h5 $e |- ( ph -> S C_ B ) $.
    poslubdg.h6 $e |- ( ph -> T e. B ) $.
    poslubdg.h7 $e |- ( ( ph /\ x e. S ) -> x .<_ T ) $.
    poslubdg.h8 $e |- ( ( ph /\ y e. B /\ A. x e. S x .<_ y ) -> T .<_ y ) $.
    $( Properties which determine the least upper bound in a poset.
       (Contributed by Stefan O'Rear, 31-Jan-2015.) $)
    poslubdg $p |- ( ph -> ( U ` S ) = T ) $=
    ( cfv eqid cv club fveq1d cbs sseqtrd eleqtrd wcel wral biimpar 3adant3
    wbr eleq2d syld3an2 poslubd eqtrd ) AEGREHUARZRFAEGUOLUBABHUCRZDEFUOHIJ
    UPSUOSMAECUPNKUDAFCUPOKUEPADTZCUFZUQUPUFZBTUQIUJBEUGZFUQIUJAUSURUTAURUS
    ACUPUQKUKUHUIQULUMUN $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d B x $.  $d B y $.  $d G x $.  $d G y $.
    $d K x $.  $d K y $.  $d S x $.  $d S y $.  $d T x $.  $d T y $.
    $d ph x $.  $d ph y $.  $d x y $.
    posglbdg.h1 $e |- .<_ = ( le ` K ) $.
    posglbdg.h2 $e |- ( ph -> B = ( Base ` K ) ) $.
    posglbdg.h3 $e |- ( ph -> G = ( glb ` K ) ) $.
    posglbdg.h4 $e |- ( ph -> K e. Poset ) $.
    posglbdg.h5 $e |- ( ph -> S C_ B ) $.
    posglbdg.h6 $e |- ( ph -> T e. B ) $.
    posglbdg.h7 $e |- ( ( ph /\ x e. S ) -> T .<_ x ) $.
    posglbdg.h8 $e |- ( ( ph /\ y e. B /\ A. x e. S y .<_ x ) -> y .<_ T ) $.
    $( Properties which determine the greatest lower bound in a poset.
       (Contributed by Stefan O'Rear, 31-Jan-2015.) $)
    posglbdg $p |- ( ph -> ( G ` S ) = T ) $=
    ( cfv wcel wbr codu ccnv eqid oduleval cbs odubas eqtrdi cglb club wceq
    cpo odulub syl eqtrd odupos cv wa wb cvv vex brcnvg sylancr adantr wral
    mpbird w3a brcnv ralbii syl3an3b sylancl 3ad2ant1 poslubdg ) ABCDEFGHUA
    RZIUBZVMIHVMUCZJUDACHUERZVMUERKVPVMHVOVPUCUFUGAGHUHRZVMUIRZLAHUKSZVQVRU
    JMVMVQHUKVOVQUCULUMUNAVSVMUKSMVMHVOUOUMNOABUPZESZUQVTFVNTZFVTITZPAWBWCU
    RZWAAVTUSSFCSZWDBUTZOVTFUSCIVAVBVCVEADUPZCSZVTWGVNTZBEVDZVFFWGVNTZWGFIT
    ZWJAWHWGVTITZBEVDWLWIWMBEVTWGIWFDUTZVGVHQVIAWHWKWLURZWJAWEWGUSSWOOWNFWG
    CUSIVAVJVKVEVL $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d S x $.  $d S y $.  $d S z $.
    $d x y $.  $d x z $.  $d y z $.
    lubeldm2.h1 $e |- B = ( Base ` K ) $.
    lubeldm2.h2 $e |- .<_ = ( le ` K ) $.
    lubeldm2.h3 $e |- U = ( lub ` K ) $.
    lubeldm2.h4 $e |- ( ps <-> ( A. y e. S y .<_ x /\ A. z e. B ( A. y e. S y
      .<_
  z -> x .<_ z ) ) ) $.
    lubeldm2.h5 $e |- ( ph -> K e. Poset ) $.
    $( Member of the domain of the least upper bound function of a poset.
       (Contributed by Zhi Wang, 26-Sep-2024.) $)
    lubeldm2 $p |- ( ph -> ( S e. dom U <-> ( S C_ B /\ E. x e. B ps ) ) ) $=
    ( wcel wa cv wbr wral cdm wss wrex cpo lubeldm biimpa reurex anim2i syl
    wreu simpl simprl wrmo poslubmo sylan rmobii sylibr anim1ci reu5 anasss
    wi biimpar syl12anc impbida ) AGHUAPZGDUBZBCDUCZQZAVEQVFBCDUJZQZVHAVEVJ
    ABCDEFGHIJUDKLMNOUEZUFVIVGVFBCDUGUHUIAVHQAVFVIVEAVHUKAVFVGULAVFVGVIAVFQ
    ZVGQVGBCDUMZQVIVLVMVGVLERZCRZJSEGTVNFRZJSEGTVOVPJSVAFDTQZCDUMZVMAIUDPVF
    VROCDEFGIJLKUNUOBVQCDNUPUQURBCDUSUQUTAVEVJVKVBVCVD $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d S x $.  $d S y $.  $d S z $.
    $d x y $.  $d x z $.  $d y z $.
    glbeldm2.h1 $e |- B = ( Base ` K ) $.
    glbeldm2.h2 $e |- .<_ = ( le ` K ) $.
    glbeldm2.h3 $e |- G = ( glb ` K ) $.
    glbeldm2.h4 $e |- ( ps <-> ( A. y e. S x .<_ y /\ A. z e. B ( A. y e. S z
      .<_
  y -> z .<_ x ) ) ) $.
    glbeldm2.h5 $e |- ( ph -> K e. Poset ) $.
    $( Member of the domain of the greatest lower bound function of a
       poset.  (Contributed by Zhi Wang, 26-Sep-2024.) $)
    glbeldm2 $p |- ( ph -> ( S e. dom G <-> ( S C_ B /\ E. x e. B ps ) ) ) $=
    ( wcel wa cv wbr wral cdm wss wrex cpo glbeldm biimpa reurex anim2i syl
    wreu simpl simprl wrmo posglbmo sylan rmobii sylibr anim1ci reu5 anasss
    wi biimpar syl12anc impbida ) AGHUAPZGDUBZBCDUCZQZAVEQVFBCDUJZQZVHAVEVJ
    ABCDEFGHIJUDKLMNOUEZUFVIVGVFBCDUGUHUIAVHQAVFVIVEAVHUKAVFVGULAVFVGVIAVFQ
    ZVGQVGBCDUMZQVIVLVMVGVLCRZERZJSEGTFRZVOJSEGTVPVNJSVAFDTQZCDUMZVMAIUDPVF
    VROCDEFGIJLKUNUOBVQCDNUPUQURBCDUSUQUTAVEVJVKVBVCVD $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d S x $.  $d S y $.  $d S z $.
    $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    lubeldm2d.h1 $e |- ( ph -> B = ( Base ` K ) ) $.
    lubeldm2d.h2 $e |- ( ph -> .<_ = ( le ` K ) ) $.
    lubeldm2d.h3 $e |- ( ph -> U = ( lub ` K ) ) $.
    lubeldm2d.h4 $e |- ( ( ph /\ x e. B ) -> ( ps <-> ( A. y e. S y .<_ x /\ A.
      z
  e. B ( A. y e. S y .<_ z -> x .<_ z ) ) ) ) $.
    lubeldm2d.h5 $e |- ( ph -> K e. Poset ) $.
    $( Member of the domain of the least upper bound function of a poset.
       (Contributed by Zhi Wang, 28-Sep-2024.) $)
    lubeldm2d $p |- ( ph -> ( S e. dom U <-> ( S C_ B /\ E. x e. B ps ) ) ) $=
    ( cfv wcel wbr wral wa club cdm cbs wss cv cple wrex eqid biid lubeldm2
    wi dmeqd eleq2d sseq2d wb breqd ralbidv imbi12d raleqbidv anbi12d bitrd
    adantr pm5.32da anbi1d rexbidv2 3bitr4d ) AGIUAPZUBZQGIUCPZUDZEUEZCUEZI
    UFPZRZEGSZVKFUEZVMRZEGSZVLVPVMRZUKZFVISZTZCVIUGZTGHUBZQGDUDZBCDUGZTAWBC
    VIEFGVGIVMVIUHVMUHVGUHWBUIOUJAWDVHGAHVGMULUMAWEVJWFWCADVIGKUNABWBCDVIAV
    LDQZBTWGWBTVLVIQZWBTAWGBWBAWGTBVKVLJRZEGSZVKVPJRZEGSZVLVPJRZUKZFDSZTZWB
    NAWPWBUOWGAWJVOWOWAAWIVNEGAJVMVKVLLUPUQAWNVTFDVIKAWLVRWMVSAWKVQEGAJVMVK
    VPLUPUQAJVMVLVPLUPURUSUTVBVAVCAWGWHWBADVIVLKUMVDVAVEUTVF $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d S x $.  $d S y $.  $d S z $.
    $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    glbeldm2d.h1 $e |- ( ph -> B = ( Base ` K ) ) $.
    glbeldm2d.h2 $e |- ( ph -> .<_ = ( le ` K ) ) $.
    glbeldm2d.h3 $e |- ( ph -> G = ( glb ` K ) ) $.
    glbeldm2d.h4 $e |- ( ( ph /\ x e. B ) -> ( ps <-> ( A. y e. S x .<_ y /\ A.
      z
  e. B ( A. y e. S z .<_ y -> z .<_ x ) ) ) ) $.
    glbeldm2d.h5 $e |- ( ph -> K e. Poset ) $.
    $( Member of the domain of the greatest lower bound function of a
       poset.  (Contributed by Zhi Wang, 29-Sep-2024.) $)
    glbeldm2d $p |- ( ph -> ( S e. dom G <-> ( S C_ B /\ E. x e. B ps ) ) ) $=
    ( cfv wcel wbr wral wa cglb cdm cbs wss cv cple wrex eqid biid glbeldm2
    wi dmeqd eleq2d sseq2d wb breqd ralbidv imbi12d raleqbidv anbi12d bitrd
    adantr pm5.32da anbi1d rexbidv2 3bitr4d ) AGIUAPZUBZQGIUCPZUDZCUEZEUEZI
    UFPZRZEGSZFUEZVLVMRZEGSZVPVKVMRZUKZFVISZTZCVIUGZTGHUBZQGDUDZBCDUGZTAWBC
    VIEFGVGIVMVIUHVMUHVGUHWBUIOUJAWDVHGAHVGMULUMAWEVJWFWCADVIGKUNABWBCDVIAV
    KDQZBTWGWBTVKVIQZWBTAWGBWBAWGTBVKVLJRZEGSZVPVLJRZEGSZVPVKJRZUKZFDSZTZWB
    NAWPWBUOWGAWJVOWOWAAWIVNEGAJVMVKVLLUPUQAWNVTFDVIKAWLVRWMVSAWKVQEGAJVMVP
    VLLUPUQAJVMVPVKLUPURUSUTVBVAVCAWGWHWBADVIVKKUMVDVAVEUTVF $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d S x $.  $d S y $.  $d S z $.
    $d T x $.  $d T y $.  $d T z $.  $d U x $.  $d U y $.  $d U z $.
    $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    lubsscl.h1 $e |- ( ph -> K e. Poset ) $.
    lubsscl.h2 $e |- ( ph -> T C_ S ) $.
    lubsscl.h3 $e |- U = ( lub ` K ) $.
    lubsscl.h4 $e |- ( ph -> S e. dom U ) $.
    lubsscl.h5 $e |- ( ph -> ( U ` S ) e. T ) $.
    $( If a subset of ` S ` contains the LUB of ` S ` , then the two sets
       have the same LUB. (Contributed by Zhi Wang, 26-Sep-2024.) $)
    lubsscl $p |- ( ph -> ( T e. dom U /\ ( U ` T ) = ( U ` S ) ) ) $=
    ( vy.tru vx.wal vz wcel cfv cv wbr wral wa cpo cdm wceq cbs wss cple wi
    wrex lubelss sstrd sseldd adantr sselda luble ralrimiva w3a breq1 simp3
    eqid 3ad2ant1 rspcdva 3expia breq2 ralbidv imbi2d anbi12d syl12anc biid
    rspcev lubeldm2 mpbir2and poslubd jca ) ACDUAZNZCDOBDOZUBAVNCEUCOZUDKPZ
    LPZEUEOZQZKCRZVQMPZVSQZKCRZVRWBVSQZUFZMVPRZSZLVPUGZACBVPGAVPBDEVSTVPURZ
    VSURZHFIUHUIZAVOVPNVQVOVSQZKCRZWDVOWBVSQZUFZMVPRZWIACVPVOWLJUJZAWMKCAVQ
    CNZSVPBDEVSTVQWJWKHAETNWSFUKABVMNWSIUKACBVQGULUMZUNAWPMVPAWBVPNZWDWOAXA
    WDUOWCWOKCVOVQVOWBVSUPAXAWDUQAXAVOCNWDJUSUTZVAUNWHWNWQSLVOVPVRVOUBZWAWN
    WGWQXCVTWMKCVRVOVQVSVBVCXCWFWPMVPXCWEWOWDVRVOWBVSUPVDVCVEVHVFAWHLVPKMCD
    EVSWJWKHWHVGFVIVJAKVPMCVODEVSWKWJHFWLWRWTXBVKVL $.
  $}

  ${
    $d G x $.  $d G y $.  $d G z $.  $d K x $.  $d K y $.  $d K z $.
    $d S x $.  $d S y $.  $d S z $.  $d T x $.  $d T y $.  $d T z $.
    $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    glbsscl.h1 $e |- ( ph -> K e. Poset ) $.
    glbsscl.h2 $e |- ( ph -> T C_ S ) $.
    glbsscl.h3 $e |- G = ( glb ` K ) $.
    glbsscl.h4 $e |- ( ph -> S e. dom G ) $.
    glbsscl.h5 $e |- ( ph -> ( G ` S ) e. T ) $.
    $( If a subset of ` S ` contains the GLB of ` S ` , then the two sets
       have the same GLB. (Contributed by Zhi Wang, 26-Sep-2024.) $)
    glbsscl $p |- ( ph -> ( T e. dom G /\ ( G ` T ) = ( G ` S ) ) ) $=
    ( vx.wal vy.tru vz wcel cfv wceq cv wbr wral wa cdm cbs wss cple wi cpo
    wrex glbelss sstrd sseldd adantr sselda glble ralrimiva w3a breq2 simp3
    eqid 3ad2ant1 rspcdva 3expia breq1 ralbidv imbi2d anbi12d syl12anc biid
    rspcev glbeldm2 mpbir2and eqidd cglb a1i posglbdg jca ) ACDUAZNZCDOBDOZ
    PAVQCEUBOZUCKQZLQZEUDOZRZLCSZMQZWAWBRZLCSZWEVTWBRZUEZMVSSZTZKVSUGZACBVS
    GAVSBDEWBUFVSURZWBURZHFIUHUIZAVRVSNVRWAWBRZLCSZWGWEVRWBRZUEZMVSSZWLACVS
    VRWOJUJZAWPLCAWACNZTVSBDEWBUFWAWMWNHAEUFNXBFUKABVPNXBIUKACBWAGULUMZUNAW
    SMVSAWEVSNZWGWRAXDWGUOWFWRLCVRWAVRWEWBUPAXDWGUQAXDVRCNWGJUSUTZVAUNWKWQW
    TTKVRVSVTVRPZWDWQWJWTXFWCWPLCVTVRWAWBVBVCXFWIWSMVSXFWHWRWGVTVRWEWBUPVDV
    CVEVHVFAWKKVSLMCDEWBWMWNHWKVGFVIVJALVSMCVRDEWBWNAVSVKDEVLOPAHVMFWOXAXCX
    EVNVO $.
  $}

  ${
    $d .<_ z $.  $d B z $.  $d X z $.  $d Y z $.
    lubprlem.h1 $e |- ( ph -> K e. Poset ) $.
    lubprlem.h2 $e |- B = ( Base ` K ) $.
    lubprlem.h3 $e |- ( ph -> X e. B ) $.
    lubprlem.h4 $e |- ( ph -> Y e. B ) $.
    lubprlem.h5 $e |- .<_ = ( le ` K ) $.
    lubprlem.h6 $e |- ( ph -> X .<_ Y ) $.
    lubprlem.h7 $e |- ( ph -> S = { X , Y } ) $.
    lubprlem.h8 $e |- U = ( lub ` K ) $.
    $( Lemma for ~ lubprdm and ~ lubpr .  (Contributed by Zhi Wang,
       26-Sep-2024.) $)
    lubprlem $p |- ( ph -> ( S e. dom U /\ ( U ` S ) = Y ) ) $=
    ( vz wcel cfv wbr cdm wceq cpr cv breq1 elrabd cpo posref syl2anc prssd
    crab lublecl prid2g syl eqeltrd lubsscl simpld fveq2d simprd 3eqtrd jca
    lubid ) ACDUAZRCDSZHUBACGHUCZVCOAVEVCRZVEDSZQUDZHFTZQBUKZDSZUBZAVJVEDEI
    AGHVJAVIGHFTQGBVHGHFUEKNUFAVIHHFTZQHBVHHHFUELAEUGRHBRZVMILBEFHJMUHUIUFU
    JPABQDEFHJMPILULAVKHVEABQDEFHJMPILVBZAVNHVERLGHBUMUNUOUPZUQUOAVDVGVKHAC
    VEDOURAVFVLVPUSVOUTVA $.
  $}

  ${
    lubprdm.h1 $e |- ( ph -> K e. Poset ) $.
    lubprdm.h2 $e |- B = ( Base ` K ) $.
    lubprdm.h3 $e |- ( ph -> X e. B ) $.
    lubprdm.h4 $e |- ( ph -> Y e. B ) $.
    lubprdm.h5 $e |- .<_ = ( le ` K ) $.
    lubprdm.h6 $e |- ( ph -> X .<_ Y ) $.
    lubprdm.h7 $e |- ( ph -> S = { X , Y } ) $.
    lubprdm.h8 $e |- U = ( lub ` K ) $.
    $( The set of two comparable elements in a poset has LUB. (Contributed
       by Zhi Wang, 26-Sep-2024.) $)
    lubprdm $p |- ( ph -> S e. dom U ) $=
    ( cdm wcel cfv wceq lubprlem simpld ) ACDQRCDSHTABCDEFGHIJKLMNOPUAUB $.
  $}

  ${
    lubpr.h1 $e |- ( ph -> K e. Poset ) $.
    lubpr.h2 $e |- B = ( Base ` K ) $.
    lubpr.h3 $e |- ( ph -> X e. B ) $.
    lubpr.h4 $e |- ( ph -> Y e. B ) $.
    lubpr.h5 $e |- .<_ = ( le ` K ) $.
    lubpr.h6 $e |- ( ph -> X .<_ Y ) $.
    lubpr.h7 $e |- ( ph -> S = { X , Y } ) $.
    lubpr.h8 $e |- U = ( lub ` K ) $.
    $( The LUB of the set of two comparable elements in a poset is the
       greater one of the two.  (Contributed by Zhi Wang, 26-Sep-2024.) $)
    lubpr $p |- ( ph -> ( U ` S ) = Y ) $=
    ( cdm wcel cfv wceq lubprlem simprd ) ACDQRCDSHTABCDEFGHIJKLMNOPUAUB $.
  $}

  ${
    glbprlem.h1 $e |- ( ph -> K e. Poset ) $.
    glbprlem.h2 $e |- B = ( Base ` K ) $.
    glbprlem.h3 $e |- ( ph -> X e. B ) $.
    glbprlem.h4 $e |- ( ph -> Y e. B ) $.
    glbprlem.h5 $e |- .<_ = ( le ` K ) $.
    glbprlem.h6 $e |- ( ph -> X .<_ Y ) $.
    glbprlem.h7 $e |- ( ph -> S = { X , Y } ) $.
    glbprlem.h8 $e |- G = ( glb ` K ) $.
    $( Lemma for ~ glbprdm and ~ glbpr .  (Contributed by Zhi Wang,
       26-Sep-2024.) $)
    glbprlem $p |- ( ph -> ( S e. dom G /\ ( G ` S ) = X ) ) $=
    ( cdm wcel cfv cpo wceq codu club odupos syl odubas oduleval wbr brcnvg
    ccnv eqid syl2anc mpbird cpr prcom eqtrdi lubprdm odulub dmeqd eleqtrrd
    wb fveq1d lubpr eqtrd jca ) ACDQZRCDSZGUAACEUBSZUCSZQVFABCVIVHFUJZHGAET
    RZVHTRIVHEVHUKZUDUEZBVHEVLJUFZLKVHFEVLMUGZAHGVJUHZGHFUHZNAHBRGBRVPVQVAL
    KHGBBFUIULUMZACGHUNHGUNOGHUOUPZVIUKZUQADVIAVKDVIUAIVHDETVLPURUEZUSUTAVG
    CVISGACDVIWAVBABCVIVHVJHGVMVNLKVOVRVSVTVCVDVE $.
  $}

  ${
    glbprdm.h1 $e |- ( ph -> K e. Poset ) $.
    glbprdm.h2 $e |- B = ( Base ` K ) $.
    glbprdm.h3 $e |- ( ph -> X e. B ) $.
    glbprdm.h4 $e |- ( ph -> Y e. B ) $.
    glbprdm.h5 $e |- .<_ = ( le ` K ) $.
    glbprdm.h6 $e |- ( ph -> X .<_ Y ) $.
    glbprdm.h7 $e |- ( ph -> S = { X , Y } ) $.
    glbprdm.h8 $e |- G = ( glb ` K ) $.
    $( The set of two comparable elements in a poset has GLB. (Contributed
       by Zhi Wang, 26-Sep-2024.) $)
    glbprdm $p |- ( ph -> S e. dom G ) $=
    ( cdm wcel cfv wceq glbprlem simpld ) ACDQRCDSGTABCDEFGHIJKLMNOPUAUB $.
  $}

  ${
    glbpr.h1 $e |- ( ph -> K e. Poset ) $.
    glbpr.h2 $e |- B = ( Base ` K ) $.
    glbpr.h3 $e |- ( ph -> X e. B ) $.
    glbpr.h4 $e |- ( ph -> Y e. B ) $.
    glbpr.h5 $e |- .<_ = ( le ` K ) $.
    glbpr.h6 $e |- ( ph -> X .<_ Y ) $.
    glbpr.h7 $e |- ( ph -> S = { X , Y } ) $.
    glbpr.h8 $e |- G = ( glb ` K ) $.
    $( The GLB of the set of two comparable elements in a poset is the less
       one of the two.  (Contributed by Zhi Wang, 26-Sep-2024.) $)
    glbpr $p |- ( ph -> ( G ` S ) = X ) $=
    ( cdm wcel cfv wceq glbprlem simprd ) ACDQRCDSGTABCDEFGHIJKLMNOPUAUB $.
  $}

  ${
    posrasymb.h1 $e |- B = ( Base ` K ) $.
    posrasymb.h2 $e |- .<_ = ( ( le ` K ) i^i ( B X. B ) ) $.
    $( A poset ordering is asymmetric.  (Contributed by Thierry Arnoux,
       13-Sep-2018.) $)
    posrasymb $p |- ( ( K e. Poset /\ X e. B /\ Y e. B ) -> ( ( X .<_ Y /\ Y
      .<_
  X ) <-> X = Y ) ) $=
    ( cpo wcel w3a wbr wa breqi wb brxp sylanbrc brin rbaib syl bitrid cple
    cfv wceq cxp cin simp2 simp3 anbi12d eqid posasymb bitrd ) BHIZDAIZEAIZ
    JZDECKZEDCKZLDEBUAUBZKZEDURKZLDEUCUOUPUSUQUTUPDEURAAUDZUEZKZUOUSDECVBGM
    UODEVAKZVCUSNUOUMUNVDULUMUNUFZULUMUNUGZDEAAOPVCUSVDDEURVAQRSTUQEDVBKZUO
    UTEDCVBGMUOEDVAKZVGUTNUOUNUMVHVFVEEDAAOPVGUTVHEDURVAQRSTUHABURDEFURUIUJ
    UK $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Examples and size of order structures
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    resiposbas.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( le ` ndx ) , ( _I
  |` B ) >. } $.
    $( Construct a poset ( ~ resipos ) for any base set.  (Contributed by
       Zhi Wang, 20-Oct-2025.) $)
    resiposbas $p |- ( B e. V -> B = ( Base ` K ) ) $=
    ( cid cres cnx cple cfv basendxltplendx plendxnn 2strbas ) AEAFBGHICDJK
    L $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.
    $d V x $.  $d V y $.  $d V z $.  $d x y $.  $d x z $.  $d y z $.
    resipos.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( le ` ndx ) , ( _I |`
      B
  ) >. } $.
    $( A set equipped with an order where no distinct elements are
       comparable is a poset.  (Contributed by Zhi Wang, 20-Oct-2025.) $)
    resipos $p |- ( B e. V -> K e. Poset ) $=
    ( vx.wal vy.tru vz wcel cvv cnx cfv cop cv wbr weq wb resieq wa syl2anc
    cple cid cres cbs cpr prex eqeltri a1i resiposbas wceq resiexg plendxnn
    basendxltplendx pleid 2strop syl anidms mpbiri adantl wi biimpd adantrd
    equid 3adant1 w3a eqtr simpr1 simpr2 simpr3 anbi12d 3imtr4d isposd ) AC
    HZEAFGBUAAUBZIBIHVLBJUCKALZJTKZVMLZUDIDVNVPUEUFUGABCDUHVLVMIHVMBTKUIACU
    JAVMTBVOIDULUKUMUNUOEMZAHZVQVQVMNZVLVRVSEEOZEVBVRVSVTPAVQVQQUPUQURVRFMZ
    AHZVQWAVMNZWAVQVMNZREFOZUSVLVRWBRZWCWEWDWFWCWEAVQWAQZUTVAVCVLVRWBGMZAHZ
    VDRZWEFGOZRZEGOZWCWAWHVMNZRVQWHVMNZWLWMUSWJVQWAWHVEUGWJWCWEWNWKWJVRWBWC
    WEPVLVRWBWIVFZVLVRWBWIVGZWGSWJWBWIWNWKPWQVLVRWBWIVHZAWAWHQSVIWJVRWIWOWM
    PWPWRAVQWHQSVJVK $.
  $}

  ${
    $d B k $.
    $( There exists a poset for any base set.  (Contributed by Zhi Wang,
       20-Oct-2025.) $)
    exbaspos $p |- ( B e. V -> E. k e. Poset B = ( Base ` k ) ) $=
    ( wcel cv cbs cfv wceq cnx cop cple cid cres cpr cpo fveq2 eqid resipos
    eqeq2d resiposbas rspcedvdw ) ACDABEZFGZHAIFGAJIKGLAMJNZFGZHBUDOUBUDHUC
    UEAUBUDFPSAUDCUDQZRAUDCUFTUA $.
  $}

  ${
    $d B k $.
    $( There exists a preordered set for any base set.  (Contributed by Zhi
       Wang, 20-Oct-2025.) $)
    exbasprs $p |- ( B e. V -> E. k e. Proset B = ( Base ` k ) ) $=
    ( wcel cbs cfv wceq cnx cop cple cid cres cpr cproset fveq2 eqeq2d eqid
    cv cpo resipos posprs syl resiposbas rspcedvdw ) ACDZABRZEFZGAHEFAIHJFK
    ALIMZEFZGBUHNUFUHGUGUIAUFUHEOPUEUHSDUHNDAUHCUHQZTUHUAUBAUHCUJUCUD $.
  $}

  ${
    $d b k $.
    $( The base function restricted to the class of posets maps the class
       of posets onto the universal class.  (Contributed by Zhi Wang,
       20-Oct-2025.) $)
    basresposfo $p |- ( Base |` Poset ) : Poset -onto-> _V $=
    ( vb vk cpo cvv cbs cres wfo wf cv cfv wceq wrex wral wfn wss basfn ssv
    fnssres mp2an wcel dffn2 mpbi exbaspos fvres eqeq2d rexbiia sylibr rgen
    dffo3 mpbir2an ) CDECFZGCDUKHZAIZBIZUKJZKZBCLZADMUKCNZULEDNCDOURPCQDCER
    SCUKUAUBUQADUMDTUMUNEJZKZBCLUQUMBDUCUPUTBCUNCTUOUSUMUNCEUDUEUFUGUHBCDAU
    KUIUJ $.
  $}

  ${
    $d b k $.
    $( The base function restricted to the class of preordered sets maps
       the class of preordered sets onto the universal class.  (Contributed
       by Zhi Wang, 20-Oct-2025.) $)
    basresprsfo $p |- ( Base |` Proset ) : Proset -onto-> _V $=
    ( vk vb cproset cbs cnx cfv cv cop cple cid cres cpr cvv basfn wcel cpo
    fvexd eqid resipos posprs syl resiposbas slotresfo ) CADEDFBGZHEIFJUDKH
    LZMBNAGZCOUFDQUDMOUEPOUECOUDUEMUERZSUETUAUDUEMUGUBUC $.
  $}

  ${
    $( The class of posets is a proper class.  (Contributed by Zhi Wang,
       20-Oct-2025.) $)
    posnex $p |- Poset e/ _V $=
    ( cpo cvv cbs cres vprc nelir basresposfo fonex ) ABCADBBEFGH $.
  $}

  ${
    $( The class of preordered sets is a proper class.  (Contributed by Zhi
       Wang, 20-Oct-2025.) $)
    prsnex $p |- Proset e/ _V $=
    ( cproset cvv cbs cres vprc nelir basresprsfo fonex ) ABCADBBEFGH $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Monotone maps and Galois connections
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
$( Define a connective symbol for use as a class variable. $)
    $( Extend class notation with monotone functions. $)
    cmnt $a class Monot $.
  $}

  ${
    $( Extend class notation with the monotone Galois connection. $)
    cmgc $a class MGalConn $.
  $}

  ${
    $d a f $.  $d a v $.  $d a w $.  $d a x $.  $d a y $.  $d f v $.
    $d f w $.  $d f x $.  $d f y $.  $d v w $.  $d v x $.  $d v y $.
    $d w x $.  $d w y $.  $d x y $.
    $( Define a monotone function between two ordered sets.  (Contributed
       by Thierry Arnoux, 20-Apr-2024.) $)
    df-mnt $a |- Monot = ( v e. _V , w e. _V |-> [_ ( Base ` v ) / a ]_ { f e.
      (
  ( Base ` w ) ^m a ) | A. x e. a A. y e. a ( x ( le ` v ) y -> ( f ` x ) ( le
  ` w ) ( f ` y ) ) } ) $.
  $}

  ${
    $d a b $.  $d a f $.  $d a g $.  $d a v $.  $d a w $.  $d a x $.
    $d a y $.  $d b f $.  $d b g $.  $d b v $.  $d b w $.  $d b x $.
    $d b y $.  $d f g $.  $d f v $.  $d f w $.  $d f x $.  $d f y $.
    $d g v $.  $d g w $.  $d g x $.  $d g y $.  $d v w $.  $d v x $.
    $d v y $.  $d w x $.  $d w y $.  $d x y $.
    $( Define monotone Galois connections.  See ~ mgcval for an expanded
       version.  (Contributed by Thierry Arnoux, 20-Apr-2024.) $)
    df-mgc $a |- MGalConn = ( v e. _V , w e. _V |-> [_ ( Base ` v ) / a ]_ [_ (
  Base ` w ) / b ]_ { <. f , g >. | ( ( f e. ( b ^m a ) /\ g e. ( a ^m b ) ) /\
  A. x e. a A. y e. b ( ( f ` x ) ( le ` w ) y <-> x ( le ` v ) ( g ` y ) ) ) }
  ) $.
  $}

  ${
    $d .<_ a $.  $d .<_ v $.  $d .<_ w $.  $d .c_ a $.  $d .c_ v $.
    $d .c_ w $.  $d A a $.  $d A f $.  $d A v $.  $d A w $.  $d A x $.
    $d A y $.  $d B a $.  $d B f $.  $d B v $.  $d B w $.  $d V a $.
    $d V f $.  $d V v $.  $d V w $.  $d V x $.  $d V y $.  $d W a $.
    $d W f $.  $d W v $.  $d W w $.  $d W x $.  $d W y $.  $d X v $.
    $d X w $.  $d Y v $.  $d Y w $.  $d a f $.  $d a v $.  $d a w $.
    $d a x $.  $d a y $.  $d f v $.  $d f w $.  $d f x $.  $d f y $.
    $d v w $.  $d v x $.  $d v y $.  $d w x $.  $d w y $.  $d x y $.
    mntoval.h1 $e |- A = ( Base ` V ) $.
    mntoval.h2 $e |- B = ( Base ` W ) $.
    mntoval.h3 $e |- .<_ = ( le ` V ) $.
    mntoval.h4 $e |- .c_ = ( le ` W ) $.
    $( Operation value of the monotone function.  (Contributed by Thierry
       Arnoux, 23-Apr-2024.) $)
    mntoval $p |- ( ( V e. X /\ W e. Y ) -> ( V Monot W ) = { f e. ( B ^m A ) |
  A. x e. A A. y e. A ( x .<_ y -> ( f ` x ) .c_ ( f ` y ) ) } ) $=
    ( cvv cv cbs cfv cple vv vw va wcel wa wbr wral cmap crab csb cmnt cmpo
    wi co df-mnt a1i fvexd fveq2 eqtr4di adantr simplr fveq2d simpr oveq12d
    wceq simpll breqd imbi12d raleqbidv rabeqbidv csbied2 adantl elex ovexd
    eqid rabexd ovmpod ) GIUDZHJUDZUEZUAGHUBPPUCUAQZRSZAQZDQZWATSZUFZWCEQZS
    ZWDWGSZUBQZTSZUFZUMZDUCQZUGZAWNUGZEWJRSZWNUHUNZUIZUJZWCWDFUFZWHWIKUFZUM
    ZDBUGZABUGZECBUHUNZUIZUKPUKUAPPUBWTULVEVTADUBUAEUCUOUPWAGVEZWJHVEZUEZWT
    XGVEVTXJUCWBBWSXGPXJWARUQXHWBBVEXIXHWBGRSBWAGRURLUSUTXJWNBVEZUEZWPXEEWR
    XFXLWQCWNBUHXLWQHRSCXLWJHRXHXIXKVAZVBMUSXJXKVCZVDXLWOXDAWNBXNXLWMXCDWNB
    XNXLWFXAWLXBXLWEFWCWDXLWEGTSFXLWAGTXHXIXKVFVBNUSVGXLWKKWHWIXLWKHTSKXLWJ
    HTXMVBOUSVGVHVIVIVJVKVLVRGPUDVSGIVMUTVSHPUDVRHJVMVLVTXEEXFXGPXGVOVTCBUH
    VNVPVQ $.
  $}

  ${
    $d .<_ f $.  $d .c_ f $.  $d A f $.  $d A x $.  $d A y $.  $d B f $.
    $d F f $.  $d F x $.  $d F y $.  $d V f $.  $d V x $.  $d V y $.
    $d W f $.  $d W x $.  $d W y $.  $d f x $.  $d f y $.  $d x y $.
    ismnt.h1 $e |- A = ( Base ` V ) $.
    ismnt.h2 $e |- B = ( Base ` W ) $.
    ismnt.h3 $e |- .<_ = ( le ` V ) $.
    ismnt.h4 $e |- .c_ = ( le ` W ) $.
    $( Express the statement " ` F ` is monotone".  (Contributed by Thierry
       Arnoux, 23-Apr-2024.) $)
    ismnt $p |- ( ( V e. X /\ W e. Y ) -> ( F e. ( V Monot W ) <-> ( F : A -->
      B
  /\ A. x e. A A. y e. A ( x .<_ y -> ( F ` x ) .c_ ( F ` y ) ) ) ) ) $=
    ( cbvex4vw.vf wcel wa cfv wral cmnt co cmap cv wbr wi wf mntoval eleq2d
    crab wceq fveq1 breq12d imbi2d 2ralbidv elrab bitrdi fvexi elmap anbi1i
    cbs ) GIQHJQRZEGHUAUBZQZECBUCUBZQZAUDZDUDZFUEZVGESZVHESZKUEZUFZDBTABTZR
    ZBCEUGZVNRVBVDEVIVGPUDZSZVHVQSZKUEZUFZDBTABTZPVEUJZQVOVBVCWCEABCDPFGHIJ
    KLMNOUHUIWBVNPEVEVQEUKZWAVMABBDWDVTVLVIWDVRVJVSVKKVGVQEULVHVQEULUMUNUOU
    PUQVFVPVNCBECHVAMURBGVALURUSUTUQ $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .c_ x $.  $d .c_ y $.  $d A x $.
    $d A y $.  $d F x $.  $d F y $.  $d V x $.  $d V y $.  $d W x $.
    $d W y $.  $d X x $.  $d X y $.  $d Y y $.  $d ph x $.  $d x y $.
    ismntd.h1 $e |- A = ( Base ` V ) $.
    ismntd.h2 $e |- B = ( Base ` W ) $.
    ismntd.h3 $e |- .<_ = ( le ` V ) $.
    ismntd.h4 $e |- .c_ = ( le ` W ) $.
    ismntd.h5 $e |- ( ph -> V e. C ) $.
    ismntd.h6 $e |- ( ph -> W e. D ) $.
    ismntd.h7 $e |- ( ph -> F e. ( V Monot W ) ) $.
    ismntd.h8 $e |- ( ph -> X e. A ) $.
    ismntd.h9 $e |- ( ph -> Y e. A ) $.
    ismntd.h10 $e |- ( ph -> X .<_ Y ) $.
    $( Property of being a monotone increasing function, deduction version.
       (Contributed by Thierry Arnoux, 24-Apr-2024.) $)
    ismntd $p |- ( ph -> ( F ` X ) .c_ ( F ` Y ) ) $=
    ( vx.wal vy.tru cv wbr cfv wi wral wcel cmnt co w3a wf wa ismnt biimp3a
    simprd syl3anc wceq breq1 fveq2 breq1d imbi12d breq2 eqidd rspc2vd mp2d
    breq2d ) AUCUEZUDUEZGUFZVJFUGZVKFUGZLUFZUHZUDBUIUCBUIZJKGUFZJFUGZKFUGZL
    UFZAHDUJZIEUJZFHIUKULUJZVQQRSWBWCWDUMBCFUNZVQWBWCWDWEVQUOUCBCUDFGHIDELM
    NOPUPUQURUSUBAVRWAUHJVKGUFZVSVNLUFZUHVPUCJKUDBBBVJJUTZVLWFVOWGVJJVKGVAW
    HVMVSVNLVJJFVBVCVDVKKUTZWFVRWGWAVKKJGVEWIVNVTVSLVKKFVBVIVDTAWHUOBVFUAVG
    VH $.
  $}

  ${
    $d A x $.  $d A y $.  $d F x $.  $d F y $.  $d V x $.  $d V y $.
    $d W x $.  $d W y $.  $d x y $.
    mntf.h1 $e |- A = ( Base ` V ) $.
    mntf.h2 $e |- B = ( Base ` W ) $.
    $( A monotone function is a function.  (Contributed by Thierry Arnoux,
       24-Apr-2024.) $)
    mntf $p |- ( ( V e. X /\ W e. Y /\ F e. ( V Monot W ) ) -> F : A --> B ) $=
    ( vx.wal vy.tru wcel cmnt co cv cple cfv wbr wral eqid wf wi wa biimp3a
    w3a ismnt simpld ) DFLZEGLZCDEMNLZUEABCUAZJOZKOZDPQZRULCQUMCQEPQZRUBKAS
    JASZUHUIUJUKUPUCJABKCUNDEFGUOHIUNTUOTUFUDUG $.
  $}

  ${
    $d .<_ a $.  $d .<_ b $.  $d .<_ v $.  $d .<_ w $.  $d .c_ a $.
    $d .c_ b $.  $d .c_ v $.  $d .c_ w $.  $d A a $.  $d A b $.  $d A f $.
    $d A g $.  $d A v $.  $d A w $.  $d A x $.  $d A y $.  $d B a $.
    $d B b $.  $d B f $.  $d B g $.  $d B v $.  $d B w $.  $d B x $.
    $d B y $.  $d V a $.  $d V b $.  $d V f $.  $d V g $.  $d V v $.
    $d V w $.  $d V x $.  $d V y $.  $d W a $.  $d W b $.  $d W f $.
    $d W g $.  $d W v $.  $d W w $.  $d W x $.  $d W y $.  $d X a $.
    $d X b $.  $d X f $.  $d X g $.  $d X v $.  $d X w $.  $d X x $.
    $d X y $.  $d Y a $.  $d Y b $.  $d Y f $.  $d Y g $.  $d Y v $.
    $d Y w $.  $d Y x $.  $d Y y $.  $d a b $.  $d a f $.  $d a g $.
    $d a v $.  $d a w $.  $d a x $.  $d a y $.  $d b f $.  $d b g $.
    $d b v $.  $d b w $.  $d b x $.  $d b y $.  $d f g $.  $d f v $.
    $d f w $.  $d f x $.  $d f y $.  $d g v $.  $d g w $.  $d g x $.
    $d g y $.  $d v w $.  $d v x $.  $d v y $.  $d w x $.  $d w y $.
    $d x y $.
    mgcoval.h1 $e |- A = ( Base ` V ) $.
    mgcoval.h2 $e |- B = ( Base ` W ) $.
    mgcoval.h3 $e |- .<_ = ( le ` V ) $.
    mgcoval.h4 $e |- .c_ = ( le ` W ) $.
    $( Operation value of the monotone Galois connection.  (Contributed by
       Thierry Arnoux, 23-Apr-2024.) $)
    mgcoval $p |- ( ( V e. X /\ W e. Y ) -> ( V MGalConn W ) = { <. f , g >. |
      (
  ( f e. ( B ^m A ) /\ g e. ( A ^m B ) ) /\ A. x e. A A. y e. B ( ( f ` x ) .c_
  y <-> x .<_ ( g ` y ) ) ) } ) $=
    ( wa cvv cv cfv vv vw va vb wcel cbs cmap co cple wbr wb wral copab csb
    cmgc cmpo wceq df-mgc fvexd simprl fveq2d eqtr4di simplrr simpr oveq12d
    simplr eleq2d anbi12d breqd ad2antrr bibi12d raleqbidv opabbidv csbied2
    a1i adantr simpl elexd ovexd simprll simprlr opabex2 ovmpod ) HJUEZIKUE
    ZQZUAHIUBRRUCUASZUFTZUDUBSZUFTZESZUDSZUCSZUGUHZUEZFSZWMWLUGUHZUEZQZASZW
    KTZDSZWIUITZUJZWTXBWPTZWGUITZUJZUKZDWLULZAWMULZQZEFUMZUNZUNZWKCBUGUHZUE
    ZWPBCUGUHZUEZQZXAXBLUJZWTXEGUJZUKZDCULZABULZQZEFUMZUORUOUARRUBXNUPUQWFA
    DUBUAEFUCUDURVOWFWGHUQZWIIUQZQQZUCWHBXMYFRYIWGUFUSYIWHHUFTBYIWGHUFWFYGY
    HUTZVAMVBYIWMBUQZQZUDWJCXLYFRYLWIUFUSYLWJIUFTCYLWIIUFWFYGYHYKVCZVANVBYL
    WLCUQZQZXKYEEFYOWSXSXJYDYOWOXPWRXRYOWNXOWKYOWLCWMBUGYLYNVDZYIYKYNVFZVEV
    GYOWQXQWPYOWMBWLCUGYQYPVEVGVHYOXIYCAWMBYQYOXHYBDWLCYPYOXDXTXGYAYOXCLXAX
    BYOXCIUITLYOWIIUIYLYHYNYMVPVAPVBVIYOXFGWTXEYOXFHUITGYOWGHUIYIYGYKYNYJVJ
    VAOVBVIVKVLVLVHVMVNVNWFHJWDWEVQVRWFIKWDWEVDVRWFYEEXOXQFRRWFCBUGVSWFBCUG
    VSWFXPXRYDVTWFXPXRYDWAWBWC $.
  $}

  ${
    $d .<_ f $.  $d .<_ g $.  $d .c_ f $.  $d .c_ g $.  $d A f $.
    $d A g $.  $d A x $.  $d A y $.  $d B f $.  $d B g $.  $d B x $.
    $d B y $.  $d F f $.  $d F g $.  $d F x $.  $d F y $.  $d G f $.
    $d G g $.  $d G x $.  $d G y $.  $d V f $.  $d V g $.  $d V x $.
    $d V y $.  $d W f $.  $d W g $.  $d W x $.  $d W y $.  $d f g $.
    $d f ph $.  $d f x $.  $d f y $.  $d g ph $.  $d g x $.  $d g y $.
    $d x y $.
    mgcval.h1 $e |- A = ( Base ` V ) $.
    mgcval.h2 $e |- B = ( Base ` W ) $.
    mgcval.h3 $e |- .<_ = ( le ` V ) $.
    mgcval.h4 $e |- .c_ = ( le ` W ) $.
    mgcval.h5 $e |- H = ( V MGalConn W ) $.
    mgcval.h6 $e |- ( ph -> V e. Proset ) $.
    mgcval.h7 $e |- ( ph -> W e. Proset ) $.
    $( Monotone Galois connection between two functions ` F ` and ` G ` .
       If this relation is satisfied, ` F ` is called the lower adjoint of
       ` G ` , and ` G ` is called the upper adjoint of ` F ` .

       Technically, this is implemented as an operation taking a pair of
       structures ` V ` and ` W ` , expected to be posets, which gives a
       relation between pairs of functions ` F ` and ` G ` .

       If such a relation exists, it can be proven to be unique.

       Galois connections generalize the fundamental theorem of Galois
       theory about the correspondence between subgroups and subfields.
       (Contributed by Thierry Arnoux, 23-Apr-2024.) $)
    mgcval $p |- ( ph -> ( F H G <-> ( ( F : A --> B /\ G : B --> A ) /\ A. x
      e.
  A A. y e. B ( ( F ` x ) .c_ y <-> x .<_ ( G ` y ) ) ) ) ) $=
    ( wa cbvex4vw.vf cbvex4vw.vg wbr cv cmap co wcel cfv wb wral copab cmgc
    wf cproset wceq mgcoval syl2anc eqtrid breqd fveq1 adantr breq1d adantl
    breq2d bibi12d 2ralbidv eqid brab2a fvexi anbi12i anbi1i bitr2i bitr4di
    cbs elmap ) AFGHUCFGUAUDZDCUEUFZUGUBUDZCDUEUFZUGTBUDZVPUHZEUDZLUCZVTWBV
    RUHZIUCZUIZEDUJBCUJZTUAUBUKZUCZCDFUMZDCGUMZTZVTFUHZWBLUCZVTWBGUHZIUCZUI
    ZEDUJBCUJZTZAHWHFGAHJKULUFZWHQAJUNUGKUNUGWTWHUORSBCDEUAUBIJKUNUNLMNOPUP
    UQURUSWIFVQUGZGVSUGZTZWRTWSWGWRUAFGUBVQVSWHVPFUOZVRGUOZTZWFWQBCDEXFWCWN
    WEWPXFWAWMWBLXDWAWMUOXEVTVPFUTVAVBXFWDWOVTIXEWDWOUOXDWBVRGUTVCVDVEVFWHV
    GVHXCWLWRXAWJXBWKDCFDKVNNVIZCJVNMVIZVOCDGXHXGVOVJVKVLVM $.
  $}

  ${
    $d A x $.  $d A y $.  $d B x $.  $d B y $.  $d F x $.  $d F y $.
    $d G x $.  $d G y $.  $d V x $.  $d V y $.  $d W x $.  $d W y $.
    $d x y $.
    mgcf1.h1 $e |- A = ( Base ` V ) $.
    mgcf1.h2 $e |- B = ( Base ` W ) $.
    mgcf1.h3 $e |- .<_ = ( le ` V ) $.
    mgcf1.h4 $e |- .c_ = ( le ` W ) $.
    mgcf1.h5 $e |- H = ( V MGalConn W ) $.
    mgcf1.h6 $e |- ( ph -> V e. Proset ) $.
    mgcf1.h7 $e |- ( ph -> W e. Proset ) $.
    mgcf1.h8 $e |- ( ph -> F H G ) $.
    $( The lower adjoint ` F ` of a Galois connection is a function.
       (Contributed by Thierry Arnoux, 24-Apr-2024.) $)
    mgcf1 $p |- ( ph -> F : A --> B ) $=
    ( vx.wal vy.tru wf cv cfv wbr wb wral wa mgcval mpbid simplld ) ABCDUAZ
    CBEUAZSUBZDUCTUBZJUDUMUNEUCGUDUETCUFSBUFZADEFUDUKULUGUOUGRASBCTDEFGHIJK
    LMNOPQUHUIUJ $.
  $}

  ${
    $d A x $.  $d A y $.  $d B x $.  $d B y $.  $d F x $.  $d F y $.
    $d G x $.  $d G y $.  $d V x $.  $d V y $.  $d W x $.  $d W y $.
    $d x y $.
    mgcf2.h1 $e |- A = ( Base ` V ) $.
    mgcf2.h2 $e |- B = ( Base ` W ) $.
    mgcf2.h3 $e |- .<_ = ( le ` V ) $.
    mgcf2.h4 $e |- .c_ = ( le ` W ) $.
    mgcf2.h5 $e |- H = ( V MGalConn W ) $.
    mgcf2.h6 $e |- ( ph -> V e. Proset ) $.
    mgcf2.h7 $e |- ( ph -> W e. Proset ) $.
    mgcf2.h8 $e |- ( ph -> F H G ) $.
    $( The upper adjoint ` G ` of a Galois connection is a function.
       (Contributed by Thierry Arnoux, 24-Apr-2024.) $)
    mgcf2 $p |- ( ph -> G : B --> A ) $=
    ( vx.wal vy.tru wf cv cfv wbr wb wral wa mgcval mpbid simplrd ) ABCDUAZ
    CBEUAZSUBZDUCTUBZJUDUMUNEUCGUDUETCUFSBUFZADEFUDUKULUGUOUGRASBCTDEFGHIJK
    LMNOPQUHUIUJ $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .c_ x $.  $d .c_ y $.  $d A x $.
    $d A y $.  $d B x $.  $d B y $.  $d F x $.  $d F y $.  $d G x $.
    $d G y $.  $d V x $.  $d V y $.  $d W x $.  $d W y $.  $d X x $.
    $d X y $.  $d ph x $.  $d ph y $.  $d x y $.
    mgccole1.h1 $e |- A = ( Base ` V ) $.
    mgccole1.h2 $e |- B = ( Base ` W ) $.
    mgccole1.h3 $e |- .<_ = ( le ` V ) $.
    mgccole1.h4 $e |- .c_ = ( le ` W ) $.
    mgccole1.h5 $e |- H = ( V MGalConn W ) $.
    mgccole1.h6 $e |- ( ph -> V e. Proset ) $.
    mgccole1.h7 $e |- ( ph -> W e. Proset ) $.
    mgccole1.h8 $e |- ( ph -> F H G ) $.
    mgccole1.h9 $e |- ( ph -> X e. A ) $.
    $( An inequality for the kernel operator ` G o. F ` .  (Contributed by
       Thierry Arnoux, 26-Apr-2024.) $)
    mgccole1 $p |- ( ph -> X .<_ ( G ` ( F ` X ) ) ) $=
    ( vx.wal vy.tru cfv wbr cproset wcel wf cv wb wral mgcval mpbid simplld
    ffvelcdmd prsref syl2anc wceq fveq2 breq1d breq1 bibi12d ralbidv simprd
    wa rspcdva simpr breq2d fveq2d rspcdv mpd ) AJDUCZVKKUDZJVKEUCZGUDZAIUE
    UFVKCUFVLRABCJDABCDUGZCBEUGZUAUHZDUCZUBUHZKUDZVQVSEUCZGUDZUIZUBCUJZUABU
    JZADEFUDVOVPVDZWEVDSAUABCUBDEFGHIKLMNOPQRUKULZUMTUNZCIKVKMOUOUPAVKVSKUD
    ZJWAGUDZUIZUBCUJZVLVNUIZAWDWLUABJVQJUQZWCWKUBCWNVTWIWBWJWNVRVKVSKVQJDUR
    USVQJWAGUTVAVBAWFWEWGVCTVEAWKWMUBVKCWHAVSVKUQZVDZWIVLWJVNWPVSVKVKKAWOVF
    ZVGWPWAVMJGWPVSVKEWQVHVGVAVIVJUL $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .c_ x $.  $d .c_ y $.  $d A x $.
    $d A y $.  $d B x $.  $d B y $.  $d F x $.  $d F y $.  $d G x $.
    $d G y $.  $d V x $.  $d V y $.  $d W x $.  $d W y $.  $d Y x $.
    $d Y y $.  $d ph x $.  $d ph y $.  $d x y $.
    mgccole2.h1 $e |- A = ( Base ` V ) $.
    mgccole2.h2 $e |- B = ( Base ` W ) $.
    mgccole2.h3 $e |- .<_ = ( le ` V ) $.
    mgccole2.h4 $e |- .c_ = ( le ` W ) $.
    mgccole2.h5 $e |- H = ( V MGalConn W ) $.
    mgccole2.h6 $e |- ( ph -> V e. Proset ) $.
    mgccole2.h7 $e |- ( ph -> W e. Proset ) $.
    mgccole2.h8 $e |- ( ph -> F H G ) $.
    mgccole2.h9 $e |- ( ph -> Y e. B ) $.
    $( Inequality for the closure operator ` ( F o. G ) ` of the Galois
       connection ` H ` .  (Contributed by Thierry Arnoux, 26-Apr-2024.) $)
    mgccole2 $p |- ( ph -> ( F ` ( G ` Y ) ) .c_ Y ) $=
    ( vx.wal vy.tru cfv wbr cproset wcel wf cv wb wral mgcval mpbid simplrd
    ffvelcdmd prsref syl2anc simprd wceq fveq2 breq1d breq1 bibi12d ralbidv
    wa adantl rspcdv mpd simpr breq2d mpbird ) AJEUCZDUCZJKUDZVKVKGUDZAHUEU
    FVKBUFVNQACBJEABCDUGZCBEUGZUAUHZDUCZUBUHZKUDZVQVSEUCZGUDZUIZUBCUJZUABUJ
    ZADEFUDVOVPVDZWEVDSAUABCUBDEFGHIKLMNOPQRUKULZUMTUNZBHGVKLNUOUPAVLVSKUDZ
    VKWAGUDZUIZUBCUJZVMVNUIZAWEWLAWFWEWGUQAWDWLUAVKBWHAVQVKURZVDWCWKUBCWNWC
    WKUIAWNVTWIWBWJWNVRVLVSKVQVKDUSUTVQVKWAGVAVBVEVCVFVGAWKWMUBJCTAVSJURZVD
    ZWIVMWJVNWPVSJVLKAWOVHVIWPWAVKVKGWOWAVKURAVSJEUSVEVIVBVFVGVJ $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .c_ x $.  $d .c_ y $.  $d A x $.
    $d A y $.  $d B x $.  $d B y $.  $d F x $.  $d F y $.  $d G x $.
    $d G y $.  $d V x $.  $d V y $.  $d W x $.  $d W y $.  $d X x $.
    $d X y $.  $d Y x $.  $d Y y $.  $d ph x $.  $d ph y $.  $d x y $.
    mgcmnt1.h1 $e |- A = ( Base ` V ) $.
    mgcmnt1.h2 $e |- B = ( Base ` W ) $.
    mgcmnt1.h3 $e |- .<_ = ( le ` V ) $.
    mgcmnt1.h4 $e |- .c_ = ( le ` W ) $.
    mgcmnt1.h5 $e |- H = ( V MGalConn W ) $.
    mgcmnt1.h6 $e |- ( ph -> V e. Proset ) $.
    mgcmnt1.h7 $e |- ( ph -> W e. Proset ) $.
    mgcmnt1.h8 $e |- ( ph -> F H G ) $.
    mgcmnt1.h9 $e |- ( ph -> X e. A ) $.
    mgcmnt1.h10 $e |- ( ph -> Y e. A ) $.
    mgcmnt1.h11 $e |- ( ph -> X .<_ Y ) $.
    $( The lower adjoint ` F ` of a Galois connection is monotonically
       increasing.  (Contributed by Thierry Arnoux, 26-Apr-2024.) $)
    mgcmnt1 $p |- ( ph -> ( F ` X ) .c_ ( F ` Y ) ) $=
    ( vx.wal vy.tru cfv wbr cproset wcel wf cv wb wral mgcval mpbid simplrd
    wa simplld ffvelcdmd mgccole1 prstr syl132anc simprd fveq2 breq1d breq1
    wceq bibi12d adantl ralbidv rspcdv mpd simpr breq2d fveq2d mpbird ) AJD
    UFZKDUFZLUGZJVREUFZGUGZAHUHUIJBUIKBUIVTBUIJKGUGKVTGUGWARUAUBACBVREABCDU
    JZCBEUJZUDUKZDUFZUEUKZLUGZWDWFEUFZGUGZULZUECUMZUDBUMZADEFUGWBWCUQZWLUQT
    AUDBCUEDEFGHILMNOPQRSUNUOZUPABCKDAWBWCWLWNURUBUSZUSUCABCDEFGHIKLMNOPQRS
    TUBUTBHGJKVTMOVAVBAVQWFLUGZJWHGUGZULZUECUMZVSWAULZAWLWSAWMWLWNVCAWKWSUD
    JBUAAWDJVGZUQWJWRUECXAWJWRULAXAWGWPWIWQXAWEVQWFLWDJDVDVEWDJWHGVFVHVIVJV
    KVLAWRWTUEVRCWOAWFVRVGZUQZWPVSWQWAXCWFVRVQLAXBVMZVNXCWHVTJGXCWFVREXDVOV
    NVHVKVLVP $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .c_ x $.  $d .c_ y $.  $d A x $.
    $d A y $.  $d B x $.  $d B y $.  $d F x $.  $d F y $.  $d G x $.
    $d G y $.  $d V x $.  $d V y $.  $d W x $.  $d W y $.  $d X x $.
    $d X y $.  $d Y x $.  $d Y y $.  $d ph x $.  $d ph y $.  $d x y $.
    mgcmnt2.h1 $e |- A = ( Base ` V ) $.
    mgcmnt2.h2 $e |- B = ( Base ` W ) $.
    mgcmnt2.h3 $e |- .<_ = ( le ` V ) $.
    mgcmnt2.h4 $e |- .c_ = ( le ` W ) $.
    mgcmnt2.h5 $e |- H = ( V MGalConn W ) $.
    mgcmnt2.h6 $e |- ( ph -> V e. Proset ) $.
    mgcmnt2.h7 $e |- ( ph -> W e. Proset ) $.
    mgcmnt2.h8 $e |- ( ph -> F H G ) $.
    mgcmnt2.h9 $e |- ( ph -> X e. B ) $.
    mgcmnt2.h10 $e |- ( ph -> Y e. B ) $.
    mgcmnt2.h11 $e |- ( ph -> X .c_ Y ) $.
    $( The upper adjoint ` G ` of a Galois connection is monotonically
       increasing.  (Contributed by Thierry Arnoux, 26-Apr-2024.) $)
    mgcmnt2 $p |- ( ph -> ( G ` X ) .<_ ( G ` Y ) ) $=
    ( vx.wal vy.tru cfv wbr cproset wcel wf cv wb wral mgcval mpbid simplld
    wa simplrd ffvelcdmd mgccole2 prstr syl132anc wceq breq2 breq2d bibi12d
    fveq2 breq1d breq1 ralbidv simprd rspcdva ) AJEUFZDUFZKLUGZVMKEUFZGUGZA
    IUHUIVNCUIJCUIKCUIVNJLUGJKLUGVOSABCVMDABCDUJZCBEUJZUDUKZDUFZUEUKZLUGZVT
    WBEUFZGUGZULZUECUMZUDBUMZADEFUGVRVSUQZWHUQTAUDBCUEDEFGHILMNOPQRSUNUOZUP
    ACBJEAVRVSWHWJURUAUSZUSUAUBABCDEFGHIJLMNOPQRSTUAUTUCCILVNJKNPVAVBAVNWBL
    UGZVMWDGUGZULZVOVQULUECKWBKVCZWLVOWMVQWBKVNLVDWOWDVPVMGWBKEVGVEVFAWGWNU
    ECUMUDBVMVTVMVCZWFWNUECWPWCWLWEWMWPWAVNWBLVTVMDVGVHVTVMWDGVIVFVJAWIWHWJ
    VKWKVLUBVLUO $.
  $}

  ${
    $d .< x $.  $d .< y $.  $d A x $.  $d A y $.  $d B x $.  $d B y $.
    $d F x $.  $d F y $.  $d G x $.  $d G y $.  $d K x $.  $d K y $.
    $d L x $.  $d L y $.  $d V x $.  $d V y $.  $d W x $.  $d W y $.
    $d X x $.  $d X y $.  $d ph x $.  $d ph y $.  $d x y $.
    mgcmntco.h1 $e |- A = ( Base ` V ) $.
    mgcmntco.h2 $e |- B = ( Base ` W ) $.
    mgcmntco.h3 $e |- .<_ = ( le ` V ) $.
    mgcmntco.h4 $e |- .c_ = ( le ` W ) $.
    mgcmntco.h5 $e |- H = ( V MGalConn W ) $.
    mgcmntco.h6 $e |- ( ph -> V e. Proset ) $.
    mgcmntco.h7 $e |- ( ph -> W e. Proset ) $.
    mgcmntco.h8 $e |- ( ph -> F H G ) $.
    mgcmntco.h9 $e |- C = ( Base ` X ) $.
    mgcmntco.h10 $e |- .< = ( le ` X ) $.
    mgcmntco.h11 $e |- ( ph -> X e. Proset ) $.
    mgcmntco.h12 $e |- ( ph -> K e. ( V Monot X ) ) $.
    mgcmntco.h13 $e |- ( ph -> L e. ( W Monot X ) ) $.
    $( A Galois connection like statement, for two functions with same
       range.  (Contributed by Thierry Arnoux, 26-Apr-2024.) $)
    mgcmntco $p |- ( ph -> ( A. x e. A ( K ` x ) .< ( L ` ( F ` x ) ) <-> A. y
      e.
  B ( K ` ( G ` y ) ) .< ( L ` y ) ) ) $=
    ( cv cfv wbr wral wa wcel cproset ad2antrr wf cmnt co mntf mgcf2 adantr
    syl3anc ffvelcdmda ffvelcdmd mgcf1 wceq wb 2fveq3 breq12d adantl rspcdv
    fveq2 imp an32s simpr mgccole2 ismntd prstr syl132anc ralrimiva impbida
    mgccole1 ) ABUKZKULZWFHULZLULZGUMZBCUNZEUKZIULZKULZWLLULZGUMZEDUNZAWKUO
    ZWPEDWRWLDUPZUOZPUQUPZWNFUPWMHULZLULZFUPWOFUPWNXCGUMZXCWOGUMWPAXAWKWSUH
    URZWTCFWMKACFKUSZWKWSANUQUPZXAKNPUTVAUPZXFUCUHUICFKNPUQUQRUFVBVEZURWRDC
    WLIADCIUSZWKACDHIJMNOQRSTUAUBUCUDUEVCZVDVFZVGWTDFXBLADFLUSZWKWSAOUQUPZX
    ALOPUTVAUPZXMUDUHUJDFLOPUQUQSUFVBVEZURWTCDWMHACDHUSZWKWSACDHIJMNOQRSTUA
    UBUCUDUEVHZURXLVGZVGWRDFWLLAXMWKXPVDVFAWSWKXDAWSUOZWKXDXTWJXDBWMCADCWLI
    XKVFWFWMVIZWJXDVJXTYAWGWNWIXCGWFWMKVOWFWMLHVKVLVMVNVPVQWTDFUQUQLQOPXBWL
    GSUFUAUGAXNWKWSUDURZXEAXOWKWSUJURXSWRWSVRZWTCDHIJMNOWLQRSTUAUBAXGWKWSUC
    URYBAHIJUMZWKWSUEURYCVSVTFPGWNXCWOUFUGWAWBWCAWQUOZWJBCYEWFCUPZUOZXAWGFU
    PWHIULZKULZFUPWIFUPWGYIGUMYIWIGUMZWJAXAWQYFUHURZYGCFWFKAXFWQYFXIURZYEYF
    VRZVGYGCFYHKYLYGDCWHIAXJWQYFXKURYECDWFHAXQWQXRVDVFZVGZVGYGDFWHLAXMWQYFX
    PURYNVGYGCFUQUQKMNPWFYHGRUFTUGAXGWQYFUCURZYKAXHWQYFUIURYMYOYGCDHIJMNOWF
    QRSTUAUBYPAXNWQYFUDURAYDWQYFUEURYMWEVTAYFWQYJAYFUOZWQYJYQWPYJEWHDACDWFH
    XRVFWLWHVIZWPYJVJYQYRWNYIWOWIGWLWHKIVKWLWHLVOVLVMVNVPVQFPGWGYIWIUFUGWAW
    BWCWD $.
  $}

  ${
    $d .<_ u $.  $d .<_ v $.  $d .<_ w $.  $d .<_ x $.  $d .<_ y $.
    $d .c_ u $.  $d .c_ v $.  $d .c_ w $.  $d .c_ x $.  $d .c_ y $.
    $d A u $.  $d A v $.  $d A w $.  $d A x $.  $d A y $.  $d A z $.
    $d B u $.  $d B v $.  $d B w $.  $d B x $.  $d B y $.  $d B z $.
    $d F u $.  $d F v $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.
    $d G u $.  $d G v $.  $d G w $.  $d G x $.  $d G y $.  $d G z $.
    $d V v $.  $d V w $.  $d V x $.  $d V y $.  $d V z $.  $d W v $.
    $d W w $.  $d W x $.  $d W y $.  $d W z $.  $d ph u $.  $d ph w $.
    $d ph x $.  $d ph z $.  $d u v $.  $d u w $.  $d u z $.  $d v w $.
    $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.  $d w z $.
    $d x y $.  $d x z $.  $d y z $.
    dfmgc2lem.h1 $e |- A = ( Base ` V ) $.
    dfmgc2lem.h2 $e |- B = ( Base ` W ) $.
    dfmgc2lem.h3 $e |- .<_ = ( le ` V ) $.
    dfmgc2lem.h4 $e |- .c_ = ( le ` W ) $.
    dfmgc2lem.h5 $e |- H = ( V MGalConn W ) $.
    dfmgc2lem.h6 $e |- ( ph -> V e. Proset ) $.
    dfmgc2lem.h7 $e |- ( ph -> W e. Proset ) $.
    dfmgc2lem.h8 $e |- ( ph -> F : A --> B ) $.
    dfmgc2lem.h9 $e |- ( ph -> G : B --> A ) $.
    dfmgc2lem.h10 $e |- ( ph -> A. x e. A A. y e. A ( x .<_ y -> ( F ` x ) .c_
      (
  F ` y ) ) ) $.
    dfmgc2lem.h11 $e |- ( ph -> A. u e. B A. v e. B ( u .c_ v -> ( G ` u ) .<_
      (
  G ` v ) ) ) $.
    dfmgc2lem.h12 $e |- ( ( ph /\ x e. A ) -> x .<_ ( G ` ( F ` x ) ) ) $.
    dfmgc2lem.h13 $e |- ( ( ph /\ u e. B ) -> ( F ` ( G ` u ) ) .c_ u ) $.
    $( Lemma for dfmgc2, backwards direction.  (Contributed by Thierry
       Arnoux, 26-Apr-2024.) $)
    dfmgc2lem $p |- ( ph -> F H G ) $=
    ( vz vw wbr wf wa cv cfv wb wral jca cproset ad3antrrr simplr ffvelcdmd
    wcel adantr ad2antrr simpr ralrimiva fveq2d breq12d rspcdv mpd wi breq1
    wceq fveq2 breq1d imbi12d breq2 breq2d ffvelcdmda rspc2vd imp syl132anc
    eqidd prstr impbida anasss ralrimivva mgcval mpbir2and ) AHIJUJCDHUKZDC
    IUKZULUHUMZHUNZUIUMZNUJZWLWNIUNZKUJZUOZUIDUPUHCUPAWJWKUBUCUQAWRUHCDUIAW
    LCVBZWNDVBZWRAWSULZWTULZWOWQXBWOULZLURVBZWSWMIUNZCVBWPCVBZWLXEKUJZXEWPK
    UJZWQAXDWSWTWOTUSXBWSWOAWSWTUTZVCZXCDCWMIAWKWSWTWOUCUSXCCDWLHAWJWSWTWOU
    BUSXJVAVAXBXFWOXBDCWNIAWKWSWTUCVDXAWTVEZVAZVCXCBUMZXMHUNZIUNZKUJZBCUPZX
    GAXQWSWTWOAXPBCUFVFUSXCXPXGBWLCXJXCXMWLVMZULZXMWLXOXEKXCXRVEZXSXNWMIXSX
    MWLHXTVGVGVHVIVJXBWOXHXBGUMZFUMZNUJZYAIUNZYBIUNZKUJZVKZFDUPGDUPZWOXHVKZ
    AYHWSWTUEVDXBYIWMYBNUJZXEYEKUJZVKYGGWMWNFDDDYAWMVMZYCYJYFYKYAWMYBNVLYLY
    DXEYEKYAWMIVNVOVPYBWNVMZYJWOYKXHYBWNWMNVQYMYEWPXEKYBWNIVNVRVPXAWMDVBZWT
    ACDWLHUBVSZVCXBYLULDWCXKVTVJWACLKWLXEWPOQWDWBXBWQULZMURVBZYNWPHUNZDVBWT
    WMYRNUJZYRWNNUJZWOAYQWSWTWQUAUSXAYNWTWQYOVDYPCDWPHAWJWSWTWQUBUSXBXFWQXL
    VCVAXAWTWQUTZXBWQYSXBXMEUMZKUJZXNUUBHUNZNUJZVKZECUPBCUPZWQYSVKZAUUGWSWT
    UDVDXBUUHWLUUBKUJZWMUUDNUJZVKUUFBWLWPECCCXRUUCUUIUUEUUJXMWLUUBKVLXRXNWM
    UUDNXMWLHVNVOVPUUBWPVMZUUIWQUUJYSUUBWPWLKVQUUKUUDYRWMNUUBWPHVNVRVPXIXBX
    RULCWCXLVTVJWAYPYDHUNZYANUJZGDUPZYTAUUNWSWTWQAUUMGDUGVFUSYPUUMYTGWNDUUA
    YPYAWNVMZULZUULYRYAWNNUUPYDWPHUUPYAWNIYPUUOVEZVGVGUUQVHVIVJDMNWMYRWNPRW
    DWBWEWFWGAUHCDUIHIJKLMNOPQRSTUAWHWI $.
  $}

  ${
    $d .<_ i $.  $d .<_ j $.  $d .<_ m $.  $d .<_ n $.  $d .<_ u $.
    $d .<_ v $.  $d .<_ x $.  $d .<_ y $.  $d .c_ i $.  $d .c_ j $.
    $d .c_ m $.  $d .c_ n $.  $d .c_ u $.  $d .c_ v $.  $d .c_ x $.
    $d .c_ y $.  $d A i $.  $d A j $.  $d A m $.  $d A n $.  $d A v $.
    $d A x $.  $d A y $.  $d B i $.  $d B j $.  $d B m $.  $d B n $.
    $d B u $.  $d B v $.  $d B x $.  $d B y $.  $d F i $.  $d F j $.
    $d F m $.  $d F n $.  $d F u $.  $d F v $.  $d F x $.  $d F y $.
    $d G i $.  $d G j $.  $d G m $.  $d G n $.  $d G u $.  $d G v $.
    $d G x $.  $d G y $.  $d H u $.  $d H v $.  $d H x $.  $d H y $.
    $d V j $.  $d V m $.  $d V n $.  $d V v $.  $d V x $.  $d V y $.
    $d W j $.  $d W m $.  $d W n $.  $d W v $.  $d W x $.  $d W y $.
    $d i j $.  $d i ph $.  $d i u $.  $d i v $.  $d i x $.  $d i y $.
    $d j m $.  $d j n $.  $d j v $.  $d j x $.  $d j y $.  $d m n $.
    $d m ph $.  $d m u $.  $d m v $.  $d m x $.  $d m y $.  $d n x $.
    $d n y $.  $d ph u $.  $d ph v $.  $d ph x $.  $d ph y $.  $d u v $.
    $d v x $.  $d v y $.  $d x y $.
    dfmgc2.h1 $e |- A = ( Base ` V ) $.
    dfmgc2.h2 $e |- B = ( Base ` W ) $.
    dfmgc2.h3 $e |- .<_ = ( le ` V ) $.
    dfmgc2.h4 $e |- .c_ = ( le ` W ) $.
    dfmgc2.h5 $e |- H = ( V MGalConn W ) $.
    dfmgc2.h6 $e |- ( ph -> V e. Proset ) $.
    dfmgc2.h7 $e |- ( ph -> W e. Proset ) $.
    $( Alternate definition of the monotone Galois connection.
       (Contributed by Thierry Arnoux, 26-Apr-2024.) $)
    dfmgc2 $p |- ( ph -> ( F H G <-> ( ( F : A --> B /\ G : B --> A ) /\ ( ( A.
      x
  e. A A. y e. A ( x .<_ y -> ( F ` x ) .c_ ( F ` y ) ) /\ A. u e. B A. v e. B
  ( u .c_ v -> ( G ` u ) .<_ ( G ` v ) ) ) /\ ( A. u e. B ( F ` ( G ` u ) ) .c_
  u /\ A. x e. A x .<_ ( G ` ( F ` x ) ) ) ) ) ) ) $=
    ( vm vn vj vi wbr wf wa cv cfv wi wral wb simprbda wcel cproset ad4antr
    mgcval simp-4r simpllr simplr simpr mgcmnt1 ralrimivva mgcmnt2 ad2antrr
    ex anasss jca mgccole2 ralrimiva mgccole1 simpld simprd weq breq1 fveq2
    breq1d imbi12d breq2 breq2d cbvral2vw sylib id 2fveq3 breq12d dfmgc2lem
    rspcdva impbida ) AHIJUFZCDHUGZDCIUGZUHZBUIZEUIZKUFZWNHUJZWOHUJZNUFZUKZ
    ECULBCULZGUIZFUIZNUFZXBIUJZXCIUJZKUFZUKZFDULGDULZUHZXEHUJZXBNUFZGDULZWN
    WQIUJZKUFZBCULZUHZUHZUHAWJUHZWMXRAWJWMWQWONUFWNWOIUJKUFUMEDULBCULABCDEH
    IJKLMNOPQRSTUAURUNXSXJXQXSXAXIXSWTBCCEXSWNCUOZWOCUOZWTXSXTUHZYAUHZWPWSY
    CWPUHCDHIJKLMWNWONOPQRSALUPUOZWJXTYAWPTUQAMUPUOZWJXTYAWPUAUQAWJXTYAWPUS
    XSXTYAWPUTYBYAWPVAYCWPVBVCVGVHVDXSXHGDDFXSXBDUOZXCDUOZXHXSYFUHZYGUHZXDX
    GYIXDUHCDHIJKLMXBXCNOPQRSAYDWJYFYGXDTUQAYEWJYFYGXDUAUQAWJYFYGXDUSXSYFYG
    XDUTYHYGXDVAYIXDVBVEVGVHVDVIXSXMXPXSXLGDYHCDHIJKLMXBNOPQRSAYDWJYFTVFAYE
    WJYFUAVFAWJYFVAXSYFVBVJVKXSXOBCYBCDHIJKLMWNNOPQRSAYDWJXTTVFAYEWJXTUAVFA
    WJXTVAXSXTVBVLVKVIVIVIAWMXRWJAWMUHZXJXQWJYJXJUHZXMXPWJYKXMUHZXPUHZUBCDU
    CUDUEHIJKLMNOPQRSAYDWMXJXMXPTUQAYEWMXJXMXPUAUQYMWKWLAWMXJXMXPUSZVMYMWKW
    LYNVNYMXAUBUIZUCUIZKUFZYOHUJZYPHUJZNUFZUKZUCCULUBCULYMXAXIYJXJXMXPUTZVM
    WTUUAYOWOKUFZYRWRNUFZUKBCCEUBUCBUBVOZWPUUCWSUUDWNYOWOKVPUUEWQYRWRNWNYOH
    VQVRVSEUCVOZUUCYQUUDYTWOYPYOKVTUUFWRYSYRNWOYPHVQWAVSWBWCYMXIUEUIZUDUIZN
    UFZUUGIUJZUUHIUJZKUFZUKZUDDULUEDULYMXAXIUUBVNXHUUMUUGXCNUFZUUJXFKUFZUKG
    DDFUEUDGUEVOZXDUUNXGUUOXBUUGXCNVPUUPXEUUJXFKXBUUGIVQVRVSFUDVOZUUNUUIUUO
    UULXCUUHUUGNVTUUQXFUUKUUJKXCUUHIVQWAVSWBWCYMYOCUOZUHXOYOYRIUJZKUFBCYOUU
    EWNYOXNUUSKUUEWDWNYOIHWEWFYLXPUURVAYMUURVBWHYMUUGDUOZUHXLUUJHUJZUUGNUFG
    DUUGUUPXKUVAXBUUGNXBUUGHIWEUUPWDWFYKXMXPUUTUTYMUUTVBWHWGVHVHVHWI $.
  $}

  ${
    $d F u $.  $d F v $.  $d F x $.  $d F y $.  $d G u $.  $d G v $.
    $d G x $.  $d G y $.  $d H u $.  $d H v $.  $d H x $.  $d H y $.
    $d V u $.  $d V v $.  $d V x $.  $d V y $.  $d W u $.  $d W v $.
    $d W x $.  $d W y $.  $d ph u $.  $d ph v $.  $d ph x $.  $d ph y $.
    $d u v $.  $d v x $.  $d v y $.  $d x y $.
    mgcmnt1d.h1 $e |- H = ( V MGalConn W ) $.
    mgcmnt1d.h2 $e |- ( ph -> V e. Proset ) $.
    mgcmnt1d.h3 $e |- ( ph -> W e. Proset ) $.
    mgcmnt1d.h4 $e |- ( ph -> F H G ) $.
    $( Galois connection implies monotonicity of the left adjoint.
       (Contributed by Thierry Arnoux, 21-Jul-2024.) $)
    mgcmnt1d $p |- ( ph -> F e. ( V Monot W ) ) $=
    ( vx.wal vy.tru vu cproset cfv cv wbr wral eqid wa vv wcel wf cple cmnt
    cbs wi co mgcf1 dfmgc2 mpbid simprld simpld ismnt biimpar syl22anc ) AE
    NUBZFNUBZEUFOZFUFOZBUCZKPZLPZEUDOZQVBBOZVCBOFUDOZQUGLUSRKUSRZBEFUEUHUBZ
    HIAUSUTBCDVDEFVFUSSZUTSZVDSZVFSZGHIJUIAVGMPZUAPZVFQVMCOZVNCOVDQUGUAUTRM
    UTRZAVAUTUSCUCTZVGVPTZVOBOVMVFQMUTRVBVECOVDQKUSRTZABCDQVQVRVSTTJAKUSUTL
    UAMBCDVDEFVFVIVJVKVLGHIUJUKULUMUQURTVHVAVGTKUSUTLBVDEFNNVFVIVJVKVLUNUOU
    P $.
  $}

  ${
    $d F u $.  $d F v $.  $d F x $.  $d F y $.  $d G u $.  $d G v $.
    $d G x $.  $d G y $.  $d H u $.  $d H v $.  $d H x $.  $d H y $.
    $d V u $.  $d V v $.  $d V x $.  $d V y $.  $d W u $.  $d W v $.
    $d W x $.  $d W y $.  $d ph u $.  $d ph v $.  $d ph x $.  $d ph y $.
    $d u v $.  $d v x $.  $d v y $.  $d x y $.
    mgcmnt2d.h1 $e |- H = ( V MGalConn W ) $.
    mgcmnt2d.h2 $e |- ( ph -> V e. Proset ) $.
    mgcmnt2d.h3 $e |- ( ph -> W e. Proset ) $.
    mgcmnt2d.h4 $e |- ( ph -> F H G ) $.
    $( Galois connection implies monotonicity of the right adjoint.
       (Contributed by Thierry Arnoux, 21-Jul-2024.) $)
    mgcmnt2d $p |- ( ph -> G e. ( W Monot V ) ) $=
    ( vu vv vx.wal cproset cfv cv wbr wral eqid wa vy.tru wcel wf cple cmnt
    cbs wi co mgcf2 dfmgc2 mpbid simprld simprd ismnt biimpar syl22anc ) AF
    NUBZENUBZFUFOZEUFOZCUCZKPZLPZFUDOZQVBCOZVCCOEUDOZQUGLUSRKUSRZCFEUEUHUBZ
    IHAUTUSBCDVFEFVDUTSZUSSZVFSZVDSZGHIJUIAMPZUAPZVFQVMBOZVNBOVDQUGUAUTRMUT
    RZVGAUTUSBUCVATZVPVGTZVEBOVBVDQKUSRVMVOCOVFQMUTRTZABCDQVQVRVSTTJAMUTUSU
    ALKBCDVFEFVDVIVJVKVLGHIUJUKULUMUQURTVHVAVGTKUSUTLCVDFENNVFVJVIVLVKUNUOU
    P $.
  $}

  ${
    $d F x $.  $d F y $.  $d G x $.  $d G y $.  $d V x $.  $d V y $.
    $d W x $.  $d W y $.  $d x y $.
    mgccnv.h1 $e |- H = ( V MGalConn W ) $.
    mgccnv.h2 $e |- M = ( ( ODual ` W ) MGalConn ( ODual ` V ) ) $.
    $( The inverse Galois connection is the Galois connection of the dual
       orders.  (Contributed by Thierry Arnoux, 26-Apr-2024.) $)
    mgccnv $p |- ( ( V e. Proset /\ W e. Proset ) -> ( F H G <-> G M F ) ) $=
    ( vx.wal vy.tru cproset wcel wa cbs cfv wbr wb wral a1i eqid wf cv cple
    ccnv ancom ralcom bicom fvex vex bicomi bibi12d bitrid ralbidva anbi12d
    brcnv simpl simpr mgcval codu odubas oduleval oduprs syl 3bitr4d ) EKLZ
    FKLZMZENOZFNOZAUAZVIVHBUAZMZIUBZAOZJUBZFUCOZPZVMVOBOZEUCOZPZQZJVIRIVHRZ
    MVKVJMZVRVMVSUDZPZVOVNVPUDZPZQZIVHRZJVIRZMABCPBADPVGVLWCWBWJVLWCQVGVJVK
    UESWBWAIVHRZJVIRVGWJWAIVHVIJUFVGWKWIJVIVGVOVILMZWAWHIVHWAVTVQQWLVMVHLMZ
    WHVQVTUGWMVTWEVQWGVTWEQWMWEVTVRVMVSVOBUHIUIUOUJSVQWGQWMWGVQVOVNVPJUIVMA
    UHUOUJSUKULUMUMULUNVGIVHVIJABCVSEFVPVHTZVITZVSTZVPTZGVEVFUPZVEVFUQZURVG
    JVIVHIBADWFFUSOZEUSOZWDVIWTFWTTZWOUTVHXAEXATZWNUTWTVPFXBWQVAXAVSEXCWPVA
    HVGVFWTKLWSWTFXBVBVCVGVEXAKLWRXAEXCVBVCURVD $.
  $}

  ${
    $d .<_ u $.  $d .<_ v $.  $d .<_ x $.  $d .<_ y $.  $d .c_ u $.
    $d .c_ v $.  $d .c_ x $.  $d .c_ y $.  $d A v $.  $d A x $.  $d A y $.
    $d B u $.  $d B v $.  $d B x $.  $d B y $.  $d F u $.  $d F v $.
    $d F x $.  $d F y $.  $d G u $.  $d G v $.  $d G x $.  $d G y $.
    $d H u $.  $d H v $.  $d H x $.  $d H y $.  $d V v $.  $d V x $.
    $d V y $.  $d W v $.  $d W x $.  $d W y $.  $d X u $.  $d X x $.
    $d ph u $.  $d ph v $.  $d ph x $.  $d ph y $.  $d u v $.  $d v x $.
    $d v y $.  $d x y $.
    mgcf1olem1.h1 $e |- H = ( V MGalConn W ) $.
    mgcf1olem1.h2 $e |- A = ( Base ` V ) $.
    mgcf1olem1.h3 $e |- B = ( Base ` W ) $.
    mgcf1olem1.h4 $e |- .<_ = ( le ` V ) $.
    mgcf1olem1.h5 $e |- .c_ = ( le ` W ) $.
    mgcf1olem1.h6 $e |- ( ph -> V e. Poset ) $.
    mgcf1olem1.h7 $e |- ( ph -> W e. Poset ) $.
    mgcf1olem1.h8 $e |- ( ph -> F H G ) $.
    mgcf1olem1.h9 $e |- ( ph -> X e. A ) $.
    $( Property of a Galois connection, lemma for ~ mgcf1o .  (Contributed
       by Thierry Arnoux, 26-Jul-2024.) $)
    mgcf1olem1 $p |- ( ph -> ( F ` ( G ` ( F ` X ) ) ) = ( F ` X ) ) $=
    ( vx.wal vy.tru vu vv cpo wcel cfv wceq wf cv wi wral wa cproset posprs
    wbr syl dfmgc2 mpbid simplld simplrd mgccole2 mgccole1 mgcmnt1 posasymb
    ffvelcdmd w3a biimpa syl32anc ) AIUEUFZJDUGZEUGZDUGZCUFZVKCUFZVMVKKUPZV
    KVMKUPZVMVKUHZRABCVLDABCDUIZCBEUIZUAUJZUBUJZGUPWADUGZWBDUGKUPUKUBBULUAB
    ULUCUJZUDUJZKUPWDEUGZWEEUGGUPUKUDCULUCCULUMWFDUGWDKUPUCCULWAWCEUGGUPUAB
    ULUMUMZADEFUPVSVTUMWGUMSAUABCUBUDUCDEFGHIKMNOPLAHUEUFHUNUFQHUOUQZAVJIUN
    UFRIUOUQZURUSZUTZACBVKEAVSVTWGWJVAABCJDWKTVFZVFZVFWLABCDEFGHIVKKMNOPLWH
    WISWLVBABCDEFGHIJVLKMNOPLWHWISTWMABCDEFGHIJKMNOPLWHWISTVCVDVJVNVOVGVPVQ
    UMVRCIKVMVKNPVEVHVI $.
  $}

  ${
    $d .<_ u $.  $d .<_ v $.  $d .<_ x $.  $d .<_ y $.  $d .c_ u $.
    $d .c_ v $.  $d .c_ x $.  $d .c_ y $.  $d A v $.  $d A x $.  $d A y $.
    $d B u $.  $d B v $.  $d B x $.  $d B y $.  $d F u $.  $d F v $.
    $d F x $.  $d F y $.  $d G u $.  $d G v $.  $d G x $.  $d G y $.
    $d H u $.  $d H v $.  $d H x $.  $d H y $.  $d V v $.  $d V x $.
    $d V y $.  $d W v $.  $d W x $.  $d W y $.  $d Y x $.  $d ph u $.
    $d ph v $.  $d ph x $.  $d ph y $.  $d u v $.  $d v x $.  $d v y $.
    $d x y $.
    mgcf1olem2.h1 $e |- H = ( V MGalConn W ) $.
    mgcf1olem2.h2 $e |- A = ( Base ` V ) $.
    mgcf1olem2.h3 $e |- B = ( Base ` W ) $.
    mgcf1olem2.h4 $e |- .<_ = ( le ` V ) $.
    mgcf1olem2.h5 $e |- .c_ = ( le ` W ) $.
    mgcf1olem2.h6 $e |- ( ph -> V e. Poset ) $.
    mgcf1olem2.h7 $e |- ( ph -> W e. Poset ) $.
    mgcf1olem2.h8 $e |- ( ph -> F H G ) $.
    mgcf1olem2.h9 $e |- ( ph -> Y e. B ) $.
    $( Property of a Galois connection, lemma for ~ mgcf1o .  (Contributed
       by Thierry Arnoux, 26-Jul-2024.) $)
    mgcf1olem2 $p |- ( ph -> ( G ` ( F ` ( G ` Y ) ) ) = ( G ` Y ) ) $=
    ( vx.wal vy.tru vu vv cpo wcel cfv wceq wf cv wi wral wa cproset posprs
    wbr syl dfmgc2 mpbid simplrd simplld mgccole2 mgcmnt2 mgccole1 posasymb
    ffvelcdmd w3a biimpa syl32anc ) AHUEUFZJEUGZDUGZEUGZBUFZVKBUFZVMVKGUPZV
    KVMGUPZVMVKUHZQACBVLEABCDUIZCBEUIZUAUJZUBUJZGUPWADUGZWBDUGKUPUKUBBULUAB
    ULUCUJZUDUJZKUPWDEUGZWEEUGGUPUKUDCULUCCULUMWFDUGWDKUPUCCULWAWCEUGGUPUAB
    ULUMUMZADEFUPVSVTUMWGUMSAUABCUBUDUCDEFGHIKMNOPLAVJHUNUFQHUOUQZAIUEUFIUN
    UFRIUOUQZURUSZUTZABCVKDAVSVTWGWJVAACBJEWKTVFZVFZVFWLABCDEFGHIVLJKMNOPLW
    HWISWMTABCDEFGHIJKMNOPLWHWISTVBVCABCDEFGHIVKKMNOPLWHWISWLVDVJVNVOVGVPVQ
    UMVRBHGVMVKMOVEVHVI $.
  $}

  ${
    $d .<_ u $.  $d .<_ v $.  $d .<_ x $.  $d .<_ y $.  $d .c_ u $.
    $d .c_ v $.  $d .c_ x $.  $d .c_ y $.  $d A u $.  $d A v $.  $d A x $.
    $d A y $.  $d B u $.  $d B v $.  $d B x $.  $d B y $.  $d F u $.
    $d F v $.  $d F x $.  $d F y $.  $d G u $.  $d G v $.  $d G x $.
    $d G y $.  $d H u $.  $d H v $.  $d H x $.  $d H y $.  $d V v $.
    $d V x $.  $d V y $.  $d W v $.  $d W x $.  $d W y $.  $d ph u $.
    $d ph v $.  $d ph x $.  $d ph y $.  $d u v $.  $d u x $.  $d u y $.
    $d v x $.  $d v y $.  $d x y $.
    mgcf1o.h1 $e |- H = ( V MGalConn W ) $.
    mgcf1o.h2 $e |- A = ( Base ` V ) $.
    mgcf1o.h3 $e |- B = ( Base ` W ) $.
    mgcf1o.h4 $e |- .<_ = ( le ` V ) $.
    mgcf1o.h5 $e |- .c_ = ( le ` W ) $.
    mgcf1o.h6 $e |- ( ph -> V e. Poset ) $.
    mgcf1o.h7 $e |- ( ph -> W e. Poset ) $.
    mgcf1o.h8 $e |- ( ph -> F H G ) $.
    $( Given a Galois connection, exhibit an order isomorphism.
       (Contributed by Thierry Arnoux, 26-Jul-2024.) $)
    mgcf1o $p |- ( ph -> ( F |` ran G ) Isom .<_ , .c_ ( ran G , ran F ) ) $=
    ( wcel wa vx.wal vy.tru vu vv crn cres wf1o wbr cfv wral wiso cmpt eqid
    cv wb wfn wf wi cpo cproset posprs syl dfmgc2 simplld ffnd simplrd frnd
    mpbid sselda fnfvelrn syl2an2r ad4antr simplr mgcf1olem1 fveq2d simpllr
    wceq simpr eqtr4d 3eqtr3rd wrex ad2antrr simplrr fvelrnb biimpa syl2anc
    rexlimddv2 mgcf1olem2 simplrl impbida feqresmpt f1oeq1d mpbird simplll wss
    sseldd adantr simprld simpld r19.21bi syl1111anc fvresd 3brtr4d breq12d
    imp ad7antr cmnt co mgcmnt2d simp-4r ffvelcdmd ismntd 3brtr3d ad3antrrr
    f1o2d syldan anasss ralrimivva df-isom sylanbrc ) AEUEZDUEZDYAUFZUGZUAU
    NZUBUNZGUHZYEYCUIZYFYCUIZJUHZUOZUBYAUJUAYAUJYAYBGJYCUKAYDYAYBUAYAYEDUIZ
    ULZUGAUAYAYBUCYLUCUNZEUIZYMYMUMADBUPZYEYASZYEBSZYLYBSABCDABCDUQZCBEUQZY
    GYLYFDUIZJUHZURZUBBUJZUABUJZYNUDUNZJUHYOUUFEUIZGUHURUDCUJUCCUJZTZYODUIZ
    YNJUHUCCUJYEYLEUIGUHUABUJTZTZADEFUHZYSYTTZUULTRAUABCUBUDUCDEFGHIJLMNOKA
    HUSSZHUTSPHVAVBZAIUSSZIUTSQIVAVBZVCVHZVDZVEZAYABYEACBEAYSYTUULUUSVFZVGZ
    VIBYEDVJVKAECUPZYNYBSZYNCSZYOYASACBEUVBVEZAYBCYNABCDUUTVGVICYNEVJVKAYQU
    VETZTZYEYOVQZYNYLVQZUVIUVJTZUUAYNVQZUVKUBBUVLYFBSZTZUVMTZUUAEUIZDUIUUAY
    LYNUVPBCDEFGHIYFJKLMNOAUUOUVHUVJUVNUVMPVLAUUQUVHUVJUVNUVMQVLAUUMUVHUVJU
    VNUVMRVLUVLUVNUVMVMVNUVPUVQYEDUVPUVQYOYEUVPUUAYNEUVOUVMVRZVOUVIUVJUVNUV
    MVPVSVOUVRVTUVLYPUVEUVMUBBWAZAYPUVHUVJUVAWBAYQUVEUVJWCYPUVEUVSUBBYNDWDW
    EWFWGUVIUVKTZUUGYEVQZUVJUDCUVTUUFCSZTZUWATZUUGDUIZEUIZUUGYOYEUWDBCDEFGH
    IUUFJKLMNOAUUOUVHUVKUWBUWAPVLAUUQUVHUVKUWBUWAQVLAUUMUVHUVKUWBUWARVLUVTU
    WBUWAVMWHUWDUWEYNEUWDUWEYLYNUWDUUGYEDUWCUWAVRZVOUVIUVKUWBUWAVPVSVOUWGVT
    UVTUVDYQUWAUDCWAZAUVDUVHUVKUVGWBAYQUVEUVKWIUVDYQUWHUDCYEEWDWEWFWGWJXOAY
    AYBYCYMAUABCYADUUTUVCWKWLWMAYKUAYAYAUBAYQYFYASZYKAYQTZUWITZYGYJUWKYGTZY
    LUUAYHYIJUWLAYRUVNYGUUBAYQUWIYGWNUWKYRYGUWKYABYEAYABWOYQUWIUVCWBZAYQUWI
    VMZWPWQUWKUVNYGUWKYABYFUWMUWJUWIVRZWPWQUWKYGVRAYRTZUVNTYGUUBUWPUUCUBBAU
    UDUABAUUEUUHAUUNUUIUUKUUSWRWSWTWTXEXAUWKYHYLVQYGUWKYEYADUWNXBZWQUWKYIUU
    AVQYGUWKYFYADUWOXBZWQXCUWKYJUUBYGUWKYJUUBUWKYHYLYIUUAJUWQUWRXDWEUWKUUBT
    ZYOYEVQZYGUCCUWSUVFTZUWTTZUUGYFVQZYGUDCUXBUWBTZUXCTZYOUUGYEYFGUXEUUJEUI
    UWFYOUUGGUXECBUSUSEJIHUUJUWEGMLONAUUQYQUWIUUBUVFUWTUWBUXCQXFZAUUOYQUWIU
    UBUVFUWTUWBUXCPXFZAEIHXGXHSYQUWIUUBUVFUWTUWBUXCADEFHIKUUPUURRXIXFUXEBCY
    ODAYSYQUWIUUBUVFUWTUWBUXCUUTXFZUXECBYNEAYTYQUWIUUBUVFUWTUWBUXCUVBXFZUWS
    UVFUWTUWBUXCXJZXKXKUXEBCUUGDUXHUXECBUUFEUXIUXBUWBUXCVMZXKXKUXEYLUUAUUJU
    WEJUWSUUBUVFUWTUWBUXCUWKUUBVRVLUXEYOYEDUXAUWTUWBUXCVPZVOUXEUUGYFDUXDUXC
    VRZVOXCXLUXEBCDEFGHIYNJKLMNOUXGUXFAUUMYQUWIUUBUVFUWTUWBUXCRXFZUXJWHUXEB
    CDEFGHIUUFJKLMNOUXGUXFUXNUXKWHXMUXLUXMXMUXBUVDUWIUXCUDCWAZUWSUVDUVFUWTA
    UVDYQUWIUUBUVGXNZWBUWJUWIUUBUVFUWTXJUVDUWIUXOUDCYFEWDWEWFWGUWSUVDYQUWTU
    CCWAZUXPAYQUWIUUBVPUVDYQUXQUCCYEEWDWEWFWGXPWJXQXRUAYAYBUBGJYCXSXT $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Order structures as thin categories
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d .<_ f $.  $d .<_ g $.  $d .<_ x $.  $d .<_ y $.  $d .<_ z $.
    $d B f $.  $d B g $.  $d B x $.  $d B y $.  $d B z $.  $d C f $.
    $d C g $.  $d C x $.  $d C y $.  $d C z $.  $d f g $.  $d f ph $.
    $d f x $.  $d f y $.  $d f z $.  $d g ph $.  $d g x $.  $d g y $.
    $d g z $.  $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.
    $d y z $.
    prsthinc.h1 $e |- ( ph -> B = ( Base ` C ) ) $.
    prsthinc.h2 $e |- ( ph -> ( .<_ X. { 1o } ) = ( Hom ` C ) ) $.
    prsthinc.h3 $e |- ( ph -> (/) = ( comp ` C ) ) $.
    prsthinc.h4 $e |- ( ph -> .<_ = ( le ` C ) ) $.
    prsthinc.h5 $e |- ( ph -> C e. Proset ) $.
    $( Preordered sets as categories.  Similar to example 3.3(4.d) of
       [Adamek] p. 24, but the hom-sets are not pairwise disjoint.  One can
       define a functor from the category of prosets to the category of
       small thin categories.  See ~ catprs and ~ catprs2 for inducing a
       preorder from a category.  Example 3.26(2) of [Adamek] p. 33
       indicates that it induces a bijection from the equivalence class of
       isomorphic small thin categories to the equivalence class of
       order-isomorphic preordered sets.  (Contributed by Zhi Wang,
       18-Sep-2024.) $)
    prsthinc $p |- ( ph -> ( C e. ThinCat /\ ( Id ` C ) = ( y e. B |-> (/) ) )
      )
  $=
    ( cbvex4vw.vf cv wcel c1o co wa c0 wbr breqd a1i vx.wal cbvex4vw.vg w3a
    csn cxp cproset cop cfv wmo eqidd f1omo df-ov eleq2i mobii sylibr 0lt1o
    biid wceq cple cbs eleq2d eqid prsref sylan sylbida biimpar syldan 1oex
    vz cvv wne 1n0 ovconstbrd mpbid eleqtrrid 0ov oveqi eqtri eqeltri simpl
    adantr 3anbi123d biimpa adantrr simprrl elovconstbrd sylc simprrr prstr
    biimpd syl112anc biimprd isthincd2 ) AUALZBMZCLZBMZVILZBMZUCZKLZWNWPENU
    DUEZOZMZUBLZWPWRXBOMZPZPZUABCVIKUBDQQXBUFFGAWOWQPPZXAWNWPUGZXBUHZMZKUIX
    DKUIXIEKXBXJXIXBUJUKXDXLKXCXKXAWNWPXBULUMUNUOHJXHUQAWQPZQNWPWPXBOZUPXMW
    PWPERZXNNURAWQWPWPDUSUHZRZXOAWQWPDUTUHZMZXQABXRWPFVAZADUFMZXSXQJXRDXPWP
    XRVBZXPVBZVCVDVEAXOXQAEXPWPWPISVFVGXMWPWPEXBVJNXMXBUJNVJMZXMVHTNQVKZXMV
    LTVMVNVOAXHPZXEXAXJWRQOZOZNWNWRXBOZYHQNYHXEXAQOQYGQXEXAXJWRVPVQXEXAVPVR
    UPVSYFWNWRERZYINURYFAWNWRXPRZYJAXHVTZYFYAWNXRMZXSWRXRMZUCZWNWPXPRZWPWRX
    PRZYKAYAXHJWAAWTYOXGAWTYOAWOYMWQXSWSYNABXRWNFVAXTABXRWRFVAWBWCWDYFAWNWP
    ERZYPYLYFWNWPEXBXANYFXBUJZAWTXDXFWEWFAYRYPAEXPWNWPISWJWGYFAWPWRERZYQYLY
    FWPWREXBXENYSAWTXDXFWHWFAYTYQAEXPWPWRISWJWGXRDXPWNWPWRYBYCWIWKAYJYKAEXP
    WNWRISWLWGYFWNWREXBVJNYSYDYFVHTYEYFVLTVMVNVOWM $.
  $}

  ${
    $d .<_ w $.  $d .<_ x $.  $d .<_ y $.  $d .<_ z $.  $d B w $.
    $d B x $.  $d B y $.  $d B z $.  $d H w $.  $d H x $.  $d H y $.
    $d H z $.  $d X w $.  $d X z $.  $d Y w $.  $d Y z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    catprslem.h1 $e |- ( ph -> A. x e. B A. y e. B ( x .<_ y <-> ( x H y ) =/=
  (/) ) ) $.
    catprslem.h2 $e |- ( ph -> X e. B ) $.
    catprslem.h3 $e |- ( ph -> Y e. B ) $.
    $( Lemma for ~ catprs .  (Contributed by Zhi Wang, 18-Sep-2024.) $)
    catprslem $p |- ( ph -> ( X .<_ Y <-> ( X H Y ) =/= (/) ) ) $=
    ( vz vw cv wbr co c0 wne wb wral breq1 oveq1 neeq1d bibi12d breq2 oveq2
    weq cbvral2vw sylib wcel wi wceq wa breq12 oveq12 rspc2gv syl2anc mpd )
    ALNZMNZFOZUSUTEPZQRZSZMCTLCTZGHFOZGHEPZQRZSZABNZDNZFOZVJVKEPZQRZSZDCTBC
    TVEIVOVDUSVKFOZUSVKEPZQRZSBCCDLMBLUGZVLVPVNVRVJUSVKFUAVSVMVQQVJUSVKEUBU
    CUDDMUGZVPVAVRVCVKUTUSFUEVTVQVBQVKUTUSEUFUCUDUHUIAGCUJHCUJVEVIUKJKVDVIL
    GHMCCUSGULUTHULUMZVAVFVCVHUSGUTHFUNWAVBVGQUSGUTHEUOUCUDUPUQUR $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d B x $.  $d B y $.  $d H x $.  $d H y $.
    $d x y $.
    catprs.h1 $e |- ( ph -> A. x e. B A. y e. B ( x .<_ y <-> ( x H y ) =/= (/)
      )
  ) $.
    catprs.h2 $e |- ( ph -> B = ( Base ` C ) ) $.
    catprs.h3 $e |- ( ph -> H = ( Hom ` C ) ) $.
    catprs.h4 $e |- ( ph -> C e. Cat ) $.
    $( A preorder can be extracted from a category.  See ~ catprs2 for more
       details.  (Contributed by Zhi Wang, 18-Sep-2024.) $)
    catprs $p |- ( ( ph /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .<_ X /\ ( (
      X
  .<_ Y /\ Y .<_ Z ) -> X .<_ Z ) ) ) $=
    ( wcel wa wbr co c0 wne w3a wi ccid cfv chom eqid adantr simpr1 eleqtrd
    cbs ccat wceq catidcl oveqd eleqtrrd ne0d cv wb wral catprslem ad2antrr
    mpbird eleq2d pm5.32i cco simplr1 simplr2 simplr3 simpr2 biimpa adantrr
    3anbi123d eqnetrrd sylanbr simpr3 adantrl catcone0 sylanb eqnetrd jca
    ex ) AHCOZICOZJCOZUAZPZHHGQZHIGQZIJGQZPZHJGQZUBWFWGHHFRZSTWFWLHEUCUDZUD
    ZWFWNHHEUEUDZRWLWFEUJUDZEWMWOHWPUFZWOUFZWMUFAEUKOZWENUGWFHCWPAWBWCWDUHZ
    ACWPULWELUGUIUMWFFWOHHAFWOULZWEMUGUNUOUPWFBCDFGHHABUQZDUQZGQXBXCFRSTURD
    CUSBCUSWEKUGZWTWTUTVBWFWJWKWFWJPZWKHJFRZSTZXEXFHJWORZSXEFWOHJAXAWEWJMVA
    ZUNWFAHWPOZIWPOZJWPOZUAZPZWJXHSTAWEXMAWBXJWCXKWDXLACWPHLVCACWPILVCACWPJ
    LVCVLVDZXNWJPWPEEVEUDZWOHIJWQWRXPUFAWSXMWJNVAXJXKXLAWJVFXJXKXLAWJVGXJXK
    XLAWJVHXNWFWJHIWORZSTXOXEHIFRZXQSXEFWOHIXIUNWFWHXRSTZWIWFWHXSWFBCDFGHIX
    DWTAWBWCWDVIZUTVJVKVMVNXNWFWJIJWORZSTXOXEIJFRZYASXEFWOIJXIUNWFWIYBSTZWH
    WFWIYCWFBCDFGIJXDXTAWBWCWDVOZUTVJVPVMVNVQVRVSWFWKXGURWJWFBCDFGHJXDWTYDU
    TUGVBWAVT $.
  $}

  ${
    $d B w $.  $d B x $.  $d B y $.  $d H x $.  $d H y $.  $d ph w $.
    $d ph z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.
    $d y z $.
    catprsc.h1 $e |- ( ph -> .<_ = { <. x , y >. | ( x e. B /\ y e. B /\ ( x H
      y
  ) =/= (/) ) } ) $.
    $( A construction of the preorder induced by a category.  See ~ catprs2
       for details.  See also ~ catprsc2 for an alternate construction.
       (Contributed by Zhi Wang, 18-Sep-2024.) $)
    catprsc $p |- ( ph -> A. z e. B A. w e. B ( z .<_ w <-> ( z H w ) =/= (/) )
      )
  $=
    ( cv wbr co c0 wne wcel wa w3a vex weq eleq1d copab breqd oveq12 neeq1d
    wb simpl simpr 3anbi123d df-3an bitrdi eqid braba baibd ralrimivva ) AE
    JZFJZHKZUOUPGLZMNZUEECCFAUQUOCOZUPCOZPZUSAUQUOUPBJZCOZDJZCOZVCVEGLZMNZQ
    ZBDUAZKVBUSPZAHVJUOUPIUBVIVKBUOUPDVJERFRBESZDFSZPZVIUTVAUSQVKVNVDUTVFVA
    VHUSVNVCUOCVLVMUFTVNVEUPCVLVMUGTVNVGURMVCUOVEUPGUCUDUHUTVAUSUIUJVJUKULU
    JUMUN $.
  $}

  ${
    $d B w $.  $d H x $.  $d H y $.  $d ph w $.  $d ph z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    catprsc2.h1 $e |- ( ph -> .<_ = { <. x , y >. | ( x H y ) =/= (/) } ) $.
    $( An alternate construction of the preorder induced by a category.
       See ~ catprs2 for details.  See also ~ catprsc for a different
       construction.  The two constructions are different because ~ df-cat
       does not require the domain of ` H ` to be ` B X. B ` .
       (Contributed by Zhi Wang, 23-Sep-2024.) $)
    catprsc2 $p |- ( ph -> A. z e. B A. w e. B ( z .<_ w <-> ( z H w ) =/= (/)
      )
  ) $=
    ( cv wbr co c0 wne wb wcel wa copab vex weq oveq12 neeq1d bitrdi adantr
    breqd eqid braba ralrimivva ) AEJZFJZHKZUIUJGLZMNZOZECCFAUNUICPUJCPQAUK
    UIUJBJZDJZGLZMNZBDRZKUMAHUSUIUJIUEURUMBUIUJDUSESFSBETDFTQUQULMUOUIUPUJG
    UAUBUSUFUGUCUDUH $.
  $}

  ${
    $d .<_ w $.  $d .<_ x $.  $d .<_ y $.  $d B u $.  $d B v $.  $d B w $.
    $d B x $.  $d B y $.  $d C u $.  $d C v $.  $d C w $.  $d H w $.
    $d H x $.  $d H y $.  $d ph u $.  $d ph v $.  $d ph w $.  $d u v $.
    $d u w $.  $d v w $.  $d w x $.  $d w y $.  $d x y $.
    catprs2.h1 $e |- ( ph -> A. x e. B A. y e. B ( x .<_ y <-> ( x H y ) =/=
      (/)
  ) ) $.
    catprs2.h2 $e |- ( ph -> B = ( Base ` C ) ) $.
    catprs2.h3 $e |- ( ph -> H = ( Hom ` C ) ) $.
    catprs2.h4 $e |- ( ph -> C e. Cat ) $.
    catprs2.h5 $e |- ( ph -> .<_ = ( le ` C ) ) $.
    $( A category equipped with the induced preorder, where an object ` x `
       is defined to be "less than or equal to" ` y ` iff there is a
       morphism from ` x ` to ` y ` , is a preordered set, or a proset.
       The category might not be thin.  See ~ catprsc and ~ catprsc2 for
       constructions satisfying the hypothesis "catprs.1".  See ~ catprs
       for a more primitive version.  See ~ prsthinc for constructing a
       thin category from a proset.  (Contributed by Zhi Wang,
       18-Sep-2024.) $)
    catprs2 $p |- ( ph -> C e. Proset ) $=
    ( vw vv vu cproset cv wbr wa wral wcel catprs ralrimivvva isprsd mpbird
    wi ccat ) AEPUAMQZUHGRUHNQZGRUIOQZGRSUHUJGRUFSZOCTNCTMCTAUKMCCNOCABCDEF
    GUHUIUJHIJKUBUCAMCNOEGUGILKUDUE $.
  $}

  ${
    $( Class function defining preordered sets as categories. $)
    cprstc $a class ProsetToCat $.
  $}

  ${
    $d B b $.  $d B x $.  $d b x $.
    $( A singlegon is an element of the class of singlegons.  The converse
       ( ~ basrestermcfolem ) also holds.  This is trivial if ` B ` is
       ` b ` ( ~ abid ).  (Contributed by Zhi Wang, 20-Oct-2025.) $)
    discsntermlem $p |- ( E. x B = { x } -> B e. { b | E. x b = { x } } ) $=
    ( cv csn wceq wex cab wcel cvv wb vsnex eleq1 mpbiri eqeq1 exbidv elabg
    exlimiv syl ibir ) BADEZFZAGZBCDZUAFZAGZCHIZUCBJIZUGUCKUBUHAUBUHUAJIALB
    UAJMNRUFUCCBJUDBFUEUBAUDBUAOPQST $.
  $}

  ${
    $d B b $.  $d B x $.  $d b x $.
    $( An element of the class of singlegons is a singlegon.  The converse
       ( ~ discsntermlem ) also holds.  This is trivial if ` B ` is ` b `
       ( ~ abid ).  (Contributed by Zhi Wang, 20-Oct-2025.) $)
    basrestermcfolem $p |- ( B e. { b | E. x b = { x } } -> E. x B = { x } ) $=
    ( cv csn wceq wex cab wcel eqeq1 exbidv elabg ibi ) BCDZADEZFZAGZCHZIBO
    FZAGZQTCBRNBFPSANBOJKLM $.
  $}

  ${
    $( Definition of the function converting a preordered set to a
       category.  Justified by ~ prsthinc .

       This definition is somewhat arbitrary.  Example 3.3(4.d) of [Adamek]
       p. 24 demonstrates an alternate definition with pairwise disjoint
       hom-sets.  The behavior of the function is defined entirely, up to
       isomorphism ( ~ thincciso ), by ~ prstcnid , ~ prstchom , and
       ~ prstcthin .  Other important properties include ~ prstcbas ,
       ~ prstcleval , ~ prstcle , ~ prstcocval , ~ prstcoc , ~ prstchom2 ,
       and ~ prstcprs .  Use those instead.

       Note that the defining property ~ prstchom is equivalent to
       ~ prstchom2 given ~ prstcthin .  See ~ thincn0eu for justification.

       "ProsetToCat" was taken instead of "ProsetCat" because the latter
       might mean the category of preordered sets (classes).  However,
       "ProsetToCat" seems too long.  (Contributed by Zhi Wang,
       20-Sep-2024.)  (New usage is discouraged.) $)
    df-prstc $a |- ProsetToCat = ( k e. Proset |-> ( ( k sSet <. ( Hom ` ndx )
      ,
  ( ( le ` k ) X. { 1o } ) >. ) sSet <. ( comp ` ndx ) , (/) >. ) ) $.
  $}

  ${
    $d K k $.
    prstcval.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcval.h2 $e |- ( ph -> K e. Proset ) $.
    $( Lemma for ~ prstcnidlem and ~ prstcthin .  (Contributed by Zhi Wang,
       20-Sep-2024.)  (New usage is discouraged.) $)
    prstcval $p |- ( ph -> C = ( ( K sSet <. ( Hom ` ndx ) , ( ( le ` K ) X. {
      1o
  } ) >. ) sSet <. ( comp ` ndx ) , (/) >. ) ) $=
    ( vk cprstc cfv cnx chom cple c1o csn cxp cop csts co cco cproset wceq
    c0 wcel cv fveq2 xpeq1d opeq2d oveq12d oveq1d df-prstc ovex fvmpt eqtrd
    id syl ) ABCGHZCIJHZCKHZLMZNZOZPQZIRHUAOZPQZDACSUBUOVCTEFCFUCZUPVDKHZUR
    NZOZPQZVBPQVCSGVDCTZVHVAVBPVIVDCVGUTPVIUMVIVFUSUPVIVEUQURVDCKUDUEUFUGUH
    FUIVAVBPUJUKUNUL $.
  $}

  ${
    prstcnidlem.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcnidlem.h2 $e |- ( ph -> K e. Proset ) $.
    prstcnidlem.h3 $e |- E = Slot ( E ` ndx ) $.
    prstcnidlem.h4 $e |- ( E ` ndx ) =/= ( comp ` ndx ) $.
    $( Lemma for ~ prstcnid and ~ prstchomval .  (Contributed by Zhi Wang,
       20-Sep-2024.)  (New usage is discouraged.) $)
    prstcnidlem $p |- ( ph -> ( E ` C ) = ( E ` ( K sSet <. ( Hom ` ndx ) , ( (
  le ` K ) X. { 1o } ) >. ) ) ) $=
    ( cfv cnx chom cple c1o csn cxp cop csts co cco c0 prstcval setsnid
    fveq2d eqtr4di ) ABCIDJKIDLIMNOPQRZJSIZTPQRZCIUECIABUGCABDEFUAUCTUFCUEG
    HUBUD $.
  $}

  ${
    prstcnid.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcnid.h2 $e |- ( ph -> K e. Proset ) $.
    prstcnid.h3 $e |- E = Slot ( E ` ndx ) $.
    prstcnid.h4 $e |- ( E ` ndx ) =/= ( comp ` ndx ) $.
    prstcnid.h5 $e |- ( E ` ndx ) =/= ( Hom ` ndx ) $.
    $( Components other than ` Hom ` and ` comp ` are unchanged.
       (Contributed by Zhi Wang, 20-Sep-2024.) $)
    prstcnid $p |- ( ph -> ( E ` K ) = ( E ` C ) ) $=
    ( cfv cnx chom cple c1o csn cxp cop csts co setsnid prstcnidlem eqtr4id
    ) ADCJDKLJZDMJNOPZQRSCJBCJUDUCCDGITABCDEFGHUAUB $.
  $}

  ${
    prstcbas.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcbas.h2 $e |- ( ph -> K e. Proset ) $.
    prstcbas.h3 $e |- ( ph -> B = ( Base ` K ) ) $.
    $( The base set is unchanged.  (Contributed by Zhi Wang,
       20-Sep-2024.) $)
    prstcbas $p |- ( ph -> B = ( Base ` C ) ) $=
    ( cbs cfv baseid cnx chom wne slotsbhcdif simp2i simp1i prstcnid eqtrd
    cco ) ABDHICHIGACHDEFJKHIZKLIZMZTKSIZMZUAUCMZNOUBUDUENPQR $.
  $}

  ${
    prstcleval.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcleval.h2 $e |- ( ph -> K e. Proset ) $.
    prstcleval.h3 $e |- ( ph -> .<_ = ( le ` K ) ) $.
    $( Value of the less-than-or-equal-to relation is unchanged.
       (Contributed by Zhi Wang, 20-Sep-2024.)  (Proof shortened by AV,
       12-Nov-2024.) $)
    prstcleval $p |- ( ph -> .<_ = ( le ` C ) ) $=
    ( cple cfv pleid cnx cco wne chom slotsdifplendx2 simpli prstcnid eqtrd
    simpri ) ADCHIBHIGABHCEFJKHIZKLIMZTKNIMZOPUAUBOSQR $.
  $}

  ${
    prstcle.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcle.h2 $e |- ( ph -> K e. Proset ) $.
    prstcle.h3 $e |- ( ph -> .<_ = ( le ` K ) ) $.
    $( Value of the less-than-or-equal-to relation is unchanged.
       (Contributed by Zhi Wang, 20-Sep-2024.) $)
    prstcle $p |- ( ph -> ( X .<_ Y <-> X ( le ` C ) Y ) ) $=
    ( cple cfv prstcleval breqd ) ADBJKEFABCDGHILM $.
  $}

  ${
    prstcocval.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcocval.h2 $e |- ( ph -> K e. Proset ) $.
    prstcocval.h3 $e |- ( ph -> ._|_ = ( oc ` K ) ) $.
    $( Orthocomplementation is unchanged.  (Contributed by Zhi Wang,
       20-Sep-2024.)  (Proof shortened by AV, 12-Nov-2024.) $)
    prstcocval $p |- ( ph -> ._|_ = ( oc ` C ) ) $=
    ( coc cfv ocid cnx cco chom slotsdifocndx simpli simpri prstcnid eqtrd
    wne ) ADCHIBHIGABHCEFJKHIZKLISZTKMISZNOUAUBNPQR $.
  $}

  ${
    prstcoc.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcoc.h2 $e |- ( ph -> K e. Proset ) $.
    prstcoc.h3 $e |- ( ph -> ._|_ = ( oc ` K ) ) $.
    $( Orthocomplementation is unchanged.  (Contributed by Zhi Wang,
       20-Sep-2024.) $)
    prstcoc $p |- ( ph -> ( ._|_ ` X ) = ( ( oc ` C ) ` X ) ) $=
    ( coc cfv prstcocval fveq1d ) AEDBIJABCDFGHKL $.
  $}

  ${
    prstchomval.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstchomval.h2 $e |- ( ph -> K e. Proset ) $.
    prstchomval.h3 $e |- ( ph -> .<_ = ( le ` C ) ) $.
    $( Hom-sets of the constructed category which depend on an arbitrary
       definition.  (Contributed by Zhi Wang, 20-Sep-2024.)
       (New usage is discouraged.) $)
    prstchomval $p |- ( ph -> ( .<_ X. { 1o } ) = ( Hom ` C ) ) $=
    ( chom cfv cnx cple c1o csn cxp cop homid wne cproset wcel cvv csts cbs
    co cco slotsbhcdif simp3i prstcnidlem wceq fvex snex xpex sylancl eqidd
    setsid prstcleval eqtr4d xpeq1d 3eqtr2rd ) ABHICJHIZCKIZLMZNZOUAUCHIZVB
    DVANABHCEFPJUBIZUSQVDJUDIZQUSVEQUEUFUGACRSVBTSVBVCUHFUTVACKUILUJUKRVBHT
    CPUNULAUTDVAAUTBKIDABCUTEFAUTUMUOGUPUQUR $.
  $}

  ${
    prstchom.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstchom.h2 $e |- ( ph -> K e. Proset ) $.
    prstchom.h3 $e |- ( ph -> .<_ = ( le ` C ) ) $.
    prstchom.h4 $e |- ( ph -> H = ( Hom ` C ) ) $.
    prstchom.h5 $e |- ( ph -> X e. ( Base ` C ) ) $.
    prstchom.h6 $e |- ( ph -> Y e. ( Base ` C ) ) $.
    $( Hom-sets of the constructed category are dependent on the preorder.

       Note that prstchom.x and prstchom.y are redundant here due to our
       definition of ` ProsetToCat ` .  However, this should not be assumed
       as it is definition-dependent.  Therefore, the two hypotheses are
       added for explicitness.  (Contributed by Zhi Wang, 20-Sep-2024.) $)
    prstchom $p |- ( ph -> ( X .<_ Y <-> ( X H Y ) =/= (/) ) ) $=
    ( cvv c1o chom cfv csn cxp a1i prstchomval eqtr4d wcel wne ovconstbrn0d
    1oex c0 1n0 ) AFGECNOACBPQEORSKABDEHIJUAUBONUCAUFTOUGUDAUHTUE $.
  $}

  ${
    $d C f $.  $d H f $.  $d X f $.  $d Y f $.  $d f ph $.
    prstchom2ALT.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstchom2ALT.h2 $e |- ( ph -> K e. Proset ) $.
    prstchom2ALT.h3 $e |- ( ph -> .<_ = ( le ` C ) ) $.
    prstchom2ALT.h4 $e |- ( ph -> H = ( Hom ` C ) ) $.
    $( Hom-sets of the constructed category are dependent on the preorder.
       This proof depends on the definition ~ df-prstc .  See ~ prstchom2
       for a version that does not depend on the definition.  (Contributed
       by Zhi Wang, 20-Sep-2024.)  (Proof modification is discouraged.)
       (New usage is discouraged.) $)
    prstchom2ALT $p |- ( ph -> ( X .<_ Y <-> E! f f e. ( X H Y ) ) ) $=
    ( wbr cv wcel c1o cvv a1i c0 wne weu cen wceq ovex chom cfv prstchomval
    co wa csn cxp eqtr4d 1n0 ovconstbrd biimpa eqeng mpsyl euen1b sylib wex
    1oex euex n0 sylibr ovconstbrn0d biimpar sylan2 impbida ) AGHFMZBNGHDUH
    ZOZBUAZAVIUIZVJPUBMZVLVJQOVMVJPUCZVNGHDUDAVIVOAGHFDQPADCUEUFFPUJUKLACEF
    IJKUGULZPQOAVARZPSTAUMRZUNUOVJPQUPUQBVJURUSVLAVJSTZVIVLVKBUTVSVKBVBBVJV
    CVDAVIVSAGHFDQPVPVQVRVEVFVGVH $.
  $}

  ${
    oduoppcbas.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    oduoppcbas.h2 $e |- ( ph -> K e. Proset ) $.
    oduoppcbas.h3 $e |- ( ph -> D = ( ProsetToCat ` ( ODual ` K ) ) ) $.
    oduoppcbas.h4 $e |- O = ( oppCat ` C ) $.
    $( The dual of a preordered set and the opposite category have the same
       set of objects.  (Contributed by Zhi Wang, 22-Sep-2025.) $)
    oduoppcbas $p |- ( ph -> ( Base ` D ) = ( Base ` O ) ) $=
    ( cbs cfv codu cproset wcel eqid oduprs syl wceq odubas prstcbas eqcomd
    a1i oppcbas eqtrdi ) ACJKZBJKZEJKAUEBDFGADJKZUEAUGCDLKZHADMNUHMNGUHDUHO
    ZPQUGUHJKRAUGUHDUIUGOSUBTUATUFBEIUFOUCUD $.
  $}

  ${
    $d C x $.  $d C y $.  $d C z $.  $d K x $.  $d K y $.  $d K z $.
    $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    prstcprs.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcprs.h2 $e |- ( ph -> K e. Proset ) $.
    $( The category is a preordered set.  (Contributed by Zhi Wang,
       20-Sep-2024.) $)
    prstcprs $p |- ( ph -> C e. Proset ) $=
    ( vx.wal vy.tru vz cproset wcel cv cple cfv wa wral eqidd cprstc isprsd
    wbr cvv wi cbs prstcbas prstcleval fvex eqeltrdi bitr4d mpbird ) ABIJZC
    IJZEAUIFKZUKCLMZSUKGKZULSUMHKZULSNUKUNULSUANHCUBMZOGUOOFUOOUJAFUOGHBULT
    AUOBCDEAUOPZUCABCULDEAULPZUDABCQMTDCQUEUFRAFUOGHCULIUPUQERUGUH $.
  $}

  ${
    $d C y $.  $d K y $.  $d ph y $.
    prstcthin.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstcthin.h2 $e |- ( ph -> K e. Proset ) $.
    $( The preordered set is equipped with a thin category.  (Contributed
       by Zhi Wang, 20-Sep-2024.) $)
    prstcthin $p |- ( ph -> C e. ThinCat ) $=
    ( vy.tru cthinc wcel ccid cfv c0 wceq cple eqidd cnx cop csts cco cvv
    co cbs cmpt prstchomval chom c1o csn cxp ovex 0ex ccoid setsid prstcval
    mp2an fveq2d eqtr4id prstcprs prsthinc simpld ) ABGHBIJFBUAJZKUBLAUSFBB
    MJZAUSNABCUTDEAUTNZUCAKCOUDJCMJUEUFUGPZQTZORJKPQTZRJZBRJVCSHKSHKVELCVBQ
    UHUISKRSVCUJUKUMABVDRABCDEULUNUOVAABCDEUPUQUR $.
  $}

  ${
    $d C f $.  $d H f $.  $d X f $.  $d Y f $.  $d f ph $.
    prstchom2.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    prstchom2.h2 $e |- ( ph -> K e. Proset ) $.
    prstchom2.h3 $e |- ( ph -> .<_ = ( le ` C ) ) $.
    prstchom2.h4 $e |- ( ph -> H = ( Hom ` C ) ) $.
    prstchom2.h5 $e |- ( ph -> X e. ( Base ` C ) ) $.
    prstchom2.h6 $e |- ( ph -> Y e. ( Base ` C ) ) $.
    $( Hom-sets of the constructed category are dependent on the preorder.

       Note that prstchom.x and prstchom.y are redundant here due to our
       definition of ` ProsetToCat ` ( see ~ prstchom2ALT ).  However, this
       should not be assumed as it is definition-dependent.  Therefore, the
       two hypotheses are added for explicitness.  (Contributed by Zhi
       Wang, 21-Sep-2024.) $)
    prstchom2 $p |- ( ph -> ( X .<_ Y <-> E! f f e. ( X H Y ) ) ) $=
    ( wbr co c0 wne cv wcel weu prstchom cbs cfv prstcthin eqidd thincn0eu
    bitrd ) AGHFOGHDPZQRBSUITBUAACDEFGHIJKLMNUBACUCUDZBCDGHACEIJUEMNAUJUFLU
    GUH $.
  $}

  ${
    $d C x $.  $d C y $.  $d D x $.  $d D y $.  $d K x $.  $d K y $.
    $d O x $.  $d O y $.  $d U x $.  $d U y $.  $d V x $.  $d V y $.
    $d ph x $.  $d ph y $.  $d x y $.
    oduoppcciso.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    oduoppcciso.h2 $e |- ( ph -> K e. Proset ) $.
    oduoppcciso.h3 $e |- ( ph -> D = ( ProsetToCat ` ( ODual ` K ) ) ) $.
    oduoppcciso.h4 $e |- O = ( oppCat ` C ) $.
    oduoppcciso.h5 $e |- ( ph -> U e. V ) $.
    oduoppcciso.h6 $e |- ( ph -> D e. U ) $.
    oduoppcciso.h7 $e |- ( ph -> O e. U ) $.
    $( The dual of a preordered set and the opposite category are
       category-isomorphic.  Example 3.6(1) of [Adamek] p. 25.
       (Contributed by Zhi Wang, 22-Sep-2025.) $)
    oduoppcciso $p |- ( ph -> D ( ~=c ` ( CatCat ` U ) ) O ) $=
    ( cfv eqid wcel co c0 wceq vx.wal vy.tru cbs cid cres chom codu cproset
    ccatc oduprs syl prstcthin cthinc oppcthin wf1o f1oi oduoppcbas f1oeq3d
    mpbii cv wa wbr wne oduleg adantl cprstc adantr eqidd prstcleval simprl
    cple simprr prstchom oppcbas eqtr4di eleqtrd 3bitr3d necon4bid ad2antrl
    wb fvresi ad2antll oveq12d oppchom eqtrdi eqeq1d bitr4d thinccisod ) AU
    AUBDUIOZCUCOZFUCOZDUDWJUEZCUFOZFUFOZGCFWIPWJPWKPWMPWNPLMNACEUGOZJAEUHQZ
    WOUHQZIWOEWOPZUJZUKULABUMQFUMQABEHIULBFKUNUKAWJWJWLUOWJWKWLUOWJUPAWJWKW
    JWLABCEFHIJKUQZURUSAUAUTZWJQZUBUTZWJQZVAZVAZXAXCWMRZSTXCXABUFOZRZSTXAWL
    OZXCWLOZWNRZSTXFXGSXISXFXAXCWOVKOZVBZXCXAEVKOZVBZXGSVCXISVCXEXNXPVTAXAX
    CWOXMXOEWJWJWRXOPXMPVDVEXFCWMWOXMXAXCACWOVFOTXEJVGZXFWPWQAWPXEIVGZWSUKZ
    XFCWOXMXQXSXFXMVHVIXFWMVHAXBXDVJZAXBXDVLZVMXFBXHEXOXCXAABEVFOTXEHVGZXRX
    FBEXOYBXRXFXOVHVIXFXHVHXFXCWJBUCOZYAAWJYCTXEAWJWKYCWTYCBFKYCPVNVOVGZVPX
    FXAWJYCXTYDVPVMVQVRXFXLXISXFXLXAXCWNRXIXFXJXAXKXCWNXBXJXATAXDWJXAWAVSXD
    XKXCTAXBWJXCWAWBWCBXHFXAXCXHPKWDWEWFWGWH $.
  $}

  ${
    $d C x $.  $d C y $.  $d K x $.  $d K y $.  $d ph x $.  $d ph y $.
    $d x y $.
    postcposALT.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    postcposALT.h2 $e |- ( ph -> K e. Proset ) $.
    $( Alternate proof of ~ postcpos .  (Contributed by Zhi Wang,
       25-Sep-2024.)  (Proof modification is discouraged.)
       (New usage is discouraged.) $)
    postcposALT $p |- ( ph -> ( K e. Poset <-> C e. Poset ) ) $=
    ( vx.wal vy.tru cv cple cfv wbr wa cbs wral cpo wcel eqidd prstcle eqid
    wi weq prstcbas anbi12d imbi1d raleqbidvv cproset wb ispos2 syl 3bitr4d
    baib prstcprs ) AFHZGHZCIJZKZUNUMUOKZLZFGUAZTZGCMJZNZFVANZUMUNBIJZKZUNU
    MVDKZLZUSTZGBMJZNZFVINZCOPZBOPZAVBVJFVAVIAVABCDEAVAQUBZAUTVHGVAVIVNAURV
    GUSAUPVEUQVFABCUOUMUNDEAUOQZRABCUOUNUMDEVORUCUDUEUEACUFPZVLVCUGEVLVPVCF
    VAGCUOVASUOSUHUKUIABUFPZVMVKUGABCDEULVMVQVKFVIGBVDVISVDSUHUKUIUJ $.
  $}

  ${
    $d B x $.  $d B y $.  $d C x $.  $d C y $.  $d ph x $.  $d ph y $.
    $d x y $.
    postc.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    postc.h2 $e |- ( ph -> K e. Proset ) $.
    postc.h3 $e |- B = ( Base ` C ) $.
    $( The converted category is a poset iff no distinct objects are
       isomorphic.  (Contributed by Zhi Wang, 25-Sep-2024.) $)
    postc $p |- ( ph -> ( C e. Poset <-> A. x e. B A. y e. B ( x ( ~=c ` C ) y
      ->
  x = y ) ) ) $=
    ( wcel cv cfv wbr wa wceq wi wral cproset eqid co cple ccic wb prstcprs
    cpo ispos2 baib syl chom c0 wne cprstc adantr prstcthin simprl thinccic
    simprr eqidd cbs eleqtrdi prstchom anbi12d bitr4d imbi1d 2ralbidva ) AE
    UEJZBKZDKZEUALZMZVHVGVIMZNZVGVHOZPZDCQBCQZVGVHEUBLMZVMPZDCQBCQAERJZVFVO
    UCAEFGHUDVFVRVOBCDEVIIVISUFUGUHAVQVNBCCDAVGCJZVHCJZNZNZVPVLVMWBVPVGVHEU
    ILZTUJUKZVHVGWCTUJUKZNVLWBCEWCVGVHWBEFAEFULLOWAGUMZAFRJWAHUMZUNIAVSVTUO
    ZAVSVTUQZWCSUPWBVJWDVKWEWBEWCFVIVGVHWFWGWBVIURZWBWCURZWBVGCEUSLZWHIUTZW
    BVHCWLWIIUTZVAWBEWCFVIVHVGWFWGWJWKWNWMVAVBVCVDVEVC $.
  $}

  ${
    $d C x $.  $d C y $.  $d K x $.  $d K y $.  $d ph x $.  $d ph y $.
    $d x y $.
    postcpos.h1 $e |- ( ph -> C = ( ProsetToCat ` K ) ) $.
    postcpos.h2 $e |- ( ph -> K e. Proset ) $.
$(
    The following cannot be proved without using discouraged theorems such as
    ~ prstchomval .
  @( The correspondence between order dual and opposite category.  Example
     3.6(1) of [Adamek] p. 25.  (Contributed by Zhi Wang, XX-Sep-2025.) @)
  oduoppccom @p |- ( ProsetToCat o. ( ODual |` Proset ) )
                   = ( ODual o. ( oppCat o. ProsetToCat ) ) @=
    (  ) ? @.
$)
    $( The converted category is a poset iff the original proset is a
       poset.  (Contributed by Zhi Wang, 26-Sep-2024.) $)
    postcpos $p |- ( ph -> ( K e. Poset <-> C e. Poset ) ) $=
    ( vx.wal vy.tru cbs cfv cproset prstcprs eqidd prstcbas cv cple wb wcel
    wbr wa prstcle adantr pospropd ) AFCHIZGCBJJEABCDEKAUCLZAUCBCDEUDMAFNZG
    NZCOIZRUEUFBOIRPUEUCQUFUCQSABCUGUEUFDEAUGLTUAUB $.
  $}

  ${
    discbas.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( le ` ndx ) , ( _I |`
      B
  ) >. } $.
    discbas.h2 $e |- C = ( ProsetToCat ` K ) $.
    $( A discrete category (a category whose only morphisms are the
       identity morphisms) can be constructed for any base set.
       (Contributed by Zhi Wang, 20-Oct-2025.) $)
    discbas $p |- ( B e. V -> B = ( Base ` C ) ) $=
    ( wcel cprstc cfv wceq a1i cpo cproset resipos syl resiposbas prstcbas
    posprs ) ADGZABCBCHIJSFKSCLGCMGACDENCROACDEPQ $.
  $}

  ${
    discthin.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( le ` ndx ) , ( _I
      |`
  B ) >. } $.
    discthin.h2 $e |- C = ( ProsetToCat ` K ) $.
    $( A discrete category (a category whose only morphisms are the
       identity morphisms) is thin.  (Contributed by Zhi Wang,
       20-Oct-2025.) $)
    discthin $p |- ( B e. V -> C e. ThinCat ) $=
    ( wcel cprstc cfv wceq a1i cpo cproset resipos posprs syl prstcthin ) A
    DGZBCBCHIJRFKRCLGCMGACDENCOPQ $.
  $}

  ${
    $d B b $.  $d B x $.  $d C b $.  $d C x $.  $d K b $.  $d b x $.
    discsnterm.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( le ` ndx ) , ( _I
  |` B ) >. } $.
    discsnterm.h2 $e |- C = ( ProsetToCat ` K ) $.
    $( A discrete category (a category whose only morphisms are the
       identity morphisms) with a singlegon base is terminal.  Corollary of
       example 3.3(4)(c) of [Adamek] p. 24 and example 3.26(1) of [Adamek]
       p. 33.  (Contributed by Zhi Wang, 20-Oct-2025.) $)
    discsnterm $p |- ( E. x B = { x } -> C e. TermCat ) $=
    ( vb csn wceq wex cthinc wcel cbs cfv ctermc cab discsntermlem discthin
    cv cvv syl wb elex discbas eqeq1d exbidv 3syl ibi eqid istermc sylanbrc
    ) BASHZIZAJZCKLZCMNZULIZAJZCOLUNBGSULIAJGPZLZUOABGQZBCDUSEFRUAUNURUNUTB
    TLZUNURUBVABUSUCVBUMUQAVBBUPULBCDTEFUDUEUFUGUHAUPCUPUIUJUK $.
  $}

  ${
    $d a b $.  $d a c $.  $d a x $.  $d b c $.  $d b x $.  $d c x $.
    $( The base function restricted to the class of terminal categories
       maps the class of terminal categories onto the class of singletons.
       (Contributed by Zhi Wang, 20-Oct-2025.) $)
    basrestermcfo $p |- ( Base |` TermCat ) : TermCat -onto-> { b | E. x b = {
      x
  } } $=
    ( vc ctermc cbs cnx cfv cop cple cid cres cpr cprstc wceq wex wcel eqid
    va cv syl csn cab id termcbas discsntermlem basrestermcfolem discsnterm
    basfn discbas slotresfo ) DCEFEGRSZHFIGJUKKHLZMGZBSASUAZNAOBUBZRUHCSZDP
    ZUPEGZUNNAOURUOPUQAURUPUQUCURQUDAURBUETUKUOPUKUNNAOUMDPAUKBUFAUKUMULULQ
    ZUMQZUGTUKUMULUOUSUTUIUJ $.
  $}

  ${
    $d b x $.
    $( The class of all terminal categories is a proper class.  Therefore
       both the class of all thin categories and the class of all
       categories are proper classes.  Note that ~ snnex is equivalent to
       ` sngl _V e/ _V ` .  (Contributed by Zhi Wang, 20-Oct-2025.) $)
    termcnex $p |- TermCat e/ _V $=
    ( vb vx.wal ctermc csn wceq wex cab cbs cres snnex basrestermcfo fonex
    cv ) CAMBMDEBFAGHCIABJBAKL $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Totally ordered sets (tosets)
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    $( Extend class notation with the class of all tosets. $)
    ctos $a class Toset $.
  $}

  ${
    $d b f $.  $d b r $.  $d b x $.  $d b y $.  $d f r $.  $d f x $.
    $d f y $.  $d r x $.  $d r y $.  $d x y $.
    $( Define the class of totally ordered sets (tosets).  (Contributed by
       FL, 17-Nov-2014.) $)
    df-toset $a |- Toset = { f e. Poset | [. ( Base ` f ) / b ]. [. ( le ` f )
      /
  r ]. A. x e. b A. y e. b ( x r y \/ y r x ) } $.
  $}

  ${
    $d .<_ b $.  $d .<_ f $.  $d .<_ r $.  $d .<_ x $.  $d .<_ y $.
    $d B b $.  $d B f $.  $d B r $.  $d B x $.  $d B y $.  $d K b $.
    $d K f $.  $d K r $.  $d b f $.  $d b r $.  $d b x $.  $d b y $.
    $d f r $.  $d f x $.  $d f y $.  $d r x $.  $d r y $.  $d x y $.
    istos.h1 $e |- B = ( Base ` K ) $.
    istos.h2 $e |- .<_ = ( le ` K ) $.
    $( The predicate "is a toset".  (Contributed by FL, 17-Nov-2014.) $)
    istos $p |- ( K e. Toset <-> ( K e. Poset /\ A. x e. B A. y e. B ( x .<_ y
      \/
  y .<_ x ) ) ) $=
    ( vr vb cbvex4vw.vf cv wbr wo wral cple cfv wsbc cbs wceq wi ctos fveq2
    sbceq1d sbceqbid fvex wb wa eqtr breq orbi12d 2ralbidv raleq raleqbi1dv
    cpo sylan9bb syl expcom eqcoms ax-mp syl5com imp sbc2ie bitrdi df-toset
    ex elrab2 ) AKZCKZHKZLZVHVGVILZMZCIKZNAVMNZHJKZOPZQZIVORPZQZVGVHELZVHVG
    ELZMZCBNZABNZJDUNUAVODSZVSVNHDOPZQZIDRPZQWDWEVQWGIVRWHVODRUBWEVNHVPWFVO
    DOUBUCUDVNWDIWHWFHDRUEDOUEVMWHSZVIWFSZVNWDUFZBWHSWIWJWKTZTZFWMWHBWIWHBS
    ZWLWIWNUGVMBSZWJWKVMWHBUHEWFSWJWOWKTZTZGWQWFEWJWFESZWPWJWRUGVIESZWPVIWF
    EUHWSWOWKWSVNWBCVMNZAVMNWOWDWSVLWBAVMVMCWSVJVTVKWAVGVHVIEUIVHVGVIEUIUJU
    KWTWCAVMBWBCVMBULUMUOVEUPUQURUSUTUQURUSVAVBVCACJHIVDVF $.
  $}

  ${
    $d .< x $.  $d .< y $.  $d .<_ x $.  $d .<_ y $.  $d B x $.  $d B y $.
    $d K x $.  $d K y $.  $d x y $.
    tosso.h1 $e |- B = ( Base ` K ) $.
    tosso.h2 $e |- .<_ = ( le ` K ) $.
    tosso.h3 $e |- .< = ( lt ` K ) $.
    $( Write the totally ordered set structure predicate in terms of the
       proper class strict order predicate.  (Contributed by Mario
       Carneiro, 8-Feb-2015.) $)
    tosso $p |- ( K e. V -> ( K e. Toset <-> ( .< Or B /\ ( _I |` B ) C_ .<_ )
      )
  ) $=
    ( vx.wal vy.tru wcel cv wbr wo wral wa weq wb pleval2 bitri cpo wpo cid
    cres wss w3o ctos wor 3expb w3a equcom orbi2i bitrdi 3com23 df-3or or32
    orbi12d orordir bitr4di 2ralbidva pm5.32i pospo anbi1d istos df-so an32
    bitrid anbi1i 3bitr4g ) CEKZCUAKZILZJLZDMZVMVLDMZNZJAOIAOZPZABUBZUCAUDD
    UEZPZVLVMBMZIJQZVMVLBMZUFZJAOIAOZPZCUGKABUHZVTPZVRVKWFPVJWGVKVQWFVKVPWE
    IAAJVKVLAKZVMAKZPPZVPWBWCNZWDWCNZNZWEWLVNWMVOWNVKWJWKVNWMRABCDVLVMFGHSU
    IVKWJWKVOWNRZVKWKWJWPVKWKWJUJVOWDJIQZNWNABCDVMVLFGHSWQWCWDJIUKULUMUNUIU
    QWEWMWDNZWOWBWCWDUOWRWBWDNWCNWOWBWCWDUPWBWDWCURTTUSUTVAVJVKWAWFABCDEFGH
    VBVCVGIAJCDFGVDWIVSWFPZVTPWGWHWSVTIAJBVEVHVSWFVTVFTVI $.
  $}

  ${
    $d F x $.  $d F y $.  $d x y $.
    $( A Toset is a Poset.  (Contributed by Thierry Arnoux,
       20-Jan-2018.) $)
    tospos $p |- ( F e. Toset -> F e. Poset ) $=
    ( vx.wal vy.tru ctos wcel cpo cv cple cfv wbr wo cbs wral istos simplbi
    eqid ) ADEAFEBGZCGZAHIZJRQSJKCALIZMBTMBTCASTPSPNO $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d B x $.  $d B y $.  $d X x $.  $d X y $.
    $d Y y $.  $d x y $.
    tleile.h1 $e |- B = ( Base ` K ) $.
    tleile.h2 $e |- .<_ = ( le ` K ) $.
    $( In a Toset, any two elements are comparable.  (Contributed by
       Thierry Arnoux, 11-Feb-2018.) $)
    tleile $p |- ( ( K e. Toset /\ X e. B /\ Y e. B ) -> ( X .<_ Y \/ Y .<_ X )
      )
  $=
    ( vx.wal vy.tru ctos wcel w3a cv wbr wo wral wceq breq1 breq2 orbi12d
    simp2 simp3 cpo istos simprbi 3ad2ant1 rspc2va syl21anc ) BJKZDAKZEAKZL
    UJUKHMZIMZCNZUMULCNZOZIAPHAPZDECNZEDCNZOZUIUJUKUAUIUJUKUBUIUJUQUKUIBUCK
    UQHAIBCFGUDUEUFUPUTDUMCNZUMDCNZOHDEIAAULDQUNVAUOVBULDUMCRULDUMCSTUMEQVA
    URVBUSUMEDCSUMEDCRTUGUH $.
  $}

  ${
    tltnle.h1 $e |- B = ( Base ` K ) $.
    tltnle.h2 $e |- .<_ = ( le ` K ) $.
    tltnle.h3 $e |- .< = ( lt ` K ) $.
    $( In a Toset, "less than" is equivalent to the negation of the
       converse of "less than or equal to", see ~ pltnle .  (Contributed by
       Thierry Arnoux, 11-Feb-2018.) $)
    tltnle $p |- ( ( K e. Toset /\ X e. B /\ Y e. B ) -> ( X .< Y <-> -. Y .<_
      X
  ) ) $=
    ( ctos wcel w3a wbr wn wa cpo wb tospos pltval3 syl3an1 wo ibar bitr2di
    tleile pm5.61 syl bitrd ) CJKZEAKZFAKZLZEFBMZEFDMZFEDMZNZOZUOUHCPKUIUJU
    LUPQCRABCDEFGHISTUKUMUNUAZUPUOQACDEFGHUDUQUOUQUOOUPUQUOUBUMUNUEUCUFUG
    $.
  $}

  ${
    $( Extend class notation with poset zero. $)
    cp0 $a class 0. $.
  $}

  ${
    $( Extend class notation with poset unit. $)
    cp1 $a class 1. $.
  $}

  ${
    $( Define poset zero.  (Contributed by NM, 12-Oct-2011.) $)
    df-p0 $a |- 0. = ( p e. _V |-> ( ( glb ` p ) ` ( Base ` p ) ) ) $.
  $}

  ${
    $( Define poset unit.  (Contributed by NM, 22-Oct-2011.) $)
    df-p1 $a |- 1. = ( p e. _V |-> ( ( lub ` p ) ` ( Base ` p ) ) ) $.
  $}

  ${
    $d B p $.  $d G p $.  $d K p $.
    p0val.h1 $e |- B = ( Base ` K ) $.
    p0val.h2 $e |- G = ( glb ` K ) $.
    p0val.h3 $e |- .0. = ( 0. ` K ) $.
    $( Value of poset zero.  (Contributed by NM, 12-Oct-2011.) $)
    p0val $p |- ( K e. V -> .0. = ( G ` B ) ) $=
    ( vp wcel cvv cfv wceq elex cp0 cv cbs cglb fveq2 eqtr4di fveq12d df-p0
    fvex fvmpt eqtrid syl ) CDJCKJZEABLZMCDNUGECOLUHHICIPZQLZUIRLZLUHKOUICM
    ZUJAUKBULUKCRLBUICRSGTULUJCQLAUICQSFTUAIUBABUCUDUEUF $.
  $}

  ${
    $d B k $.  $d K k $.  $d U k $.
    p1val.h1 $e |- B = ( Base ` K ) $.
    p1val.h2 $e |- U = ( lub ` K ) $.
    p1val.h3 $e |- .1. = ( 1. ` K ) $.
    $( Value of poset zero.  (Contributed by NM, 22-Oct-2011.) $)
    p1val $p |- ( K e. V -> .1. = ( U ` B ) ) $=
    ( vk wcel cvv cfv wceq elex cp1 cv cbs club fveq2 eqtr4di fveq12d df-p1
    fvex fvmpt eqtrid syl ) DEJDKJZCABLZMDENUGCDOLUHHIDIPZQLZUIRLZLUHKOUIDM
    ZUJAUKBULUKDRLBUIDRSGTULUJDQLAUIDQSFTUAIUBABUCUDUEUF $.
  $}

  ${
    p0le.h1 $e |- B = ( Base ` K ) $.
    p0le.h2 $e |- G = ( glb ` K ) $.
    p0le.h3 $e |- .<_ = ( le ` K ) $.
    p0le.h4 $e |- .0. = ( 0. ` K ) $.
    p0le.h5 $e |- ( ph -> K e. V ) $.
    p0le.h6 $e |- ( ph -> X e. B ) $.
    p0le.h7 $e |- ( ph -> B e. dom G ) $.
    $( Any element is less than or equal to a poset's upper bound (if
       defined).  (Contributed by NM, 22-Oct-2011.)  (Revised by NM,
       13-Sep-2018.) $)
    p0le $p |- ( ph -> .0. .<_ X ) $=
    ( cfv wcel wceq p0val syl glble eqbrtrd ) AHBCPZGEADFQHUCRMBCDFHIJLSTAB
    BCDEFGIKJMONUAUB $.
  $}

  ${
    ple1.h1 $e |- B = ( Base ` K ) $.
    ple1.h2 $e |- U = ( lub ` K ) $.
    ple1.h3 $e |- .<_ = ( le ` K ) $.
    ple1.h4 $e |- .1. = ( 1. ` K ) $.
    ple1.h5 $e |- ( ph -> K e. V ) $.
    ple1.h6 $e |- ( ph -> X e. B ) $.
    ple1.h7 $e |- ( ph -> B e. dom U ) $.
    $( Any element is less than or equal to a poset's upper bound (if
       defined).  (Contributed by NM, 22-Oct-2011.)  (Revised by NM,
       13-Sep-2018.) $)
    ple1 $p |- ( ph -> X .<_ .1. ) $=
    ( cfv luble wcel wceq p1val syl breqtrrd ) AHBCPZDFABBCEFGHIKJMONQAEGRD
    UCSMBCDEGIJLTUAUB $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d F x $.  $d F y $.  $d F z $.
    $d x y $.  $d x z $.  $d y z $.
    $( The restriction of a Poset is a Poset.  (Contributed by Thierry
       Arnoux, 20-Jan-2018.) $)
    resspos $p |- ( ( F e. Poset /\ A e. V ) -> ( F |`s A ) e. Poset ) $=
    ( vx.wal vy.tru vz cpo wcel wa cress cvv cv cple cfv wbr wi wral ssralv
    eqid breq co w3a cbs ovexd wss cin ressbas inss2 eqsstrrdi adantl ispos
    wceq simprbi adantr ralimdv syld sylc wb ressle anbi12d imbi12d ralbidv
    imbi1d 3anbi123d 2ralbidv syl mpbid sylanbrc ) BGHZACHZIZBAJUAZKHDLZVMV
    LMNZOZVMELZVNOZVPVMVNOZIZVMVPULZPZVQVPFLZVNOZIZVMWBVNOZPZUBZFVLUCNZQZEW
    HQDWHQZVLGHVKBAJUDVKVMVMBMNZOZVMVPWKOZVPVMWKOZIZVTPZWMVPWBWKOZIZVMWBWKO
    ZPZUBZFWHQZEWHQZDWHQZWJVKWHBUCNZUEZXAFXEQZEXEQZDXEQZXDVJXFVIVJWHAXEUFXE
    AXEVLCBVLSZXESZUGAXEUHUIUJVIXIVJVIBKHXIDXEEFBWKXKWKSZUKUMUNXFXIXCDXEQXD
    XFXHXCDXEXFXHXBEXEQXCXFXGXBEXEXAFWHXERUOXBEWHXERUPUOXCDWHXERUPUQVKWKVNU
    LZXDWJURVJXMVIABWKCVLXJXLUSUJXMXBWIDWHWHEXMXAWGFWHXMWLVOWPWAWTWFVMVMWKV
    NTXMWOVSVTXMWMVQWNVRVMVPWKVNTZVPVMWKVNTUTVCXMWRWDWSWEXMWMVQWQWCXNVPWBWK
    VNTUTVMWBWKVNTVAVDVBVEVFVGDWHEFVLVNWHSVNSUKVH $.
  $}

  ${
    $d A x $.  $d A y $.  $d F x $.  $d F y $.  $d V x $.  $d V y $.
    $d x y $.
    $( The restriction of a Toset is a Toset.  (Contributed by Thierry
       Arnoux, 20-Jan-2018.) $)
    resstos $p |- ( ( F e. Toset /\ A e. V ) -> ( F |`s A ) e. Toset ) $=
    ( vx.wal vy.tru ctos wcel cpo cv cple cfv wbr wo wral eqid adantl istos
    cbs ssralv breqd wa cress co tospos resspos sylan wss cin ressbas inss2
    eqsstrrdi simprbi adantr ralimdv syld sylc wb orbi12d 2ralbidv sylanbrc
    ressle mpbid ) BFGZACGZUAZBAUBUCZHGZDIZEIZVFJKZLZVIVHVJLZMZEVFRKZNDVNNZ
    VFFGVCBHGZVDVGBUDABCUEUFVEVHVIBJKZLZVIVHVQLZMZEVNNZDVNNZVOVEVNBRKZUGZVT
    EWCNZDWCNZWBVDWDVCVDVNAWCUHWCAWCVFCBVFOZWCOZUIAWCUJUKPVCWFVDVCVPWFDWCEB
    VQWHVQOZQULUMWDWFWEDVNNWBWEDVNWCSWDWEWADVNVTEVNWCSUNUOUPVDWBVOUQVCVDVTV
    MDVNVNEVDVRVKVSVLVDVQVJVHVIABVQCVFWGWIVAZTVDVQVJVIVHWJTURUSPVBDVNEVFVJV
    NOVJOQUT $.
  $}

  ${
    $d K x $.  $d K y $.  $d x y $.
    odutos.h1 $e |- D = ( ODual ` K ) $.
    $( Being a toset is a self-dual property.  (Contributed by Thierry
       Arnoux, 13-Sep-2018.) $)
    odutos $p |- ( K e. Toset -> D e. Toset ) $=
    ( vx.wal vy.tru ctos wcel cpo cv cple cfv ccnv wbr cbs wral tospos eqid
    wo vex brcnv odupos syl w3a tleile orbi12i sylibr 3com23 3expb oduleval
    ralrimivva odubas istos sylanbrc ) BFGZAHGZDIZEIZBJKZLZMZUQUPUSMZRZEBNK
    ZODVCOAFGUNBHGUOBPABCUAUBUNVBDVCVCEUNUPVCGZUQVCGZVBUNVEVDVBUNVEVDUCUQUP
    URMZUPUQURMZRVBVCBURUQUPVCQZURQZUDUTVFVAVGUPUQURDSZESZTUQUPURVKVJTUEUFU
    GUHUJDVCEAUSVCABCVHUKAURBCVIUIULUM $.
  $}

  ${
    trleile.h1 $e |- B = ( Base ` K ) $.
    trleile.h2 $e |- .<_ = ( ( le ` K ) i^i ( B X. B ) ) $.
    $( In a Toset, two elements must compare.  (Contributed by Thierry
       Arnoux, 12-Sep-2018.) $)
    trleile $p |- ( ( K e. Toset /\ X e. B /\ Y e. B ) -> ( X .<_ Y \/ Y .<_ X
      )
  ) $=
    ( ctos wcel w3a wbr wo wb wa brxp sylibr brin rbaib syl breqi cple eqid
    cfv cxp cin tleile 3simpc ancomd orbi12d mpbird orbi12i ) BHIZDAIZEAIZJ
    ZDEBUAUCZAAUDZUEZKZEDURKZLZDECKZEDCKZLUOVADEUPKZEDUPKZLABUPDEFUPUBUFUOU
    SVDUTVEUODEUQKZUSVDMUOUMUNNVFULUMUNUGZDEAAOPUSVDVFDEUPUQQRSUOEDUQKZUTVE
    MUOUNUMNVHUOUMUNVGUHEDAAOPUTVEVHEDUPUQQRSUIUJVBUSVCUTDECURGTEDCURGTUKP
    $.
  $}

  ${
    tlt2.h1 $e |- B = ( Base ` K ) $.
    tlt2.h2 $e |- .<_ = ( le ` K ) $.
    tlt2.h3 $e |- .< = ( lt ` K ) $.
    $( In a Toset, two elements must compare.  (Contributed by Thierry
       Arnoux, 13-Apr-2018.) $)
    tlt2 $p |- ( ( K e. Toset /\ X e. B /\ Y e. B ) -> ( X .<_ Y \/ Y .< X ) )
      $=
    ( ctos wcel w3a wbr wo wn exmidd wb tltnle 3com23 orbi2d mpbird ) CJKZE
    AKZFAKZLZEFDMZFEBMZNUFUFOZNUEUFPUEUGUHUFUBUDUCUGUHQABCDFEGHIRSTUA $.
  $}

  ${
    tlt3.h1 $e |- B = ( Base ` K ) $.
    tlt3.h2 $e |- .< = ( lt ` K ) $.
    $( In a Toset, two elements must compare strictly, or be equal.
       (Contributed by Thierry Arnoux, 13-Apr-2018.) $)
    tlt3 $p |- ( ( K e. Toset /\ X e. B /\ Y e. B ) -> ( X = Y \/ X .< Y \/ Y
      .<
  X ) ) $=
    ( ctos wcel w3a wceq wbr wo w3o cple cfv eqid tlt2 cpo wb pleval2 orcom
    tospos bitrdi syl3an1 orbi1d mpbid df-3or sylibr ) CHIZDAIZEAIZJZDEKZDE
    BLZMZEDBLZMZUNUOUQNUMDECOPZLZUQMURABCUSDEFUSQZGRUMUTUPUQUJCSIZUKULUTUPT
    CUCVBUKULJUTUOUNMUPABCUSDEFVAGUAUOUNUBUDUEUFUGUNUOUQUHUI $.
  $}

  ${
    $d .< a $.  $d .< b $.  $d .< c $.  $d .< d $.  $d A a $.  $d A b $.
    $d A c $.  $d A d $.  $d B a $.  $d B b $.  $d B c $.  $d B d $.
    $d K a $.  $d K b $.  $d K c $.  $d a b $.  $d a c $.  $d a d $.
    $d a ph $.  $d b c $.  $d b d $.  $d b ph $.  $d c d $.  $d c ph $.
    toslublem.h1 $e |- B = ( Base ` K ) $.
    toslublem.h2 $e |- .< = ( lt ` K ) $.
    toslublem.h3 $e |- ( ph -> K e. Toset ) $.
    toslublem.h4 $e |- ( ph -> A C_ B ) $.
    toslublem.h5 $e |- .<_ = ( le ` K ) $.
    $( Lemma for ~ toslub and ~ xrsclat .  (Contributed by Thierry Arnoux,
       17-Feb-2018.)  (Revised by NM, 15-Sep-2018.) $)
    toslublem $p |- ( ( ph /\ a e. B ) -> ( ( A. b e. A b .<_ a /\ A. c e. B (
      A.
  b e. A b .<_ c -> a .<_ c ) ) <-> ( A. b e. A -. a .< b /\ A. b e. B ( b .< a
  -> E. d e. A b .< d ) ) ) ) $=
    ( wcel wa wbr wral wn cv wi wrex ctos ad2antrr simplr wss adantr sselda
    tltnle syl3anc con2bid ralbidva simpr sseldd syl3an1 3expa syldan breq2
    wb weq notbid cbvralvw ralnex bitri bitrdi adantlr imbi12d con34b breq1
    bitr4di rexbidv anbi12d ) AGUAZCPZQZHUAZVNFRZHBSVNVQDRZTZHBSVQIUAZFRZHB
    SZVNWAFRZUBZICSZVQVNDRZVQJUAZDRZJBUCZUBZHCSZVPVRVTHBVPVQBPZQZVSVRWNEUDP
    ZVOVQCPZVSVRTUTAWOVOWMMUEAVOWMUFVPBCVQABCUGZVONUHUICDEFVNVQKOLUJUKULUMV
    PWFWAVNDRZWAWHDRZJBUCZUBZICSWLVPWEXAICVPWACPZQZWEWTTZWRTZUBXAXCWCXDWDXE
    AXBWCXDUTVOAXBQZWCWAVQDRZTZHBSZXDXFWBXHHBXFWMWPWBXHUTXFWMQBCVQAWQXBWMNU
    EXFWMUNUOXFWPQXGWBAXBWPXGWBTUTZAWOXBWPXJMCDEFWAVQKOLUJUPUQULURUMXIWSTZJ
    BSXDXHXKHBJHJVAXGWSVQWHWADUSVBVCWSJBVDVEVFVGXCWRWDXCWOXBVOWRWDTUTAWOVOX
    BMUEVPXBUNAVOXBUFCDEFWAVNKOLUJUKULVHWRWTVIVKUMWKXAHCIHIVAZWGWRWJWTVQWAV
    NDVJXLWIWSJBVQWAWHDVJVLVHVCVKVM $.
  $}

  ${
    $d .< a $.  $d .< b $.  $d .< c $.  $d .< d $.  $d A a $.  $d A b $.
    $d A c $.  $d A d $.  $d B a $.  $d B b $.  $d B c $.  $d B d $.
    $d K a $.  $d K b $.  $d K c $.  $d a b $.  $d a c $.  $d a d $.
    $d a ph $.  $d b c $.  $d b d $.  $d b ph $.  $d c d $.  $d c ph $.
    toslub.h1 $e |- B = ( Base ` K ) $.
    toslub.h2 $e |- .< = ( lt ` K ) $.
    toslub.h3 $e |- ( ph -> K e. Toset ) $.
    toslub.h4 $e |- ( ph -> A C_ B ) $.
    $( In a toset, the lowest upper bound ` lub ` , defined for partial
       orders is the supremum, ` sup ( A , B , .< ) ` , defined for total
       orders.  (these are the set.mm definitions: lowest upper bound and
       supremum are normally synonymous).  Note that those two values are
       also equal if such a supremum does not exist: in that case, both are
       equal to the empty set.  (Contributed by Thierry Arnoux,
       15-Feb-2018.)  (Revised by Thierry Arnoux, 24-Sep-2018.) $)
    toslub $p |- ( ph -> ( ( lub ` K ) ` A ) = sup ( A , B , .< ) ) $=
    ( vb va vc vd cv cfv wbr wral wi wa ctos cple crio wrex club riotabidva
    wn csup eqid toslublem biid lubval wcel wor wceq cid cres wss tosso ibi
    simpld id supval2 3syl 3eqtr4d ) AJNZKNZEUAOZPJBQVELNZVGPJBQVFVHVGPRLCQ
    SZKCUBVFVEDPUFJBQVEVFDPVEMNDPMBUCRJCQSZKCUBZBEUDOZOBCDUGZAVIVJKCABCDEVG
    KJLMFGHIVGUHZUIUEAVIKCJLBVLEVGTFVNVLUHVIUJHIUKAETULZCDUMZVMVKUNHVOVPUOC
    UPVGUQZVOVPVQSCDEVGTFVNGURUSUTVPKCBJMDVPVAVBVCVD $.
  $}

  ${
    $d .< a $.  $d .< b $.  $d .< c $.  $d .< d $.  $d A a $.  $d A b $.
    $d A c $.  $d A d $.  $d B a $.  $d B b $.  $d B c $.  $d B d $.
    $d K a $.  $d K b $.  $d K c $.  $d a b $.  $d a c $.  $d a d $.
    $d a ph $.  $d b c $.  $d b d $.  $d b ph $.  $d c d $.  $d c ph $.
    tosglblem.h1 $e |- B = ( Base ` K ) $.
    tosglblem.h2 $e |- .< = ( lt ` K ) $.
    tosglblem.h3 $e |- ( ph -> K e. Toset ) $.
    tosglblem.h4 $e |- ( ph -> A C_ B ) $.
    tosglblem.h5 $e |- .<_ = ( le ` K ) $.
    $( Lemma for ~ tosglb and ~ xrsclat .  (Contributed by Thierry Arnoux,
       17-Feb-2018.)  (Revised by NM, 15-Sep-2018.) $)
    tosglblem $p |- ( ( ph /\ a e. B ) -> ( ( A. b e. A a .<_ b /\ A. c e. B (
      A.
  b e. A c .<_ b -> c .<_ a ) ) <-> ( A. b e. A -. a `' .< b /\ A. b e. B ( b
  `' .< a -> E. d e. A b `' .< d ) ) ) ) $=
    ( wcel wa wbr wral wn cv wi wrex ccnv ad2antrr wss adantr sselda simplr
    ctos tltnle syl3anc con2bid ralbidva simpr sseldd syl3an1 3com23 syldan
    wb 3expa weq breq1 notbid cbvralvw ralnex bitrdi adantlr imbi12d con34b
    bitri bitr4di breq2 rexbidv anbi12d brcnv notbii ralbii imbi12i anbi12i
    vex rexbii ) AGUAZCPZQZWCHUAZFRZHBSZIUAZWFFRZHBSZWIWCFRZUBZICSZQWFWCDRZ
    TZHBSZWCWFDRZJUAZWFDRZJBUCZUBZHCSZQWCWFDUDZRZTZHBSZWFWCXDRZWFWSXDRZJBUC
    ZUBZHCSZQWEWHWQWNXCWEWGWPHBWEWFBPZQZWOWGXNEUJPZWFCPZWDWOWGTUTAXOWDXMMUE
    WEBCWFABCUFZWDNUGUHAWDXMUICDEFWFWCKOLUKULUMUNWEWNWCWIDRZWSWIDRZJBUCZUBZ
    ICSXCWEWMYAICWEWICPZQZWMXTTZXRTZUBYAYCWKYDWLYEAYBWKYDUTWDAYBQZWKWFWIDRZ
    TZHBSZYDYFWJYHHBYFXMXPWJYHUTYFXMQBCWFAXQYBXMNUEYFXMUOUPYFXPQYGWJAYBXPYG
    WJTUTZAXPYBYJAXOXPYBYJMCDEFWFWIKOLUKUQURVAUMUSUNYIXSTZJBSYDYHYKHBJHJVBY
    GXSWFWSWIDVCVDVEXSJBVFVKVGVHYCXRWLYCXOWDYBXRWLTUTAXOWDYBMUEAWDYBUIWEYBU
    OCDEFWCWIKOLUKULUMVIXRXTVJVLUNXBYAHCIHIVBZWRXRXAXTWFWIWCDVMYLWTXSJBWFWI
    WSDVMVNVIVEVLVOXGWQXLXCXFWPHBXEWOWCWFDGWAZHWAZVPVQVRXKXBHCXHWRXJXAWFWCD
    YNYMVPXIWTJBWFWSDYNJWAVPWBVSVRVTVL $.
  $}

  ${
    $d .< a $.  $d .< b $.  $d .< c $.  $d .< d $.  $d A a $.  $d A b $.
    $d A c $.  $d A d $.  $d B a $.  $d B b $.  $d B c $.  $d B d $.
    $d K a $.  $d K b $.  $d K c $.  $d a b $.  $d a c $.  $d a d $.
    $d a ph $.  $d b c $.  $d b d $.  $d b ph $.  $d c d $.  $d c ph $.
    tosglb.h1 $e |- B = ( Base ` K ) $.
    tosglb.h2 $e |- .< = ( lt ` K ) $.
    tosglb.h3 $e |- ( ph -> K e. Toset ) $.
    tosglb.h4 $e |- ( ph -> A C_ B ) $.
    $( Same theorem as ~ toslub , for infinimum.  (Contributed by Thierry
       Arnoux, 17-Feb-2018.)  (Revised by AV, 28-Sep-2020.) $)
    tosglb $p |- ( ph -> ( ( glb ` K ) ` A ) = inf ( A , B , .< ) ) $=
    ( va vb vc vd cfv cv wbr wral wi wa ctos cglb ccnv csup cinf riotabidva
    cple crio wn wrex eqid tosglblem biid glbval wcel wor wceq cid cres wss
    tosso ibi simpld cnvso sylib id supval2 3eqtr4d df-inf eqcomi a1i eqtrd
    3syl ) ABEUANZNZBCDUBZUCZBCDUDZAJOZKOZEUFNZPKBQLOZVSVTPKBQWAVRVTPRLCQSZ
    JCUGVRVSVOPUHKBQVSVRVOPVSMOVOPMBUIRKCQSZJCUGZVNVPAWBWCJCABCDEVTJKLMFGHI
    VTUJZUKUEAWBJCKLBVMEVTTFWEVMUJWBULHIUMAETUNZCVOUOZVPWDUPHWFCDUOZWGWFWHU
    QCURVTUSZWFWHWISCDEVTTFWEGUTVAVBCDVCVDWGJCBKMVOWGVEVFVLVGVPVQUPAVQVPBCD
    VHVIVJVK $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Lattices
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Lattice operations and basic properties
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d .\/ x $.  $d .\/ y $.  $d B x $.  $d B y $.  $d ph x $.  $d ph y $.
    $d x y $.
    joindm2.h1 $e |- B = ( Base ` K ) $.
    joindm2.h2 $e |- ( ph -> K e. V ) $.
    joindm2.h3 $e |- U = ( lub ` K ) $.
    joindm2.h4 $e |- .\/ = ( join ` K ) $.
    $( The join of any two elements always exists iff all unordered pairs
       have LUB. (Contributed by Zhi Wang, 25-Sep-2024.) $)
    joindm2 $p |- ( ph -> ( dom .\/ = ( B X. B ) <-> A. x e. B A. y e. B { x ,
      y
  } e. dom U ) ) $=
    ( cdm wss cv wcel wal wb a1i cvv cxp wceq cop wi cpr wral joindmss eqss
    baib syl wrel relxp ssrel wa opelxp vex joindef imbi12d 2albidv bitr4di
    mp1i r2al 3bitrd ) AFMZCCUAZUBZVEVDNZBOZDOZUCZVEPZVJVDPZUDZDQBQZVHVIUEE
    MPZDCUFBCUFZAVDVENZVFVGRACFGHILJUGVFVQVGVDVEUHUIUJVEUKVGVNRACCULBVEVDDU
    MVAAVNVHCPVICPUNZVOUDZDQBQVPAVMVSBDAVKVRVLVOVKVRRAVHVICCUOSAEFGHTVHVITK
    LJVHTPABUPSVITPADUPSUQURUSVOBCCDVBUTVC $.
  $}

  ${
    $d .<_ v $.  $d .\/ w $.  $d .\/ x $.  $d .\/ y $.  $d .\/ z $.
    $d B w $.  $d B x $.  $d B y $.  $d B z $.  $d K v $.  $d K w $.
    $d K z $.  $d ph x $.  $d ph y $.  $d v w $.  $d v x $.  $d v y $.
    $d v z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.
    $d y z $.
    joindm3.h1 $e |- B = ( Base ` K ) $.
    joindm3.h2 $e |- ( ph -> K e. V ) $.
    joindm3.h3 $e |- U = ( lub ` K ) $.
    joindm3.h4 $e |- .\/ = ( join ` K ) $.
    joindm3.h5 $e |- .<_ = ( le ` K ) $.
    $( The join of any two elements always exists iff all unordered pairs
       have LUB (expanded version).  (Contributed by Zhi Wang,
       25-Sep-2024.) $)
    joindm3 $p |- ( ph -> ( dom .\/ = ( B X. B ) <-> A. x e. B A. y e. B E! z
      e.
  B ( ( x .<_ z /\ y .<_ z ) /\ A. w e. B ( ( x .<_ w /\ y .<_ w ) -> z .<_ w )
  ) ) ) $=
    ( vv wral wbr wa cdm cxp wceq cv cpr wcel wi wreu joindm2 wss wb simprl
    simprr prssd biid lubeldm baibd syldan adantr joinval2lem reubidv bitrd
    adantl 2ralbidva ) AHUACCUBUCBUDZDUDZUEZGUAUFZDCRBCRVEEUDZJSVFVIJSTVEFU
    DZJSVFVJJSTVIVJJSZUGFCRTZECUHZDCRBCRABCDGHIKLMNOUIAVHVMBCCDAVECUFZVFCUF
    ZTZTZVHQUDZVIJSQVGRVRVJJSQVGRVKUGFCRTZECUHZVMAVPVGCUJZVHVTUKVQVEVFCAVNV
    OULZAVNVOUMZUNAVHWAVTAVSECQFVGGIJKLPNVSUOMUPUQURVPVTVMUKAVPVSVLECVQECQF
    HIJKVEVFLPOAIKUFVPMUSWBWCUTVAVCVBVDVB $.
  $}

  ${
    $d ./\ x $.  $d ./\ y $.  $d B x $.  $d B y $.  $d ph x $.  $d ph y $.
    $d x y $.
    meetdm2.h1 $e |- B = ( Base ` K ) $.
    meetdm2.h2 $e |- ( ph -> K e. V ) $.
    meetdm2.h3 $e |- G = ( glb ` K ) $.
    meetdm2.h4 $e |- ./\ = ( meet ` K ) $.
    $( The meet of any two elements always exists iff all unordered pairs
       have GLB. (Contributed by Zhi Wang, 25-Sep-2024.) $)
    meetdm2 $p |- ( ph -> ( dom ./\ = ( B X. B ) <-> A. x e. B A. y e. B { x ,
      y
  } e. dom G ) ) $=
    ( cdm wss cv wcel wal wb a1i cvv cxp wceq cop wi cpr wral meetdmss eqss
    baib syl wrel relxp ssrel wa opelxp vex meetdef imbi12d 2albidv bitr4di
    mp1i r2al 3bitrd ) AGMZCCUAZUBZVEVDNZBOZDOZUCZVEPZVJVDPZUDZDQBQZVHVIUEE
    MPZDCUFBCUFZAVDVENZVFVGRACFGHILJUGVFVQVGVDVEUHUIUJVEUKVGVNRACCULBVEVDDU
    MVAAVNVHCPVICPUNZVOUDZDQBQVPAVMVSBDAVKVRVLVOVKVRRAVHVICCUOSAEFGHTVHVITK
    LJVHTPABUPSVITPADUPSUQURUSVOBCCDVBUTVC $.
  $}

  ${
    $d ./\ w $.  $d ./\ x $.  $d ./\ y $.  $d ./\ z $.  $d .<_ v $.
    $d B w $.  $d B x $.  $d B y $.  $d B z $.  $d K v $.  $d K w $.
    $d K z $.  $d ph x $.  $d ph y $.  $d v w $.  $d v x $.  $d v y $.
    $d v z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.
    $d y z $.
    meetdm3.h1 $e |- B = ( Base ` K ) $.
    meetdm3.h2 $e |- ( ph -> K e. V ) $.
    meetdm3.h3 $e |- G = ( glb ` K ) $.
    meetdm3.h4 $e |- ./\ = ( meet ` K ) $.
    meetdm3.h5 $e |- .<_ = ( le ` K ) $.
    $( The meet of any two elements always exists iff all unordered pairs
       have GLB (expanded version).  (Contributed by Zhi Wang,
       25-Sep-2024.) $)
    meetdm3 $p |- ( ph -> ( dom ./\ = ( B X. B ) <-> A. x e. B A. y e. B E! z
      e.
  B ( ( z .<_ x /\ z .<_ y ) /\ A. w e. B ( ( w .<_ x /\ w .<_ y ) -> w .<_ z )
  ) ) ) $=
    ( vv wral wbr wa cdm cxp wceq cv cpr wcel wi wreu meetdm2 wss wb simprl
    simprr prssd biid glbeldm baibd syldan adantr meetval2lem reubidv bitrd
    adantl 2ralbidva ) AJUACCUBUCBUDZDUDZUEZGUAUFZDCRBCREUDZVEISVIVFISTFUDZ
    VEISVJVFISTVJVIISZUGFCRTZECUHZDCRBCRABCDGHJKLMNOUIAVHVMBCCDAVECUFZVFCUF
    ZTZTZVHVIQUDZISQVGRVJVRISQVGRVKUGFCRTZECUHZVMAVPVGCUJZVHVTUKVQVEVFCAVNV
    OULZAVNVOUMZUNAVHWAVTAVSECQFVGGHIKLPNVSUOMUPUQURVPVTVMUKAVPVSVLECVQECQF
    HIJKVEVFLPOAHKUFVPMUSWBWCUTVAVCVBVDVB $.
  $}

  ${
    posjidm.h1 $e |- B = ( Base ` K ) $.
    posjidm.h2 $e |- .\/ = ( join ` K ) $.
    $( Poset join is idempotent. ~ latjidm could be shortened by this.
       (Contributed by Zhi Wang, 27-Sep-2024.) $)
    posjidm $p |- ( ( K e. Poset /\ X e. B ) -> ( X .\/ X ) = X ) $=
    ( cpo wcel wa cpr club cfv eqid simpl simpr joinval cple posref eqidd
    co lubpr eqtrd ) CGHZDAHZIZDDBTDDJZCKLZLDUEUGBCGADDAUGMZFUCUDNZUCUDOZUJ
    PUEAUFUGCCQLZDDUIEUJUJUKMZACUKDEULRUEUFSUHUAUB $.
  $}

  ${
    posmidm.h1 $e |- B = ( Base ` K ) $.
    posmidm.h2 $e |- ./\ = ( meet ` K ) $.
    $( Poset meet is idempotent. ~ latmidm could be shortened by this.
       (Contributed by Zhi Wang, 27-Sep-2024.) $)
    posmidm $p |- ( ( K e. Poset /\ X e. B ) -> ( X ./\ X ) = X ) $=
    ( cpo wcel wa cpr cglb cfv eqid simpl simpr meetval cple posref eqidd
    co glbpr eqtrd ) BGHZDAHZIZDDCTDDJZBKLZLDUEUGBCGADDAUGMZFUCUDNZUCUDOZUJ
    PUEAUFUGBBQLZDDUIEUJUJUKMZABUKDEULRUEUFSUHUAUB $.
  $}

  ${
    $( Extend class notation with the class of all lattices. $)
    clat $a class Lat $.
  $}

  ${
    $( Define the class of all lattices.  A lattice is a poset in which the
       join and meet of any two elements always exists.  (Contributed by
       NM, 18-Oct-2012.)  (Revised by NM, 12-Sep-2018.) $)
    df-lat $a |- Lat = { p e. Poset | ( dom ( join ` p ) = ( ( Base ` p ) X. (
  Base ` p ) ) /\ dom ( meet ` p ) = ( ( Base ` p ) X. ( Base ` p ) ) ) } $.
  $}

  ${
    $d ./\ l $.  $d .\/ l $.  $d B l $.  $d K l $.
    islat.h1 $e |- B = ( Base ` K ) $.
    islat.h2 $e |- .\/ = ( join ` K ) $.
    islat.h3 $e |- ./\ = ( meet ` K ) $.
    $( The predicate "is a lattice".  (Contributed by NM, 18-Oct-2012.)
       (Revised by NM, 12-Sep-2018.) $)
    islat $p |- ( K e. Lat <-> ( K e. Poset /\ ( dom .\/ = ( B X. B ) /\ dom
      ./\
  = ( B X. B ) ) ) ) $=
    ( vl cjn cfv cdm cbs cxp wceq cmee wa fveq2 eqtr4di dmeqd eqeq12d clat
    cv cpo sqxpeqd anbi12d df-lat elrab2 ) HUBZIJZKZUHLJZUKMZNZUHOJZKZULNZP
    BKZAAMZNZDKZURNZPHCUCUAUHCNZUMUSUPVAVBUJUQULURVBUIBVBUICIJBUHCIQFRSVBUK
    AVBUKCLJAUHCLQERUDZTVBUOUTULURVBUNDVBUNCOJDUHCOQGRSVCTUEHUFUG $.
  $}

  ${
    odulatb.h1 $e |- D = ( ODual ` O ) $.
    $( Being a lattice is self-dual.  (Contributed by Stefan O'Rear,
       29-Jan-2015.) $)
    odulatb $p |- ( O e. V -> ( O e. Lat <-> D e. Lat ) ) $=
    ( wcel cpo cjn cfv cdm cbs cxp wceq cmee wa clat oduposb wb ancom islat
    eqid a1i anbi12d odubas odujoin odumeet 3bitr4g ) BCEZBFEZBGHZIBJHZUJKZ
    LZBMHZIUKLZNZNAFEZUNULNZNBOEAOEUGUHUPUOUQABCDPUOUQQUGULUNRUAUBUJUIBUMUJ
    TZUITZUMTZSUJUMAUIUJABDURUCAUMBDUTUDAUIBDUSUESUF $.
  $}

  ${
    odulat.h1 $e |- D = ( ODual ` O ) $.
    $( Being a lattice is self-dual.  (Contributed by Stefan O'Rear,
       29-Jan-2015.) $)
    odulat $p |- ( O e. Lat -> D e. Lat ) $=
    ( clat wcel odulatb ibi ) BDEADEABDCFG $.
  $}

  ${
    latcl2.h1 $e |- B = ( Base ` K ) $.
    latcl2.h2 $e |- .\/ = ( join ` K ) $.
    latcl2.h3 $e |- ./\ = ( meet ` K ) $.
    latcl2.h4 $e |- ( ph -> K e. Lat ) $.
    latcl2.h5 $e |- ( ph -> X e. B ) $.
    latcl2.h6 $e |- ( ph -> Y e. B ) $.
    $( The join and meet of any two elements exist.  (Contributed by NM,
       14-Sep-2018.) $)
    latcl2 $p |- ( ph -> ( <. X , Y >. e. dom .\/ /\ <. X , Y >. e. dom ./\ ) )
  $=
    ( cop cdm wcel cxp wceq wa eleqtrrd opelxpd islat sylib simprld simprrd
    cpo clat jca ) AFGNZCOZPUIEOZPAUIBBQZUJAFGBBLMUAZADUFPZUJULRZUKULRZADUG
    PUNUOUPSSKBCDEHIJUBUCZUDTAUIULUKUMAUNUOUPUQUETUH $.
  $}

  ${
    latlem.h1 $e |- B = ( Base ` K ) $.
    latlem.h2 $e |- .\/ = ( join ` K ) $.
    latlem.h3 $e |- ./\ = ( meet ` K ) $.
    $( Lemma for lattice properties.  (Contributed by NM, 14-Sep-2011.) $)
    latlem $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( ( X .\/ Y ) e. B /\ (
      X
  ./\ Y ) e. B ) ) $=
    ( clat wcel w3a co simp1 cdm wceq wa sylbi 3ad2ant1 eleqtrrd cop simprl
    simp2 simp3 cxp opelxpi 3adant1 cpo islat joincl simprr meetcl jca ) CJ
    KZEAKZFAKZLZEFBMAKEFDMAKUQABCJEFGHUNUOUPNZUNUOUPUCZUNUOUPUDZUQEFUAZAAUE
    ZBOZUOUPVAVBKUNEFAAUFUGZUNUOVCVBPZUPUNCUHKZVEDOZVBPZQQZVEABCDGHIUIZVFVE
    VHUBRSTUJUQACDJEFGIURUSUTUQVAVBVGVDUNUOVHUPUNVIVHVJVFVEVHUKRSTULUM $.
  $}

  ${
    $( A lattice is a poset.  (Contributed by NM, 17-Sep-2011.) $)
    latpos $p |- ( K e. Lat -> K e. Poset ) $=
    ( clat wcel cpo cjn cfv cdm cbs cxp wceq cmee wa eqid islat simplbi ) A
    BCADCAEFZGAHFZQIZJAKFZGRJLQPASQMPMSMNO $.
  $}

  ${
    latjcl.h1 $e |- B = ( Base ` K ) $.
    latjcl.h2 $e |- .\/ = ( join ` K ) $.
    $( Closure of join operation in a lattice.  ( upstream label chjcom
       analog.)  (Contributed by NM, 14-Sep-2011.) $)
    latjcl $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X .\/ Y ) e. B ) $=
    ( clat wcel w3a co cmee cfv eqid latlem simpld ) CHIDAIEAIJDEBKAIDECLMZ
    KAIABCQDEFGQNOP $.
  $}

  ${
    latmcl.h1 $e |- B = ( Base ` K ) $.
    latmcl.h2 $e |- ./\ = ( meet ` K ) $.
    $( Closure of meet operation in a lattice.  ( ~ incom analog.)
       (Contributed by NM, 14-Sep-2011.) $)
    latmcl $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X ./\ Y ) e. B ) $=
    ( clat wcel w3a cjn cfv co eqid latlem simprd ) BHIDAIEAIJDEBKLZMAIDECM
    AIAQBCDEFQNGOP $.
  $}

  ${
    latref.h1 $e |- B = ( Base ` K ) $.
    latref.h2 $e |- .<_ = ( le ` K ) $.
    $( A lattice ordering is reflexive.  ( ~ ssid analog.)  (Contributed by
       NM, 8-Oct-2011.) $)
    latref $p |- ( ( K e. Lat /\ X e. B ) -> X .<_ X ) $=
    ( clat wcel cpo wbr latpos posref sylan ) BGHBIHDAHDDCJBKABCDEFLM $.
  $}

  ${
    latasymb.h1 $e |- B = ( Base ` K ) $.
    latasymb.h2 $e |- .<_ = ( le ` K ) $.
    $( A lattice ordering is asymmetric.  ( ~ eqss analog.)  (Contributed
       by NM, 22-Oct-2011.) $)
    latasymb $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( ( X .<_ Y /\ Y .<_ X
      )
  <-> X = Y ) ) $=
    ( clat wcel cpo wbr wa wceq wb latpos posasymb syl3an1 ) BHIBJIDAIEAIDE
    CKEDCKLDEMNBOABCDEFGPQ $.
  $}

  ${
    latasym.h1 $e |- B = ( Base ` K ) $.
    latasym.h2 $e |- .<_ = ( le ` K ) $.
    $( A lattice ordering is asymmetric.  ( ~ eqss analog.)  (Contributed
       by NM, 8-Oct-2011.) $)
    latasym $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( ( X .<_ Y /\ Y .<_ X
      )
  -> X = Y ) ) $=
    ( clat wcel w3a wbr wa wceq latasymb biimpd ) BHIDAIEAIJDECKEDCKLDEMABC
    DEFGNO $.
  $}

  ${
    lattr.h1 $e |- B = ( Base ` K ) $.
    lattr.h2 $e |- .<_ = ( le ` K ) $.
    $( A lattice ordering is transitive.  ( ~ sstr analog.)  (Contributed
       by NM, 17-Nov-2011.) $)
    lattr $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .<_ Y
  /\ Y .<_ Z ) -> X .<_ Z ) ) $=
    ( clat wcel cpo w3a wbr wa wi latpos postr sylan ) BIJBKJDAJEAJFAJLDECM
    EFCMNDFCMOBPABCDEFGHQR $.
  $}

  ${
    latasymd.h1 $e |- B = ( Base ` K ) $.
    latasymd.h2 $e |- .<_ = ( le ` K ) $.
    latasymd.h3 $e |- ( ph -> K e. Lat ) $.
    latasymd.h4 $e |- ( ph -> X e. B ) $.
    latasymd.h5 $e |- ( ph -> Y e. B ) $.
    latasymd.h6 $e |- ( ph -> X .<_ Y ) $.
    latasymd.h7 $e |- ( ph -> Y .<_ X ) $.
    $( Deduce equality from lattice ordering.  ( ~ eqssd analog.)
       (Contributed by NM, 18-Nov-2011.) $)
    latasymd $p |- ( ph -> X = Y ) $=
    ( wbr wceq clat wcel wa wb latasymb syl3anc mpbi2and ) AEFDNZFEDNZEFOZL
    MACPQEBQFBQUCUDRUESIJKBCDEFGHTUAUB $.
  $}

  ${
    lattrd.h1 $e |- B = ( Base ` K ) $.
    lattrd.h2 $e |- .<_ = ( le ` K ) $.
    lattrd.h3 $e |- ( ph -> K e. Lat ) $.
    lattrd.h4 $e |- ( ph -> X e. B ) $.
    lattrd.h5 $e |- ( ph -> Y e. B ) $.
    lattrd.h6 $e |- ( ph -> Z e. B ) $.
    lattrd.h7 $e |- ( ph -> X .<_ Y ) $.
    lattrd.h8 $e |- ( ph -> Y .<_ Z ) $.
    $( A lattice ordering is transitive.  Deduction version of ~ lattr .
       (Contributed by NM, 3-Sep-2012.) $)
    lattrd $p |- ( ph -> X .<_ Z ) $=
    ( wbr clat wcel wa wi lattr syl13anc mp2and ) AEFDPZFGDPZEGDPZNOACQREBR
    FBRGBRUDUESUFTJKLMBCDEFGHIUAUBUC $.
  $}

  ${
    latjcom.h1 $e |- B = ( Base ` K ) $.
    latjcom.h2 $e |- .\/ = ( join ` K ) $.
    $( The join of a lattice commutes.  ( upstream label chjcom analog.)
       (Contributed by NM, 16-Sep-2011.) $)
    latjcom $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X .\/ Y ) = ( Y .\/ X
      )
  ) $=
    ( clat wcel w3a cop cdm wa co wceq cxp opelxpi 3adant1 cpo eleqtrrd cfv
    cmee eqid islat simprl sylbi 3ad2ant1 ancoms jca joincom syl3anl1 mpdan
    latpos ) CHIZDAIZEAIZJZDEKZBLZIZEDKZUSIZMZDEBNEDBNOZUQUTVBUQURAAPZUSUOU
    PURVEIUNDEAAQRUNUOUSVEOZUPUNCSIZVFCUBUAZLVEOZMMVFABCVHFGVHUCUDVGVFVIUEU
    FUGZTUQVAVEUSUOUPVAVEIZUNUPUOVKEDAAQUHRVJTUIUNVGUOUPVCVDCUMABCDEFGUJUKU
    L $.
  $}

  ${
    latlej1.h1 $e |- B = ( Base ` K ) $.
    latlej1.h2 $e |- .<_ = ( le ` K ) $.
    latlej1.h3 $e |- .\/ = ( join ` K ) $.
    $( A join's first argument is less than or equal to the join.
       ( upstream label chub1 analog.)  (Contributed by NM,
       17-Sep-2011.) $)
    latlej1 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> X .<_ ( X .\/ Y ) ) $=
    ( clat wcel w3a simp1 simp2 simp3 cop cdm cmee cfv eqid latcl2 lejoin1
    simpld ) CJKZEAKZFAKZLZABCDJEFGHIUDUEUFMZUDUEUFNZUDUEUFOZUGEFPZBQKUKCRS
    ZQKUGABCULEFGIULTUHUIUJUAUCUB $.
  $}

  ${
    latlej2.h1 $e |- B = ( Base ` K ) $.
    latlej2.h2 $e |- .<_ = ( le ` K ) $.
    latlej2.h3 $e |- .\/ = ( join ` K ) $.
    $( A join's second argument is less than or equal to the join.
       ( upstream label chub2 analog.)  (Contributed by NM,
       17-Sep-2011.) $)
    latlej2 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> Y .<_ ( X .\/ Y ) ) $=
    ( clat wcel w3a simp1 simp2 simp3 cop cdm cmee cfv eqid latcl2 lejoin2
    simpld ) CJKZEAKZFAKZLZABCDJEFGHIUDUEUFMZUDUEUFNZUDUEUFOZUGEFPZBQKUKCRS
    ZQKUGABCULEFGIULTUHUIUJUAUCUB $.
  $}

  ${
    latjle12.h1 $e |- B = ( Base ` K ) $.
    latjle12.h2 $e |- .<_ = ( le ` K ) $.
    latjle12.h3 $e |- .\/ = ( join ` K ) $.
    $( A join is less than or equal to a third value iff each argument is
       less than or equal to the third value.  ( upstream label chlub
       analog.)  (Contributed by NM, 17-Sep-2011.) $)
    latjle12 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X
      .<_
  Z /\ Y .<_ Z ) <-> ( X .\/ Y ) .<_ Z ) ) $=
    ( clat wcel w3a wa cpo latpos adantr simpr1 simpr2 cdm simpr3 cmee eqid
    cop cfv simpl latcl2 simpld joinle ) CKLZEALZFALZGALZMZNZABCDEFGHIJUJCO
    LUNCPQUJUKULUMRZUJUKULUMSZUJUKULUMUAUOEFUDZBTLURCUBUEZTLUOABCUSEFHJUSUC
    UJUNUFUPUQUGUHUI $.
  $}

  ${
    latleeqj1.h1 $e |- B = ( Base ` K ) $.
    latleeqj1.h2 $e |- .<_ = ( le ` K ) $.
    latleeqj1.h3 $e |- .\/ = ( join ` K ) $.
    $( "Less than or equal to" in terms of join.  ( upstream label chlejb1
       analog.)  (Contributed by NM, 21-Oct-2011.) $)
    latleeqj1 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X .<_ Y <-> ( X .\/
      Y
  ) = Y ) ) $=
    ( clat wcel w3a wbr co wa wceq latref biantrud wb bitrd 3adant2 latlej2
    simp1 simp2 simp3 latjle12 syl13anc cpo latpos 3ad2ant1 latjcl posasymb
    syl3anc ) CJKZEAKZFAKZLZEFDMZEFBNZFDMZFUSDMZOZUSFPZUQURUTVBUQURURFFDMZO
    ZUTUQVDURUNUPVDUOACDFGHQUARUQUNUOUPUPVEUTSUNUOUPUCUNUOUPUDUNUOUPUEZVFAB
    CDEFFGHIUFUGTUQVAUTABCDEFGHIUBRTUQCUHKZUSAKUPVBVCSUNUOVGUPCUIUJABCEFGIU
    KVFACDUSFGHULUMT $.
  $}

  ${
    latleeqj2.h1 $e |- B = ( Base ` K ) $.
    latleeqj2.h2 $e |- .<_ = ( le ` K ) $.
    latleeqj2.h3 $e |- .\/ = ( join ` K ) $.
    $( "Less than or equal to" in terms of join.  ( upstream label chlejb2
       analog.)  (Contributed by NM, 14-Nov-2011.) $)
    latleeqj2 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X .<_ Y <-> ( Y .\/
      X
  ) = Y ) ) $=
    ( clat wcel w3a wbr co wceq latleeqj1 latjcom eqeq1d bitrd ) CJKEAKFAKL
    ZEFDMEFBNZFOFEBNZFOABCDEFGHIPTUAUBFABCEFGIQRS $.
  $}

  ${
    latjlej1.h1 $e |- B = ( Base ` K ) $.
    latjlej1.h2 $e |- .<_ = ( le ` K ) $.
    latjlej1.h3 $e |- .\/ = ( join ` K ) $.
    $( Add join to both sides of a lattice ordering.  ( upstream label
       chlej1i analog.)  (Contributed by NM, 8-Nov-2011.) $)
    latjlej1 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .<_
      Y
  -> ( X .\/ Z ) .<_ ( Y .\/ Z ) ) ) $=
    ( clat wcel w3a wa wbr co latlej1 3adant3r1 wi simpl simpr1 syl13anc wb
    simpr2 latjcl lattr mpan2d latlej2 jctird simpr3 latjle12 syldan sylibd
    3jca ) CKLZEALZFALZGALZMZNZEFDOZEFGBPZDOZGVBDOZNZEGBPVBDOZUTVAVCVDUTVAF
    VBDOZVCUOUQURVGUPABCDFGHIJQRUTUOUPUQVBALZVAVGNVCSUOUSTUOUPUQURUAZUOUPUQ
    URUDUOUQURVHUPABCFGHJUERZACDEFVBHIUFUBUGUOUQURVDUPABCDFGHIJUHRUIUOUSUPU
    RVHMVEVFUCUTUPURVHVIUOUPUQURUJVJUNABCDEGVBHIJUKULUM $.
  $}

  ${
    latjlej2.h1 $e |- B = ( Base ` K ) $.
    latjlej2.h2 $e |- .<_ = ( le ` K ) $.
    latjlej2.h3 $e |- .\/ = ( join ` K ) $.
    $( Add join to both sides of a lattice ordering.  ( upstream label
       chlej2i analog.)  (Contributed by NM, 8-Nov-2011.) $)
    latjlej2 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .<_
      Y
  -> ( Z .\/ X ) .<_ ( Z .\/ Y ) ) ) $=
    ( clat wcel w3a wa wbr co latjlej1 wceq latjcom 3adant3r2 3adant3r1
    breq12d sylibd ) CKLZEALZFALZGALZMNZEFDOEGBPZFGBPZDOGEBPZGFBPZDOABCDEFG
    HIJQUHUIUKUJULDUDUEUGUIUKRUFABCEGHJSTUDUFUGUJULRUEABCFGHJSUAUBUC $.
  $}

  ${
    latjlej12.h1 $e |- B = ( Base ` K ) $.
    latjlej12.h2 $e |- .<_ = ( le ` K ) $.
    latjlej12.h3 $e |- .\/ = ( join ` K ) $.
    $( Add join to both sides of a lattice ordering.  ( upstream label
       chlej12i analog.)  (Contributed by NM, 8-Nov-2011.) $)
    latjlej12 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B ) /\ ( Z e. B /\ W e. B
      )
  ) -> ( ( X .<_ Y /\ Z .<_ W ) -> ( X .\/ Z ) .<_ ( Y .\/ W ) ) ) $=
    ( clat wcel wa wbr co wi syl13anc latjcl syl3anc simp2l simp2r latjlej1
    w3a simp1 simp3l simp3r latjlej2 lattr syl2and ) CLMZFAMZGAMZNZHAMZEAMZ
    NZUDZFGDOZFHBPZGHBPZDOZHEDOZVAGEBPZDOZUTVDDOZURUKULUMUOUSVBQUKUNUQUEZUK
    ULUMUQUAZUKULUMUQUBZUKUNUOUPUFZABCDFGHIJKUCRURUKUOUPUMVCVEQVGVJUKUNUOUP
    UGZVIABCDHEGIJKUHRURUKUTAMZVAAMZVDAMZVBVENVFQVGURUKULUOVLVGVHVJABCFHIKS
    TURUKUMUOVMVGVIVJABCGHIKSTURUKUMUPVNVGVIVKABCGEIKSTACDUTVAVDIJUIRUJ $.
  $}

  ${
    latnlej.h1 $e |- B = ( Base ` K ) $.
    latnlej.h2 $e |- .<_ = ( le ` K ) $.
    latnlej.h3 $e |- .\/ = ( join ` K ) $.
    $( An idiom to express that a lattice element differs from two others.
       (Contributed by NM, 28-May-2012.) $)
    latnlej $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ -. X .<_ (
      Y
  .\/ Z ) ) -> ( X =/= Y /\ X =/= Z ) ) $=
    ( clat wcel wbr wne wa wceq 3adant3r1 breq1 syl5ibrcom necon3bd latlej1
    w3a co wn latlej2 jcad 3impia ) CKLZEALZFALZGALZUBZEFGBUCZDMZUDZEFNZEGN
    ZOUHULOZUOUPUQURUNEFURUNEFPFUMDMZUHUJUKUSUIABCDFGHIJUAQEFUMDRSTURUNEGUR
    UNEGPGUMDMZUHUJUKUTUIABCDFGHIJUEQEGUMDRSTUFUG $.
  $}

  ${
    latnlej1l.h1 $e |- B = ( Base ` K ) $.
    latnlej1l.h2 $e |- .<_ = ( le ` K ) $.
    latnlej1l.h3 $e |- .\/ = ( join ` K ) $.
    $( An idiom to express that a lattice element differs from two others.
       (Contributed by NM, 19-Jul-2012.) $)
    latnlej1l $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ -. X .<_
      (
  Y .\/ Z ) ) -> X =/= Y ) $=
    ( clat wcel w3a co wbr wn wne latnlej simpld ) CKLEALFALGALMEFGBNDOPMEF
    QEGQABCDEFGHIJRS $.
  $}

  ${
    latnlej1r.h1 $e |- B = ( Base ` K ) $.
    latnlej1r.h2 $e |- .<_ = ( le ` K ) $.
    latnlej1r.h3 $e |- .\/ = ( join ` K ) $.
    $( An idiom to express that a lattice element differs from two others.
       (Contributed by NM, 19-Jul-2012.) $)
    latnlej1r $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ -. X .<_
      (
  Y .\/ Z ) ) -> X =/= Z ) $=
    ( clat wcel w3a co wbr wn wne latnlej simprd ) CKLEALFALGALMEFGBNDOPMEF
    QEGQABCDEFGHIJRS $.
  $}

  ${
    latnlej2.h1 $e |- B = ( Base ` K ) $.
    latnlej2.h2 $e |- .<_ = ( le ` K ) $.
    latnlej2.h3 $e |- .\/ = ( join ` K ) $.
    $( An idiom to express that a lattice element differs from two others.
       (Contributed by NM, 10-Jul-2012.) $)
    latnlej2 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ -. X .<_ (
      Y
  .\/ Z ) ) -> ( -. X .<_ Y /\ -. X .<_ Z ) ) $=
    ( wcel wbr wn wa 3adant3r1 wi lattr syl13anc mpan2d con3d clat co simpl
    w3a latlej1 simpr1 simpr2 latjcl latlej2 simpr3 jcad 3impia ) CUAKZEAKZ
    FAKZGAKZUDZEFGBUBZDLZMZEFDLZMZEGDLZMZNUMUQNZUTVBVDVEVAUSVEVAFURDLZUSUMU
    OUPVFUNABCDFGHIJUEOVEUMUNUOURAKZVAVFNUSPUMUQUCZUMUNUOUPUFZUMUNUOUPUGUMU
    OUPVGUNABCFGHJUHOZACDEFURHIQRSTVEVCUSVEVCGURDLZUSUMUOUPVKUNABCDFGHIJUIO
    VEUMUNUPVGVCVKNUSPVHVIUMUNUOUPUJVJACDEGURHIQRSTUKUL $.
  $}

  ${
    latnlej2l.h1 $e |- B = ( Base ` K ) $.
    latnlej2l.h2 $e |- .<_ = ( le ` K ) $.
    latnlej2l.h3 $e |- .\/ = ( join ` K ) $.
    $( An idiom to express that a lattice element differs from two others.
       (Contributed by NM, 19-Jul-2012.) $)
    latnlej2l $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ -. X .<_
      (
  Y .\/ Z ) ) -> -. X .<_ Y ) $=
    ( clat wcel w3a co wbr wn latnlej2 simpld ) CKLEALFALGALMEFGBNDOPMEFDOP
    EGDOPABCDEFGHIJQR $.
  $}

  ${
    latnlej2r.h1 $e |- B = ( Base ` K ) $.
    latnlej2r.h2 $e |- .<_ = ( le ` K ) $.
    latnlej2r.h3 $e |- .\/ = ( join ` K ) $.
    $( An idiom to express that a lattice element differs from two others.
       (Contributed by NM, 19-Jul-2012.) $)
    latnlej2r $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ -. X .<_
      (
  Y .\/ Z ) ) -> -. X .<_ Z ) $=
    ( clat wcel w3a co wbr wn latnlej2 simprd ) CKLEALFALGALMEFGBNDOPMEFDOP
    EGDOPABCDEFGHIJQR $.
  $}

  ${
    latjidm.h1 $e |- B = ( Base ` K ) $.
    latjidm.h2 $e |- .\/ = ( join ` K ) $.
    $( Lattice join is idempotent.  Analogue of ~ unidm .  (Contributed by
       NM, 8-Oct-2011.) $)
    latjidm $p |- ( ( K e. Lat /\ X e. B ) -> ( X .\/ X ) = X ) $=
    ( clat wcel wa cple cfv co eqid simpl latjcl 3anidm23 simpr wbr latref
    wb latjle12 syl13anc mpbi2and latlej1 latasymd ) CGHZDAHZIZACCJKZDDBLZD
    EUIMZUFUGNZUFUGUJAHABCDDEFOPUFUGQZUHDDUIRZUNUJDUIRZACUIDEUKSZUPUHUFUGUG
    UGUNUNIUOTULUMUMUMABCUIDDDEUKFUAUBUCUFUGDUJUIRABCUIDDEUKFUDPUE $.
  $}

  ${
    latmcom.h1 $e |- B = ( Base ` K ) $.
    latmcom.h2 $e |- ./\ = ( meet ` K ) $.
    $( The join of a lattice commutes.  (Contributed by NM, 6-Nov-2011.) $)
    latmcom $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X ./\ Y ) = ( Y ./\ X
      )
  ) $=
    ( clat wcel w3a cop cdm wa co wceq cxp opelxpi 3adant1 cpo eleqtrrd cjn
    cfv eqid islat simprr sylbi 3ad2ant1 ancoms jca latpos meetcom syl3anl1
    mpdan ) BHIZDAIZEAIZJZDEKZCLZIZEDKZUSIZMZDECNEDCNOZUQUTVBUQURAAPZUSUOUP
    URVEIUNDEAAQRUNUOUSVEOZUPUNBSIZBUAUBZLVEOZVFMMVFAVHBCFVHUCGUDVGVIVFUEUF
    UGZTUQVAVEUSUOUPVAVEIZUNUPUOVKEDAAQUHRVJTUIUNVGUOUPVCVDBUJABCDEFGUKULUM
    $.
  $}

  ${
    latmle1.h1 $e |- B = ( Base ` K ) $.
    latmle1.h2 $e |- .<_ = ( le ` K ) $.
    latmle1.h3 $e |- ./\ = ( meet ` K ) $.
    $( A meet is less than or equal to its first argument.  (Contributed by
       NM, 21-Oct-2011.) $)
    latmle1 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X ./\ Y ) .<_ X ) $=
    ( clat wcel w3a simp1 simp2 simp3 cop cjn cfv cdm eqid latcl2 lemeet1
    simprd ) BJKZEAKZFAKZLZABCDJEFGHIUDUEUFMZUDUEUFNZUDUEUFOZUGEFPZBQRZSKUK
    DSKUGAULBDEFGULTIUHUIUJUAUCUB $.
  $}

  ${
    latmle2.h1 $e |- B = ( Base ` K ) $.
    latmle2.h2 $e |- .<_ = ( le ` K ) $.
    latmle2.h3 $e |- ./\ = ( meet ` K ) $.
    $( A meet is less than or equal to its second argument.  (Contributed
       by NM, 21-Oct-2011.) $)
    latmle2 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X ./\ Y ) .<_ Y ) $=
    ( clat wcel w3a simp1 simp2 simp3 cop cjn cfv cdm eqid latcl2 lemeet2
    simprd ) BJKZEAKZFAKZLZABCDJEFGHIUDUEUFMZUDUEUFNZUDUEUFOZUGEFPZBQRZSKUK
    DSKUGAULBDEFGULTIUHUIUJUAUCUB $.
  $}

  ${
    latlem12.h1 $e |- B = ( Base ` K ) $.
    latlem12.h2 $e |- .<_ = ( le ` K ) $.
    latlem12.h3 $e |- ./\ = ( meet ` K ) $.
    $( An element is less than or equal to a meet iff the element is less
       than or equal to each argument of the meet.  (Contributed by NM,
       21-Oct-2011.) $)
    latlem12 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X
      .<_
  Y /\ X .<_ Z ) <-> X .<_ ( Y ./\ Z ) ) ) $=
    ( clat wcel w3a wa cpo latpos adantr simpr2 simpr3 cdm cop cjn cfv eqid
    simpr1 simpl latcl2 simprd meetle ) BKLZEALZFALZGALZMZNZABCDFGEHIJUJBOL
    UNBPQUJUKULUMRZUJUKULUMSZUJUKULUMUEUOFGUAZBUBUCZTLURDTLUOAUSBDFGHUSUDJU
    JUNUFUPUQUGUHUI $.
  $}

  ${
    latleeqm1.h1 $e |- B = ( Base ` K ) $.
    latleeqm1.h2 $e |- .<_ = ( le ` K ) $.
    latleeqm1.h3 $e |- ./\ = ( meet ` K ) $.
    $( "Less than or equal to" in terms of meet.  (Contributed by NM,
       7-Nov-2011.) $)
    latleeqm1 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X .<_ Y <-> ( X ./\
      Y
  ) = X ) ) $=
    ( clat wcel w3a wbr co wa wceq latref biantrurd wb bitrd simp1 latlem12
    3adant3 simp2 simp3 syl13anc latmle1 cpo latpos 3ad2ant1 latmcl syl3anc
    posasymb ) BJKZEAKZFAKZLZEFCMZEFDNZECMZEUSCMZOZUSEPZUQURVAVBUQUREECMZUR
    OZVAUQVDURUNUOVDUPABCEGHQUCRUQUNUOUOUPVEVASUNUOUPUAUNUOUPUDZVFUNUOUPUEA
    BCDEEFGHIUBUFTUQUTVAABCDEFGHIUGRTUQBUHKZUSAKUOVBVCSUNUOVGUPBUIUJABDEFGI
    UKVFABCUSEGHUMULT $.
  $}

  ${
    latleeqm2.h1 $e |- B = ( Base ` K ) $.
    latleeqm2.h2 $e |- .<_ = ( le ` K ) $.
    latleeqm2.h3 $e |- ./\ = ( meet ` K ) $.
    $( "Less than or equal to" in terms of meet.  (Contributed by NM,
       7-Nov-2011.) $)
    latleeqm2 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X .<_ Y <-> ( Y ./\
      X
  ) = X ) ) $=
    ( clat wcel w3a wbr co wceq latleeqm1 latmcom eqeq1d bitrd ) BJKEAKFAKL
    ZEFCMEFDNZEOFEDNZEOABCDEFGHIPTUAUBEABDEFGIQRS $.
  $}

  ${
    latmlem1.h1 $e |- B = ( Base ` K ) $.
    latmlem1.h2 $e |- .<_ = ( le ` K ) $.
    latmlem1.h3 $e |- ./\ = ( meet ` K ) $.
    $( Add meet to both sides of a lattice ordering.  (Contributed by NM,
       10-Nov-2011.) $)
    latmlem1 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .<_
      Y
  -> ( X ./\ Z ) .<_ ( Y ./\ Z ) ) ) $=
    ( clat wcel w3a wa wbr co latmle1 3adant3r2 wi simpl latmcl lattr mpand
    simpr1 simpr2 syl13anc latmle2 jctird wb simpr3 latlem12 syldan sylibd
    3jca ) BKLZEALZFALZGALZMZNZEFCOZEGDPZFCOZVBGCOZNZVBFGDPCOZUTVAVCVDUTVBE
    COZVAVCUOUPURVGUQABCDEGHIJQRUTUOVBALZUPUQVGVANVCSUOUSTUOUPURVHUQABDEGHJ
    UARZUOUPUQURUDUOUPUQURUEZABCVBEFHIUBUFUCUOUPURVDUQABCDEGHIJUGRUHUOUSVHU
    QURMVEVFUIUTVHUQURVIVJUOUPUQURUJUNABCDVBFGHIJUKULUM $.
  $}

  ${
    latmlem2.h1 $e |- B = ( Base ` K ) $.
    latmlem2.h2 $e |- .<_ = ( le ` K ) $.
    latmlem2.h3 $e |- ./\ = ( meet ` K ) $.
    $( Add meet to both sides of a lattice ordering.  ( ~ sslin analog.)
       (Contributed by NM, 10-Nov-2011.) $)
    latmlem2 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .<_
      Y
  -> ( Z ./\ X ) .<_ ( Z ./\ Y ) ) ) $=
    ( clat wcel w3a wa wbr co latmlem1 wceq latmcom 3adant3r2 3adant3r1
    breq12d sylibd ) BKLZEALZFALZGALZMNZEFCOEGDPZFGDPZCOGEDPZGFDPZCOABCDEFG
    HIJQUHUIUKUJULCUDUEUGUIUKRUFABDEGHJSTUDUFUGUJULRUEABDFGHJSUAUBUC $.
  $}

  ${
    latmlem12.h1 $e |- B = ( Base ` K ) $.
    latmlem12.h2 $e |- .<_ = ( le ` K ) $.
    latmlem12.h3 $e |- ./\ = ( meet ` K ) $.
    $( Add join to both sides of a lattice ordering.  ( ~ ss2in analog.)
       (Contributed by NM, 10-Nov-2011.) $)
    latmlem12 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B ) /\ ( Z e. B /\ W e. B
      )
  ) -> ( ( X .<_ Y /\ Z .<_ W ) -> ( X ./\ Z ) .<_ ( Y ./\ W ) ) ) $=
    ( clat wcel wa wbr co wi syl13anc latmcl syl3anc simp2l simp2r latmlem1
    w3a simp1 simp3l simp3r latmlem2 lattr syl2and ) BLMZFAMZGAMZNZHAMZEAMZ
    NZUDZFGCOZFHDPZGHDPZCOZHECOZVAGEDPZCOZUTVDCOZURUKULUMUOUSVBQUKUNUQUEZUK
    ULUMUQUAZUKULUMUQUBZUKUNUOUPUFZABCDFGHIJKUCRURUKUOUPUMVCVEQVGVJUKUNUOUP
    UGZVIABCDHEGIJKUHRURUKUTAMZVAAMZVDAMZVBVENVFQVGURUKULUOVLVGVHVJABDFHIKS
    TURUKUMUOVMVGVIVJABDGHIKSTURUKUMUPVNVGVIVKABDGEIKSTABCUTVAVDIJUIRUJ $.
  $}

  ${
    latnlemlt.h1 $e |- B = ( Base ` K ) $.
    latnlemlt.h2 $e |- .<_ = ( le ` K ) $.
    latnlemlt.h3 $e |- .< = ( lt ` K ) $.
    latnlemlt.h4 $e |- ./\ = ( meet ` K ) $.
    $( Negation of "less than or equal to" expressed in terms of meet and
       less-than.  ( ~ nssinpss analog.)  (Contributed by NM,
       5-Feb-2012.) $)
    latnlemlt $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( -. X .<_ Y <-> ( X
  ./\ Y ) .< X ) ) $=
    ( clat wcel w3a co wne wbr wa wn latmle1 biantrurd latleeqm1 necon3bbid
    wb simp1 latmcl simp2 pltval syl3anc 3bitr4d ) CLMZFAMZGAMZNZFGEOZFPZUO
    FDQZUPRZFGDQZSUOFBQZUNUQUPACDEFGHIKTUAUNUSUOFACDEFGHIKUBUCUNUKUOAMULUTU
    RUDUKULUMUEACEFGHKUFUKULUMUGLAABCDUOFIJUHUIUJ $.
  $}

  ${
    latnle.h1 $e |- B = ( Base ` K ) $.
    latnle.h2 $e |- .<_ = ( le ` K ) $.
    latnle.h3 $e |- .< = ( lt ` K ) $.
    latnle.h4 $e |- .\/ = ( join ` K ) $.
    $( Equivalent expressions for "not less than" in a lattice.  ( upstream
       label chnle analog.)  (Contributed by NM, 16-Nov-2011.) $)
    latnle $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( -. Y .<_ X <-> X .< (
      X
  .\/ Y ) ) ) $=
    ( clat wcel w3a co wne wbr wa wceq wb latlej1 biantrurd latleeqj1 eqcom
    wn 3com23 bitrdi latjcom eqeq2d bitr4d necon3bbid latjcl pltval 3bitr4d
    syld3an3 ) DLMZFAMZGAMZNZFFGCOZPZFUTEQZVARZGFEQZUEFUTBQZUSVBVAACDEFGHIK
    UAUBUSVDFUTUSVDFGFCOZSZFUTSUSVDVFFSZVGUPURUQVDVHTACDEGFHIKUCUFVFFUDUGUS
    UTVFFACDFGHKUHUIUJUKUPUQURUTAMVEVCTACDFGHKULLAABDEFUTIJUMUOUN $.
  $}

  ${
    latmidm.h1 $e |- B = ( Base ` K ) $.
    latmidm.h2 $e |- ./\ = ( meet ` K ) $.
    $( Lattice meet is idempotent.  Analogue of ~ inidm .  (Contributed by
       NM, 8-Nov-2011.) $)
    latmidm $p |- ( ( K e. Lat /\ X e. B ) -> ( X ./\ X ) = X ) $=
    ( clat wcel wa cple cfv co eqid simpl latmcl 3anidm23 simpr wbr latmle1
    latref wb latlem12 syl13anc mpbi2and latasymd ) BGHZDAHZIZABBJKZDDCLZDE
    UIMZUFUGNZUFUGUJAHABCDDEFOPUFUGQZUFUGUJDUIRABUICDDEUKFSPUHDDUIRZUNDUJUI
    RZABUIDEUKTZUPUHUFUGUGUGUNUNIUOUAULUMUMUMABUICDDDEUKFUBUCUDUE $.
  $}

  ${
    latabs1.h1 $e |- B = ( Base ` K ) $.
    latabs1.h2 $e |- .\/ = ( join ` K ) $.
    latabs1.h3 $e |- ./\ = ( meet ` K ) $.
    $( Lattice absorption law.  From definition of lattice in [Kalmbach]
       p. 14.  ( upstream label chabs1 analog.)  (Contributed by NM,
       8-Nov-2011.) $)
    latabs1 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X .\/ ( X ./\ Y ) ) =
      X
  ) $=
    ( clat wcel w3a co cple cfv wbr wceq eqid latmle1 wb latleeqj2 syld3an3
    latmcl 3com23 mpbid ) CJKZEAKZFAKZLEFDMZECNOZPZEUIBMEQZACUJDEFGUJRZISUF
    UGUHUIAKZUKULTZACDEFGIUCUFUNUGUOABCUJUIEGUMHUAUDUBUE $.
  $}

  ${
    latabs2.h1 $e |- B = ( Base ` K ) $.
    latabs2.h2 $e |- .\/ = ( join ` K ) $.
    latabs2.h3 $e |- ./\ = ( meet ` K ) $.
    $( Lattice absorption law.  From definition of lattice in [Kalmbach]
       p. 14.  ( upstream label chabs2 analog.)  (Contributed by NM,
       8-Nov-2011.) $)
    latabs2 $p |- ( ( K e. Lat /\ X e. B /\ Y e. B ) -> ( X ./\ ( X .\/ Y ) ) =
      X
  ) $=
    ( clat wcel w3a co cple cfv wbr wceq eqid latlej1 wb latleeqm1 syld3an3
    latjcl mpbid ) CJKZEAKZFAKZLEEFBMZCNOZPZEUHDMEQZABCUIEFGUIRZHSUEUFUGUHA
    KUJUKTABCEFGHUCACUIDEUHGULIUAUBUD $.
  $}

  ${
    latledi.h1 $e |- B = ( Base ` K ) $.
    latledi.h2 $e |- .<_ = ( le ` K ) $.
    latledi.h3 $e |- .\/ = ( join ` K ) $.
    latledi.h4 $e |- ./\ = ( meet ` K ) $.
    $( An ortholattice is distributive in one ordering direction.
       ( upstream label ledi analog.)  (Contributed by NM, 7-Nov-2011.) $)
    latledi $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X ./\
      Y
  ) .\/ ( X ./\ Z ) ) .<_ ( X ./\ ( Y .\/ Z ) ) ) $=
    ( wcel w3a wa co wbr latmle1 3adant3r3 3adant3r2 latmcl simpr1 latjle12
    clat wb syldan mpbi2and latmle2 simpl simpr2 simpr3 latjlej12 syl122anc
    3jca wi mp2and latjcl syl3anc 3adant3r1 latlem12 syl13anc ) CUDMZFAMZGA
    MZHAMZNZOZFGEPZFHEPZBPZFDQZVJGHBPZDQZVJFVLEPDQZVGVHFDQZVIFDQZVKVBVCVDVO
    VEACDEFGIJLRSVBVCVEVPVDACDEFHIJLRTVBVFVHAMZVIAMZVCNVOVPOVKUEVGVQVRVCVBV
    CVDVQVEACEFGILUASZVBVCVEVRVDACEFHILUATZVBVCVDVEUBZUNABCDVHVIFIJKUCUFUGV
    GVHGDQZVIHDQZVMVBVCVDWBVEACDEFGIJLUHSVBVCVEWCVDACDEFHIJLUHTVGVBVQVDVRVE
    WBWCOVMUOVBVFUIZVSVBVCVDVEUJVTVBVCVDVEUKABCDHVHGVIIJKULUMUPVGVBVJAMZVCV
    LAMZVKVMOVNUEWDVGVBVQVRWEWDVSVTABCVHVIIKUQURWAVBVDVEWFVCABCGHIKUQUSACDE
    VJFVLIJLUTVAUG $.
  $}

  ${
    latmlej11.h1 $e |- B = ( Base ` K ) $.
    latmlej11.h2 $e |- .<_ = ( le ` K ) $.
    latmlej11.h3 $e |- .\/ = ( join ` K ) $.
    latmlej11.h4 $e |- ./\ = ( meet ` K ) $.
    $( Ordering of a meet and join with a common variable.  (Contributed by
       NM, 4-Oct-2012.) $)
    latmlej11 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X ./\
      Y
  ) .<_ ( X .\/ Z ) ) $=
    ( clat wcel w3a wa co 3adant3r3 3adant3r2 wbr latmcl latmle1 latlej1
    simpl simpr1 latjcl lattrd ) CMNZFANZGANZHANZOZPACDFGEQZFFHBQZIJUHULUDU
    HUIUJUMANUKACEFGILUARUHUIUJUKUEUHUIUKUNANUJABCFHIKUFSUHUIUJUMFDTUKACDEF
    GIJLUBRUHUIUKFUNDTUJABCDFHIJKUCSUG $.
  $}

  ${
    latmlej12.h1 $e |- B = ( Base ` K ) $.
    latmlej12.h2 $e |- .<_ = ( le ` K ) $.
    latmlej12.h3 $e |- .\/ = ( join ` K ) $.
    latmlej12.h4 $e |- ./\ = ( meet ` K ) $.
    $( Ordering of a meet and join with a common variable.  (Contributed by
       NM, 4-Oct-2012.) $)
    latmlej12 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X ./\
      Y
  ) .<_ ( Z .\/ X ) ) $=
    ( clat wcel w3a wa co latmlej11 wceq latjcom 3adant3r2 breqtrd ) CMNZFA
    NZGANZHANZOPFGEQFHBQZHFBQZDABCDEFGHIJKLRUCUDUFUGUHSUEABCFHIKTUAUB $.
  $}

  ${
    latmlej21.h1 $e |- B = ( Base ` K ) $.
    latmlej21.h2 $e |- .<_ = ( le ` K ) $.
    latmlej21.h3 $e |- .\/ = ( join ` K ) $.
    latmlej21.h4 $e |- ./\ = ( meet ` K ) $.
    $( Ordering of a meet and join with a common variable.  (Contributed by
       NM, 4-Oct-2012.) $)
    latmlej21 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( Y ./\
      X
  ) .<_ ( X .\/ Z ) ) $=
    ( clat wcel w3a wa co wceq latmcom 3adant3r3 latmlej11 eqbrtrrd ) CMNZF
    ANZGANZHANZOPFGEQZGFEQZFHBQDUCUDUEUGUHRUFACEFGILSTABCDEFGHIJKLUAUB $.
  $}

  ${
    latmlej22.h1 $e |- B = ( Base ` K ) $.
    latmlej22.h2 $e |- .<_ = ( le ` K ) $.
    latmlej22.h3 $e |- .\/ = ( join ` K ) $.
    latmlej22.h4 $e |- ./\ = ( meet ` K ) $.
    $( Ordering of a meet and join with a common variable.  (Contributed by
       NM, 4-Oct-2012.) $)
    latmlej22 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( Y ./\
      X
  ) .<_ ( Z .\/ X ) ) $=
    ( clat wcel w3a wa co wceq latmcom 3adant3r3 latmlej12 eqbrtrrd ) CMNZF
    ANZGANZHANZOPFGEQZGFEQZHFBQDUCUDUEUGUHRUFACEFGILSTABCDEFGHIJKLUAUB $.
  $}

  ${
    lubsn.h1 $e |- B = ( Base ` K ) $.
    lubsn.h2 $e |- U = ( lub ` K ) $.
    $( The least upper bound of a singleton.  ( upstream label chsupsn
       analog.)  (Contributed by NM, 20-Oct-2011.) $)
    lubsn $p |- ( ( K e. Lat /\ X e. B ) -> ( U ` { X } ) = X ) $=
    ( clat wcel wa csn cfv cjn co cpr dfsn2 fveq2i eqid simpl simpr joinval
    eqtr4id latjidm eqtrd ) CGHZDAHZIZDJZBKZDDCLKZMZDUFUHDDNZBKUJUGUKBDOPUF
    BUICGADDAFUIQZUDUERUDUESZUMTUAAUICDEULUBUC $.
  $}

  ${
    latjass.h1 $e |- B = ( Base ` K ) $.
    latjass.h2 $e |- .\/ = ( join ` K ) $.
    $( Lattice join is associative.  Lemma 2.2 in [MegPav2002] p. 362.
       ( upstream label chjass analog.)  (Contributed by NM,
       17-Sep-2011.) $)
    latjass $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .\/
      Y
  ) .\/ Z ) = ( X .\/ ( Y .\/ Z ) ) ) $=
    ( wcel wa co latjcl syl3anc latlej1 latlej2 lattrd wb latjle12 syl13anc
    wbr clat w3a cple eqid simpl 3adant3r3 simpr3 simpr1 3adant3r1 mpbi2and
    cfv simpr2 latasymd ) CUAIZDAIZEAIZFAIZUBZJZACCUCUKZDEBKZFBKZDEFBKZBKZG
    UTUDZUNURUEZUSUNVAAIZUQVBAIZVFUNUOUPVGUQABCDEGHLUFZUNUOUPUQUGZABCVAFGHL
    MZUSUNUOVCAIZVDAIZVFUNUOUPUQUHZUNUPUQVLUOABCEFGHLUIZABCDVCGHLMZUSVAVDUT
    TZFVDUTTZVBVDUTTZUSDVDUTTZEVDUTTZVQUSUNUOVLVTVFVNVOABCUTDVCGVEHNMUSACUT
    EVCVDGVEVFUNUOUPUQULZVOVPUNUPUQEVCUTTUOABCUTEFGVEHNUIUSUNUOVLVCVDUTTVFV
    NVOABCUTDVCGVEHOMZPUSUNUOUPVMVTWAJVQQVFVNWBVPABCUTDEVDGVEHRSUJUSACUTFVC
    VDGVEVFVJVOVPUNUPUQFVCUTTUOABCUTEFGVEHOUIWCPUSUNVGUQVMVQVRJVSQVFVIVJVPA
    BCUTVAFVDGVEHRSUJUSDVBUTTZVCVBUTTZVDVBUTTZUSACUTDVAVBGVEVFVNVIVKUNUOUPD
    VAUTTUQABCUTDEGVEHNUFUSUNVGUQVAVBUTTVFVIVJABCUTVAFGVEHNMZPUSEVBUTTZFVBU
    TTZWEUSACUTEVAVBGVEVFWBVIVKUNUOUPEVAUTTUQABCUTDEGVEHOUFWGPUSUNVGUQWIVFV
    IVJABCUTVAFGVEHOMUSUNUPUQVHWHWIJWEQVFWBVJVKABCUTEFVBGVEHRSUJUSUNUOVLVHW
    DWEJWFQVFVNVOVKABCUTDVCVBGVEHRSUJUM $.
  $}

  ${
    latj12.h1 $e |- B = ( Base ` K ) $.
    latj12.h2 $e |- .\/ = ( join ` K ) $.
    $( Swap 1st and 2nd members of lattice join.  ( upstream label chj12
       analog.)  (Contributed by NM, 4-Jun-2012.) $)
    latj12 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .\/ (
      Y
  .\/ Z ) ) = ( Y .\/ ( X .\/ Z ) ) ) $=
    ( clat wcel w3a wa wceq latjcom 3adant3r3 oveq1d latjass simpl simpr2
    co simpr1 simpr3 syl13anc 3eqtr3d ) CIJZDAJZEAJZFAJZKZLZDEBTZFBTEDBTZFB
    TZDEFBTBTEDFBTBTZUJUKULFBUEUFUGUKULMUHABCDEGHNOPABCDEFGHQUJUEUGUFUHUMUN
    MUEUIRUEUFUGUHSUEUFUGUHUAUEUFUGUHUBABCEDFGHQUCUD $.
  $}

  ${
    latj32.h1 $e |- B = ( Base ` K ) $.
    latj32.h2 $e |- .\/ = ( join ` K ) $.
    $( Swap 2nd and 3rd members of lattice join.  Lemma 2.2 in [MegPav2002]
       p. 362.  (Contributed by NM, 2-Dec-2011.) $)
    latj32 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .\/
      Y
  ) .\/ Z ) = ( ( X .\/ Z ) .\/ Y ) ) $=
    ( clat wcel w3a wa wceq latjcom 3adant3r1 oveq2d latjass simpr1 simpr3
    co simpr2 3jca syldan 3eqtr4d ) CIJZDAJZEAJZFAJZKZLZDEFBTZBTDFEBTZBTZDE
    BTFBTDFBTEBTZUJUKULDBUEUGUHUKULMUFABCEFGHNOPABCDEFGHQUEUIUFUHUGKUNUMMUJ
    UFUHUGUEUFUGUHRUEUFUGUHSUEUFUGUHUAUBABCDFEGHQUCUD $.
  $}

  ${
    latj13.h1 $e |- B = ( Base ` K ) $.
    latj13.h2 $e |- .\/ = ( join ` K ) $.
    $( Swap 1st and 3rd members of lattice join.  (Contributed by NM,
       4-Jun-2012.) $)
    latj13 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .\/ (
      Y
  .\/ Z ) ) = ( Z .\/ ( Y .\/ X ) ) ) $=
    ( clat wcel w3a wa co wceq simpl simpr2 simpr3 latjcl latjcom syl3anc
    simpr1 latj32 syl13anc 3adant3r1 3eqtr4d ) CIJZDAJZEAJZFAJZKZLZEFBMZDBM
    ZEDBMZFBMZDULBMZFUNBMZUKUFUHUIUGUMUONUFUJOZUFUGUHUIPZUFUGUHUIQZUFUGUHUI
    UAZABCEFDGHUBUCUKUFUGULAJZUPUMNURVAUFUHUIVBUGABCEFGHRUDABCDULGHSTUKUFUI
    UNAJZUQUONURUTUKUFUHUGVCURUSVAABCEDGHRTABCFUNGHSTUE $.
  $}

  ${
    latj31.h1 $e |- B = ( Base ` K ) $.
    latj31.h2 $e |- .\/ = ( join ` K ) $.
    $( Swap 2nd and 3rd members of lattice join.  Lemma 2.2 in [MegPav2002]
       p. 362.  (Contributed by NM, 23-Jun-2012.) $)
    latj31 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .\/
      Y
  ) .\/ Z ) = ( ( Z .\/ Y ) .\/ X ) ) $=
    ( clat wcel w3a wa co wceq simpl simpr3 simpr1 latjcl latjcom syl3anc
    simpr2 latj12 syl13anc 3adant3r3 3eqtr4d ) CIJZDAJZEAJZFAJZKZLZFDEBMZBM
    ZDFEBMZBMZULFBMZUNDBMZUKUFUIUGUHUMUONUFUJOZUFUGUHUIPZUFUGUHUIQZUFUGUHUI
    UAZABCFDEGHUBUCUKUFULAJZUIUPUMNURUFUGUHVBUIABCDEGHRUDUSABCULFGHSTUKUFUN
    AJZUGUQUONURUKUFUIUHVCURUSVAABCFEGHRTUTABCUNDGHSTUE $.
  $}

  ${
    latjrot.h1 $e |- B = ( Base ` K ) $.
    latjrot.h2 $e |- .\/ = ( join ` K ) $.
    $( Rotate lattice join of 3 classes.  (Contributed by NM,
       23-Jul-2012.) $)
    latjrot $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .\/
      Y
  ) .\/ Z ) = ( ( Z .\/ X ) .\/ Y ) ) $=
    ( clat wcel w3a wa co latj31 wceq simpl simpr3 simpr2 simpr1 latj32
    syl13anc eqtrd ) CIJZDAJZEAJZFAJZKZLZDEBMFBMFEBMDBMZFDBMEBMZABCDEFGHNUH
    UCUFUEUDUIUJOUCUGPUCUDUEUFQUCUDUEUFRUCUDUEUFSABCFEDGHTUAUB $.
  $}

  ${
    latj4.h1 $e |- B = ( Base ` K ) $.
    latj4.h2 $e |- .\/ = ( join ` K ) $.
    $( Rearrangement of lattice join of 4 classes.  ( upstream label chj4
       analog.)  (Contributed by NM, 14-Jun-2012.) $)
    latj4 $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B ) /\ ( Z e. B /\ W e. B ) )
      ->
  ( ( X .\/ Y ) .\/ ( Z .\/ W ) ) = ( ( X .\/ Z ) .\/ ( Y .\/ W ) ) ) $=
    ( clat wcel wa w3a co wceq simp1 syl13anc latjcl syl3anc latjass simp2r
    simp3l simp3r latj12 oveq2d simp2l 3eqtr4d ) CJKZEAKZFAKZLZGAKZDAKZLZMZ
    EFGDBNZBNZBNZEGFDBNZBNZBNZEFBNUPBNZEGBNUSBNZUOUQUTEBUOUHUJULUMUQUTOUHUK
    UNPZUHUIUJUNUAZUHUKULUMUBZUHUKULUMUCZABCFGDHIUDQUEUOUHUIUJUPAKZVBUROVDU
    HUIUJUNUFZVEUOUHULUMVHVDVFVGABCGDHIRSABCEFUPHITQUOUHUIULUSAKZVCVAOVDVIV
    FUOUHUJUMVJVDVEVGABCFDHIRSABCEGUSHITQUG $.
  $}

  ${
    latj4rot.h1 $e |- B = ( Base ` K ) $.
    latj4rot.h2 $e |- .\/ = ( join ` K ) $.
    $( Rotate lattice join of 4 classes.  (Contributed by NM,
       11-Jul-2012.) $)
    latj4rot $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B ) /\ ( Z e. B /\ W e. B )
      )
  -> ( ( X .\/ Y ) .\/ ( Z .\/ W ) ) = ( ( W .\/ X ) .\/ ( Y .\/ Z ) ) ) $=
    ( clat wcel wa w3a co wceq simp1 simp3l simp3r latjcom syl3anc syld3an3
    oveq2d jca latj4 simp2l oveq1d 3eqtrd ) CJKZEAKZFAKZLZGAKZDAKZLZMZEFBNZ
    GDBNZBNUPDGBNZBNZEDBNZFGBNZBNZDEBNZVABNUOUQURUPBUOUHULUMUQUROUHUKUNPZUH
    UKULUMQZUHUKULUMRZABCGDHISTUBUHUKUNUMULLUSVBOUOUMULVFVEUCABCGEFDHIUDUAU
    OUTVCVABUOUHUIUMUTVCOVDUHUIUJUNUEVFABCEDHISTUFUG $.
  $}

  ${
    latjjdi.h1 $e |- B = ( Base ` K ) $.
    latjjdi.h2 $e |- .\/ = ( join ` K ) $.
    $( Lattice join distributes over itself.  (Contributed by NM,
       30-Jul-2012.) $)
    latjjdi $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .\/ (
      Y
  .\/ Z ) ) = ( ( X .\/ Y ) .\/ ( X .\/ Z ) ) ) $=
    ( clat wcel w3a wa co wceq simpr1 latjidm syldan oveq1d simpl simpr2
    simpr3 latj4 syl122anc eqtr3d ) CIJZDAJZEAJZFAJZKZLZDDBMZEFBMZBMZDULBMD
    EBMDFBMBMZUJUKDULBUEUIUFUKDNUEUFUGUHOZABCDGHPQRUJUEUFUFUGUHUMUNNUEUISUO
    UOUEUFUGUHTUEUFUGUHUAABCFDDEGHUBUCUD $.
  $}

  ${
    latjjdir.h1 $e |- B = ( Base ` K ) $.
    latjjdir.h2 $e |- .\/ = ( join ` K ) $.
    $( Lattice join distributes over itself.  (Contributed by NM,
       2-Aug-2012.) $)
    latjjdir $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X
      .\/
  Y ) .\/ Z ) = ( ( X .\/ Z ) .\/ ( Y .\/ Z ) ) ) $=
    ( clat wcel w3a wa co wceq latjidm 3ad2antr3 oveq2d simpl simpr1 simpr2
    simpr3 latj4 syl122anc eqtr3d ) CIJZDAJZEAJZFAJZKZLZDEBMZFFBMZBMZUKFBMD
    FBMEFBMBMZUJULFUKBUEUFUHULFNUGABCFGHOPQUJUEUFUGUHUHUMUNNUEUIRUEUFUGUHSU
    EUFUGUHTUEUFUGUHUAZUOABCFDEFGHUBUCUD $.
  $}

  ${
    mod1ile.h1 $e |- B = ( Base ` K ) $.
    mod1ile.h2 $e |- .<_ = ( le ` K ) $.
    mod1ile.h3 $e |- .\/ = ( join ` K ) $.
    mod1ile.h4 $e |- ./\ = ( meet ` K ) $.
    $( The weak direction of the modular law (e.g., ~ pmod1i , ~ atmod1i1 )
       that holds in any lattice.  (Contributed by NM, 11-May-2012.) $)
    mod1ile $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .<_ Z
  -> ( X .\/ ( Y ./\ Z ) ) .<_ ( ( X .\/ Y ) ./\ Z ) ) ) $=
    ( wcel wa wbr co syl3anc wb syl13anc mpbi2and clat simpll simplr1 simpr
    w3a simplr2 latlej1 latjcl simplr3 latlem12 latmlej12 latmle2 latmcl ex
    latjle12 ) CUAMZFAMZGAMZHAMZUEZNZFHDOZFGHEPZBPFGBPZHEPZDOZVAVBNZFVEDOZV
    CVEDOZVFVGFVDDOZVBVHVGUPUQURVJUPUTVBUBZUQURUSUPVBUCZUQURUSUPVBUFZABCDFG
    IJKUGQVAVBUDVGUPUQVDAMZUSVJVBNVHRVKVLVGUPUQURVNVKVLVMABCFGIKUHQZUQURUSU
    PVBUIZACDEFVDHIJLUJSTVGVCVDDOZVCHDOZVIVGUPURUSUQVQVKVMVPVLABCDEGHFIJKLU
    KSVGUPURUSVRVKVMVPACDEGHIJLULQVGUPVCAMZVNUSVQVRNVIRVKVGUPURUSVSVKVMVPAC
    EGHILUMQZVOVPACDEVCVDHIJLUJSTVGUPUQVSVEAMZVHVINVFRVKVLVTVGUPVNUSWAVKVOV
    PACEVDHILUMQABCDFVCVEIJKUOSTUN $.
  $}

  ${
    mod2ile.h1 $e |- B = ( Base ` K ) $.
    mod2ile.h2 $e |- .<_ = ( le ` K ) $.
    mod2ile.h3 $e |- .\/ = ( join ` K ) $.
    mod2ile.h4 $e |- ./\ = ( meet ` K ) $.
    $( The weak direction of the modular law (e.g., ~ pmod2iN ) that holds
       in any lattice.  (Contributed by NM, 11-May-2012.) $)
    mod2ile $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( Z .<_ X
  -> ( ( X ./\ Y ) .\/ Z ) .<_ ( X ./\ ( Y .\/ Z ) ) ) ) $=
    ( wcel w3a wa wbr co wceq latmcom syl3anc clat simplr3 simplr2 3jca jca
    simpll simplr1 simpr mod1ile oveq1d latmcl latjcom eqtrd oveq2d 3brtr4d
    sylc latjcl ex ) CUAMZFAMZGAMZHAMZNZOZHFDPZFGEQZHBQZFGHBQZEQZDPVDVEOZHG
    FEQZBQZHGBQZFEQZVGVIDVJUSVBVAUTNZOVEVLVNDPVJUSVOUSVCVEUFZVJVBVAUTUTVAVB
    USVEUBZUTVAVBUSVEUCZUTVAVBUSVEUGZUDUEVDVEUHABCDEHGFIJKLUIUPVJVGVKHBQZVL
    VJVFVKHBVJUSUTVAVFVKRVPVSVRACEFGILSTUJVJUSVKAMZVBVTVLRVPVJUSVAUTWAVPVRV
    SACEGFILUKTVQABCVKHIKULTUMVJVIFVMEQZVNVJVHVMFEVJUSVAVBVHVMRVPVRVQABCGHI
    KULTUNVJUSUTVMAMZWBVNRVPVSVJUSVBVAWCVPVQVRABCHGIKUQTACEFVMILSTUMUOUR $.
  $}

  ${
    latmass.h1 $e |- B = ( Base ` K ) $.
    latmass.h2 $e |- ./\ = ( meet ` K ) $.
    $( Lattice meet is associative.  (Contributed by Stefan O'Rear,
       30-Jan-2015.) $)
    latmass $p |- ( ( K e. Lat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X ./\
      Y
  ) ./\ Z ) = ( X ./\ ( Y ./\ Z ) ) ) $=
    ( clat wcel codu cfv w3a co wceq eqid odulat odubas odujoin latjass
    sylan ) BIJBKLZIJDAJEAJFAJMDECNFCNDEFCNCNOUBBUBPZQACUBDEFAUBBUCGRUBCBUC
    HSTUA $.
  $}

  ${
    $d ./\ u $.  $d ./\ v $.  $d ./\ w $.  $d ./\ x $.  $d ./\ y $.
    $d ./\ z $.  $d .\/ u $.  $d .\/ v $.  $d .\/ w $.  $d .\/ x $.
    $d .\/ y $.  $d .\/ z $.  $d B u $.  $d B v $.  $d B w $.  $d B x $.
    $d B y $.  $d B z $.  $d K u $.  $d K v $.  $d K w $.  $d K x $.
    $d K y $.  $d K z $.  $d u v $.  $d u w $.  $d u x $.  $d u y $.
    $d u z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    latdisdlem.h1 $e |- B = ( Base ` K ) $.
    latdisdlem.h2 $e |- .\/ = ( join ` K ) $.
    latdisdlem.h3 $e |- ./\ = ( meet ` K ) $.
    $( Lemma for ~ latdisd .  (Contributed by Stefan O'Rear,
       30-Jan-2015.) $)
    latdisdlem $p |- ( K e. Lat -> ( A. u e. B A. v e. B A. w e. B ( u .\/ ( v
  ./\ w ) ) = ( ( u .\/ v ) ./\ ( u .\/ w ) ) -> A. x e. B A. y e. B A. z e. B
  ( x ./\ ( y .\/ z ) ) = ( ( x ./\ y ) .\/ ( x ./\ z ) ) ) ) $=
    ( wcel cv co wceq oveq1 oveq2d syl3anc clat wral wa wi latmcl 3adant3r3
    w3a simpr1 simpr3 oveq12d eqeq12d weq oveq2 oveq1d rspc3v simpl latjcom
    imp latabs1 eqtrd adantr simpr2 latjcl latmass syl13anc latabs2 3eqtrrd
    eqtr3d an32s ralrimivvva ex ) IUANZGOZFOZEOZJPZHPZVMVNHPZVMVOHPZJPZQZEB
    UBFBUBGBUBZAOZCOZDOZHPZJPZWCWDJPZWCWEJPZHPZQZDBUBCBUBABUBVLWBUCWKABBCDB
    VLWCBNZWDBNZWEBNZUGZWBWKVLWOUCZWBUCZWJWHWCHPZWHWEHPZJPZWCWEWHHPZJPZWGWP
    WBWJWTQZWPWHBNZWLWNWBXCUDVLWLWMXDWNBIJWCWDKMUEUFZVLWLWMWNUHZVLWLWMWNUIZ
    WAXCWHVPHPZWHVNHPZWHVOHPZJPZQWHWCVOJPZHPZWRXJJPZQGWHWCFEWEBBBVMWHQZVQXH
    VTXKVMWHVPHRXOVRXIVSXJJVMWHVNHRVMWHVOHRUJUKFAULZXHXMXKXNXPVPXLWHHVNWCVO
    JRZSXPXIWRXJJVNWCWHHUMUNUKEDULZXMWJXNWTXRXLWIWHHVOWEWCJUMSXRXJWSWRJVOWE
    WHHUMSUKUOTURWPWTXBQWBWPWRWCWSXAJWPWRWCWHHPZWCWPVLXDWLWRXSQVLWOUPZXEXFB
    HIWHWCKLUQTVLWLWMXSWCQWNBHIJWCWDKLMUSUFUTWPVLXDWNWSXAQXTXEXGBHIWHWEKLUQ
    TUJVAWQXBWCWEWCHPZWEWDHPZJPZJPZWGWQXAYCWCJWPWBXAYCQZWPWNWLWMWBYEUDXGXFV
    LWLWMWNVBZWAYEWEVPHPZWEVNHPZWEVOHPZJPZQWEXLHPZYAYIJPZQGWEWCFEWDBBBGDULZ
    VQYGVTYJVMWEVPHRYMVRYHVSYIJVMWEVNHRVMWEVOHRUJUKXPYGYKYJYLXPVPXLWEHXQSXP
    YHYAYIJVNWCWEHUMUNUKECULZYKXAYLYCYNXLWHWEHVOWDWCJUMSYNYIYBYAJVOWDWEHUMS
    UKUOTURSWPYDWGQWBWPWCYAJPZYBJPZYDWGWPVLWLYABNZYBBNZYPYDQXTXFWPVLWNWLYQX
    TXGXFBHIWEWCKLVCTWPVLWNWMYRXTXGYFBHIWEWDKLVCTBIJWCYAYBKMVDVEWPYOWCYBWFJ
    WPYOWCWCWEHPZJPZWCWPYAYSWCJWPVLWNWLYAYSQXTXGXFBHIWEWCKLUQTSWPVLWLWNYTWC
    QXTXFXGBHIJWCWEKLMVFTUTWPVLWNWMYBWFQXTXGYFBHIWEWDKLUQTUJVHVAUTVGVIVJVK
    $.
  $}

  ${
    $d ./\ u $.  $d ./\ v $.  $d ./\ w $.  $d ./\ x $.  $d ./\ y $.
    $d ./\ z $.  $d .\/ u $.  $d .\/ v $.  $d .\/ w $.  $d .\/ x $.
    $d .\/ y $.  $d .\/ z $.  $d B u $.  $d B v $.  $d B w $.  $d B x $.
    $d B y $.  $d B z $.  $d K u $.  $d K v $.  $d K w $.  $d K x $.
    $d K y $.  $d K z $.  $d u v $.  $d u w $.  $d u x $.  $d u y $.
    $d u z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    latdisd.h1 $e |- B = ( Base ` K ) $.
    latdisd.h2 $e |- .\/ = ( join ` K ) $.
    latdisd.h3 $e |- ./\ = ( meet ` K ) $.
    $( In a lattice, joins distribute over meets if and only if meets
       distribute over joins; the distributive property is self-dual.
       (Contributed by Stefan O'Rear, 29-Jan-2015.) $)
    latdisd $p |- ( K e. Lat -> ( A. x e. B A. y e. B A. z e. B ( x .\/ ( y ./\
      z
  ) ) = ( ( x .\/ y ) ./\ ( x .\/ z ) ) <-> A. x e. B A. y e. B A. z e. B ( x
  ./\ ( y .\/ z ) ) = ( ( x ./\ y ) .\/ ( x ./\ z ) ) ) ) $=
    ( vu vv vw cv co wceq wral weq oveq1 eqeq12d clat wcel codu cfv wi eqid
    latdisdlem odulat odubas odujoin odumeet syl impbid oveq2d oveq2 oveq1d
    oveq12d cbvral3vw bitrdi ) FUAUBZANZCNZDNZGOEOVAVBEOVAVCEOGOPDBQCBQABQZ
    KNZLNZMNZEOZGOZVEVFGOZVEVGGOZEOZPZMBQLBQKBQZVAVBVCEOZGOZVAVBGOZVAVCGOZE
    OZPZDBQCBQABQUTVDVNKBLMDCAEFGHIJUGUTFUCUDZUAUBVNVDUEWAFWAUFZUHABCDMLKGW
    AEBWAFWBHUIWAGFWBJUJWAEFWBIUKUGULUMVMVTVAVHGOZVAVFGOZVAVGGOZEOZPVAVBVGE
    OZGOZVQWEEOZPKBBLMACDBKARZVIWCVLWFVEVAVHGSWJVJWDVKWEEVEVAVFGSVEVAVGGSUQ
    TLCRZWCWHWFWIWKVHWGVAGVFVBVGESUNWKWDVQWEEVFVBVAGUOUPTMDRZWHVPWIVSWLWGVO
    VAGVGVCVBEUOUNWLWEVRVQEVGVCVAGUOUNTURUS $.
  $}

  ${
    $d K x $.  $d K y $.  $d x y $.
    $( A toset is a lattice.  (Contributed by Zhi Wang, 26-Sep-2024.) $)
    toslat $p |- ( K e. Toset -> K e. Lat ) $=
    ( vx.wal vy.tru wcel cpo cfv cdm wceq wa cpr wral ad2antrr eqid simplrl
    cv wbr simplrr simpr lubprdm mpjaodan ctos cjn cbs cxp cmee clat tospos
    club cple eqidd prcom wo tleile 3expb ralrimivva joindm2 mpbird glbprdm
    a1i cglb meetdm2 jca islat sylanbrc ) AUADZAEDZAUBFZGAUCFZVHUDZHZAUEFZG
    VIHZIAUFDAUGZVEVJVLVEVJBOZCOZJZAUHFZGDZCVHKBVHKVEVRBVHVHCVEVNVHDZVOVHDZ
    IZIZVNVOAUIFZPZVRVOVNWCPZWBWDIZVHVPVQAWCVNVOVEVFWAWDVMLZVHMZVEVSVTWDNZV
    EVSVTWDQZWCMZWBWDRZWFVPUJZVQMZSWBWEIZVHVPVQAWCVOVNVEVFWAWEVMLZWHVEVSVTW
    EQZVEVSVTWENZWKWBWERZVPVOVNJHWOVNVOUKUSZWNSVEVSVTWDWEULVHAWCVNVOWHWKUMU
    NZTUOVEBVHCVQVGAEWHVMWNVGMZUPUQVEVLVPAUTFZGDZCVHKBVHKVEXDBVHVHCWBWDXDWE
    WFVHVPXCAWCVNVOWGWHWIWJWKWLWMXCMZURWOVHVPXCAWCVOVNWPWHWQWRWKWSWTXEURXAT
    UOVEBVHCXCAVKEWHVMXEVKMZVAUQVBVHVGAVKWHXBXFVCVD $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Complete lattices
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend class notation with complete lattices. $)
    ccla $a class CLat $.
  $}

  ${
    $( Define the class of all complete lattices, where every subset of the
       base set has an LUB and a GLB. (Contributed by NM, 18-Oct-2012.)
       (Revised by NM, 12-Sep-2018.) $)
    df-clat $a |- CLat = { p e. Poset | ( dom ( lub ` p ) = ~P ( Base ` p ) /\
  dom ( glb ` p ) = ~P ( Base ` p ) ) } $.
  $}

  ${
    $d B l $.  $d G l $.  $d K l $.  $d U l $.
    isclat.h1 $e |- B = ( Base ` K ) $.
    isclat.h2 $e |- U = ( lub ` K ) $.
    isclat.h3 $e |- G = ( glb ` K ) $.
    $( The predicate "is a complete lattice".  (Contributed by NM,
       18-Oct-2012.)  (Revised by NM, 12-Sep-2018.) $)
    isclat $p |- ( K e. CLat <-> ( K e. Poset /\ ( dom U = ~P B /\ dom G = ~P B
      )
  ) ) $=
    ( vl club cfv cdm cbs cpw wceq cglb wa fveq2 eqtr4di dmeqd eqeq12d ccla
    cv cpo pweqd anbi12d df-clat elrab2 ) HUBZIJZKZUHLJZMZNZUHOJZKZULNZPBKZ
    AMZNZCKZURNZPHDUCUAUHDNZUMUSUPVAVBUJUQULURVBUIBVBUIDIJBUHDIQFRSVBUKAVBU
    KDLJAUHDLQERUDZTVBUOUTULURVBUNCVBUNDOJCUHDOQGRSVCTUEHUFUG $.
  $}

  ${
    $( A complete lattice is a poset.  (Contributed by NM, 8-Sep-2018.) $)
    clatpos $p |- ( K e. CLat -> K e. Poset ) $=
    ( ccla wcel cpo club cfv cdm cbs cpw wceq cglb wa eqid isclat simplbi )
    ABCADCAEFZGAHFZIZJAKFZGRJLQPSAQMPMSMNO $.
  $}

  ${
    clatlem.h1 $e |- B = ( Base ` K ) $.
    clatlem.h2 $e |- U = ( lub ` K ) $.
    clatlem.h3 $e |- G = ( glb ` K ) $.
    $( Lemma for properties of a complete lattice.  (Contributed by NM,
       14-Sep-2011.) $)
    clatlem $p |- ( ( K e. CLat /\ S C_ B ) -> ( ( U ` S ) e. B /\ ( G ` S ) e.
      B
  ) ) $=
    ( ccla wcel wss wa cfv simpl cpw cdm cbs fvexi wceq eleqtrrd cpo isclat
    elpw2 bilanri birani simprld lubcl simprrd glbcl jca ) EIJZBAKZLZBCMAJB
    DMAJUMABCEIFGUKULNZUMBAOZCPZBUOJULUKBAAEQFRUCUDZUMEUAJZUPUOSZDPZUOSZUKU
    RUSVALLULACDEFGHUBUEZUFTUGUMABDEIFHUNUMBUOUTUQUMURUSVAVBUHTUIUJ $.
  $}

  ${
    clatlubcl.h1 $e |- B = ( Base ` K ) $.
    clatlubcl.h2 $e |- U = ( lub ` K ) $.
    $( Any subset of the base set has an LUB in a complete lattice.
       (Contributed by NM, 14-Sep-2011.) $)
    clatlubcl $p |- ( ( K e. CLat /\ S C_ B ) -> ( U ` S ) e. B ) $=
    ( ccla wcel wss wa cfv cglb eqid clatlem simpld ) DGHBAIJBCKAHBDLKZKAHA
    BCPDEFPMNO $.
  $}

  ${
    clatlubcl2.h1 $e |- B = ( Base ` K ) $.
    clatlubcl2.h2 $e |- U = ( lub ` K ) $.
    $( Any subset of the base set has an LUB in a complete lattice.
       (Contributed by NM, 13-Sep-2018.) $)
    clatlubcl2 $p |- ( ( K e. CLat /\ S C_ B ) -> S e. dom U ) $=
    ( ccla wcel wss wa cpw cdm cbs fvexi elpw2 bilanri wceq cpo cglb cfv
    eqid isclat simprl sylbi adantr eleqtrrd ) DGHZBAIZJBAKZCLZBUIHUHUGBAAD
    MENOPUGUJUIQZUHUGDRHZUKDSTZLUIQZJJUKACUMDEFUMUAUBULUKUNUCUDUEUF $.
  $}

  ${
    clatglbcl.h1 $e |- B = ( Base ` K ) $.
    clatglbcl.h2 $e |- G = ( glb ` K ) $.
    $( Any subset of the base set has a GLB in a complete lattice.
       (Contributed by NM, 14-Sep-2011.) $)
    clatglbcl $p |- ( ( K e. CLat /\ S C_ B ) -> ( G ` S ) e. B ) $=
    ( ccla wcel wss wa club cfv eqid clatlem simprd ) DGHBAIJBDKLZLAHBCLAHA
    BPCDEPMFNO $.
  $}

  ${
    clatglbcl2.h1 $e |- B = ( Base ` K ) $.
    clatglbcl2.h2 $e |- G = ( glb ` K ) $.
    $( Any subset of the base set has a GLB in a complete lattice.
       (Contributed by NM, 13-Sep-2018.) $)
    clatglbcl2 $p |- ( ( K e. CLat /\ S C_ B ) -> S e. dom G ) $=
    ( ccla wcel wss wa cpw cdm cbs fvexi elpw2 bilanri wceq cpo club cfv
    eqid isclat simprr sylbi adantr eleqtrrd ) DGHZBAIZJBAKZCLZBUIHUHUGBAAD
    MENOPUGUJUIQZUHUGDRHZDSTZLUIQZUKJJUKAUMCDEUMUAFUBULUNUKUCUDUEUF $.
  $}

  ${
    oduclatb.h1 $e |- D = ( ODual ` O ) $.
    $( Being a complete lattice is self-dual.  (Contributed by Stefan
       O'Rear, 29-Jan-2015.) $)
    oduclatb $p |- ( O e. CLat <-> D e. CLat ) $=
    ( ccla wcel cvv c0 club cfv eqid codu cpo cdm wceq cglb wa dmeqd eqeq1d
    anbi12d isclat elex wn noel wss ssid base0 clatlubcl mpan2 fvprc eqtrid
    mto eleq1d mtbiri con4i cbs oduposb odulub oduglb bitrid odubas 3bitr4g
    cpw ancom pm5.21nii ) BDEZBFEZADEZBDUAVFVGVFUBZVGGDEZVIGGHIZIZGEZVKUCVI
    GGUDVLGUEGGVJGUFVJJUGUHUKVHAGDVHABKIGCBKUIUJULUMUNVFBLEZBHIZMZBUOIZVBZN
    ZBOIZMZVQNZPZPALEZAHIZMZVQNZAOIZMZVQNZPZPVEVGVFVMWCWBWJABFCUPWBWAVRPVFW
    JVRWAVCVFWAWFVRWIVFVTWEVQVFVSWDAVSBFCVSJZUQQRVFVOWHVQVFVNWGAVNBFCVNJZUR
    QRSUSSVPVNVSBVPJZWLWKTVPWDWGAVPABCWMUTWDJWGJTVAVD $.
  $}

  ${
    $d K x $.  $d K y $.  $d x y $.
    $( A complete lattice is a lattice.  (Contributed by NM, 18-Sep-2011.)
       TODO: use ~ eqrelrdv2 to shorten proof and eliminate ~ joindmss and
       ~ meetdmss ? $)
    clatl $p |- ( K e. CLat -> K e. Lat ) $=
    ( vx.wal vy.tru cpo wcel cfv cdm wceq wa eqid simpl a1i cv wi vex eleq2
    imbitrrid adantl cvv sylibrd club cbs cglb cmee ccla clat joindmss wrel
    cpw cjn cxp relxp cop cpr opelxp prss sylbb prex sylibr joindef relssdv
    wss elpw eqssd meetdmss meetdef anim12d imdistani isclat islat 3imtr4i
    ex ) ADEZAUAFZGZAUBFZUIZHZAUCFZGZVQHZIZIVMAUJFZGZVPVPUKZHZAUDFZGZWEHZIZ
    IAUEEAUFEVMWBWJVMVRWFWAWIVMVRWFVMVRIZWDWEWKVPWCADVPJZWCJZVMVRKZUGWKBWEW
    DCWEUHZWKVPVPULZLWKBMZCMZUMZWEEZWQWRUNZVOEZWSWDEVRWTXBNVMWTXBVRXAVQEZWT
    XAVPVBZXCWTWQVPEWRVPEIXDWQWRVPVPUOWQWRVPBOZCOZUPUQXAVPWQWRURVCUSZVOVQXA
    PQRWKVNWCADSWQWRSVNJZWMWNWQSEZWKXELWRSEZWKXFLUTTVAVDVLVMWAWIVMWAIZWHWEX
    KVPAWGDWLWGJZVMWAKZVEXKBWEWHCWOXKWPLXKWTXAVTEZWSWHEWAWTXNNVMWTXNWAXCXGV
    TVQXAPQRXKVSAWGDSWQWRSVSJZXLXMXIXKXELXJXKXFLVFTVAVDVLVGVHVPVNVSAWLXHXOV
    IVPWCAWGWLWMXLVJVK $.
  $}

  ${
    $d .<_ h $.  $d B h $.  $d B x $.  $d H h $.  $d H x $.  $d H y $.
    $d K h $.  $d K x $.  $d K y $.  $d S h $.  $d S x $.  $d S y $.
    $d h x $.  $d h y $.  $d ph x $.  $d ph y $.  $d x y $.
    isglbd.h1 $e |- B = ( Base ` K ) $.
    isglbd.h2 $e |- .<_ = ( le ` K ) $.
    isglbd.h3 $e |- G = ( glb ` K ) $.
    isglbd.h4 $e |- ( ( ph /\ y e. S ) -> H .<_ y ) $.
    isglbd.h5 $e |- ( ( ph /\ x e. B /\ A. y e. S x .<_ y ) -> x .<_ H ) $.
    isglbd.h6 $e |- ( ph -> K e. CLat ) $.
    isglbd.h7 $e |- ( ph -> S C_ B ) $.
    isglbd.h8 $e |- ( ph -> H e. B ) $.
    $( Properties that determine the greatest lower bound of a complete
       lattice.  (Contributed by Mario Carneiro, 19-Mar-2014.) $)
    isglbd $p |- ( ph -> ( G ` S ) = H ) $=
    ( vh wbr wral cfv cv crio ccla biid glbval wceq ralrimiva wcel ralrimiv
    wi wa 3exp wreu wb wss cdm clatglbcl2 syl2anc glbeu breq1 ralbidv breq2
    imbi2d anbi12d riota2 mpbi2and eqtrd ) AEFUARUBZDUBZISZDETZBUBZVJISDETZ
    VMVIISZUKZBCTZULZRCUCZGAVRRCDBEFHIUDJKLVRUEZOPUFAGVJISZDETZVNVMGISZUKZB
    CTZVSGUGZAWADEMUHAWDBCAVMCUIVNWCNUMUJAGCUIVRRCUNWBWEULZWFUOQAVRRCDBEFHI
    UDJKLVTOAHUDUIECUPEFUQUIOPCEFHJLURUSUTVRWGRCGVIGUGZVLWBVQWEWHVKWADEVIGV
    JIVAVBWHVPWDBCWHVOWCVNVIGVMIVCVDVBVEVFUSVGVH $.
  $}

  ${
    $d .<_ y $.  $d .<_ z $.  $d B z $.  $d K y $.  $d K z $.  $d S y $.
    $d S z $.  $d U y $.  $d U z $.  $d y z $.
    lublem.h1 $e |- B = ( Base ` K ) $.
    lublem.h2 $e |- .<_ = ( le ` K ) $.
    lublem.h3 $e |- U = ( lub ` K ) $.
    $( Lemma for the least upper bound properties in a complete lattice.
       (Contributed by NM, 19-Oct-2011.) $)
    lublem $p |- ( ( K e. CLat /\ S C_ B ) -> ( A. y e. S y .<_ ( U ` S ) /\ A.
      z
  e. B ( A. y e. S y .<_ z -> ( U ` S ) .<_ z ) ) ) $=
    ( ccla wcel wss wa simpl clatlubcl2 lubprop ) FKLZDAMZNABCDEFGKHIJRSOAD
    EFHJPQ $.
  $}

  ${
    $d .<_ y $.  $d .<_ z $.  $d B z $.  $d K y $.  $d K z $.  $d S y $.
    $d S z $.  $d U y $.  $d U z $.  $d X y $.  $d X z $.  $d y z $.
    lubub.h1 $e |- B = ( Base ` K ) $.
    lubub.h2 $e |- .<_ = ( le ` K ) $.
    lubub.h3 $e |- U = ( lub ` K ) $.
    $( The LUB of a complete lattice subset is an upper bound.
       (Contributed by NM, 19-Oct-2011.) $)
    lubub $p |- ( ( K e. CLat /\ S C_ B /\ X e. S ) -> X .<_ ( U ` S ) ) $=
    ( vy.tru vz ccla wcel wss cv cfv wbr wral wa wi lublem simpld rspccva
    breq1 stoic3 ) DLMZBANZJOZBCPZEQZJBRZFBMFUIEQZUFUGSUKUHKOZEQJBRUIUMEQTK
    ARAJKBCDEGHIUAUBUJULJFBUHFUIEUDUCUE $.
  $}

  ${
    $d .<_ y $.  $d .<_ z $.  $d B z $.  $d K y $.  $d K z $.  $d S y $.
    $d S z $.  $d U y $.  $d U z $.  $d X y $.  $d X z $.  $d y z $.
    lubl.h1 $e |- B = ( Base ` K ) $.
    lubl.h2 $e |- .<_ = ( le ` K ) $.
    lubl.h3 $e |- U = ( lub ` K ) $.
    $( The LUB of a complete lattice subset is the least bound.
       (Contributed by NM, 19-Oct-2011.) $)
    lubl $p |- ( ( K e. CLat /\ S C_ B /\ X e. B ) -> ( A. y e. S y .<_ X -> (
      U
  ` S ) .<_ X ) ) $=
    ( vz ccla wcel wss cv wbr wral cfv wi breq2 lublem wceq ralbidv imbi12d
    wa simprd rspccva stoic3 ) ELMZCANZBOZKOZFPZBCQZCDRZULFPZSZKAQZGAMUKGFP
    ZBCQZUOGFPZSZUIUJUEUKUOFPBCQURABKCDEFHIJUAUFUQVBKGAULGUBZUNUTUPVAVCUMUS
    BCULGUKFTUCULGUOFTUDUGUH $.
  $}

  ${
    $d .<_ y $.  $d B y $.  $d K y $.  $d S y $.  $d T y $.  $d U y $.
    lubss.h1 $e |- B = ( Base ` K ) $.
    lubss.h2 $e |- .<_ = ( le ` K ) $.
    lubss.h3 $e |- U = ( lub ` K ) $.
    $( Subset law for least upper bounds.  ( upstream label chsupss
       analog.)  (Contributed by NM, 20-Oct-2011.) $)
    lubss $p |- ( ( K e. CLat /\ T C_ B /\ S C_ T ) -> ( U ` S ) .<_ ( U ` T )
      )
  $=
    ( vy.tru ccla wcel wss w3a cfv cv wbr wral simp1 sstr2 impcom clatlubcl
    3adant1 3adant3 3jca wa simpl1 simpl2 ssel2 3ad2antl3 syl3anc ralrimiva
    lubub lubl sylc ) EKLZCAMZBCMZNZUPBAMZCDOZALZNJPZVAFQZJBRBDOVAFQUSUPUTV
    BUPUQURSUQURUTUPURUQUTBCATUAUCUPUQVBURACDEGIUBUDUEUSVDJBUSVCBLZUFUPUQVC
    CLZVDUPUQURVEUGUPUQURVEUHURUPVEVFUQBCVCUIUJACDEFVCGHIUMUKULAJBDEFVAGHIU
    NUO $.
  $}

  ${
    lubel.h1 $e |- B = ( Base ` K ) $.
    lubel.h2 $e |- .<_ = ( le ` K ) $.
    lubel.h3 $e |- U = ( lub ` K ) $.
    $( An element of a set is less than or equal to the least upper bound
       of the set.  (Contributed by NM, 21-Oct-2011.) $)
    lubel $p |- ( ( K e. CLat /\ X e. S /\ S C_ B ) -> X .<_ ( U ` S ) ) $=
    ( ccla wcel wss w3a csn cfv wceq clat wa clatl ssel impcom lubsn syl2an
    3impb wbr snssi lubss syl3an3 3com23 eqbrtrrd ) DJKZFBKZBALZMFNZCOZFBCO
    ZEUKULUMUOFPZUKDQKFAKZUQULUMRDSUMULURBAFTUAACDFGIUBUCUDUKUMULUOUPEUEZUL
    UKUMUNBLUSFBUFAUNBCDEGHIUGUHUIUJ $.
  $}

  ${
    $d .\/ x $.  $d .\/ y $.  $d .\/ z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d S x $.  $d S y $.  $d S z $.
    $d T x $.  $d T y $.  $d T z $.  $d U x $.  $d U y $.  $d U z $.
    $d x y $.  $d x z $.  $d y z $.
    lubun.h1 $e |- B = ( Base ` K ) $.
    lubun.h2 $e |- .\/ = ( join ` K ) $.
    lubun.h3 $e |- U = ( lub ` K ) $.
    $( The LUB of a union.  (Contributed by NM, 5-Mar-2012.) $)
    lubun $p |- ( ( K e. CLat /\ S C_ B /\ T C_ B ) -> ( U ` ( S u. T ) ) = ( (
      U
  ` S ) .\/ ( U ` T ) ) ) $=
    ( vy.tru vx.wal vz wcel wbr wral wi wa syl3anc syl2anc adantr ccla cple
    wss w3a cun cfv cv crio eqid biid simp1 unss biimpi 3adant1 lubval clat
    clatl 3ad2ant1 clatlubcl 3adant3 3adant2 latjcl simpl1 syl simpl2 simpr
    co sseldd simpl3 lubel latlej1 lattrd ralrimiva latlej2 ralunb sylanbrc
    wceq breq2 ralbidv imbi12d rspcv mpid imp ad2ant2rl anim12d wb latjle12
    lubl syl13anc sylibd biimtrid adantrr latasymb mpbi2and ex elun sylan2b
    wo jaodan breq1 imbi2d anbi12d biimprcd impbid riota5 eqtrd ) FUAMZBAUC
    ZCAUCZUDZBCUEZDUFJUGZKUGZFUBUFZNZJXKOZXLLUGZXNNZJXKOZXMXQXNNZPZLAOZQZKA
    UHBDUFZCDUFZEVGZXJYCKAJLXKDFXNUAGXNUIZIYCUJXGXHXIUKXHXIXKAUCZXGXHXIQYHB
    CAULUMUNUOXJYCKAYFXJFUPMZYDAMZYEAMZYFAMZXGXHYIXIFUQZURZXGXHYJXIABDFGIUS
    ZUTZXGXIYKXHACDFGIUSZVAZAEFYDYEGHVBZRZXJXMAMZQZYCXMYFVQZUUBYCUUCUUBYCQX
    MYFXNNZYFXMXNNZUUCXJYBUUDUUAXPXJYBUUDXJYBXLYFXNNZJXKOZUUDXJUUFJBOUUFJCO
    UUGXJUUFJBXJXLBMZQZAFXNXLYDYFGYGUUIXGYIXGXHXIUUHVCZYMVDZUUIBAXLXGXHXIUU
    HVEZXJUUHVFZVHUUIXGXHYJUUJUULYOSZUUIYIYJYKYLUUKUUNUUIXGXIYKUUJXGXHXIUUH
    VIYQSZYSRUUIXGUUHXHXLYDXNNUUJUUMUULABDFXNXLGYGIVJRUUIYIYJYKYDYFXNNUUKUU
    NUUOAEFXNYDYEGYGHVKRVLZVMXJUUFJCXJXLCMZQZAFXNXLYEYFGYGXJYIUUQYNTZUURCAX
    LXGXHXIUUQVIZXJUUQVFZVHUURXGXIYKXGXHXIUUQVCZUUTYQSZXJYLUUQYTTUURXGUUQXI
    XLYEXNNUVBUVAUUTACDFXNXLGYGIVJRUURYIYJYKYEYFXNNUUSUURXGXHYJUVBXGXHXIUUQ
    VEYOSUVCAEFXNYDYEGYGHVNRVLZVMUUFJBCVOVPXJYLYBUUGUUDPZPYTYAUVELYFAXQYFVQ
    ZXSUUGXTUUDUVFXRUUFJXKXQYFXLXNVRVSXQYFXMXNVRVTWAVDWBWCWDUUBXPUUEYBUUBXP
    UUEXPXOJBOZXOJCOZQZUUBUUEXOJBCVOUUBUVIYDXMXNNZYEXMXNNZQZUUEUUBUVGUVJUVH
    UVKUUBXGXHUUAUVGUVJPXGXHXIUUAVCZXGXHXIUUAVEXJUUAVFZAJBDFXNXMGYGIWHRUUBX
    GXIUUAUVHUVKPUVMXGXHXIUUAVIUVNAJCDFXNXMGYGIWHRWEUUBYIYJYKUUAUVLUUEWFUUB
    XGYIUVMYMVDZXJYJUUAYPTXJYKUUAYRTUVNAEFXNYDYEXMGYGHWGWIWJWKWCWLUUBUUDUUE
    QUUCWFZYCUUBYIUUAYLUVPUVOUVNXJYLUUAYTTAFXNXMYFGYGWMRTWNWOXJUUCYCPZUUAXJ
    UUGXSYFXQXNNZPZLAOZUVQXJUUFJXKXLXKMXJUUHUUQWRUUFXLBCWPXJUUHUUFUUQUUPUVD
    WSWQVMXJUVSLAXJXQAMZQZXSYDXQXNNZYEXQXNNZQZUVRXSXRJBOZXRJCOZQUWBUWEXRJBC
    VOUWBUWFUWCUWGUWDUWBXGXHUWAUWFUWCPXGXHXIUWAVCZXGXHXIUWAVEZXJUWAVFZAJBDF
    XNXQGYGIWHRUWBXGXIUWAUWGUWDPUWHXGXHXIUWAVIZUWJAJCDFXNXQGYGIWHRWEWKUWBYI
    YJYKUWAUWEUVRWFUWBXGYIUWHYMVDUWBXGXHYJUWHUWIYOSUWBXGXIYKUWHUWKYQSUWJAEF
    XNYDYEXQGYGHWGWIWJVMUUCYCUUGUVTQUUCXPUUGYBUVTUUCXOUUFJXKXMYFXLXNVRVSUUC
    YAUVSLAUUCXTUVRXSXMYFXQXNWTXAVSXBXCSTXDXEXF $.
  $}

  ${
    $d .<_ y $.  $d .<_ z $.  $d B y $.  $d B z $.  $d G y $.  $d G z $.
    $d K y $.  $d K z $.  $d S y $.  $d S z $.  $d y z $.
    clatglb.h1 $e |- B = ( Base ` K ) $.
    clatglb.h2 $e |- .<_ = ( le ` K ) $.
    clatglb.h3 $e |- G = ( glb ` K ) $.
    $( Properties of greatest lower bound of a complete lattice.
       (Contributed by NM, 5-Dec-2011.) $)
    clatglb $p |- ( ( K e. CLat /\ S C_ B ) -> ( A. y e. S ( G ` S ) .<_ y /\
      A.
  z e. B ( A. y e. S z .<_ y -> z .<_ ( G ` S ) ) ) ) $=
    ( ccla wcel wss wa simpl clatglbcl2 glbprop ) FKLZDAMZNABCDEFGKHIJRSOAD
    EFHJPQ $.
  $}

  ${
    clatglble.h1 $e |- B = ( Base ` K ) $.
    clatglble.h2 $e |- .<_ = ( le ` K ) $.
    clatglble.h3 $e |- G = ( glb ` K ) $.
    $( The greatest lower bound is the least element.  (Contributed by NM,
       5-Dec-2011.) $)
    clatglble $p |- ( ( K e. CLat /\ S C_ B /\ X e. S ) -> ( G ` S ) .<_ X ) $=
    ( ccla wcel wss w3a simp1 cdm clatglbcl2 3adant3 simp3 glble ) DJKZBALZ
    FBKZMABCDEJFGHITUAUBNTUABCOKUBABCDGIPQTUAUBRS $.
  $}

  ${
    $d .<_ y $.  $d .<_ z $.  $d B y $.  $d B z $.  $d G y $.  $d G z $.
    $d K y $.  $d K z $.  $d S y $.  $d S z $.  $d X y $.  $d X z $.
    $d y z $.
    clatleglb.h1 $e |- B = ( Base ` K ) $.
    clatleglb.h2 $e |- .<_ = ( le ` K ) $.
    clatleglb.h3 $e |- G = ( glb ` K ) $.
    $( Two ways of expressing "less than or equal to the greatest lower
       bound."  (Contributed by NM, 5-Dec-2011.) $)
    clatleglb $p |- ( ( K e. CLat /\ X e. B /\ S C_ B ) -> ( X .<_ ( G ` S )
      <->
  A. y e. S X .<_ y ) ) $=
    ( vz ccla wcel wss wbr cv wral wa wi breq1 w3a clatglble 3expa 3adantl2
    cfv clat simpl1 clatl syl simpl2 clatglbcl 3adant2 adantr ssel 3ad2ant3
    imp lattr syl13anc mpan2d ralrimdva clatglb wceq ralbidv imbi12d rspccv
    simpl2im ex com23 3imp impbid ) ELMZGAMZCANZUAZGCDUEZFOZGBPZFOZBCQZVNVP
    VRBCVNVQCMZRZVPVOVQFOZVRVKVMVTWBVLVKVMVTWBACDEFVQHIJUBUCUDWAEUFMZVLVOAM
    ZVQAMZVPWBRVRSWAVKWCVKVLVMVTUGEUHUIVKVLVMVTUJVNWDVTVKVMWDVLACDEHJUKULUM
    VNVTWEVMVKVTWESVLCAVQUNUOUPAEFGVOVQHIUQURUSUTVKVLVMVSVPSZVKVMVLWFVKVMVL
    WFSZVKVMRWBBCQKPZVQFOZBCQZWHVOFOZSZKAQWGABKCDEFHIJVAWLWFKGAWHGVBZWJVSWK
    VPWMWIVRBCWHGVQFTVCWHGVOFTVDVEVFVGVHVIVJ $.
  $}

  ${
    $d .<_ y $.  $d B y $.  $d G y $.  $d K y $.  $d S y $.  $d T y $.
    clatglbss.h1 $e |- B = ( Base ` K ) $.
    clatglbss.h2 $e |- .<_ = ( le ` K ) $.
    clatglbss.h3 $e |- G = ( glb ` K ) $.
    $( Subset law for greatest lower bound.  (Contributed by Mario
       Carneiro, 16-Apr-2014.) $)
    clatglbss $p |- ( ( K e. CLat /\ T C_ B /\ S C_ T ) -> ( G ` T ) .<_ ( G `
      S
  ) ) $=
    ( vy.tru ccla wcel wss w3a cfv wbr cv wral wa syl3anc clatglble 3adant3
    simpl1 simpl2 simp3 sselda ralrimiva wb clatglbcl sstr ancoms clatleglb
    simp1 3adant1 mpbird ) EKLZCAMZBCMZNZCDOZBDOFPZUTJQZFPZJBRZUSVCJBUSVBBL
    ZSUPUQVBCLVCUPUQURVEUCUPUQURVEUDUSBCVBUPUQURUEUFACDEFVBGHIUATUGUSUPUTAL
    ZBAMZVAVDUHUPUQURUMUPUQVFURACDEGIUIUBUQURVGUPURUQVGBCAUJUKUNAJBDEFUTGHI
    ULTUO $.
  $}

  ${
    clatp0cl.h1 $e |- B = ( Base ` W ) $.
    clatp0cl.h2 $e |- .0. = ( 0. ` W ) $.
    $( The poset zero of a complete lattice belongs to its base.
       (Contributed by Thierry Arnoux, 17-Feb-2018.) $)
    clatp0cl $p |- ( W e. CLat -> .0. e. B ) $=
    ( ccla wcel cglb cfv eqid p0val wss ssid clatglbcl mpan2 eqeltrd ) BFGZ
    CABHIZIZAARBFCDRJZEKQAALSAGAMAARBDTNOP $.
  $}

  ${
    clatp1cl.h1 $e |- B = ( Base ` W ) $.
    clatp1cl.h2 $e |- .1. = ( 1. ` W ) $.
    $( The poset one of a complete lattice belongs to its base.
       (Contributed by Thierry Arnoux, 17-Feb-2018.) $)
    clatp1cl $p |- ( W e. CLat -> .1. e. B ) $=
    ( ccla wcel club cfv eqid p1val wss ssid clatlubcl mpan2 eqeltrd ) CFGZ
    BACHIZIZAARBCFDRJZEKQAALSAGAMAARCDTNOP $.
  $}

  ${
    $d B s $.  $d G s $.  $d K t $.  $d K x $.  $d K y $.  $d K z $.
    $d U s $.  $d ph s $.  $d t x $.  $d t y $.  $d t z $.  $d x y $.
    $d x z $.  $d y z $.
    isclatd.h1 $e |- ( ph -> B = ( Base ` K ) ) $.
    isclatd.h2 $e |- ( ph -> U = ( lub ` K ) ) $.
    isclatd.h3 $e |- ( ph -> G = ( glb ` K ) ) $.
    isclatd.h4 $e |- ( ph -> K e. Poset ) $.
    isclatd.h5 $e |- ( ( ph /\ s C_ B ) -> s e. dom U ) $.
    isclatd.h6 $e |- ( ( ph /\ s C_ B ) -> s e. dom G ) $.
    $( The predicate "is a complete lattice" (deduction form).
       (Contributed by Zhi Wang, 29-Sep-2024.) $)
    isclatd $p |- ( ph -> K e. CLat ) $=
    ( vy.tru vx.wal vt vz wcel cv wbr wral cpo club cfv wceq cglb ccla cple
    cdm cbs cpw wi wa wreu crab eqid lubdm ssrab2 eqsstrdi wss elpwi sylan2
    ralrimiva dfss3 sylibr pweqd dmeqd 3sstr3d eqssd glbdm biimpri syl12anc
    biid isclat ) AFUAQZFUBUCZUHZFUIUCZUJZUDZFUEUCZUHZVRUDZFUFQZJAVPVRAVPMR
    ZNRZFUGUCZSMORZTWDPRZWFSMWGTWEWHWFSUKPVQTULZNVQUMZOVRUNVRAWINVQMPOVOFWF
    UAVQUOZWFUOZVOUOZWIVLJUPWJOVRUQURABUJZDUHZVRVPACRZWOQZCWNTWNWOUSAWQCWNW
    PWNQZAWPBUSZWQWPBUTZKVAVBCWNWOVCVDABVQGVEZADVOHVFVGVHAWAVRAWAWEWDWFSMWG
    TWHWDWFSMWGTWHWEWFSUKPVQTULZNVQUMZOVRUNVRAXBNVQMPOVTFWFUAWKWLVTUOZXBVLJ
    VIXCOVRUQURAWNEUHZVRWAAWPXEQZCWNTWNXEUSAXFCWNWRAWSXFWTLVAVBCWNXEVCVDXAA
    EVTIVFVGVHWCVNVSWBULULVQVOVTFWKWMXDVMVJVK $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Distributive lattices
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( The class of distributive lattices. $)
    cdlat $a class DLat $.
  $}

  ${
    $d b j $.  $d b k $.  $d b m $.  $d b x $.  $d b y $.  $d b z $.
    $d j k $.  $d j m $.  $d j x $.  $d j y $.  $d j z $.  $d k m $.
    $d k x $.  $d k y $.  $d k z $.  $d m x $.  $d m y $.  $d m z $.
    $d x y $.  $d x z $.  $d y z $.
    $( A _distributive lattice_ is a lattice in which meets distribute over
       joins, or equivalently ( ~ latdisd ) joins distribute over meets.
       (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    df-dlat $a |- DLat = { k e. Lat | [. ( Base ` k ) / b ]. [. ( join ` k ) /
      j
  ]. [. ( meet ` k ) / m ]. A. x e. b A. y e. b A. z e. b ( x m ( y j z ) ) = (
  ( x m y ) j ( x m z ) ) } $.
  $}

  ${
    $d ./\ b $.  $d ./\ j $.  $d ./\ k $.  $d ./\ m $.  $d ./\ x $.
    $d ./\ y $.  $d ./\ z $.  $d .\/ b $.  $d .\/ j $.  $d .\/ k $.
    $d .\/ m $.  $d .\/ x $.  $d .\/ y $.  $d .\/ z $.  $d B b $.
    $d B j $.  $d B k $.  $d B m $.  $d B x $.  $d B y $.  $d B z $.
    $d K b $.  $d K j $.  $d K k $.  $d K m $.  $d K x $.  $d K y $.
    $d K z $.  $d b j $.  $d b k $.  $d b m $.  $d b x $.  $d b y $.
    $d b z $.  $d j k $.  $d j m $.  $d j x $.  $d j y $.  $d j z $.
    $d k m $.  $d k x $.  $d k y $.  $d k z $.  $d m x $.  $d m y $.
    $d m z $.  $d x y $.  $d x z $.  $d y z $.
    isdlat.h1 $e |- B = ( Base ` K ) $.
    isdlat.h2 $e |- .\/ = ( join ` K ) $.
    isdlat.h3 $e |- ./\ = ( meet ` K ) $.
    $( Property of being a distributive lattice.  (Contributed by Stefan
       O'Rear, 30-Jan-2015.) $)
    isdlat $p |- ( K e. DLat <-> ( K e. Lat /\ A. x e. B A. y e. B A. z e. B (
      x
  ./\ ( y .\/ z ) ) = ( ( x ./\ y ) .\/ ( x ./\ z ) ) ) ) $=
    ( vj vm vb cv co wceq wral cmee cfv wsbc vk cjn cbs cdlat fveq2 eqtr4di
    clat sbceq1d sbceqbid fvexi wb raleq raleqbi1dv simpr eqidd simpl oveqd
    oveq123d eqeq12d ralbidv 2ralbidv sylan9bb sbc3ie bitrdi df-dlat elrab2
    wa 3impb ) ANZCNZDNZKNZOZLNZOZVIVJVNOZVIVKVNOZVLOZPZDMNZQZCVTQZAVTQZLUA
    NZRSZTZKWDUBSZTZMWDUCSZTZVIVJVKEOZGOZVIVJGOZVIVKGOZEOZPZDBQZCBQABQZUAFU
    GUDWDFPZWJWCLGTZKETZMBTWRWSWHXAMWIBWSWIFUCSBWDFUCUEHUFWSWFWTKWGEWSWGFUB
    SEWDFUBUEIUFWSWCLWEGWSWEFRSGWDFRUEJUFUHUIUIWCWRMBEKLGBFUCHUJEFUBIUJGFRJ
    UJVTBPZVLEPZVNGPZWCWRUKXBWCVSDBQZCBQZABQXCXDVGZWRWBXFAVTBWAXECVTBVSDVTB
    ULUMUMXGXEWQABBCXGVSWPDBXGVOWLVRWOXGVIVIVMWKVNGXCXDUNZXGVIUOXGVLEVJVKXC
    XDUPZUQURXGVPWMVQWNVLEXIXGVNGVIVJXHUQXGVNGVIVKXHUQURUSUTVAVBVHVCVDACDKU
    ALMVEVF $.
  $}

  ${
    $d ./\ x $.  $d ./\ y $.  $d ./\ z $.  $d .\/ x $.  $d .\/ y $.
    $d .\/ z $.  $d B x $.  $d B y $.  $d B z $.  $d K x $.  $d K y $.
    $d K z $.  $d X x $.  $d X y $.  $d X z $.  $d Y x $.  $d Y y $.
    $d Y z $.  $d Z x $.  $d Z y $.  $d Z z $.  $d x y $.  $d x z $.
    $d y z $.
    dlatmjdi.h1 $e |- B = ( Base ` K ) $.
    dlatmjdi.h2 $e |- .\/ = ( join ` K ) $.
    dlatmjdi.h3 $e |- ./\ = ( meet ` K ) $.
    $( In a distributive lattice, meets distribute over joins.
       (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    dlatmjdi $p |- ( ( K e. DLat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X ./\
      (
  Y .\/ Z ) ) = ( ( X ./\ Y ) .\/ ( X ./\ Z ) ) ) $=
    ( vx.wal vy.tru vz wcel cv co wceq wral oveq1 eqeq12d cdlat clat isdlat
    w3a simprbi oveq12d oveq2d oveq2 oveq1d rspc3v mpan9 ) CUANZKOZLOZMOZBP
    ZDPZUMUNDPZUMUODPZBPZQZMARLARKARZEANFANGANUDEFGBPZDPZEFDPZEGDPZBPZQZULC
    UBNVBKALMBCDHIJUCUEVAVHEUPDPZEUNDPZEUODPZBPZQEFUOBPZDPZVEVKBPZQKEFLMGAA
    AUMEQZUQVIUTVLUMEUPDSVPURVJUSVKBUMEUNDSUMEUODSUFTUNFQZVIVNVLVOVQUPVMEDU
    NFUOBSUGVQVJVEVKBUNFEDUHUITUOGQZVNVDVOVGVRVMVCEDUOGFBUHUGVRVKVFVEBUOGED
    UHUGTUJUK $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.  $d y z $.
    $( A distributive lattice is a lattice.  (Contributed by Stefan O'Rear,
       30-Jan-2015.) $)
    dlatl $p |- ( K e. DLat -> K e. Lat ) $=
    ( vx.wal vy.tru vz cdlat wcel clat cv cjn cfv cmee wceq cbs wral isdlat
    co eqid simplbi ) AEFAGFBHZCHZDHZAIJZPAKJZPSTUCPSUAUCPUBPLDAMJZNCUDNBUD
    NBUDCDUBAUCUDQUBQUCQOR $.
  $}

  ${
    $d D x $.  $d D y $.  $d D z $.  $d K x $.  $d K y $.  $d K z $.
    $d V x $.  $d V y $.  $d V z $.  $d x y $.  $d x z $.  $d y z $.
    odudlatb.h1 $e |- D = ( ODual ` K ) $.
    $( The dual of a distributive lattice is a distributive lattice and
       conversely.  (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    odudlatb $p |- ( K e. V -> ( K e. DLat <-> D e. DLat ) ) $=
    ( vx.wal vy.tru vz wcel clat cv cjn cfv co cmee wceq wral wa cdlat eqid
    isdlat cbs latdisd bicomd pm5.32i odulatb anbi1d bitrid odujoin odumeet
    odubas 3bitr4g ) BCHZBIHZEJZFJZGJZBKLZMBNLZMUNUOURMUNUPURMUQMOGBUALZPFU
    SPEUSPZQZAIHZUNUOUPURMUQMUNUOUQMUNUPUQMURMOGUSPFUSPEUSPZQZBRHARHVAUMVCQ
    ULVDUMUTVCUMVCUTEUSFGUQBURUSSZUQSZURSZUBUCUDULUMVBVCABCDUEUFUGEUSFGUQBU
    RVEVFVGTEUSFGURAUQUSABDVEUJAURBDVGUHAUQBDVFUITUK $.
  $}

  ${
    dlatjmdi.h1 $e |- B = ( Base ` K ) $.
    dlatjmdi.h2 $e |- .\/ = ( join ` K ) $.
    dlatjmdi.h3 $e |- ./\ = ( meet ` K ) $.
    $( In a distributive lattice, joins distribute over meets.
       (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    dlatjmdi $p |- ( ( K e. DLat /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X .\/
      (
  Y ./\ Z ) ) = ( ( X .\/ Y ) ./\ ( X .\/ Z ) ) ) $=
    ( cdlat wcel codu cfv w3a co wceq eqid odudlatb ibi odujoin dlatmjdi
    odubas odumeet sylan ) CKLZCMNZKLZEALFALGALOEFGDPBPEFBPEGBPDPQUFUHUGCKU
    GRZSTADUGBEFGAUGCUIHUCUGDCUIJUAUGBCUIIUDUBUE $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Subset order structures
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Class function defining inclusion posets. $)
    cipo $a class toInc $.
  $}

  ${
    $d f o $.  $d f x $.  $d f y $.  $d o x $.  $d o y $.  $d x y $.
    $( For any family of sets, define the poset of that family ordered by
       inclusion.  See ~ ipobas , ~ ipolerval , and ~ ipole for its
       contract.

       _EDITORIAL_:  I'm not thrilled with the name.  Any suggestions?
       (Contributed by Stefan O'Rear, 30-Jan-2015.)
       (New usage is discouraged.) $)
    df-ipo $a |- toInc = ( f e. _V |-> [_ { <. x , y >. | ( { x , y } C_ f /\ x
  C_ y ) } / o ]_ ( { <. ( Base ` ndx ) , f >. , <. ( TopSet ` ndx ) , ( ordTop
  ` o ) >. } u. { <. ( le ` ndx ) , o >. , <. ( oc ` ndx ) , ( x e. f |-> U. {
  y e. f | ( y i^i x ) = (/) } ) >. } ) ) $.
  $}

  ${
    $( The structure of ~ df-ipo is a structure defining indices up to 11.
       (Contributed by Mario Carneiro, 25-Oct-2015.) $)
    ipostr $p |- ( { <. ( Base ` ndx ) , B >. , <. ( TopSet ` ndx ) , J >. } u.
      {
  <. ( le ` ndx ) , .<_ >. , <. ( oc ` ndx ) , ._|_ >. } ) Struct <. 1 , ; 1 1
  >. $=
    ( c1 cc0 cdc cnx cbs cfv cop cts cpr cple coc 1nn basendx strle2 1nn0
    c9 1lt9 tsetndx 10nn plendx 0nn0 0lt1 declt decnncl ocndx 9lt10 strleun
    9nn ) ETEFGZEEGZHIJZAKHLJZBKMHNJZCKHOJZDKMUOUPETABPQUAULUBRUQURUMUNCDUC
    UDEFESUEPUFUGEESPUHUIRUJUK $.
  $}

  ${
    $d .<_ f $.  $d .<_ o $.  $d F f $.  $d F o $.  $d F x $.  $d F y $.
    $d I x $.  $d I y $.  $d V x $.  $d V y $.  $d f o $.  $d f x $.
    $d f y $.  $d o x $.  $d o y $.  $d x y $.
    ipoval.h1 $e |- I = ( toInc ` F ) $.
    ipoval.h2 $e |- .<_ = { <. x , y >. | ( { x , y } C_ F /\ x C_ y ) } $.
    $( Value of the inclusion poset.  (Contributed by Stefan O'Rear,
       30-Jan-2015.) $)
    ipoval $p |- ( F e. V -> I = ( { <. ( Base ` ndx ) , F >. , <. ( TopSet `
      ndx
  ) , ( ordTop ` .<_ ) >. } u. { <. ( le ` ndx ) , .<_ >. , <. ( oc ` ndx ) , (
  x e. F |-> U. { y e. F | ( y i^i x ) = (/) } ) >. } ) ) $=
    ( cbvex4vw.vf vo wcel cvv cnx cfv cop cpr cv wceq wa opeq2d cbs cts coc
    cordt cple cin crab cuni cmpt cun elex cipo wss copab csb cxp xpex prss
    c0 vex biranri ssopab2i df-xp sseqtrri ssexi a1i sseq2 opabbidv eqtr4di
    anbi1d simpl simpr fveq2d preq12d rabeq unieqd mpteq12dv adantr uneq12d
    id csbied2 df-ipo prex unex fvmpt eqtrid syl ) CFKCLKZDMUANZCOZMUBNZEUD
    NZOZPZMUENZEOZMUCNZACBQZAQZUFUSRZBCUGZUHZUIZOZPZUJZRCFUKWHDCULNXFGICJWS
    WRPZIQZUMZWSWRUMZSZABUNZWIXHOZWKJQZUDNZOZPZWOXNOZWQAXHWTBXHUGZUHZUIZOZP
    ZUJZUOXFLULXHCRZJXLEYDXFLXLLKYEXLXHXHUPZXHXHIUTZYGUQXLWSXHKWRXHKSZABUNY
    FXKYHABYHXIXJWSWRXHAUTBUTURVAVBAXHXHBVCVDVEVFYEXLXGCUMZXJSZABUNEYEXKYJA
    BYEXIYIXJXHCXGVGVJVHHVIYEXNERZSZXQWNYCXEYLXMWJXPWMYLXHCWIYEYKVKTYLXOWLW
    KYLXNEUDYEYKVLZVMTVNYLXRWPYBXDYLXNEWOYMTYLYAXCWQYEYAXCRYKYEAXHXTCXBYEVT
    YEXSXAWTBXHCVOVPVQVRTVNVSWAABIJWBWNXEWJWMWCWPXDWCWDWEWFWG $.
  $}

  ${
    $d F x $.  $d F y $.  $d I x $.  $d I y $.  $d V x $.  $d V y $.
    $d x y $.
    ipobas.h1 $e |- I = ( toInc ` F ) $.
    $( Base set of the inclusion poset.  (Contributed by Stefan O'Rear,
       30-Jan-2015.)  (Revised by Mario Carneiro, 25-Oct-2015.) $)
    ipobas $p |- ( F e. V -> F = ( Base ` I ) ) $=
    ( vx.wal vy.tru wcel cnx cbs cfv cop cts cv cpr wss wa copab cordt cple
    c1 coc cin c0 wceq crab cuni cmpt cun cdc ipostr baseid csn ssun1 sstri
    snsspr1 strfv eqid ipoval fveq2d eqtr4d ) ACGZAHIJAKZHLJEMZFMZNAOVCVDOP
    EFQZRJZKZNZHSJVEKHUAJEAVDVCUBUCUDFAUEUFUGZKNZUHZIJBIJAVKICTTTUIKAVFVEVI
    UJUKVBULVHVKVBVGUOVHVJUMUNUPVABVKIEFABVECDVEUQURUSUT $.
  $}

  ${
    $d F x $.  $d F y $.  $d I x $.  $d I y $.  $d V x $.  $d V y $.
    $d x y $.
    ipolerval.h1 $e |- I = ( toInc ` F ) $.
    $( Relation of the inclusion poset.  (Contributed by Stefan O'Rear,
       30-Jan-2015.) $)
    ipolerval $p |- ( F e. V -> { <. x , y >. | ( { x , y } C_ F /\ x C_ y ) }
      =
  ( le ` I ) ) $=
    ( wcel cv cpr wss wa copab cnx cfv cop cple wceq cvv vex c1 cbs cts coc
    cordt cin c0 crab cuni cmpt cun cxp prss biranri ssopab2i df-xp sqxpexg
    sseqtrri ssexg sylancr cdc pleid csn snsspr1 ssun2 sstri strfv syl eqid
    ipostr ipoval fveq2d eqtr4d ) CEGZAHZBHZICJZVNVOJZKZABLZMUANCOMUBNVSUDN
    ZOIZMPNVSOZMUCNACVOVNUEUFQBCUGUHUIZOZIZUJZPNZDPNVMVSRGZVSWGQVMVSCCUKZJW
    IRGWHVSVNCGVOCGKZABLWIVRWJABWJVPVQVNVOCASBSULUMUNACCBUOUQCEUPVSWIRURUSV
    SWFPRTTTUTOCVTVSWCVIVAWBVBWEWFWBWDVCWEWAVDVEVFVGVMDWFPABCDVSEFVSVHVJVKV
    L $.
  $}

  ${
    $d F x $.  $d F y $.  $d I x $.  $d I y $.  $d V x $.  $d V y $.
    $d x y $.
    ipotset.h1 $e |- I = ( toInc ` F ) $.
    ipotset.h2 $e |- .<_ = ( le ` I ) $.
    $( Topology of the inclusion poset.  (Contributed by Mario Carneiro,
       24-Oct-2015.) $)
    ipotset $p |- ( F e. V -> ( ordTop ` .<_ ) = ( TopSet ` I ) ) $=
    ( vx.wal vy.tru wcel cv cpr wss cordt cfv cnx cop cts cple wceq c1 crab
    wa copab cbs coc cin c0 cuni cmpt cun cvv cdc ipostr tsetid csn snsspr2
    fvex ssun1 sstri strfv ax-mp ipolerval eqtr4id fveq2d ipoval 3eqtr4a
    eqid ) ADIZGJZHJZKALVIVJLUBGHUCZMNZOUDNAPZOQNVLPZKZORNVKPOUENGAVJVIUFUG
    SHAUAUHUIZPKZUJZQNZCMNBQNVLUKIVLVSSVKMUQVLVRQUKTTTULPAVLVKVPUMUNVNUOVOV
    RVMVNUPVOVQURUSUTVAVHCVKMVHCBRNVKFGHABDEVBVCVDVHBVRQGHABVKDEVKVGVEVDVF
    $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d F x $.  $d F y $.  $d I x $.  $d I y $.
    $d V x $.  $d V y $.  $d X x $.  $d X y $.  $d Y x $.  $d Y y $.
    $d x y $.
    ipole.h1 $e |- I = ( toInc ` F ) $.
    ipole.h2 $e |- .<_ = ( le ` I ) $.
    $( Weak order condition of the inclusion poset.  (Contributed by Stefan
       O'Rear, 30-Jan-2015.) $)
    ipole $p |- ( ( F e. V /\ X e. F /\ Y e. F ) -> ( X .<_ Y <-> X C_ Y ) ) $=
    ( vx.wal vy.tru wcel w3a cv cpr wss wa wbr wb wceq 3adant1 copab preq12
    sseq1d sseq12 anbi12d eqid brabga cple ipolerval eqtr4id breqd 3ad2ant1
    cfv prssi biantrurd 3bitr4d ) ADKZEAKZFAKZLZEFIMZJMZNZAOZVAVBOZPZIJUAZQ
    ZEFNZAOZEFOZPZEFCQZVKURUSVHVLRUQVFVLIEFJVGAAVAESVBFSPZVDVJVEVKVNVCVIAVA
    VBEFUBUCVAEVBFUDUEVGUFUGTUQURVMVHRUSUQCVGEFUQCBUHUMVGHIJABDGUIUJUKULUTV
    JVKURUSVJUQEFAUNTUOUP $.
  $}

  ${
    ipolt.h1 $e |- I = ( toInc ` F ) $.
    ipolt.h2 $e |- .< = ( lt ` I ) $.
    $( Strict order condition of the inclusion poset.  (Contributed by
       Stefan O'Rear, 30-Jan-2015.) $)
    ipolt $p |- ( ( F e. V /\ X e. F /\ Y e. F ) -> ( X .< Y <-> X C. Y ) ) $=
    ( wcel w3a cple cfv wbr wne wa wss wpss eqid wb cvv ipole anbi1d pltval
    cipo fvexi mp3an1 3adant1 df-pss a1i 3bitr4d ) BDIZEBIZFBIZJZEFCKLZMZEF
    NZOZEFPZUQOZEFAMZEFQZUNUPUSUQBCUODEFGUORZUAUBULUMVAURSZUKCTIULUMVDCBUDG
    UETBBACUOEFVCHUCUFUGVBUTSUNEFUHUIUJ $.
  $}

  ${
    $d F a $.  $d F b $.  $d F c $.  $d I a $.  $d I b $.  $d I c $.
    $d a b $.  $d a c $.  $d b c $.
    ipopos.h1 $e |- I = ( toInc ` F ) $.
    $( The inclusion poset on a family of sets is actually a poset.
       (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    ipopos $p |- I e. Poset $=
    ( va vb vc cvv wcel cpo cfv cipo a1i cv wa wbr wss wb ipole w3a anbi12d
    cple fvexi ipobas eqidd ssid eqid 3anidm23 mpbiri weq simpl simpr eqssd
    3com23 biimtrdi wi sstr 3adant3r3 3adant3r1 3adant3r2 3imtr4d isposd wn
    c0 fvprc eqtrid 0pos eqeltrdi pm2.61i ) AGHZBIHVIDAEFBBUAJZGBGHVIBAKCUB
    LABGCUCVIVJUDVIDMZAHZNVKVKVJOZVKVKPZVKUEVIVLVMVNQABVJGVKVKCVJUFZRUGUHVI
    VLEMZAHZSZVKVPVJOZVPVKVJOZNVKVPPZVPVKPZNZDEUIVRVSWAVTWBABVJGVKVPCVORZVI
    VQVLVTWBQABVJGVPVKCVORUMTWCVKVPWAWBUJWAWBUKULUNVIVLVQFMZAHZSNZWAVPWEPZN
    ZVKWEPZVSVPWEVJOZNVKWEVJOZWIWJUOWGVKVPWEUPLWGVSWAWKWHVIVLVQVSWAQWFWDUQV
    IVQWFWKWHQVLABVJGVPWECVORURTVIVLWFWLWJQVQABVJGVKWECVORUSUTVAVIVBZBVCIWM
    BAKJVCCAKVDVEVFVGVH $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d x y $.  $d x z $.  $d y z $.
    $( Condition for a family of sets to be directed by inclusion.
       (Contributed by Stefan O'Rear, 2-Apr-2015.) $)
    isipodrs $p |- ( ( toInc ` A ) e. Dirset <-> ( A e. _V /\ A =/= (/) /\ A. x
  e. A A. y e. A E. z e. A ( x u. y ) C_ z ) ) $=
    ( cipo cfv wcel cvv c0 wne cv wss wrex wral w3a cbs eqid wa wb anbi12d
    cdrs cun wceq drsbn0 neneqd wn fvprc fveq2d base0 eqtr4di nsyl2 cproset
    simp1 cple wbr isdrs ipopos posprs mp1i id 2thd ipobas neeq1 raleqbi1dv
    cpo rexeq syl simpll simplrl simpr syl3anc simplrr unss bitrdi rexbidva
    ipole 2ralbidva anbi2d bitr3d 3anass 3bitr4g bitrid pm5.21nii ) BEFZUAG
    ZBHGZWFBIJZAKZCKZUBDKZLZDBMZCBNABNZOZWEWDPFZIUCWFWEWOIWOWDWOQZUDUEWFUFZ
    WOIPFIWQWDIPBEUGUHUIUJUKWFWGWMUMWEWDULGZWOIJZWHWJWDUNFZUOZWIWJWTUOZRZDW
    OMZCWONZAWONZOZWFWNAWOCDWDWTWPWTQZUPWFWRWSXFRZRWFWGWMRZRXGWNWFWRWFXIXJW
    FWRWFWDVEGWRWFBWDWDQZUQWDURUSWFUTVAWFWGXCDBMZCBNZABNZRZXIXJWFBWOUCZXOXI
    SBWDHXKVBXPWGWSXNXFBWOIVCXMXEABWOXLXDCBWOXCDBWOVFVDVDTVGWFXNWMWGWFXLWLA
    BBCWFWHBGZWIBGZRZRZXCWKDBXTWJBGZRZXCWHWJLZWIWJLZRWKYBXAYCXBYDYBWFXQYAXA
    YCSWFXSYAVHZWFXQXRYAVIXTYAVJZBWDWTHWHWJXKXHVPVKYBWFXRYAXBYDSYEWFXQXRYAV
    LYFBWDWTHWIWJXKXHVPVKTWHWIWJVMVNVOVQVRVSTWRWSXFVTWFWGWMVTWAWBWC $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d x y $.  $d x z $.  $d y z $.
    $( Direction by inclusion as used here implies sethood.  (Contributed
       by Stefan O'Rear, 2-Apr-2015.) $)
    ipodrscl $p |- ( ( toInc ` A ) e. Dirset -> A e. _V ) $=
    ( vx.wal vy.tru vz cipo cfv cdrs wcel cvv c0 wne cun wrex wral isipodrs
    cv wss simp1bi ) AEFGHAIHAJKBPCPLDPQDAMCANBANBACDOR $.
  $}

  ${
    $d A w $.  $d A z $.  $d X w $.  $d X z $.  $d w z $.
    $( Finite upper bound property for directed collections of sets.
       (Contributed by Stefan O'Rear, 2-Apr-2015.) $)
    ipodrsfi $p |- ( ( ( toInc ` A ) e. Dirset /\ X C_ A /\ X e. Fin ) -> E. z
      e.
  A U. X C_ z ) $=
    ( vw cipo cfv cdrs wcel wss cfn w3a cv cple wbr wral wrex eqid 3ad2ant1
    cvv wa cbs cuni simp2 wceq ipodrscl ipobas syl sseqtrd drsdirfi rexeqdv
    syld3an2 wb adantr sselda adantrl simprl ipole syl3anc anassrs ralbidva
    unissb bitr4di rexbidva bitr3d mpbid ) AEFZGHZCAIZCJHZKZDLZBLZVFMFZNZDC
    OZBVFUAFZPZCUBVLIZBAPZVGCVPIVHVIVQVJCAVPVGVHVIUCZVGVHAVPUDZVIVGASHZWAAU
    EZAVFSVFQZUFUGRZUHVPBDVFVMCVPQVMQZUIUKVJVOBAPVQVSVJVOBAVPWEUJVJVOVRBAVJ
    VLAHZTZVOVKVLIZDCOVRWHVNWIDCVJWGVKCHZVNWIULZVJWGWJTZTWBVKAHZWGWKVJWBWLV
    GVHWBVIWCRUMVJWJWMWGVJCAVKVTUNUOVJWGWJUPAVFVMSVKVLWDWFUQURUSUTDCVLVAVBV
    CVDVE $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d x y $.  $d x z $.  $d y z $.
    $( The finite subsets of any set are directed by inclusion.
       (Contributed by Stefan O'Rear, 2-Apr-2015.) $)
    fpwipodrs $p |- ( A e. V -> ( toInc ` ( ~P A i^i Fin ) ) e. Dirset ) $=
    ( vx.wal vy.tru vz wcel cpw cfn cin cvv c0 wne cv cun wrex wral cipo wa
    wss elin cfv cdrs pwexg inex1g syl 0elpw 0fi elini ne0i pwuncl ad2ant2r
    mp1i unfi ad2ant2l elind syl2anb ssid sseq2 rspcev sylancl a1i isipodrs
    rgen2 syl3anbrc ) ABFZAGZHIZJFZVGKLZCMZDMZNZEMZSZEVGOZDVGPCVGPZVGQUAUBF
    VEVFJFVHABUCVFHJUDUEKVGFVIVEKVFHAUFUGUHVGKUIULVPVEVOCVGVGDVJVGFZVKVGFZR
    VLVGFZVLVLSZVOVQVJVFFZVJHFZRZVKVFFZVKHFZRZVSVRVJVFHTVKVFHTWCWFRVFHVLWAW
    DVLVFFWBWEVJVKAUJUKWBWEVLHFWAWDVJVKUMUNUOUPVLUQVNVTEVLVGVMVLVLURUSUTVCV
    ACVGDEVBVD $.
  $}

  ${
    $d A a $.  $d A b $.  $d A c $.  $d A u $.  $d A v $.  $d A x $.
    $d A y $.  $d A z $.  $d B a $.  $d B b $.  $d B c $.  $d B x $.
    $d B y $.  $d B z $.  $d F a $.  $d F b $.  $d F c $.  $d F u $.
    $d F v $.  $d F x $.  $d F y $.  $d F z $.  $d a b $.  $d a c $.
    $d a ph $.  $d a u $.  $d a v $.  $d a x $.  $d a y $.  $d a z $.
    $d b c $.  $d b ph $.  $d b u $.  $d b v $.  $d b y $.  $d b z $.
    $d c ph $.  $d c u $.  $d c v $.  $d c z $.  $d ph u $.  $d ph v $.
    $d u v $.  $d x y $.  $d x z $.  $d y z $.
    ipodrsima.h1 $e |- ( ph -> F Fn ~P A ) $.
    ipodrsima.h2 $e |- ( ( ph /\ ( u C_ v /\ v C_ A ) ) -> ( F ` u ) C_ ( F ` v
      )
  ) $.
    ipodrsima.h3 $e |- ( ph -> ( toInc ` B ) e. Dirset ) $.
    ipodrsima.h4 $e |- ( ph -> B C_ ~P A ) $.
    ipodrsima.h5 $e |- ( ph -> ( F " B ) e. V ) $.
    $( The monotone image of a directed set.  (Contributed by Stefan
       O'Rear, 2-Apr-2015.) $)
    ipodrsima $p |- ( ph -> ( toInc ` ( F " B ) ) e. Dirset ) $=
    ( vz va vb vc cv wss wral wa vx.wal vy.tru cima cvv wcel c0 wne cun cfv
    wrex cipo cdrs elexd w3a isipodrs sylib simp2d cpw wfn wceq wb fnimaeq0
    syl2anc necon3bid mpbird simp3d wi simplll simpr ad2antrr simprr sseldd
    elpwid adantr vex weq sseq12 sseq1 adantl anbi12d anbi2d syl2an imbi12d
    fveq2 vtocl2 syl12anc ex anim12d unss 3imtr3g anassrs reximdva ralimdva
    uneq1 sseq1d rexbidv ralbidv ralima uneq2 sseq2 rexima bitrd syl3anbrc
    mpd ) AFCUCZUDUEXEUFUGZUAQZUBQZUHZMQZRZMXEUJZUBXESZUAXESZXEUKUIULUEAXEG
    LUMAXFCUFUGZACUDUEZXONQZOQZUHPQZRZPCUJZOCSZNCSZACUKUIULUEXPXOYCUNJNCOPU
    OUPZUQAXEUFCUFAFBURZUSZCYERZXEUFUTCUFUTVAHKYECFVBVCVDVEAXNXQFUIZXRFUIZU
    HZXSFUIZRZPCUJZOCSZNCSZAYCYOAXPXOYCYDVFAYBYNNCAXQCUEZTZYAYMOCYQXRCUEZTX
    TYLPCYQYRXSCUEZXTYLVGYQYRYSTZTZXQXSRZXRXSRZTYHYKRZYIYKRZTXTYLUUAUUBUUDU
    UCUUEUUAUUBUUDUUAUUBTAUUBXSBRZUUDAYPYTUUBVHUUAUUBVIUUAUUFUUBUUAXSBUUACY
    EXSAYGYPYTKVJYQYRYSVKVLVMZVNAEQZDQZRZUUIBRZTZTZUUHFUIZUUIFUIZRZVGZAUUBU
    UFTZTZUUDVGEXQXSDNVOPVOZENVPZDPVPZTZUUMUUSUUPUUDUVCUULUURAUVCUUJUUBUUKU
    UFUUHXQUUIXSVQUVBUUKUUFVAZUVAUUIXSBVRZVSVTWAUVAUUNYHUTUUOYKUTZUUPUUDVAU
    VBUUHXQFWDUUIXSFWDZUUNYHUUOYKVQWBWCIWEWFWGUUAUUCUUEUUAUUCTAUUCUUFUUEAYP
    YTUUCVHUUAUUCVIUUAUUFUUCUUGVNUUQAUUCUUFTZTZUUEVGEXRXSDOVOUUTEOVPZUVBTZU
    UMUVIUUPUUEUVKUULUVHAUVKUUJUUCUUKUUFUUHXRUUIXSVQUVBUVDUVJUVEVSVTWAUVJUU
    NYIUTUVFUUPUUEVAUVBUUHXRFWDUVGUUNYIUUOYKVQWBWCIWEWFWGWHXQXRXSWIYHYIYKWI
    WJWKWLWMWMXDAXNYHXHUHZXJRZMXEUJZUBXESZNCSZYOAYFYGXNUVPVAHKXMUVOUAYECNFX
    GYHUTZXLUVNUBXEUVQXKUVMMXEUVQXIUVLXJXGYHXHWNWOWPWQWRVCAUVOYNNCAUVOYJXJR
    ZMXEUJZOCSZYNAYFYGUVOUVTVAHKUVNUVSUBYECOFXHYIUTZUVMUVRMXEUWAUVLYJXJXHYI
    YHWSWOWPWRVCAUVSYMOCAYFYGUVSYMVAHKUVRYLMYECPFXJYKYJWTXAVCWQXBWQXBVEUAXE
    UBMUOXC $.
  $}

  ${
    $d C s $.  $d C x $.  $d C y $.  $d X s $.  $d X x $.  $d X y $.
    $d s x $.  $d s y $.  $d x y $.
    $( An algebraic closure system satisfies ~ isacs3 .  (Contributed by
       Stefan O'Rear, 2-Apr-2015.) $)
    isacs3lem $p |- ( C e. ( ACS ` X ) -> ( C e. ( Moore ` X ) /\ A. s e. ~P C
      (
  ( toInc ` s ) e. Dirset -> U. s e. C ) ) ) $=
    ( vx.wal vy.tru cfv wcel cuni cpw wral wss cfn cin elpwid wrex ad2antrr
    cv wa sstrd adantl cacs cmre cipo cdrs wi acsmre cmrc mresspw syl sspwd
    sselda sspwuni sylib elinel1 elinel2 fissuni syl2anc ad2antll ad3antrrr
    adantr eqid simprr unissd ad2antrl mrcssd simpl ipodrsfi syl3anc simprl
    wel sseldd mrcsscl elssuni rexlimddv anassrs adantrr adantlrr ralrimiva
    elpwi wb acsfiel mpbir2and ex jca ) BCUAFGZBCUBFGZAQZUCFUDGZWGHZBGZUEZA
    BIZJBCUFZWEWKAWLWEWGWLGZRZWHWJWOWHRZWJWICKZDQZBUGFZFZWIKZDWIIZLMZJZWOWQ
    WHWOWGCIZKWQWOWGXEWEWLXEIWGWEBXEWEWFBXEKWMBCUHUIUJUKNWGCULUMZUTWPXADXCW
    OWHWRXCGZXAWOWHXGRZRZWREQZHZKZXAEWGIZLMZXGXLEXNOZWOWHXGWRWIKZWRLGXOXGWR
    WIWRXBLUNNWRXBLUOWRWGEUPUQURXIXJXNGZXLRZRZWTXKWSFZWIXSBWRWSXKCWEWFWNXHX
    RWMUSWSVAZXIXQXLVBXSXKWICXQXKWIKXIXLXQXJWGXQXJWGXJXMLUNNZVCVDWOWQXHXRXF
    PSVEWOWHXRXTWIKZXGWPXQYCXLWOWHXQYCWOWHXQRZRZXKWRKZYCDWGYDYFDWGOZWOYDWHX
    JWGKZXJLGZYGWHXQVFXQYHWHYBTXQYIWHXJXMLUOTWGDXJVGVHTYEDAVJZYFRZRZXTWRWIY
    LWFYFWRBGXTWRKWEWFWNYDYKWMUSYEYJYFVBYLWGBWRWOWGBKZYDYKWNYMWEWGBVSTPYEYJ
    YFVIVKBXKWSWRCYAVLVHYJXPYEYFWRWGVMVDSVNVOVPVQSVNVOVRWEWJWQXDRVTWNWHDBWI
    WSCYAWAPWBWCVRWD $.
  $}

  ${
    $d C s $.  $d X s $.  $d Y s $.
    $( An algebraic closure system contains all directed unions of closed
       sets.  (Contributed by Stefan O'Rear, 2-Apr-2015.) $)
    acsdrsel $p |- ( ( C e. ( ACS ` X ) /\ Y C_ C /\ ( toInc ` Y ) e. Dirset )
      ->
  U. Y e. C ) $=
    ( v.vs cacs cfv wcel wss cipo cdrs cuni wa cv wi cpw fveq2 eleq1d unieq
    wceq imbi12d wral isacs3lem simprd adantr elpw2g biimpar rspcdva 3impia
    cmre ) ABEFZGZCAHZCIFZJGZCKZAGZUKULLDMZIFZJGZUQKZAGZNZUNUPNDAOZCUQCSZUS
    UNVAUPVDURUMJUQCIPQVDUTUOAUQCRQTUKVBDVCUAZULUKABUIFGVEDABUBUCUDUKCVCGUL
    CAUJUEUFUGUH $.
  $}

  ${
    $d C s $.  $d C t $.  $d C x $.  $d C y $.  $d F s $.  $d F t $.
    $d F x $.  $d F y $.  $d X s $.  $d X t $.  $d X x $.  $d X y $.
    $d s t $.  $d s x $.  $d s y $.  $d t x $.  $d t y $.  $d x y $.
    isacs4lem.h1 $e |- F = ( mrCls ` C ) $.
    $( In a closure system in which directed unions of closed sets are
       closed, closure commutes with directed unions.  (Contributed by
       Stefan O'Rear, 2-Apr-2015.) $)
    isacs4lem $p |- ( ( C e. ( Moore ` X ) /\ A. s e. ~P C ( ( toInc ` s ) e.
  Dirset -> U. s e. C ) ) -> ( C e. ( Moore ` X ) /\ A. t e. ~P ~P X ( ( toInc
  ` t ) e. Dirset -> ( F ` U. t ) = U. ( F " t ) ) ) ) $=
    ( vy.tru vx.wal cfv wcel cv cipo cdrs cuni wi cpw wral wceq wa wss cmre
    cima simpll elpwi ad2antrl mrcuni syl2anc cvv mrcf adantr simprl simprr
    wfn ffnd mrcssd cmrc fvexi imaex ipodrsima adantlr fveq2 eleq1d imbi12d
    a1i unieq simplr imassrn frnd sstrid elpw sylibr ad2antrr rspcdva mrcid
    crn mpd eqtrd exp32 ralrimiv ex imdistani ) CEUAIJZBKZLIZMJZWCNZCJZOZBC
    PZQZAKZLIMJZWKNDIZDWKUBZNZRZOZAEPZPZQZWBWJWTWBWJSZWQAWSXAWKWSJZWLWPXAXB
    WLSZSZWMWODIZWOXDWBWKWRTZWMXERWBWJXCUCZXBXFXAWLWKWRUDZUECWKDEFUFUGXDWBW
    OCJZXEWORXGXDWNLIZMJZXIWBXCXKWJWBXCSZEWKGHDUHWBDWRUMXCWBWRCDCDEFUIZUNUJ
    XLHKZGKZTZXOETZSZSCXNDXOEWBXCXRUCFXLXPXQUKXLXPXQULUOWBXBWLULXBXFWBWLXHU
    EWNUHJXLDWKDCUPFUQURZVDUSUTXDWHXKXIOBWIWNWCWNRZWEXKWGXIXTWDXJMWCWNLVAVB
    XTWFWOCWCWNVEVBVCWBWJXCVFWBWNWIJZWJXCWBWNCTYAWBWNDVOCDWKVGWBWRCDXMVHVIW
    NCXSVJVKVLVMVPCWODEFVNUGVQVRVSVTWA $.
  $}

  ${
    $d C s $.  $d C t $.  $d F s $.  $d F t $.  $d X s $.  $d X t $.
    $d s t $.
    isacs5lem.h1 $e |- F = ( mrCls ` C ) $.
    $( If closure commutes with directed unions, then the closure of a set
       is the closure of its finite subsets.  (Contributed by Stefan
       O'Rear, 2-Apr-2015.) $)
    isacs5lem $p |- ( ( C e. ( Moore ` X ) /\ A. t e. ~P ~P X ( ( toInc ` t )
      e.
  Dirset -> ( F ` U. t ) = U. ( F " t ) ) ) -> ( C e. ( Moore ` X ) /\ A. s e.
  ~P X ( F ` s ) = U. ( F " ( ~P s i^i Fin ) ) ) ) $=
    ( cfv wcel cv cipo cdrs cuni cima wceq wi cpw wral cfn wa cvv fpwipodrs
    cmre cin unifpw fveq2i vex mp1i fveq2 eleq1d unieq fveq2d imaeq2 unieqd
    eqeq12d imbi12d simplr inss1 elpwi sspwd adantl sstrid vpwex inex1 elpw
    wss sylibr adantlr rspcdva mpd eqtr3id ralrimiva ex imdistani ) CEUBGHZ
    AIZJGZKHZVOLZDGZDVOMZLZNZOZAEPZPZQZBIZDGZDWGPZRUCZMZLZNZBWDQZVNWFWNVNWF
    SZWMBWDWOWGWDHZSZWHWJLZDGZWLWRWGDWGUDUEWQWJJGZKHZWSWLNZWGTHXAWQBUFWGTUA
    UGWQWCXAXBOAWEWJVOWJNZVQXAWBXBXCVPWTKVOWJJUHUIXCVSWSWAWLXCVRWRDVOWJUJUK
    XCVTWKVOWJDULUMUNUOVNWFWPUPVNWPWJWEHZWFVNWPSZWJWDVEXDXEWJWIWDWIRUQWPWIW
    DVEVNWPWGEWGEURUSUTVAWJWDWIRBVBVCVDVFVGVHVIVJVKVLVM $.
  $}

  ${
    $d C s $.  $d C t $.  $d F s $.  $d F t $.  $d X s $.  $d X t $.
    $d Y s $.  $d Y t $.  $d s t $.
    acsdrscl.h1 $e |- F = ( mrCls ` C ) $.
    $( In an algebraic closure system, closure commutes with directed
       unions.  (Contributed by Stefan O'Rear, 2-Apr-2015.) $)
    acsdrscl $p |- ( ( C e. ( ACS ` X ) /\ Y C_ ~P X /\ ( toInc ` Y ) e. Dirset
      )
  -> ( F ` U. Y ) = U. ( F " Y ) ) $=
    ( vt v.vs cacs cfv wcel cpw cipo cdrs cuni cima wceq wa cv wi wral cmre
    wss fveq2 eleq1d unieq fveq2d imaeq2 unieqd eqeq12d isacs3lem isacs4lem
    imbi12d syl simprd adantr cdm cvv wb elfvdm elpw2g 3syl biimpar rspcdva
    pwexg 3impia ) ACHIJZDCKZUBZDLIZMJZDNZBIZBDOZNZPZVFVHQFRZLIZMJZVPNZBIZB
    VPOZNZPZSZVJVOSFVGKZDVPDPZVRVJWCVOWFVQVIMVPDLUCUDWFVTVLWBVNWFVSVKBVPDUE
    UFWFWAVMVPDBUGUHUIULVFWDFWETZVHVFACUAIJZWGVFWHGRZLIMJWINAJSGAKTQWHWGQGA
    CUJFGABCEUKUMUNUOVFDWEJZVHVFCHUPZJVGUQJWJVHURACHUSCWKVDDVGUQUTVAVBVCVE
    $.
  $}

  ${
    $d C s $.  $d C t $.  $d F s $.  $d F t $.  $d S s $.  $d X s $.
    $d X t $.  $d s t $.
    acsficl.h1 $e |- F = ( mrCls ` C ) $.
    $( A closure in an algebraic closure system is the union of the
       closures of finite subsets.  (Contributed by Stefan O'Rear,
       2-Apr-2015.) $)
    acsficl $p |- ( ( C e. ( ACS ` X ) /\ S C_ X ) -> ( F ` S ) = U. ( F " ( ~P
      S
  i^i Fin ) ) ) $=
    ( v.vs vt cacs cfv wcel wa cv cpw cfn cin cima cuni wceq wral cipo pweq
    wss fveq2 ineq1d imaeq2d unieqd cmre cdrs isacs3lem isacs4lem isacs5lem
    eqeq12d wi 3syl simprd adantr cdm wb elfvdm elpw2g syl biimpar rspcdva
    ) ADHIJZBDUBZKFLZCIZCVFMZNOZPZQZRZBCIZCBMZNOZPZQZRFDMZBVFBRZVGVMVKVQVFB
    CUCVSVJVPVSVIVOCVSVHVNNVFBUAUDUEUFULVDVLFVRSZVEVDADUGIJZVTVDWAVFTIUHJVF
    QAJUMFAMSKWAGLZTIUHJWBQCICWBPQRUMGVRMSKWAVTKFADUIGFACDEUJGFACDEUKUNUOUP
    VDBVRJZVEVDDHUQZJWCVEURADHUSBDWDUTVAVBVC $.
  $}

  ${
    $d C s $.  $d C t $.  $d F s $.  $d F t $.  $d X s $.  $d X t $.
    $d s t $.
    isacs5.h1 $e |- F = ( mrCls ` C ) $.
    $( A closure system is algebraic iff the closure of a generating set is
       the union of the closures of its finite subsets.  (Contributed by
       Stefan O'Rear, 2-Apr-2015.) $)
    isacs5 $p |- ( C e. ( ACS ` X ) <-> ( C e. ( Moore ` X ) /\ A. s e. ~P X (
      F
  ` s ) = U. ( F " ( ~P s i^i Fin ) ) ) ) $=
    ( vt cfv wcel cv cpw cima cuni wceq wral wa cipo cdrs wi 3syl wss simpl
    cacs cmre cfn cin isacs3lem isacs4lem isacs5lem wb elpwi mrcidb2 sylan2
    adantr ciun simpr wfun mrcf ffun funiunfv ad2antrr eqtr4d sseq1d bitrdi
    wf iunss bitrd ex ralimdva imp isacs2 sylanbrc impbii ) BDUBGHZBDUCGHZA
    IZCGZCVOJUDUEZKLZMZADJZNZOZVMVNVOPGQHVOLBHRABJNOVNFIZPGQHWCLCGCWCKLMRFV
    TJNOWBABDUFFABCDEUGFABCDEUHSWBVNVOBHZWCCGZVOTFVQNZUIZAVTNZVMVNWAUAVNWAW
    HVNVSWGAVTVNVOVTHZOZVSWGWJVSOZWDVPVOTZWFWJWDWLUIZVSWIVNVODTWMVODUJBVOCD
    EUKULUMWKWLFVQWEUNZVOTWFWKVPWNVOWKVPVRWNWJVSUOVNWNVRMZWIVSVNVTBCVDCUPWO
    BCDEUQVTBCURFVQCUSSUTVAVBFVQWEVOVEVCVFVGVHVIFABCDEVJVKVL $.
  $}

  ${
    $d C s $.  $d C t $.  $d F s $.  $d F t $.  $d X s $.  $d X t $.
    $d s t $.
    isacs4.h1 $e |- F = ( mrCls ` C ) $.
    $( A closure system is algebraic iff closure commutes with directed
       unions.  (Contributed by Stefan O'Rear, 2-Apr-2015.) $)
    isacs4 $p |- ( C e. ( ACS ` X ) <-> ( C e. ( Moore ` X ) /\ A. s e. ~P ~P X
      (
  ( toInc ` s ) e. Dirset -> ( F ` U. s ) = U. ( F " s ) ) ) ) $=
    ( vt cacs cfv wcel cmre cv cipo cdrs cuni cima wceq wi cpw wral wa syl
    isacs3lem isacs4lem cfn cin isacs5lem isacs5 sylibr impbii ) BDGHIZBDJH
    IZAKZLHMIULNCHCULONPQADRZRSTZUJUKFKZLHMIUONBIQFBRSTUNFBDUBAFBCDEUCUAUNU
    KUOCHCUORUDUEONPFUMSTUJAFBCDEUFFBCDEUGUHUI $.
  $}

  ${
    $d C s $.  $d C t $.  $d X s $.  $d X t $.  $d s t $.
    $( A closure system is algebraic iff directed unions of closed sets are
       closed.  (Contributed by Stefan O'Rear, 2-Apr-2015.) $)
    isacs3 $p |- ( C e. ( ACS ` X ) <-> ( C e. ( Moore ` X ) /\ A. s e. ~P C (
      (
  toInc ` s ) e. Dirset -> U. s e. C ) ) ) $=
    ( vt cacs cfv wcel cmre cv cipo cdrs cuni wi cpw wral wa isacs3lem cmrc
    cima wceq eqid isacs4lem isacs4 sylibr impbii ) BCEFGZBCHFGZAIZJFKGUHLB
    GMABNOPZABCQUIUGDIZJFKGUJLBRFZFUKUJSLTMDCNNOPUFDABUKCUKUAZUBDBUKCULUCUD
    UE $.
  $}

  ${
    acsficld.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsficld.h2 $e |- N = ( mrCls ` A ) $.
    acsficld.h3 $e |- ( ph -> S C_ X ) $.
    $( In an algebraic closure system, the closure of a set is the union of
       the closures of its finite subsets.  Deduction form of ~ acsficl .
       (Contributed by David Moews, 1-May-2017.) $)
    acsficld $p |- ( ph -> ( N ` S ) = U. ( N " ( ~P S i^i Fin ) ) ) $=
    ( cacs cfv wcel wss cpw cfn cin cima cuni wceq acsficl syl2anc ) ABEIJK
    CELCDJDCMNOPQRFHBCDEGST $.
  $}

  ${
    $d A w $.  $d A z $.  $d N w $.  $d N x $.  $d N z $.  $d S x $.
    $d X w $.  $d X z $.  $d Y x $.  $d w z $.
    acsficl2d.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsficl2d.h2 $e |- N = ( mrCls ` A ) $.
    acsficl2d.h3 $e |- ( ph -> S C_ X ) $.
    $( In an algebraic closure system, an element is in the closure of a
       set if and only if it is in the closure of a finite subset.
       Alternate form of ~ acsficl .  Deduction form.  (Contributed by
       David Moews, 1-May-2017.) $)
    acsficl2d $p |- ( ph -> ( Y e. ( N ` S ) <-> E. x e. ( ~P S i^i Fin ) Y e.
      (
  N ` x ) ) ) $=
    ( vz vw cfv wcel cpw cfn cin cima cv wfun cuni wrex eleq2d cmre acsmred
    acsficld wss crab cint cmpt funmpt mrcfval funeqd mpbiri eluniima bitrd
    wb 3syl ) AGDEMZNGEDOPQZRUAZNZGBSEMNBUTUBZAUSVAGACDEFHIJUFUCACFUDMNZETZ
    VBVCUQACFHUEVDVEKFOZKSLSUGLCUHUIZUJZTKVFVGUKVDEVHKLCEFIULUMUNBUTGEUOURU
    P $.
  $}

  ${
    $d A x $.  $d I s $.  $d I t $.  $d I x $.  $d N s $.  $d N t $.
    $d S s $.  $d S t $.  $d S x $.  $d ph s $.  $d ph t $.  $d ph x $.
    $d s t $.  $d s x $.  $d t x $.
    acsfiindd.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsfiindd.h2 $e |- N = ( mrCls ` A ) $.
    acsfiindd.h3 $e |- I = ( mrInd ` A ) $.
    acsfiindd.h4 $e |- ( ph -> S C_ X ) $.
    $( In an algebraic closure system, a set is independent if and only if
       all its finite subsets are independent.  Part of Proposition 4.1.3
       in [FaureFrolicher] p. 83.  (Contributed by David Moews,
       1-May-2017.) $)
    acsfiindd $p |- ( ph -> ( S e. I <-> ( ~P S i^i Fin ) C_ I ) ) $=
    ( v.vs vt wcel cfn wss wa cfv simpr adantr wn vx.wal cpw cin cv acsmred
    wral ad2antrr simplr elin1d elpwid mrissmrid ralrimiva dfss3 sylibr csn
    cmre cdif cun elfpw sylib simpld difss2d snssd simprd snfi unfi sylancl
    unssd sylanbrc wceq ad4antr simpllr snidg elun2 3syl eleqtrrd ismri2dad
    wi ad3antrrr neldifsnd ssneldd difsnb sseqtrrid ssdifd eqsstrrd eqsstrd
    ssun1 sstrd ssdifssd mrcssd mtod ex rspcimdv biimtrid impancom ralrimiv
    sseld wb acsficl2d notbid ralnex bitr4di mpbird an32s ismri2dd impbida
    wrex ) ACDMZCUBZNUCZDOZAXHPZKUDZDMZKXJUFZXKXLXNKXJXLXMXJMZPZBCXMDEFABFU
    PQMZXHXPABFGUEZUGHIAXHXPUHXQXMCXQXINXMXLXPRUIUJUKULKXJDUMZUNAXKPZUABCDE
    FHIAXRXKXSSACFOZXKJSYAUAUDZCYCUOZUQZEQMZTZUACAYCCMZXKYGAYHPZXKPZYGYCLUD
    ZEQZMZTZLYEUBNUCZUFZYJYNLYOYIYKYOMZXKYNXKXOYIYQPZYNXTYRXNYNKYKYDURZXJYR
    YSCOZYSNMZYSXJMYRYKYDCYRYKCYDYRYKYEOZYKNMZYRYQUUBUUCPYIYQRYKYEUSUTZVAZV
    BYRYCCAYHYQUHVCVHZYRUUCYDNMUUAYRUUBUUCUUDVDYCVEYKYDVFVGYSCUSVIYRXMYSVJZ
    PZXNYNUUHXNPZYMYCXMYDUQZEQZMZUUIBXMDEFYCHIAXRYHYQUUGXNXSVKUUHXNRUUHYCXM
    MXNUUHYCYSXMUUHYHYCYDMYCYSMAYHYQUUGVLYCCVMYCYDYKVNVOYRUUGRZVPSVQUUHYMUU
    LVRXNUUHYLUUKYCUUHBYKEUUJFAXRYHYQUUGXSVSHUUHYKYKYDUQZUUJUUHYCYKMTUUNYKV
    JUUHYKYEYCYRUUBUUGUUESUUHYCCVTWAYCYKWBUTUUHYKXMYDUUHYSYKXMYKYDWGUUMWCWD
    WEUUHXMFYDUUHXMYSFUUMUUHYSCFYRYTUUGUUFSAYBYHYQUUGJVSWHWFWIWJWQSWKWLWMWN
    WOWPAYGYPWRYHXKAYGYMLYOXGZTYPAYFUUOALBYEEFYCGHACFYDJWIWSWTYMLYOXAXBUGXC
    XDULXEXF $.
  $}

  ${
    $d N f $.  $d N x $.  $d N y $.  $d S f $.  $d S x $.  $d S y $.
    $d T f $.  $d T x $.  $d f ph $.  $d f x $.  $d f y $.  $d ph x $.
    $d x y $.
    acsmapd.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsmapd.h2 $e |- N = ( mrCls ` A ) $.
    acsmapd.h3 $e |- ( ph -> S C_ X ) $.
    acsmapd.h4 $e |- ( ph -> T C_ ( N ` S ) ) $.
    $( In an algebraic closure system, if ` T ` is contained in the closure
       of ` S ` , there is a map ` f ` from ` T ` into the set of finite
       subsets of ` S ` such that the closure of ` U. ran f ` contains
       ` T ` .  This is proven by applying ~ acsficl2d to each element of
       ` T ` .  See Section II.5 in [Cohn] p. 81 to 82.  (Contributed by
       David Moews, 1-May-2017.)  Remove dependency on ~ ax-reg and
       ~ axinf2 .  (Revised by Timothy J. O'Malley, 15-Oct-2026.) $)
    acsmapd $p |- ( ph -> E. f ( f : T --> ( ~P S i^i Fin ) /\ T C_ ( N ` U.
      ran
  f ) ) ) $=
    ( vx.wal vy.tru cv cfv wcel wa cuni wss cvv cpw cfn cin wf wral wex crn
    wrex fvex ssex cacs elfvexd ssexd pwexd inex1g sseld acsficl2d ralrimiv
    syl sylibd wceq fveq2 eleq2d ac6 syl3anc simprl wal nfra1 nfan ad2antrr
    wi nfv csn acsmred wfn simplrl ffnd fnfvelrn sylancom unissd frn unifpw
    snssd sseqtrdi sstrd mrcssd simprr unisn fveq2i eleqtrrdi sseldd alrimi
    r19.21bi ex df-ss sylibr jca eximdv mpd ) AEDUAZUBUCZCNZUDZLNZXDXBOZFOZ
    PZLEUEZQZCUFZXCEXBUGZRZFOZSZQZCUFAETPZXATPZXDMNZFOZPZMXAUHZLEUEXJAEDFOZ
    SXPKEYBDFUIUJUSAWTTPXQADTADGTABUKGHULJUMUNWTUBTUOUSAYALEAXDEPZXDYBPYAAE
    YBXDKUPAMBDFGXDHIJUQUTURXTXGLEXAMCTTXRXEVAXSXFXDXRXEFVBVCVDVEAXIXOCAXIX
    OAXIQZXCXNAXCXHVFYDYCXDXMPZVKZLVGXNYDYFLAXILALVLXCXHLXCLVLXGLEVHVIVIYDY
    CYEYDYCQZXEVMZRZFOZXMXDYGBYIFXLGYGBGABGUKOPXIYCHVJVNIYGYHXKYGXEXKYDYCXB
    EVOXEXKPYGEXAXBAXCXHYCVPZVQEXDXBVRVSWCVTYGXLDGYGXCXLDSYKXCXLXARDXCXKXAE
    XAXBWAVTDWBWDUSADGSXIYCJVJWEWFYGXDXFYJYDXGLEAXCXHWGWMYIXEFXEXDXBUIWHWIW
    JWKWNWLLEXMWOWPWQWNWRWS $.
  $}

  ${
    $d N f $.  $d S f $.  $d T f $.  $d f ph $.
    acsmap2d.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsmap2d.h2 $e |- N = ( mrCls ` A ) $.
    acsmap2d.h3 $e |- I = ( mrInd ` A ) $.
    acsmap2d.h4 $e |- ( ph -> S e. I ) $.
    acsmap2d.h5 $e |- ( ph -> T C_ X ) $.
    acsmap2d.h6 $e |- ( ph -> ( N ` S ) = ( N ` T ) ) $.
    $( In an algebraic closure system, if ` S ` and ` T ` have the same
       closure and ` S ` is independent, then there is a map ` f ` from
       ` T ` into the set of finite subsets of ` S ` such that ` S ` equals
       the union of ` ran f ` .  This is proven by taking the map ` f `
       from ~ acsmapd and observing that, since ` S ` and ` T ` have the
       same closure, the closure of ` U. ran f ` must contain ` S ` .
       Since ` S ` is independent, by ~ mrissmrcd , ` U. ran f ` must equal
       ` S ` .  See Section II.5 in [Cohn] p. 81 to 82.  (Contributed by
       David Moews, 1-May-2017.) $)
    acsmap2d $p |- ( ph -> E. f ( f : T --> ( ~P S i^i Fin ) /\ S = U. ran f )
      )
  $=
    ( cuni cfv wss wa wex adantr cpw cfn cin cv wf crn wceq mrissd mrcssidd
    acsmred sseqtrrd acsmapd simprl simprr mrcssvd mrcssd frn unissd unifpw
    cmre wcel sseqtrdi ad2antrl sstrd mrcidmd sseqtrd eqsstrd mrissmrcd jca
    ex eximdv mpd ) AEDUAUBUCZCUDZUEZEVNUFZOZGPZQZRZCSVODVQUGZRZCSABCDEGHIJ
    ABDFHKABHIUJZLUHAEEGPZDGPZABEGHWCJMUINUKULAVTWBCAVTWBAVTRZVOWAAVOVSUMWF
    BDVQFGHABHUTPVAVTWCTZJKWFDWEVRWFBDGHWGJWFBDFHKWGADFVAVTLTZUHZUIWFWEWDVR
    AWEWDUGVTNTWFWDVRGPVRWFBEGVRHWGJAVOVSUNWFBVQGHWGJUOUPWFBVQGHWGJWFVQDHVO
    VQDQAVSVOVQVMODVOVPVMEVMVNUQURDUSVBVCZWIVDVEVFVGVDWJWHVHVIVJVKVL $.
  $}

  ${
    $d c f s ph $.
    $d c f s A $.
    $d c f s X $.
    $d c f s F $.
    $d c f s S $.
    $d c f s B $.
    acsfinimage.1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsfinimage.2 $e |- ( ph -> S C_ X ) $.
    acsfinimage.3 $e |- ( ph -> X C_ ( ( mrCls ` A ) ` S ) ) $.
    acsfinimage.4 $e |- ( ph -> F : X -onto-> B ) $.
    acsfinimage.5 $e |- ( ph -> B e. Fin ) $.
    $( If a generating set maps onto a finite set after algebraic closure,
      the closure of a finite subset already maps onto that set.  Prepared
      with AI assistance from OpenAI Codex.  (Contributed by Owen Orger,
      27-Dec-2026.) $)
    acsfinimage $p |- ( ph -> E. s e. ( ~P S i^i Fin ) B C_ ( F " ( ( mrCls `
      A ) ` s ) ) ) $=
      ( vc cfv wss cfn wcel syl wa adantr cbvex4vw.vf cv cima wceq cmrc cpw cin
      wrex wfn crn wfo fofn forn eqimss2 fipreima syl3anc cuni cacs eqid simpld
      simpr elin1d elpwi sstrd acsmapd elin2d rnffi syl2anc frn inss2 a1i unifi
      wf inss1 sspwuni sylib elpwd elind simprd imass2d eqsstrrd imaeq2d sseq2d
      fveq2 rspcev exlimddv rexlimddv ) AFMUBZUCZCUDZCFDUBZBUENZNZUCZOZDEUFZPUG
      ZUHZMGUFZPUGZAFGUIZCFUJZOZCPQWJMWTUHAGCFUKZXAKGCFULRAXBCUDZXCAXDXEKGCFUMR
      CXBUNRLCGFMUOUPAWHWTQZWJSZSZWHWQUAUBZVMZWHXIUJZUQZWLNZOZSZWRUAXHBUAEWHWLG
      ABGURNQXGHTWLUSAEGOXGITXHWHGEWLNZXHWHWSQWHGOXHWSPWHXHXFWJAXGVAZUTZVBWHGVC
      RAGXPOXGJTVDVEXHXOSZXLWQQCFXMUCZOZWRXSWPPXLXSXLEPXSXKPQZXKPOXLPQXSXJWHPQZ
      YBXSXJXNXHXOVAZUTZXHYCXOXHWSPWHXRVFTWHWQXIVGVHXSXKWQPXSXJXKWQOYEWHWQXIVIR
      ZWQPOXSWPPVJVKVDXKVLVHZXSXKWPOXLEOXSXKWQWPYFWQWPOXSWPPVNVKVDXKEVOVPVQYGVR
      XSCWIXTXHWJXOXHXFWJXQVSTXSWHXMFXSXJXNYDVSVTWAWOYADXLWQWKXLUDZWNXTCYHWMXMF
      WKXLWLWDWBWCWEVHWFWG $.
  $}

  ${
    $d N f $.  $d S f $.  $d T f $.  $d f ph $.
    acsinfd.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsinfd.h2 $e |- N = ( mrCls ` A ) $.
    acsinfd.h3 $e |- I = ( mrInd ` A ) $.
    acsinfd.h4 $e |- ( ph -> S e. I ) $.
    acsinfd.h5 $e |- ( ph -> T C_ X ) $.
    acsinfd.h6 $e |- ( ph -> ( N ` S ) = ( N ` T ) ) $.
    acsinfd.h7 $e |- ( ph -> -. S e. Fin ) $.
    $( In an algebraic closure system, if ` S ` and ` T ` have the same
       closure and ` S ` is infinite independent, then ` T ` is infinite.
       This follows from applying ~ unirnffid to the map given in
       ~ acsmap2d .  See Section II.5 in [Cohn] p. 81 to 82.  (Contributed
       by David Moews, 1-May-2017.) $)
    acsinfd $p |- ( ph -> -. T e. Fin ) $=
    ( cbvex4vw.vf cfn wf wa wcel wn cpw cin cv crn acsmap2d simplrr simplrl
    cuni wss inss2 fss sylancl unirnffid eqeltrd ad2antrr pm2.65da exlimddv
    wceq simpr ) ADCUAZPUBZOUCZQZCVBUDUHZURZRZDPSZTOABOCDEFGHIJKLMUEAVFRZVG
    CPSZVHVGRZCVDPAVCVEVGUFVJDVBVJVCVAPUIDPVBQAVCVEVGUGUTPUJDVAPVBUKULVHVGU
    SUMUNAVITVFVGNUOUPUQ $.
  $}

  ${
    $d N f $.  $d S f $.  $d T f $.  $d f ph $.
    acsdomd.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsdomd.h2 $e |- N = ( mrCls ` A ) $.
    acsdomd.h3 $e |- I = ( mrInd ` A ) $.
    acsdomd.h4 $e |- ( ph -> S e. I ) $.
    acsdomd.h5 $e |- ( ph -> T C_ X ) $.
    acsdomd.h6 $e |- ( ph -> ( N ` S ) = ( N ` T ) ) $.
    acsdomd.h7 $e |- ( ph -> -. S e. Fin ) $.
    $( In an algebraic closure system, if ` S ` and ` T ` have the same
       closure and ` S ` is infinite independent, then ` T ` dominates
       ` S ` .  This follows from applying ~ acsinfd and then applying
       ~ unirnfdomd to the map given in ~ acsmap2d .  See Section II.5 in
       [Cohn] p. 81 to 82.  (Contributed by David Moews, 1-May-2017.) $)
    acsdomd $p |- ( ph -> S ~<_ T ) $=
    ( cbvex4vw.vf cfn wf wa cdom adantr cpw cin cv crn cuni wceq wbr simprr
    acsmap2d cvv wss simprl inss2 fss sylancl wcel acsinfd cacs cfv elfvexd
    wn ssexd unirnfdomd eqbrtrd exlimddv ) ADCUAZPUBZOUCZQZCVHUDUEZUFZRZCDS
    UGOABOCDEFGHIJKLMUIAVLRZCVJDSAVIVKUHVMDVHUJVMVIVGPUKDPVHQAVIVKULVFPUMDV
    GPVHUNUOADPUPVAVLABCDEFGHIJKLMNUQTVMDGUJVMBURGABGURUSUPVLHTUTADGUKVLLTV
    BVCVDVE $.
  $}

  ${
    acsinfdimd.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsinfdimd.h2 $e |- N = ( mrCls ` A ) $.
    acsinfdimd.h3 $e |- I = ( mrInd ` A ) $.
    acsinfdimd.h4 $e |- ( ph -> S e. I ) $.
    acsinfdimd.h5 $e |- ( ph -> T e. I ) $.
    acsinfdimd.h6 $e |- ( ph -> ( N ` S ) = ( N ` T ) ) $.
    acsinfdimd.h7 $e |- ( ph -> -. S e. Fin ) $.
    $( In an algebraic closure system, if two independent sets have equal
       closure and one is infinite, then they are equinumerous.  This is
       proven by using ~ acsdomd twice with ~ acsinfd .  See Section II.5
       in [Cohn] p. 81 to 82.  (Contributed by David Moews, 1-May-2017.) $)
    acsinfdimd $p |- ( ph -> S ~~ T ) $=
    ( cdom wbr cen mrissd acsdomd cfv acsmred eqcomd acsinfd sbth syl2anc )
    ACDOPDCOPCDQPABCDEFGHIJKABDEGJABGHUAZLRZMNSABDCEFGHIJLABCEGJUFKRACFTDFT
    MUBABCDEFGHIJKUGMNUCSCDUDUE $.
  $}

  ${
    $d I s $.  $d I y $.  $d I z $.  $d N s $.  $d N y $.  $d N z $.
    $d S s $.  $d S y $.  $d S z $.  $d X s $.  $d X y $.  $d X z $.
    $d ph s $.  $d ph y $.  $d ph z $.  $d s y $.  $d s z $.  $d y z $.
    acsexdimd.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    acsexdimd.h2 $e |- N = ( mrCls ` A ) $.
    acsexdimd.h3 $e |- I = ( mrInd ` A ) $.
    acsexdimd.h4 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u. {
      y
  } ) ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    acsexdimd.h5 $e |- ( ph -> S e. I ) $.
    acsexdimd.h6 $e |- ( ph -> T e. I ) $.
    acsexdimd.h7 $e |- ( ph -> ( N ` S ) = ( N ` T ) ) $.
    $( In an algebraic closure system whose closure operator has the
       exchange property, if two independent sets have equal closure, they
       are equinumerous.  See ~ mreexfidimd for the finite case and
       ~ acsinfdimd for the infinite case.  This is a special case of
       Theorem 4.2.2 in [FaureFrolicher] p. 87.  (Contributed by David
       Moews, 1-May-2017.) $)
    acsexdimd $p |- ( ph -> S ~~ T ) $=
    ( wcel cfv adantr cfn cen wbr wa cmre acsmred cv csn cun cdif cpw simpr
    wral wceq mreexfidimd wn cacs acsinfdimd pm2.61dan ) AFUARZFGUBUCAUTUDB
    CDEFGHIJABJUESRUTABJKUFTLMACUGZEUGZDUGUHUIISRDVBVAUHUIISVBISUJUMCJUMEJU
    KUMUTNTAFHRZUTOTAGHRZUTPTAUTULAFISGISUNZUTQTUOAUTUPZUDBFGHIJABJUQSRVFKT
    LMAVCVFOTAVDVFPTAVEVFQTAVFULURUS $.
  $}

  ${
    $d C x $.  $d C y $.  $d G x $.  $d G y $.  $d I x $.  $d I y $.
    $d U x $.  $d U y $.  $d X x $.  $d X y $.  $d x y $.
    mrelatglb.h1 $e |- I = ( toInc ` C ) $.
    mrelatglb.h2 $e |- G = ( glb ` I ) $.
    $( Greatest lower bounds in a Moore space are realized by
       intersections.  (Contributed by Stefan O'Rear, 31-Jan-2015.)  See
       ~ mrelatglbALT for an alternate proof. $)
    mrelatglb $p |- ( ( C e. ( Moore ` X ) /\ U C_ C /\ U =/= (/) ) -> ( G ` U
      )
  = |^| U ) $=
    ( vx.wal vy.tru cfv wcel wss w3a wceq 3ad2ant1 wa wbr wb ipole syl3anc
    cmre c0 wne cint cple eqid cbs ipobas cglb a1i ipopos simp2 mreintcl cv
    cpo intss1 adantl simpl1 adantr sselda mpbird wral simplr simpl2 biimpd
    simpll1 ralimdva 3impia ssint sylibr simp11 posglbdg ) AEUAJZKZBALZBUBU
    CZMZHAIBBUDZCDDUEJZVSUFZVNVOADUGJNVPADVMFUHOCDUIJNVQGUJDUOKVQADFUKUJVNV
    OVPULZABEUMZVQHUNZBKZPZVRWCVSQZVRWCLZWDWGVQWCBUPUQWEVNVRAKZWCAKZWFWGRVN
    VOVPWDURVQWHWDWBUSVQBAWCWAUTADVSVMVRWCFVTSTVAVQIUNZAKZWJWCVSQZHBVBZMZWJ
    VRVSQZWJVRLZWNWJWCLZHBVBZWPVQWKWMWRVQWKPZWLWQHBWSWDPZWLWQWTVNWKWIWLWQRV
    NVOVPWKWDVFVQWKWDVCWSBAWCVNVOVPWKVDUTADVSVMWJWCFVTSTVEVGVHHWJBVIVJWNVNW
    KWHWOWPRVNVOVPWKWMVKVQWKWMULVQWKWHWMWBOADVSVMWJVRFVTSTVAVL $.
  $}

  ${
    $d C x $.  $d C y $.  $d G x $.  $d G y $.  $d I x $.  $d I y $.
    $d X x $.  $d X y $.  $d x y $.
    mrelatglb0.h1 $e |- I = ( toInc ` C ) $.
    mrelatglb0.h2 $e |- G = ( glb ` I ) $.
    $( The empty intersection in a Moore space is realized by the base set.
       (Contributed by Stefan O'Rear, 31-Jan-2015.) $)
    mrelatglb0 $p |- ( C e. ( Moore ` X ) -> ( G ` (/) ) = X ) $=
    ( vx.wal vy.tru cmre cfv wcel c0 cple eqid ipobas cglb a1i wss cv wbr
    wceq cpo ipopos 0ss mre1cl ral0 rspec adantl wral wa mress adantr ipole
    wb mpd3an3 mpbird 3adant3 posglbdg ) ADIJZKZGAHLDBCCMJZVANZACUSEOBCPJUA
    UTFQCUBKUTACEUCQLARUTAUDQADUEZGSZLKDVDVATZUTVEGLVEGUFUGUHUTHSZAKZVFDVAT
    ZVFVDVATGLUIUTVGUJVHVFDRZAVFDUKUTVGDAKZVHVIUNUTVJVGVCULACVAUSVFDEVBUMUO
    UPUQUR $.
  $}

  ${
    $d C x $.  $d C y $.  $d F x $.  $d F y $.  $d I x $.  $d I y $.
    $d L x $.  $d L y $.  $d U x $.  $d U y $.  $d X x $.  $d X y $.
    $d x y $.
    mrelatlub.h1 $e |- I = ( toInc ` C ) $.
    mrelatlub.h2 $e |- F = ( mrCls ` C ) $.
    mrelatlub.h3 $e |- L = ( lub ` I ) $.
    $( Least upper bounds in a Moore space are realized by the closure of
       the union.  (Contributed by Stefan O'Rear, 31-Jan-2015.)  See
       ~ mrelatlubALT for an alternate proof. $)
    mrelatlub $p |- ( ( C e. ( Moore ` X ) /\ U C_ C ) -> ( L ` U ) = ( F ` U.
      U
  ) ) $=
    ( vx.wal cfv wcel wss wa wceq adantr wbr wb ipole syl3anc cmre cuni cbs
    vy.tru cple eqid ipobas club a1i cpo ipopos simpr adantl mreuni sseqtrd
    uniss syldan cv elssuni mrcssid sylan9ssr simpll sselda mpbird wral w3a
    mrccl simp1l simplll simplr biimpd ralimdva 3impia unissb simp2 mrcsscl
    sylibr 3ad2ant1 poslubdg ) AFUAKZLZBAMZNZJAUDBBUBZCKZEDDUEKZWFUFZWAADUC
    KOWBADVTGUGPEDUHKOWCIUIDUJLWCADGUKUIWAWBULZWAWBWDFMZWEALZWCWDAUBZFWBWDW
    KMWABAUPUMWAWKFOWBAFUNPUOZAWDCFHVGUQZWCJURZBLZNZWNWEWFQZWNWEMZWOWCWNWDW
    EWNBUSWAWBWIWDWEMWLAWDCFHUTUQVAWPWAWNALZWJWQWRRWAWBWOVBWCBAWNWHVCWCWJWO
    WMPADWFVTWNWEGWGSTVDWCUDURZALZWNWTWFQZJBVEZVFZWEWTWFQZWEWTMZXDWAWDWTMZX
    AXFWAWBXAXCVHZXDWNWTMZJBVEZXGWCXAXCXJWCXANZXBXIJBXKWONZXBXIXLWAWSXAXBXI
    RWAWBXAWOVIXKBAWNWAWBXAVJVCWCXAWOVJADWFVTWNWTGWGSTVKVLVMJBWTVNVQWCXAXCV
    OZAWDCWTFHVPTXDWAWJXAXEXFRXHWCXAWJXCWMVRXMADWFVTWEWTGWGSTVDVS $.
  $}

  ${
    $d C x $.  $d I x $.  $d X x $.
    mreclatBAD.h1 $e |- I = ( toInc ` C ) $.
    mreclatBAD.h2 $e |- ( I e. CLat <-> ( I e. Poset /\ A. x ( x C_ ( Base ` I
      )
  -> ( ( ( lub ` I ) ` x ) e. ( Base ` I ) /\ ( ( glb ` I ) ` x ) e. ( Base ` I
  ) ) ) ) ) $.
$( A Moore space is a complete lattice under inclusion.  (Contributed by
       Stefan O'Rear, 31-Jan-2015.)  TODO ( ~ df-riota update): Finish this
       proof using the new ~ isclat then use it to replace ~ mreclatBAD
       below. $)
$(
    mreclat $p |- ( C e. ( Moore ` X ) -> I e. CLat ) $=
      ( vy vx vs vz cfv wcel cpo cdm wceq wa cv wbr wral eqid jca sylibr ipopos
      cmre club cbs cpw cglb ccla a1i cple wi wreu crab biid lubdm wss vex elpw
      wrex wrmo adantr simpr poslubmo syl sylan2b ralrimiva rabid2 eqtr4d glbdm
      reu5 posglbmo isclat ) ACUBIJZBKJZBUCIZLZBUDIZUEZMZBUFIZLZVQMZNZNBUGJVLVM
      WBVMVLABDUAUHZVLVRWAVLVOEOZFOZBUIIZPEGOZQWDHOZWFPEWGQWEWHWFPUJHVPQNZFVPUK
      ZGVQULZVQVLWIFEHVPVNBWFKGVPRZWFRZVNRZWIUMWCUNVLWJGVQQVQWKMVLWJGVQWGVQJZVL
      WGVPUOZWJWGVPGUPUQZVLWPNZWIFVPURZWIFVPUSZNWJWRWSWT?WRVMWPNZWTWRVMWPVLVMWP
      WCUTVLWPVASZFEHVPWGBWFWMWLVBVCSWIFVPVITVDVEWJGVQVFTVGVLVTWEWDWFPEWGQWHWDW
      FPEWGQWHWEWFPUJHVPQNZFVPUKZGVQULZVQVLXCFEHVPVSBWFKGWLWMVSRZXCUMWCVHVLXDGV
      QQVQXEMVLXDGVQWOVLWPXDWQWRXCFVPURZXCFVPUSZNXDWRXGXH?WRXAXHXBFEHVPWGBWFWMW
      LVJVCSXCFVPVITVDVEXDGVQVFTVGSSVPVNVSBWLWNXFVKT $.
$)
$( This hypothesis is the instance of the old ~ isclat that is needed.
       Remove it and ~ mreclatBAD when mreclat above is finished. $)
    $( A Moore space is a complete lattice under inclusion.  (Contributed
       by Stefan O'Rear, 31-Jan-2015.)  TODO ( ~ df-riota update):  Reprove
       using ~ isclat instead of the isclatBAD. hypothesis.  See
       commented-out mreclat above.  See ~ mreclat for a good version. $)
    mreclatBAD $p |- ( C e. ( Moore ` X ) -> I e. CLat ) $=
    ( cmre cfv wcel wss wa wi cuni eqid adantl wceq eqeltrd ad2antrr eleq2
    c0 cpo cv cbs club cglb wal ccla ipopos a1i cmrc mrelatlub uniss mreuni
    adantr sseqtrd mrccl syldan fveq2 mrelatglb0 eqtrd mre1cl wne mrelatglb
    w3a cint mreintcl 3expa pm2.61dane jca ex wb ipobas anbi12d imbi12d syl
    sseq2 mpbid alrimiv sylanbrc ) BDGHZIZCUAIZAUBZCUCHZJZWCCUDHZHZWDIZWCCU
    EHZHZWDIZKZLZAUFCUGIWBWABCEUHUIWAWMAWAWCBJZWGBIZWJBIZKZLZWMWAWNWQWAWNKZ
    WOWPWSWGWCMZBUJHZHZBBWCXACWFDEXANZWFNUKWAWNWTDJXBBIWSWTBMZDWNWTXDJWAWCB
    ULOWAXDDPWNBDUMUNUOBWTXADXCUPUQQWSWPWCTWSWCTPZKZWJDBXFWJTWIHZDXEWJXGPWS
    WCTWIUROWAXGDPWNXEBWICDEWINZUSRUTWADBIWNXEBDVARQWAWNWCTVBZWPWAWNXIVDWJW
    CVEBBWCWICDEXHVCBWCDVFQVGVHVIVJWABWDPZWRWMVKBCVTEVLXJWNWEWQWLBWDWCVPXJW
    OWHWPWKBWDWGSBWDWJSVMVNVOVQVRFVS $.
  $}

  ${
    $d F i $.  $d F j $.  $d F m $.  $d F n $.  $d F y $.  $d G u $.
    $d G v $.  $d H u $.  $d H v $.  $d V i $.  $d V j $.  $d V m $.
    $d V n $.  $d V u $.  $d V v $.  $d V y $.  $d W i $.  $d W j $.
    $d W m $.  $d W n $.  $d W u $.  $d W v $.  $d W y $.  $d X m $.
    $d X n $.  $d Y i $.  $d Y j $.  $d Y m $.  $d Y n $.  $d Y y $.
    $d i ph $.  $d i u $.  $d i v $.  $d i y $.  $d j ph $.  $d j u $.
    $d j v $.  $d j y $.  $d m ph $.  $d m u $.  $d m v $.  $d m y $.
    $d n ph $.  $d n u $.  $d n v $.  $d ph u $.  $d ph v $.  $d ph y $.
    $d u v $.  $d u y $.  $d v y $.
    pwrssmgc.h1 $e |- G = ( n e. ~P Y |-> ( `' F " n ) ) $.
    pwrssmgc.h2 $e |- H = ( m e. ~P X |-> { y e. Y | ( `' F " { y } ) C_ m } )
      $.
    pwrssmgc.h3 $e |- V = ( toInc ` ~P Y ) $.
    pwrssmgc.h4 $e |- W = ( toInc ` ~P X ) $.
    pwrssmgc.h5 $e |- ( ph -> X e. A ) $.
    pwrssmgc.h6 $e |- ( ph -> Y e. B ) $.
    pwrssmgc.h7 $e |- ( ph -> F : X --> Y ) $.
    $( Given a function ` F ` , exhibit a Galois connection between subsets
       of its domain and subsets of its range.  (Contributed by Thierry
       Arnoux, 26-Apr-2024.) $)
    pwrssmgc $p |- ( ph -> G ( V MGalConn W ) H ) $=
    ( vu vv vj vi cmgc co wbr cbs cfv wf wa cv cple wral cpw ccnv cima wcel
    wb adantr wss cnvimass fssdm sselpwd fmptd cvv wceq pwexg ipobas feq23d
    3syl mpbid csn crab ssrab2 a1i jca sneq sseq1d simplr ad2antrr eleqtrrd
    imaeq2d elpwid sselda ffund ad4antr snssi adantl sspreima syl2anc sstrd
    wfun elrabd ex ssrdv wfn ffnd simpr elpreima biimpa simprd sseldd elrab
    simprbi syl simpld fniniseg biimpar syl12anc impbida fexd cnvexg imaexg
    eqidd fvmptd2 sseq2d rabbidv 3bitr4d ffvelcdmd ipole syl3anc ralrimivva
    eqid anasss cpo cproset ipopos posprs mp1i mgcval mpbir2and ) AHIJKUEUF
    ZUGJUHUIZKUHUIZHUJZYOYNIUJZUKUAULZHUIZUBULZKUMUIZUGZYRYTIUIZJUMUIZUGZUS
    ZUBYOUNUAYNUNAYPYQAMUOZLUOZHUJZYPAFUUGGUPZFULZUQZUUHHAUUKUUGURZUKUULLBA
    LBURZUUMRUTAUULLVAUUMALMUULGGUUKVBTVCUTVDNVEZAUUGUUHYNYOHAMCURZUUGVFURZ
    UUGYNVGZSMCVHZUUGJVFPVIVKZAUUNUUHVFURZUUHYOVGZRLBVHZUUHKVFQVIZVKZVJVLAU
    UHUUGIUJZYQAEUUHUUJDULZVMZUQZEULZVAZDMVNZUUGIAUVJUUHURZUKZUVLMCAUUPUVMS
    UTUVLMVAUVNUVKDMVOVPVDOVEZAUUHUUGYOYNIUVEUUTVJVLVQAUUFUAYNYOUBAYRYNURZY
    TYOURZUUFAUVPUKZUVQUKZYSYTVAZYRUUCVAZUUBUUEUVSUUJYRUQZYTVAZYRUVIYTVAZDM
    VNZVAZUVTUWAUVSUWCUWFUVSUWCUKZUCYRUWEUWGUCULZYRURZUWHUWEURUWGUWIUKZUWDU
    UJUWHVMZUQZYTVADUWHMUVGUWHVGZUVIUWLYTUWMUVHUWKUUJUVGUWHVRWCVSUWGYRMUWHU
    WGYRMUVSYRUUGURZUWCUVSYRYNUUGAUVPUVQVTAUURUVPUVQUUTWAWBZUTWDWEUWJUWLUWB
    YTUWJGWMZUWKYRVAZUWLUWBVAAUWPUVPUVQUWCUWIALMGTWFWGUWIUWQUWGUWHYRWHWIUWK
    YRGWJWKUVSUWCUWIVTWLWNWOWPUVSUWFUKZUDUWBYTUWRUDULZUWBURZUWSYTURUWRUWTUK
    ZUUJUWSGUIZVMZUQZYTUWSUXAUXBUWEURZUXDYTVAZUXAYRUWEUXBUVSUWFUWTVTUXAUWSL
    URZUXBYRURZUXAGLWQZUWTUXGUXHUKZAUXIUVPUVQUWFUWTALMGTWRWGZUWRUWTWSUXIUWT
    UXJLUWSYRGWTXAWKZXBXCUXEUXBMURUXFUWDUXFDUXBMUVGUXBVGZUVIUXDYTUXMUVHUXCU
    UJUVGUXBVRWCVSXDXEXFUXAUXIUXGUXBUXBVGZUWSUXDURZUXKUXAUXGUXHUXLXGUXAUXBX
    OUXIUXOUXGUXNUKLUXBUWSGXHXIXJXCWOWPXKUVSYSUWBYTUVSFYRUULUWBUUGHVFNUVSUU
    KYRVGZUKUUKYRUUJUVSUXPWSWCUWOAUWBVFURZUVPUVQAGVFURUUJVFURUXQALMBGTRXLGV
    FXMUUJYRVFXNVKWAXPVSUVSUUCUWEYRUVSEYTUVLUWEUUHIUUGOUVSUVJYTVGZUKZUVKUWD
    DMUXSUVJYTUVIUVSUXRWSXQXRUVSYTYOUUHUVRUVQWSUVSUVAUVBAUVAUVPUVQAUUNUVARU
    VCXFWAZUVDXFWBZUVSUWEMCAUUPUVPUVQSWAUWEMVAUVSUWDDMVOVPVDXPXQXSUVSUVAYSU
    UHURYTUUHURUUBUVTUSUXTUVSUUGUUHYRHAUUIUVPUVQUUOWAUWOXTUYAUUHKUUAVFYSYTQ
    UUAYDZYAYBUVSUUQUWNUUCUUGURUUEUWAUSAUUQUVPUVQAUUPUUQSUUSXFWAUWOUVSUUHUU
    GYTIAUVFUVPUVQUVOWAUYAXTUUGJUUDVFYRUUCPUUDYDZYAYBXSYEYCAUAYNYOUBHIYMUUD
    JKUUAYNYDYOYDUYCUYBYMYDJYFURJYGURAUUGJPYHJYIYJKYFURKYGURAUUHKQYHKYIYJYK
    YL $.
  $}

  ${
    $d C g $.  $d C h $.  $d C i $.  $d C s $.  $d C t $.  $d X g $.
    $d X h $.  $d X i $.  $d X s $.  $d X t $.  $d g h $.  $d g i $.
    $d g s $.  $d g t $.  $d h i $.  $d h s $.  $d h t $.  $d i s $.
    $d s t $.
    $( A choice-free order equivalent to the Noetherian condition on a
       closure system.  (Contributed by Stefan O'Rear, 4-Apr-2015.) $)
    isnacs3 $p |- ( C e. ( NoeACS ` X ) <-> ( C e. ( Moore ` X ) /\ A. s e. ~P
      C
  ( ( toInc ` s ) e. Dirset -> U. s e. s ) ) ) $=
    ( cbvex4vw.vg vh vi vt cfv wcel cv cipo wi cpw wa wceq cfn wrex adantlr
    wss cvv cnacs cmre cdrs cuni wral nacsacs cmrc cin simpll cacs ad2antrr
    acsmred elpwi ad2antlr simpr acsdrsel syl3anc nacsfg syl2anc mrefg2 syl
    eqid wb mpbid elfpw fissuni sylbi ipodrsfi sylan2b ancoms simprr simprl
    3expb sstr sseldd mrcsscl eqsstrd simplrl elssuni eqssd eqeltrd ex expr
    adantr syl5 rexlimdva expdimp rexlimdv mpd ralrimiva simpl adantl sseld
    expd jca imim2d ralimdva imp isacs3 sylanbrc cima mrcid acsficld eqtr3d
    mress wfn mrcf ffnd mrcss fpwipodrs mp1i inss1 sspwd sstrid fvex imaexg
    vex ax-mp a1i ipodrsima crn imassrn frnd elpw sylibr simplr fveq2 unieq
    eleq1d id eleq12d imbi12d rspcva fvelimab rexbii mpbird isnacs impbii
    eqcom ) BCUAHIZBCUBHIZAJZKHZUCIZUUBUDZUUBIZLZABMZUEZNZYTUUAUUIYTBCBCUFZ
    ULZYTUUGAUUHYTUUBUUHIZNZUUDUUFUUNUUDNZUUEDJZBUGHZHZOZDUUEMPUHZQZUUFUUOU
    USDCMZPUHZQZUVAUUOYTUUEBIZUVDYTUUMUUDUIUUOBCUJHIZUUBBSZUUDUVEYTUVFUUMUU
    DUUKUKUUMUVGYTUUDUUBBUMZUNUUNUUDUOBCUUBUPUQDBUUEUUQCUUQVBZURUSYTUVDUVAV
    CZUUMUUDYTUUAUVJUULDBUUEUUQCUVIUTVAUKVDUUOUUSUUFDUUTUUPUUTIZUUPEJZUDZSZ
    EUUBMPUHZQZUUOUUSUUFLZUVKUUPUUESUUPPINUVPUUPUUEVEUUPUUBEVFVGUUOUVNUVQEU
    VOUUNUUDUVLUVOIZUVNUVQLZUUDUVRNUVMFJZSZFUUBQZUUNUVSUVRUUDUVLUUBSZUVLPIZ
    NUWBUVLUUBVEUUDUWCUWDUWBUUBFUVLVHVMVIUUNUWAUVSFUUBUUNUVTUUBIZNZUWAUVNUV
    QUWAUVNNUUPUVTSZUWFUVQUVNUWAUWGUUPUVMUVTVNVJUUNUWEUWGUVQUUNUWEUWGNZNZUU
    SUUFUWIUUSNZUUEUVTUUBUWJUUEUVTUWJUUEUURUVTUWIUUSUOUWIUURUVTSZUUSUWIUUAU
    WGUVTBIUWKYTUUAUUMUWHUULUKUUNUWEUWGVKUWIUUBBUVTUUMUVGYTUWHUVHUNUUNUWEUW
    GVLVOBUUPUUQUVTCUVIVPUQWDVQUWJUWEUVTUUESUUNUWEUWGUUSVRZUVTUUBVSVAVTUWLW
    AWBWCWEWNWFWEWGWHWEWHWIWBWJWOUUJUVFGJZUUROZDUVCQZGBUEYTUUJUUAUUDUVELZAU
    UHUEZUVFUUAUUIWKUUAUUIUWQUUAUUGUWPAUUHUUAUUMNZUUFUVEUUDUWRUUBBUUEUUMUVG
    UUAUVHWLWMWPWQWRABCWSWTZUUJUWOGBUUJUWMBIZNZUWOUWNDUWMMZPUHZQZUXAUURUWMO
    ZDUXCQZUXDUXAUWMUUQUXCXAZIZUXFUXAUWMUXGUDZUXGUXAUWMUUQHZUWMUXIUUAUWTUXJ
    UWMOUUIBUWMUUQCUVIXBRUXABUWMUUQCUUJUVFUWTUWSWDUVIUUAUWTUWMCSUUIBUWMCXEZ
    RXCXDUXAUXGKHZUCIZUXIUXGIZUUAUWTUXMUUIUUAUWTNZCUXCEDUUQTUUAUUQUVBXFZUWT
    UUAUVBBUUQBUUQCUVIXGZXHWDZUUAUUPUVLSZUVLCSZNUURUVLUUQHSZUWTUUAUXSUXTUYA
    BUUPUUQUVLCUVIXIVMRUWMTIUXCKHUCIUXOGXQUWMTXJXKUXOUXCUXBUVBUXBPXLUXOUWMC
    UXKXMXNZUXGTIZUXOUUQTIUYCBUGXOUUQUXCTXPXRZXSXTRUXAUXGUUHIZUUIUXMUXNLZUU
    AUWTUYEUUIUXOUXGBSZUYEUUAUYGUWTUUAUXGUUQYABUUQUXCYBUUAUVBBUUQUXQYCXNWDU
    XGBUYDYDYERUUAUUIUWTYFUUGUYFAUXGUUHUUBUXGOZUUDUXMUUFUXNUYHUUCUXLUCUUBUX
    GKYGYIUYHUUEUXIUUBUXGUUBUXGYHUYHYJYKYLYMUSWIWAUUAUWTUXHUXFVCZUUIUXOUXPU
    XCUVBSUYIUXRUYBDUVBUXCUWMUUQYNUSRVDUWNUXEDUXCUWMUURYSYOYEUUAUWOUXDVCUUI
    UWTDBUWMUUQCUVIUTUKYPWJDGBUUQCUVIYQWTYR $.
  $}

  ${
    $d C a $.  $d C b $.  $d C y $.  $d C z $.  $d F a $.  $d F b $.
    $d F c $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d X a $.
    $d X b $.  $d X y $.  $d X z $.  $d a b $.  $d a c $.  $d a w $.
    $d a x $.  $d a y $.  $d a z $.  $d b c $.  $d b w $.  $d b x $.
    $d b z $.  $d c w $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.
    $d y z $.
    $( An increasing sequence of closed sets in a Noetherian-type closure
       system eventually fixates.  (Contributed by Stefan O'Rear,
       4-Apr-2015.) $)
    nacsfix $p |- ( ( C e. ( NoeACS ` X ) /\ F : NN0 --> C /\ A. x e. NN0 ( F `
      x
  ) C_ ( F ` ( x + 1 ) ) ) -> E. y e. NN0 A. z e. ( ZZ>= ` y ) ( F ` z ) = ( F
  ` y ) ) $=
    ( vw va vb vc cfv wcel cn0 cv wss wral wceq wa wrex wb cnacs wf w3a crn
    c1 caddc co cuni cuz fvssunirn simplrr sseqtrrid simpll3 simpr incssnn0
    simplrl syl3anc eqssd ralrimiva cipo cdrs cvv c0 wne cun cpw frn elpw2g
    3ad2ant2 3ad2ant1 mpbird elex syl cc0 wfn 0nn0 fnfvelrn sylancl ne0d cr
    ffn nn0re ad2antrl ad2antll cle wbr cz nn0z eluz syl2an biimpar adantll
    ssequn1 sylib eqimss weq fveq2 sseq2d rspcev syl2anc syl2anr ralrimivva
    ssequn2 lecasei uneq1 sseq1d rexbidv ralbidv ralrn uneq2 sseq2 isipodrs
    rexrn bitrd syl3anbrc cmre isnacs3 simprbi eleq1d unieq eleq12d imbi12d
    wi id rspcva mpd fvelrnb mpbid reximddv ) DFUAKZLZMDEUBZANZEKYMUEUFUGEK
    OAMPZUCZBNZEKZEUDZUHZQZCNZEKZYQQZCYPUIKZPBMYOYPMLZYTRZRZUUCCUUDUUGUUAUU
    DLZRZUUBYQUUIYSUUBYQEUUAUJYOUUEYTUUHUKULUUIYNUUEUUHYQUUBOYKYLYNUUFUUHUM
    YOUUEYTUUHUPUUGUUHUNAYPUUAEUOUQURUSYOYSYRLZYTBMSZYOYRUTKZVALZUUJYOYRVBL
    ZYRVCVDYPUUAVEZGNZOZGYRSZCYRPZBYRPZUUMYOYRDVFZLZUUNYOUVBYRDOZYLYKUVCYNM
    DEVGVIYKYLUVBUVCTYNYRDYJVHVJVKZYRUVAVLVMYOYRVNEKZYOEMVOZVNMLUVEYRLYLYKU
    VFYNMDEWAVIZVPMVNEVQVRVSYOUUTHNZEKZINZEKZVEZJNZEKZOZJMSZIMPZHMPZYOUVPHM
    MIYOUVHMLZUVJMLZRZRZUVPUVHUVJUVSUVHVTLYOUVTUVHWBWCUVTUVJVTLYOUVSUVJWBWD
    UWBUVHUVJWEWFZRZUVTUVLUVKOZUVPYOUVSUVTUWCUKUWDUVLUVKQZUWEUWDUVIUVKOZUWF
    UWDYNUVSUVJUVHUIKLZUWGYKYLYNUWAUWCUMYOUVSUVTUWCUPUWAUWCUWHYOUWAUWHUWCUV
    SUVHWGLZUVJWGLZUWHUWCTUVTUVHWHZUVJWHZUVHUVJWIWJWKWLAUVHUVJEUOUQUVIUVKWM
    WNUVLUVKWOVMUVOUWEJUVJMJIWPUVNUVKUVLUVMUVJEWQWRWSWTUWBUVJUVHWEWFZRZUVSU
    VLUVIOZUVPYOUVSUVTUWMUPUWNUVLUVIQZUWOUWNUVKUVIOZUWPUWNYNUVTUVHUVJUIKLZU
    WQYKYLYNUWAUWMUMYOUVSUVTUWMUKUWAUWMUWRYOUWAUWRUWMUVTUWJUWIUWRUWMTUVSUWL
    UWKUVJUVHWIXAWKWLAUVJUVHEUOUQUVKUVIXCWNUVLUVIWOVMUVOUWOJUVHMJHWPUVNUVIU
    VLUVMUVHEWQWRWSWTXDXBYOUVFUUTUVRTUVGUVFUUTUVIUUAVEZUUPOZGYRSZCYRPZHMPUV
    RUUSUXBBMHEYPUVIQZUURUXACYRUXCUUQUWTGYRUXCUUOUWSUUPYPUVIUUAXEXFXGXHXIUV
    FUXBUVQHMUVFUXBUVLUUPOZGYRSZIMPUVQUXAUXECMIEUUAUVKQZUWTUXDGYRUXFUWSUVLU
    UPUUAUVKUVIXJXFXGXIUVFUXEUVPIMUXDUVOGMJEUUPUVNUVLXKXMXHXNXHXNVMVKBYRCGX
    LXOYOUVBYPUTKZVALZYPUHZYPLZYCZBUVAPZUUMUUJYCZUVDYKYLUXLYNYKDFXPKLUXLBDF
    XQXRVJUXKUXMBYRUVAYPYRQZUXHUUMUXJUUJUXNUXGUULVAYPYRUTWQXSUXNUXIYSYPYRYP
    YRXTUXNYDYAYBYEWTYFYOUVFUUJUUKTUVGBMYSEYGVMYHYI $.
  $}

  ${
    $d C y $.  $d C z $.  $d F k $.  $d F y $.  $d F z $.  $d X y $.  $d X z $.
    $d k y $.  $d k z $.  $d ph y $.  $d y z $.
    nacsnpss.1 $e |- ( ph -> C e. ( NoeACS ` X ) ) $.
    nacsnpss.2 $e |- ( ph -> F : NN0 --> C ) $.
    $( A Noetherian algebraic closure system has no infinite strictly
      ascending sequence of closed sets.  Compare successive terms at the
      stabilization index supplied by ~ nacsfix .  Prepared with AI
      assistance from OpenAI Codex.  (Contributed by Owen Orger,
      20-Dec-2026.) $)
    nacsnpss $p |- ( ph -> -. A. k e. NN0 ( F ` k ) C. ( F ` ( k + 1 ) ) ) $=
      ( vz vy.tru cv cfv c1 caddc cn0 wral wceq wa wcel adantr syl co wpss wrex
      cuz cnacs wss simpr pssss ralimi nacsfix syl3anc wne fveq2 oveq1 psseq12d
      wf fveq2d rspcva syl2anc pssne neneqd cz nn0z uzid peano2uz eqeq1d eqcomd
      mtand nrexdv pm2.65da ) ACJZDKZVKLMUAZDKZUBZCNOZHJZDKZIJZDKZPZHVSUDKZOZIN
      UCZAVPQZBEUEKRZNBDUPZVLVNUFZCNOZWDAWFVPFSAWGVPGSWEVPWIAVPUGZVOWHCNVLVNUHU
      ITCIHBDEUJUKWEWCINWEVSNRZQZWCVTVSLMUAZDKZPWLVTWNWLVTWNUBZVTWNULWLWKVPWOWE
      WKUGZWEVPWKWJSVOWOCVSNVKVSPZVLVTVNWNVKVSDUMWQVMWMDVKVSLMUNUQUOURUSVTWNUTT
      VAWLWCQZWNVTWRWMWBRZWCWNVTPZWLWSWCWLVSWBRZWSWLVSVBRZXAWLWKXBWPVSVCTVSVDTV
      SVSVETSWLWCUGWAWTHWMWBVQWMPVRWNVTVQWMDUMVFURUSVGVHVIVJ $.
  $}

  ${
    nacsmaxlem1.1 $e |- ( ph -> A e. _V ) $.
    nacsmaxlem1.2 $e |- ( ph -> N e. NN0 ) $.
    nacsmaxlem1.3 $e |- ( ph -> U e. A ) $.
    nacsmaxlem1.4 $e |- ( ph -> V e. A ) $.
    $( Restrict strict inclusion to a set and use it as the transition
      relation at each index.  Prepared with AI assistance from OpenAI
      Codex.  (Contributed by Owen Orger, 20-Dec-2026.) $)
    nacsmaxlem1 $p |- ( ph -> ( <. U , V >. e. ( ( NN0 X. { ( [C.] i^i ( A
      X. A ) ) } ) ` N ) <-> U C. V ) ) $=
      ( cop cn0 crpss cxp wcel cvv wa jca syl bitrid bitrd cin wpss wceq inex2g
      csn cfv xpexg fvconst2g syl2anc eleq2d elin opelxp sylibr biantrud bicomd
      wbr df-br bicomi wb brrpssg ) ACEJZDKLBBMZUAZUEMUFZNVAVCNZCEUBZAVDVCVAAVC
      ONZDKNVDVCUCAVBONZVGABONZVIPVHAVIVIFFQBBOOUGRVBLOUDRGKVCDOUHUIUJAVEVALNZV
      FVEVJVAVBNZPZAVJVALVBUKAVJVLAVKVJACBNZEBNZPVKAVMVNHIQCEBBULUMUNUOSVJCELUP
      ZAVFVOVJCELUQURAVNVOVFUSICEBUTRSTT $.
  $}

  ${
    $d A g $.  $d A k $.  $d A n $.  $d A x $.  $d A y $.  $d D g $.  $d D k $.
    $d D n $.  $d D x $.  $d D y $.  $d g k $.  $d g n $.  $d g ph $.
    $d g x $.  $d g y $.  $d k n $.  $d k ph $.  $d k x $.  $d k y $.
    $d n ph $.  $d n x $.  $d n y $.  $d ph x $.  $d ph y $.  $d x y $.
    nacsmaxlem2.1 $e |- ( ph -> A e. _V ) $.
    nacsmaxlem2.2 $e |- ( ph -> D e. A ) $.
    nacsmaxlem2.3 $e |- ( ph -> -. E. x e. A A. y e. A -. x C. y ) $.
    $( If a nonempty family has no maximal member, dependent choice
      produces a sequence following strict inclusion.  Prepared with AI
      assistance from OpenAI Codex.  (Contributed by Owen Orger,
      20-Dec-2026.) $)
    nacsmaxlem2 $p |- ( ph -> E. g ( g : NN0 --> A /\ ( g ` 0 ) = D /\ A.
      k e. NN0 <. ( g ` k ) , ( g ` ( k + 1 ) ) >. e. ( ( NN0 X. { ( [C.]
      i^i ( A X. A ) ) } ) ` k ) ) ) $=
      ( vn cn0 cxp cv wcel wa wrex wn wral adantr crpss cin csn wpss cop ralnex
      cfv sylibr simprr rspa syl2anc wb bicomi a1i mtbird notnotrd simprl simpr
      cvv nacsmaxlem1 biimprd reximdva mpd nn0dcrel ) ABCDEFLUACCMUBUCMZGKHIAKN
      ZLOZBNZCOZPZPZVHDNZUDZDCQZVHVLUEVFVEUGOZDCQVKVNVKVNRZVMRDCSZVKVQRZBCSZVIV
      RAVSVJAVQBCQRVSJVQBCUFUHTAVGVIUIZVRBCUJUKAVPVQULZVJWAAVQVPVMDCUFUMUNTUOUP
      VKVMVODCVKVLCOZPZVOVMWCCVHVFVLVKCUSOZWBAWDVJHTTVKVGWBAVGVIUQTVKVIWBVTTVKW
      BURUTVAVBVCVD $.
  $}

  ${
    $d A g $.  $d A j $.  $d A k $.  $d A u $.  $d A v $.  $d A x $.  $d A y $.
    $d D g $.  $d D j $.  $d D k $.  $d D u $.  $d D v $.  $d g j $.  $d g k $.
    $d g ph $.  $d g u $.  $d g v $.  $d g x $.  $d g y $.  $d j k $.
    $d j ph $.  $d j u $.  $d j v $.  $d j x $.  $d j y $.  $d k ph $.
    $d ph u $.  $d ph v $.  $d u v $.  $d u x $.  $d u y $.  $d v x $.
    $d v y $.  $d x y $.
    nacsmax.1 $e |- ( ph -> C e. ( NoeACS ` X ) ) $.
    nacsmax.2 $e |- ( ph -> A C_ C ) $.
    nacsmax.3 $e |- ( ph -> D e. A ) $.
    $( Every nonempty subfamily of a Noetherian algebraic closure system
      has a maximal member under inclusion.  Otherwise dependent choice
      would give a strictly ascending sequence, contradicting ~ nacsnpss .
      Prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
      Orger, 20-Dec-2026.) $)
    nacsmax $p |- ( ph -> E. x e. A A. y e. A -. x C. y ) $=
      ( cbvex4vw.vg vj vk cv wn wral cn0 cfv wcel adantr vu vv wpss wrex wf cc0
      c1 caddc co cop crpss cxp cin csn w3a wex wal wa simpr simp3d fveq2 oveq1
      wceq fveq2d opeq12d eleq12d rspcva syl2anc cnacs ssexd ffvelcdm peano2nn0
      cvv simp1d syl nacsmaxlem1 mpbid ralrimiva wss fss nacsnpss alrimiv alnex
      pm2.65da sylib psseq1 notbid ralbidv psseq2 cbvralvw cbvrexvw nacsmaxlem2
      bitrdi notbii ex mt3d ) ABNZDNZUCZOZDCPZBCUDZQCKNZUEZUFXCRFVCZLNZXCRZXFUG
      UHUIZXCRZUJZXFQUKCCULUMUNULZRZSZLQPZUOZKUPZAXOOZKUQXPOAXQKAXOMNZXCRZXRUGU
      HUIZXCRZUCZMQPAXOURZYBMQYCXRQSZURZXSYAUJZXRXKRZSZYBYEYDXNYHYCYDUSZYCXNYDY
      CXDXEXNAXOUSZUTTXMYHLXRQXFXRVCZXJYFXLYGYKXGXSXIYAXFXRXCVAYKXHXTXCXFXRUGUH
      VBVDVEXFXRXKVAVFVGVHYECXSXRYAYCCVMSZYDAYLXOACEGVIRZHIVJZTTYIYEXDYDXSCSYCX
      DYDYCXDXEXNYJVNZTZYIQCXRXCVKVHYEXDXTQSZYACSYPYEYDYQYIXRVLVOQCXTXCVKVHVPVQ
      VRYCEMXCGAEYMSXOHTYCXDCEVSZQEXCUEYOAYRXOITQCEXCVTVHWAWDWBXOKWCWEAXBOZXPAY
      SURZUACUBKFLAYLYSYNTAFCSYSJTYTYSUANZUBNZUCZOZUBCPZUACUDZOAYSUSXBUUFXAUUEB
      CUAWQUUAVCZXAUUAWRUCZOZDCPUUEUUGWTUUIDCUUGWSUUHWQUUAWRWFWGWHUUIUUDDCUBWRU
      UBVCUUHUUCWRUUBUUAWIWGWJWMWKWNWEWLWOWP $.
  $}


  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d C y $.  $d C z $.  $d x y $.  $d x z $.  $d y z $.
    $( Existential uniqueness of the least upper bound.  (Contributed by
       Zhi Wang, 28-Sep-2024.) $)
    intubeu $p |- ( C e. B -> ( ( A C_ C /\ A. y e. B ( A C_ y -> C C_ y ) )
      <->
  C = |^| { x e. B | A C_ x } ) ) $=
    ( vz wcel cv wi wral wa crab cint wceq ssint sseq2 ralrab bitri bilanri
    wss simpll simplr elrabd cbvrabv eleqtrdi intss1 syl eqssd expl ssintub
    mpbiri eqimss sylib jca impbid1 ) ECGZBETZBDHZTZEURTZIDCJZKEBAHZTZACLZM
    ZNZUPUQVAVFUPUQKZVAKZEVEEVETZVAVGVIUTDVDJVADEVDOVCUSUTDCAVBURBPQRZSVHEV
    DGVEETVHEBFHZTZFCLVDVHVLUQFECVKEBPUPUQVAUAUPUQVAUBUCVLVCFCAVKVBBPUDUEEV
    DUFUGUHUIVFUQVAVFUQBVETABCUJEVEBPUKVFVIVAEVEULVJUMUNUO $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d C y $.  $d C z $.  $d x y $.  $d x z $.  $d y z $.
    $( Existential uniqueness of the greatest lower bound.  (Contributed by
       Zhi Wang, 29-Sep-2024.) $)
    unilbeu $p |- ( C e. B -> ( ( C C_ A /\ A. y e. B ( y C_ A -> y C_ C ) )
      <->
  C = U. { x e. B | x C_ A } ) ) $=
    ( vz wcel wss cv wi wral wa crab cuni wceq simpll simplr elrabd cbvrabv
    sseq1 eleqtrdi elssuni unissb ralrab bitri bilanri eqssd unilbss mpbiri
    syl expl eqimss2 sylib jca impbid1 ) ECGZEBHZDIZBHZUREHZJDCKZLEAIZBHZAC
    MZNZOZUPUQVAVFUPUQLZVALZEVEVHEVDGEVEHVHEFIZBHZFCMVDVHVJUQFECVIEBTUPUQVA
    PUPUQVAQRVJVCFCAVIVBBTSUAEVDUBUJVEEHZVAVGVKUTDVDKVADVDEUCVCUSUTDCAVBURB
    TUDUEZUFUGUKVFUQVAVFUQVEBHABCUHEVEBTUIVFVKVAVEEULVLUMUNUO $.
  $}

  ${
    $d F y $.  $d F z $.  $d S y $.  $d X y $.  $d X z $.  $d ph y $.
    $d ph z $.  $d y z $.
    ipolublem.h1 $e |- I = ( toInc ` F ) $.
    ipolublem.h2 $e |- ( ph -> F e. V ) $.
    ipolublem.h3 $e |- ( ph -> S C_ F ) $.
    ipolublem.h4 $e |- .<_ = ( le ` I ) $.
    $( Lemma for ~ ipolubdm and ~ ipolub .  (Contributed by Zhi Wang,
       28-Sep-2024.) $)
    ipolublem $p |- ( ( ph /\ X e. F ) -> ( ( U. S C_ X /\ A. z e. F ( U. S C_
      z
  -> X C_ z ) ) <-> ( A. y e. S y .<_ X /\ A. z e. F ( A. y e. S y .<_ z -> X
  .<_ z ) ) ) ) $=
    ( wcel wa wss wbr wral wb ad2antrr cuni cv wi unissb simpr sseldd ipole
    simplr syl3anc ralbidva bitr4id adantlr bicomd imbi12d anbi12d ) AIENZO
    ZDUAZIPZBUBZIGQZBDRZURCUBZPZIVCPZUCZCERUTVCGQZBDRZIVCGQZUCZCERUQUSUTIPZ
    BDRVBBDIUDUQVAVKBDUQUTDNZOZEHNZUTENZUPVAVKSAVNUPVLKTZVMDEUTADEPUPVLLTUQ
    VLUEUFZAUPVLUHEFGHUTIJMUGUIUJUKUQVFVJCEUQVCENZOZVDVHVEVIVSVDUTVCPZBDRVH
    BDVCUDVSVGVTBDVSVLOVNVOVRVGVTSUQVLVNVRVPULUQVLVOVRVQULUQVRVLUHEFGHUTVCJ
    MUGUIUJUKVSVIVEVSVNUPVRVIVESAVNUPVRKTAUPVRUHUQVRUEEFGHIVCJMUGUIUMUNUJUO
    $.
  $}

  ${
    $d F t $.  $d F x $.  $d F y $.  $d F z $.  $d I t $.  $d I y $.
    $d I z $.  $d S t $.  $d S x $.  $d S y $.  $d S z $.  $d T t $.
    $d T y $.  $d T z $.  $d U y $.  $d U z $.  $d ph t $.  $d ph y $.
    $d ph z $.  $d t x $.  $d t y $.  $d t z $.  $d x y $.  $d x z $.
    $d y z $.
    ipolubdm.h1 $e |- I = ( toInc ` F ) $.
    ipolubdm.h2 $e |- ( ph -> F e. V ) $.
    ipolubdm.h3 $e |- ( ph -> S C_ F ) $.
    ipolubdm.h4 $e |- ( ph -> U = ( lub ` I ) ) $.
    ipolubdm.h5 $e |- ( ph -> T = |^| { x e. F | U. S C_ x } ) $.
    $( The domain of the LUB of the inclusion poset.  (Contributed by Zhi
       Wang, 28-Sep-2024.) $)
    ipolubdm $p |- ( ph -> ( S e. dom U <-> T e. F ) ) $=
    ( vt vz wcel cv wss wa wceq vy.tru cdm cuni wi wral wrex cfv cbs ipobas
    cple syl eqid ipolublem cpo ipopos a1i lubeldm2d mpbirand crab ad2antrr
    eqidd intubeu biimpa adantll eqtr4d simplr eqeltrd simpr biimparc sylan
    cint ex sseq2 sseq1 imbi2d ralbidv anbi12d rspceb2dv bitrd ) ACEUBPZCUC
    ZNQZRZWAOQZRZWBWDRZUDZOFUEZSZNFUFZDFPZAVTCFRWJKAWINFUAOCEGGUJUGZAFHPFGU
    HUGTJFGHIUIUKAWLVALAUAOCFGWLHWBIJKWLULUMGUNPAFGIUOUPUQURAWIWKWADRZWEDWD
    RZUDZOFUEZSZNDFAWBFPZSZWIWKWSWISZDWBFWTDWABQRBFUSVKZWBADXATZWRWIMUTWRWI
    WBXATZAWRWIXCBWAFOWBVBVCVDVEAWRWIVFVGVLAWKVHAXBWKWQMWKWQXBBWAFODVBVIVJW
    BDTZWCWMWHWPWBDWAVMXDWGWOOFXDWFWNWEWBDWDVNVOVPVQVRVS $.
  $}

  ${
    $d F v $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d I v $.
    $d I w $.  $d I y $.  $d I z $.  $d S v $.  $d S w $.  $d S x $.
    $d S y $.  $d S z $.  $d T v $.  $d T w $.  $d T y $.  $d T z $.
    $d U v $.  $d U w $.  $d U y $.  $d U z $.  $d ph v $.  $d ph w $.
    $d ph y $.  $d ph z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    ipolub.h1 $e |- I = ( toInc ` F ) $.
    ipolub.h2 $e |- ( ph -> F e. V ) $.
    ipolub.h3 $e |- ( ph -> S C_ F ) $.
    ipolub.h4 $e |- ( ph -> U = ( lub ` I ) ) $.
    ipolub.h5 $e |- ( ph -> T = |^| { x e. F | U. S C_ x } ) $.
    ipolub.h6 $e |- ( ph -> T e. F ) $.
    $( The LUB of the inclusion poset.  (hypotheses "ipolub.s" and
       "ipolub.t" could be eliminated with ` S e. dom U ` .)  Could be
       significantly shortened if ~ poslubdg is in quantified form.
       ~ mrelatlub could potentially be shortened using this.  See
       ~ mrelatlubALT .  (Contributed by Zhi Wang, 28-Sep-2024.) $)
    ipolub $p |- ( ph -> ( U ` S ) = T ) $=
    ( vw vv wcel cv wbr wral vy.tru vz cple cfv eqid cbs wceq ipobas ipopos
    syl cpo a1i wa breq1 wi cuni wss crab intubeu biimpar syl2anc ipolublem
    cint wb mpdan mpbid simpld adantr simpr rspcdva ralbidv cbvralvw bitrdi
    breq2 imbi12d simprd 3impia poslubdg ) AUAFUBCDEGGUCUDZVSUEZAFHQFGUFUDU
    GJFGHIUHUJLGUKQAFGIUIULKNAUARZCQZUMORZDVSSZWADVSSOCWAWCWADVSUNAWDOCTZWB
    AWEWCPRZVSSZOCTZDWFVSSZUOZPFTZACUPZDUQWLWFUQDWFUQUOPFTUMZWEWKUMZADFQZDW
    LBRUQBFURVCUGZWMNMWOWMWPBWLFPDUSUTVAAWOWMWNVDNAOPCFGVSHDIJKVTVBVEVFZVGV
    HAWBVIVJAUBRZFQZWAWRVSSZUACTZDWRVSSZAWSUMWJXAXBUOPFWRWFWRUGZWHXAWIXBXCW
    HWCWRVSSZOCTXAXCWGXDOCWFWRWCVSVNVKXDWTOCUAWCWAWRVSUNVLVMWFWRDVSVNVOAWKW
    SAWEWKWQVPVHAWSVIVJVQVR $.
  $}

  ${
    $d F y $.  $d F z $.  $d S y $.  $d X y $.  $d X z $.  $d ph y $.
    $d ph z $.  $d y z $.
    ipoglblem.h1 $e |- I = ( toInc ` F ) $.
    ipoglblem.h2 $e |- ( ph -> F e. V ) $.
    ipoglblem.h3 $e |- ( ph -> S C_ F ) $.
    ipoglblem.h4 $e |- .<_ = ( le ` I ) $.
    $( Lemma for ~ ipoglbdm and ~ ipoglb .  (Contributed by Zhi Wang,
       29-Sep-2024.) $)
    ipoglblem $p |- ( ( ph /\ X e. F ) -> ( ( X C_ |^| S /\ A. z e. F ( z C_
      |^|
  S -> z C_ X ) ) <-> ( A. y e. S X .<_ y /\ A. z e. F ( A. y e. S z .<_ y -> z
  .<_ X ) ) ) ) $=
    ( wcel wa wss wbr wral wb ad2antrr cint cv wi ssint simplr simpr sseldd
    ipole syl3anc ralbidva bitr4id adantlr bicomd imbi12d anbi12d ) AIENZOZ
    IDUAZPZIBUBZGQZBDRZCUBZURPZVCIPZUCZCERVCUTGQZBDRZVCIGQZUCZCERUQUSIUTPZB
    DRVBBIDUDUQVAVKBDUQUTDNZOZEHNZUPUTENZVAVKSAVNUPVLKTZAUPVLUEVMDEUTADEPUP
    VLLTUQVLUFUGZEFGHIUTJMUHUIUJUKUQVFVJCEUQVCENZOZVDVHVEVIVSVDVCUTPZBDRVHB
    VCDUDVSVGVTBDVSVLOVNVRVOVGVTSUQVLVNVRVPULUQVRVLUEUQVLVOVRVQULEFGHVCUTJM
    UHUIUJUKVSVIVEVSVNVRUPVIVESAVNUPVRKTUQVRUFAUPVRUEEFGHVCIJMUHUIUMUNUJUO
    $.
  $}

  ${
    $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d G w $.  $d G y $.
    $d G z $.  $d I w $.  $d I y $.  $d I z $.  $d S w $.  $d S x $.
    $d S y $.  $d S z $.  $d T w $.  $d T y $.  $d T z $.  $d ph w $.
    $d ph y $.  $d ph z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.
    $d x z $.  $d y z $.
    ipoglbdm.h1 $e |- I = ( toInc ` F ) $.
    ipoglbdm.h2 $e |- ( ph -> F e. V ) $.
    ipoglbdm.h3 $e |- ( ph -> S C_ F ) $.
    ipoglbdm.h4 $e |- ( ph -> G = ( glb ` I ) ) $.
    ipoglbdm.h5 $e |- ( ph -> T = U. { x e. F | x C_ |^| S } ) $.
    $( The domain of the GLB of the inclusion poset.  (Contributed by Zhi
       Wang, 29-Sep-2024.) $)
    ipoglbdm $p |- ( ph -> ( S e. dom G <-> T e. F ) ) $=
    ( vw vz wcel cv wss wa wceq vy.tru cdm cint wi wral wrex cfv cbs ipobas
    cple syl eqid ipoglblem cpo ipopos a1i glbeldm2d mpbirand crab ad2antrr
    eqidd unilbeu biimpa adantll eqtr4d simplr eqeltrd simpr biimparc sylan
    cuni ex sseq1 sseq2 imbi2d ralbidv anbi12d rspceb2dv bitrd ) ACFUBPZNQZ
    CUCZRZOQZWBRZWDWARZUDZOEUEZSZNEUFZDEPZAVTCERWJKAWINEUAOCFGGUJUGZAEHPEGU
    HUGTJEGHIUIUKAWLVALAUAOCEGWLHWAIJKWLULUMGUNPAEGIUOUPUQURAWIWKDWBRZWEWDD
    RZUDZOEUEZSZNDEAWAEPZSZWIWKWSWISZDWAEWTDBQWBRBEUSVKZWAADXATZWRWIMUTWRWI
    WAXATZAWRWIXCBWBEOWAVBVCVDVEAWRWIVFVGVLAWKVHAXBWKWQMWKWQXBBWBEODVBVIVJW
    ADTZWCWMWHWPWADWBVMXDWGWOOEXDWFWNWEWADWDVNVOVPVQVRVS $.
  $}

  ${
    $d F v $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d G v $.
    $d G w $.  $d G y $.  $d G z $.  $d I v $.  $d I w $.  $d I y $.
    $d I z $.  $d S v $.  $d S w $.  $d S x $.  $d S y $.  $d S z $.
    $d T v $.  $d T w $.  $d T y $.  $d T z $.  $d ph v $.  $d ph w $.
    $d ph y $.  $d ph z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    ipoglb.h1 $e |- I = ( toInc ` F ) $.
    ipoglb.h2 $e |- ( ph -> F e. V ) $.
    ipoglb.h3 $e |- ( ph -> S C_ F ) $.
    ipoglb.h4 $e |- ( ph -> G = ( glb ` I ) ) $.
    ipoglb.h5 $e |- ( ph -> T = U. { x e. F | x C_ |^| S } ) $.
    ipoglb.h6 $e |- ( ph -> T e. F ) $.
    $( The GLB of the inclusion poset.  (hypotheses "ipolub.s" and
       "ipoglb.t" could be eliminated with ` S e. dom G ` .)  Could be
       significantly shortened if ~ posglbdg is in quantified form.
       ~ mrelatglb could potentially be shortened using this.  See
       ~ mrelatglbALT .  (Contributed by Zhi Wang, 29-Sep-2024.) $)
    ipoglb $p |- ( ph -> ( G ` S ) = T ) $=
    ( vy.tru vz wcel cv wbr wral vv vw cple cfv eqid cbs wceq ipobas ipopos
    syl cpo a1i wa breq2 wi cint wss crab unilbeu biimpar syl2anc ipoglblem
    cuni wb mpdan mpbid simpld adantr simpr rspcdva ralbidv cbvralvw bitrdi
    breq1 imbi12d simprd 3impia posglbdg ) AUAEUBCDFGGUCUDZVSUEZAEHQEGUFUDU
    GJEGHIUHUJLGUKQAEGIUIULKNAUARZCQZUMDORZVSSZDWAVSSOCWAWCWADVSUNAWDOCTZWB
    AWEPRZWCVSSZOCTZWFDVSSZUOZPETZADCUPZUQWFWLUQWFDUQUOPETUMZWEWKUMZADEQZDB
    RWLUQBEURVCUGZWMNMWOWMWPBWLEPDUSUTVAAWOWMWNVDNAOPCEGVSHDIJKVTVBVEVFZVGV
    HAWBVIVJAUBRZEQZWRWAVSSZUACTZWRDVSSZAWSUMWJXAXBUOPEWRWFWRUGZWHXAWIXBXCW
    HWRWCVSSZOCTXAXCWGXDOCWFWRWCVSVNVKXDWTOCUAWCWAWRVSUNVLVMWFWRDVSVNVOAWKW
    SAWEWKWQVPVHAWSVIVJVQVR $.
  $}

  ${
    $d F x $.  $d I x $.  $d U x $.  $d V x $.
    ipolub0.h1 $e |- I = ( toInc ` F ) $.
    ipolub0.h2 $e |- ( ph -> U = ( lub ` I ) ) $.
    ipolub0.h3 $e |- ( ph -> |^| F e. F ) $.
    ipolub0.h4 $e |- ( ph -> F e. V ) $.
    $( The LUB of the empty set is the intersection of the base.
       (Contributed by Zhi Wang, 30-Sep-2024.) $)
    ipolub0 $p |- ( ph -> ( U ` (/) ) = |^| F ) $=
    ( vx.wal c0 cint wss 0ss a1i cuni cv crab wceq wcel uni0 eqsstri rabeqc
    eqcomi inteqi ipolub ) AJKCLZBCDEFIKCMACNOGUGKPZJQZMZJCRZLSACUKUKCUJJCU
    JUICTUHKUIUAUINUBOUCUDUEOHUF $.
  $}

  ${
    $d F x $.  $d F y $.  $d F z $.  $d I x $.  $d I y $.  $d I z $.
    $d U x $.  $d U y $.  $d U z $.  $d x y $.  $d x z $.  $d y z $.
    ipolub00.h1 $e |- I = ( toInc ` F ) $.
    ipolub00.h2 $e |- ( ph -> U = ( lub ` I ) ) $.
    ipolub00.h3 $e |- ( ph -> (/) e. F ) $.
    $( The LUB of the empty set is the empty set if it is contained.
       (Contributed by Zhi Wang, 30-Sep-2024.) $)
    ipolub00 $p |- ( ph -> ( U ` (/) ) = (/) ) $=
    ( vy.tru vx.wal vz wcel c0 cfv wceq wa club adantr eqtrd cv wbr cvv syl
    cint int0el eqeltrd simpr ipolub0 fvprc adantl eqtrid fveq2d fveq1d cdm
    wn cipo wss cple wral wi wrex rex0 intnan base0 eqid biid 0pos lubeldm2
    cpo a1i mtbiri ndmfv pm2.61dan ) ACUAKZLBMZLNAVMOZVNCUCZLVOBCDUAEABDPMZ
    NZVMFQAVPCKVMAVPLCALCKVPLNZGCUDUBZGUEQAVMUFUGAVSVMVTQRAVMUNZOZVNLLPMZMZ
    LWBLBWCWBBVQWCAVRWAFQWBDLPWBDCUOMZLEWAWELNACUOUHUIUJUKRULWBLWCUMKZUNWDL
    NWBWFLLUPZHSZISZLUQMZTHLURWHJSZWJTHLURWIWKWJTUSJLUROZILUTZOWMWGWLIVAVBW
    BWLILHJLWCLWJVCWJVDWCVDWLVELVHKWBVFVIVGVJLWCVKUBRVL $.
  $}

  ${
    $d F x $.  $d G x $.  $d I x $.
    ipoglb0.h1 $e |- I = ( toInc ` F ) $.
    ipoglb0.h2 $e |- ( ph -> G = ( glb ` I ) ) $.
    ipoglb0.h3 $e |- ( ph -> U. F e. F ) $.
    $( The GLB of the empty set is the union of the base.  (Contributed by
       Zhi Wang, 30-Sep-2024.) $)
    ipoglb0 $p |- ( ph -> ( G ` (/) ) = U. F ) $=
    ( vx.wal c0 cuni cvv wcel uniexr syl wss 0ss a1i cv cint crab wceq int0
    ssv sseqtrri rabeqc unieqi eqcomi ipoglb ) AHIBJZBCDKEAUIBLBKLGBBMNIBOA
    BPQFUIHRZISZOZHBTZJZUAAUNUIUMBULHBULUJBLUJKUKUJUCUBUDQUEUFUGQGUH $.
  $}

  ${
    $d C x $.  $d F x $.  $d I x $.  $d U x $.  $d X x $.
    mrelatlubALT.h1 $e |- I = ( toInc ` C ) $.
    mrelatlubALT.h2 $e |- F = ( mrCls ` C ) $.
    mrelatlubALT.h3 $e |- L = ( lub ` I ) $.
    $( Least upper bounds in a Moore space are realized by the closure of
       the union.  (Contributed by Stefan O'Rear, 31-Jan-2015.)  (Proof
       shortened by Zhi Wang, 29-Sep-2024.)
       (Proof modification is discouraged.)  (New usage is discouraged.) $)
    mrelatlubALT $p |- ( ( C e. ( Moore ` X ) /\ U C_ C ) -> ( L ` U ) = ( F `
      U.
  U ) ) $=
    ( vx.wal cmre cfv wcel wss wa cuni simpl simpr wceq syldan club cv crab
    a1i cint mreuniss mrcval mrccl ipolub ) AFKLZMZBANZOZJBBPZCLZEADUJGUKUL
    QUKULREDUALSUMIUDUKULUNFNZUOUNJUBNJAUCUESABFUFZJAUNCFHUGTUKULUPUOAMUQAU
    NCFHUHTUI $.
  $}

  ${
    $d C x $.  $d G x $.  $d I x $.  $d U x $.  $d X x $.
    mrelatglbALT.h1 $e |- I = ( toInc ` C ) $.
    mrelatglbALT.h2 $e |- G = ( glb ` I ) $.
    $( Greatest lower bounds in a Moore space are realized by
       intersections.  (Contributed by Stefan O'Rear, 31-Jan-2015.)  (Proof
       shortened by Zhi Wang, 29-Sep-2024.)
       (Proof modification is discouraged.)  (New usage is discouraged.) $)
    mrelatglbALT $p |- ( ( C e. ( Moore ` X ) /\ U C_ C /\ U =/= (/) ) -> ( G `
      U
  ) = |^| U ) $=
    ( vx.wal cmre cfv wcel wss c0 wne w3a cint simp1 simp2 cglb wceq a1i cv
    crab cuni mreintcl unimax eqcomd syl ipoglb ) AEIJZKZBALZBMNZOZHBBPZACD
    UJFUKULUMQUKULUMRCDSJTUNGUAUNUOAKZUOHUBUOLHAUCUDZTABEUEZUPUQUOHUOAUFUGU
    HURUI $.
  $}

  ${
    $d C x $.  $d C y $.  $d I x $.  $d I y $.  $d X x $.  $d X y $.
    $d x y $.
    mreclat.h1 $e |- I = ( toInc ` C ) $.
    $( A Moore space is a complete lattice under inclusion.  (Contributed
       by Zhi Wang, 30-Sep-2024.) $)
    mreclat $p |- ( C e. ( Moore ` X ) -> I e. CLat ) $=
    ( vx.wal vy.tru cfv wcel eqidd cv wss wa cdm cuni syldan crab cint wceq
    c0 eqeltrd cmre club cglb ipobas cpo a1i cmrc mreuniss eqid mrccl simpl
    ipopos simpr mrcval ipolubdm mpbird cvv ssv int0 sseqtrri simplr inteqd
    sseqtrrid rabeqcda unieqd mreuni mre1cl ad2antrr wne w3a mreintcl 3expa
    unimax syl pm2.61dane ipoglbdm isclatd ) ACUAGZHZAEBUBGZBUCGZBABVRDUDVS
    VTIVSWAIBUEHVSABDULUFVSEJZAKZLZWBVTMHWBNZAUGGZGZAHZVSWCWECKZWHAWBCUHZAW
    EWFCWFUIZUJOWDFWBWGVTABVRDVSWCUKZVSWCUMZWDVTIVSWCWIWGWEFJZKFAPQRWJFAWEW
    FCWKUNOUOUPWDWBWAMHWNWBQZKZFAPZNZAHZWDWSWBSWDWBSRZLZWRANZAXAWQAXAWPFAXA
    WNAHZLZSQZWNWOWNUQXEWNURUSUTXDWBSWDWTXCVAVBVCVDVEVSXBAHWCWTVSXBCAACVFAC
    VGTVHTVSWCWBSVIZWSVSWCXFVJZWRWOAXGWOAHWRWORAWBCVKZFWOAVMVNXHTVLVOWDFWBW
    RAWABVRDWLWMWDWAIWDWRIVPUPVQ $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Ortholattices and orthomodular lattices
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend class notation with orthoposets. $)
    cops $a class OP $.
  $}

  ${
    $( Extend class notation with the commutes relation. $)
    ccmtN $a class cm $.
  $}

  ${
    $( Extend class notation with orthlattices. $)
    col $a class OL $.
  $}

  ${
    $( Extend class notation with orthomodular lattices. $)
    coml $a class OML $.
  $}

  ${
    $d a b $.  $d a o $.  $d a p $.  $d b o $.  $d b p $.  $d o p $.
    $( Define the class of orthoposets, which are bounded posets with an
       orthocomplementation operation.  Note that ` ( Base ` p ) e. dom
       ( lub ` p ) ` means there is an upper bound ` 1. ` , and similarly
       for the ` 0. ` element.  (Contributed by NM, 20-Oct-2011.)  (Revised
       by NM, 13-Sep-2018.) $)
    df-oposet $a |- OP = { p e. Poset | ( ( ( Base ` p ) e. dom ( lub ` p ) /\
      (
  Base ` p ) e. dom ( glb ` p ) ) /\ E. o ( o = ( oc ` p ) /\ A. a e. ( Base `
  p ) A. b e. ( Base ` p ) ( ( ( o ` a ) e. ( Base ` p ) /\ ( o ` ( o ` a ) ) =
  a /\ ( a ( le ` p ) b -> ( o ` b ) ( le ` p ) ( o ` a ) ) ) /\ ( a ( join ` p
  ) ( o ` a ) ) = ( 1. ` p ) /\ ( a ( meet ` p ) ( o ` a ) ) = ( 0. ` p ) ) ) )
  } $.
  $}

  ${
    $d p x $.  $d p y $.  $d x y $.
    $( Define the commutes relation for orthoposets.  Definition of
       commutes in [Kalmbach] p. 20.  (Contributed by NM, 6-Nov-2011.) $)
    df-cmtN $a |- cm = ( p e. _V |-> { <. x , y >. | ( x e. ( Base ` p ) /\ y
      e.
  ( Base ` p ) /\ x = ( ( x ( meet ` p ) y ) ( join ` p ) ( x ( meet ` p ) ( (
  oc ` p ) ` y ) ) ) ) } ) $.
  $}

  ${
    $( Define the class of ortholattices.  Definition from [Kalmbach]
       p. 16.  (Contributed by NM, 18-Sep-2011.) $)
    df-ol $a |- OL = ( Lat i^i OP ) $.
  $}

  ${
    $d a b $.  $d a l $.  $d b l $.
    $( Define the class of orthomodular lattices.  Definition from
       [Kalmbach] p. 16.  (Contributed by NM, 18-Sep-2011.) $)
    df-oml $a |- OML = { l e. OL | A. a e. ( Base ` l ) A. b e. ( Base ` l ) (
      a
  ( le ` l ) b -> b = ( a ( join ` l ) ( b ( meet ` l ) ( ( oc ` l ) ` a ) ) )
  ) } $.
  $}

  ${
    $d ./\ n $.  $d ./\ p $.  $d .0. n $.  $d .0. p $.  $d .1. n $.
    $d .1. p $.  $d .<_ n $.  $d .<_ p $.  $d .\/ n $.  $d .\/ p $.
    $d ._|_ n $.  $d ._|_ p $.  $d ._|_ x $.  $d ._|_ y $.  $d B n $.
    $d B p $.  $d B x $.  $d B y $.  $d G p $.  $d K n $.  $d K p $.
    $d K x $.  $d K y $.  $d U p $.  $d n p $.  $d n x $.  $d n y $.
    $d p x $.  $d p y $.  $d x y $.
    isopos.h1 $e |- B = ( Base ` K ) $.
    isopos.h2 $e |- U = ( lub ` K ) $.
    isopos.h3 $e |- G = ( glb ` K ) $.
    isopos.h4 $e |- .<_ = ( le ` K ) $.
    isopos.h5 $e |- ._|_ = ( oc ` K ) $.
    isopos.h6 $e |- .\/ = ( join ` K ) $.
    isopos.h7 $e |- ./\ = ( meet ` K ) $.
    isopos.h8 $e |- .0. = ( 0. ` K ) $.
    isopos.h9 $e |- .1. = ( 1. ` K ) $.
    $( The predicate "is an orthoposet."  (Contributed by NM, 20-Oct-2011.)
       (Revised by NM, 14-Sep-2018.) $)
    isopos $p |- ( K e. OP <-> ( ( K e. Poset /\ B e. dom U /\ B e. dom G ) /\
      A.
  x e. B A. y e. B ( ( ( ._|_ ` x ) e. B /\ ( ._|_ ` ( ._|_ ` x ) ) = x /\ ( x
  .<_ y -> ( ._|_ ` y ) .<_ ( ._|_ ` x ) ) ) /\ ( x .\/ ( ._|_ ` x ) ) = .1. /\
  ( x ./\ ( ._|_ ` x ) ) = .0. ) ) ) $=
    ( vn vp cops wcel cpo cdm wa cv wceq cfv wbr w3a wral wex cbs club cglb
    wi coc cple cjn cp1 cmee cp0 fveq2 eqtr4di dmeqd eleq12d anbi12d eqeq2d
    co eleq2d imbi12d 3anbi13d eqeq12d 3anbi123d raleqbidv exbidv df-oposet
    breqd oveqd elrab2 anass 3anass bicomi eleq1d id fveq12d eqeq1d breq12d
    fvexi fveq1 imbi2d oveq2d 2ralbidv ceqsexv anbi12i 3bitr2i ) HUDUEHUFUE
    ZBDUGZUEZBFUGZUEZUHZUBUIZKUJZAUIZXFUKZBUEZXIXFUKZXHUJZXHCUIZIULZXMXFUKZ
    XIIULZUSZUMZXHXIGVLZEUJZXHXIJVLZLUJZUMZCBUNZABUNZUHZUBUOZUHZUHWTXEUHZYG
    UHWTXBXDUMZXHKUKZBUEZYKKUKZXHUJZXNXMKUKZYKIULZUSZUMZXHYKGVLZEUJZXHYKJVL
    ZLUJZUMZCBUNABUNZUHUCUIZUPUKZUUEUQUKZUGZUEZUUFUUEURUKZUGZUEZUHZXFUUEUTU
    KZUJZXIUUFUEZXLXHXMUUEVAUKZULZXOXIUUQULZUSZUMZXHXIUUEVBUKZVLZUUEVCUKZUJ
    ZXHXIUUEVDUKZVLZUUEVEUKZUJZUMZCUUFUNZAUUFUNZUHZUBUOZUHYHUCHUFUDUUEHUJZU
    UMXEUVNYGUVOUUIXBUULXDUVOUUFBUUHXAUVOUUFHUPUKBUUEHUPVFMVGZUVOUUGDUVOUUG
    HUQUKDUUEHUQVFNVGVHVIUVOUUFBUUKXCUVPUVOUUJFUVOUUJHURUKFUUEHURVFOVGVHVIV
    JUVOUVMYFUBUVOUUOXGUVLYEUVOUUNKXFUVOUUNHUTUKKUUEHUTVFQVGVKUVOUVKYDAUUFB
    UVPUVOUVJYCCUUFBUVPUVOUVAXRUVEXTUVIYBUVOUUPXJUUTXQXLUVOUUFBXIUVPVMUVOUU
    RXNUUSXPUVOUUQIXHXMUVOUUQHVAUKIUUEHVAVFPVGZWAUVOUUQIXOXIUVQWAVNVOUVOUVC
    XSUVDEUVOUVBGXHXIUVOUVBHVBUKGUUEHVBVFRVGWBUVOUVDHVCUKEUUEHVCVFUAVGVPUVO
    UVGYAUVHLUVOUVFJXHXIUVOUVFHVDUKJUUEHVDVFSVGWBUVOUVHHVEUKLUUEHVEVFTVGVPV
    QVRVRVJVSVJUBUCACVTWCWTXEYGWDYIYJYGUUDYJYIWTXBXDWEWFYEUUDUBKKHUTQWLXGYC
    UUCABBCXGXRYRXTYTYBUUBXGXJYLXLYNXQYQXGXIYKBXHXFKWMZWGXGXKYMXHXGXIYKXFKX
    GWHUVRWIWJXGXPYPXNXGXOYOXIYKIXMXFKWMUVRWKWNVQXGXSYSEXGXIYKXHGUVRWOWJXGY
    AUUALXGXIYKXHJUVRWOWJVQWPWQWRWS $.
  $}

  ${
    $d K x $.  $d K y $.  $d x y $.
    $( Every orthoposet is a poset.  (Contributed by NM, 12-Oct-2011.) $)
    opposet $p |- ( K e. OP -> K e. Poset ) $=
    ( vx.wal vy.tru cops wcel cpo cbs cfv club cdm cglb w3a cv coc wceq wbr
    cple co wral eqid wi cjn cp1 cmee cp0 wa isopos simpl1 sylbi ) ADEAFEZA
    GHZAIHZJEZUKAKHZJEZLBMZANHZHZUKEURUQHUPOUPCMZAQHZPUSUQHURUTPUALUPURAUBH
    ZRAUCHZOUPURAUDHZRAUEHZOLCUKSBUKSZUFUJBUKCULVBUNVAAUTVCUQVDUKTULTUNTUTT
    UQTVATVCTVDTVBTUGUJUMUOVEUHUI $.
  $}

  ${
    $d ./\ x $.  $d ./\ y $.  $d .0. x $.  $d .0. y $.  $d .1. x $.
    $d .1. y $.  $d .<_ x $.  $d .<_ y $.  $d .\/ x $.  $d .\/ y $.
    $d ._|_ x $.  $d ._|_ y $.  $d B x $.  $d B y $.  $d K x $.  $d K y $.
    $d X x $.  $d X y $.  $d Y y $.  $d x y $.
    oposlem.h1 $e |- B = ( Base ` K ) $.
    oposlem.h2 $e |- .<_ = ( le ` K ) $.
    oposlem.h3 $e |- ._|_ = ( oc ` K ) $.
    oposlem.h4 $e |- .\/ = ( join ` K ) $.
    oposlem.h5 $e |- ./\ = ( meet ` K ) $.
    oposlem.h6 $e |- .0. = ( 0. ` K ) $.
    oposlem.h7 $e |- .1. = ( 1. ` K ) $.
    $( Lemma for orthoposet properties.  (Contributed by NM,
       20-Oct-2011.) $)
    oposlem $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( ( ( ._|_ ` X ) e. B /\
      (
  ._|_ ` ( ._|_ ` X ) ) = X /\ ( X .<_ Y -> ( ._|_ ` Y ) .<_ ( ._|_ ` X ) ) )
  /\ ( X .\/ ( ._|_ ` X ) ) = .1. /\ ( X ./\ ( ._|_ ` X ) ) = .0. ) ) $=
    ( wcel cfv wceq vx.wal vy.tru cops wbr wi w3a co wral cpo club cdm cglb
    cv wa eqid isopos simprbi fveq2 eleq1d 2fveq3 id eqeq12d breq2d imbi12d
    breq1 3anbi123d oveq12d eqeq1d breq2 breq1d 3anbi3d 3anbi1d mpan9 3impb
    rspc2v ) DUCRZHARZIARZHGSZARZVSGSZHTZHIEUDZIGSZVSEUDZUEZUFZHVSCUGZBTZHV
    SFUGZJTZUFZVPUAUMZGSZARZWNGSZWMTZWMUBUMZEUDZWRGSZWNEUDZUEZUFZWMWNCUGZBT
    ZWMWNFUGZJTZUFZUBAUHUAAUHZVQVRUNWLVPDUIRADUJSZUKRADULSZUKRUFXIUAAUBXJBX
    KCDEFGJKXJUOXKUOLMNOPQUPUQXHWLVTWBHWREUDZWTVSEUDZUEZUFZWIWKUFUAHIUBAAWM
    HTZXCXOXEWIXGWKXPWOVTWQWBXBXNXPWNVSAWMHGURZUSXPWPWAWMHWMHGGUTXPVAZVBXPW
    SXLXAXMWMHWREVEXPWNVSWTEXQVCVDVFXPXDWHBXPWMHWNVSCXRXQVGVHXPXFWJJXPWMHWN
    VSFXRXQVGVHVFWRITZXOWGWIWKXSXNWFVTWBXSXLWCXMWEWRIHEVIXSWTWDVSEWRIGURVJV
    DVKVLVOVMVN $.
  $}

  ${
    $d B x $.  $d B y $.  $d K x $.  $d K y $.  $d x y $.
    op01dm.h1 $e |- B = ( Base ` K ) $.
    op01dm.h2 $e |- U = ( lub ` K ) $.
    op01dm.h3 $e |- G = ( glb ` K ) $.
    $( Conditions necessary for zero and unity elements to exist.
       (Contributed by NM, 14-Sep-2018.) $)
    op01dm $p |- ( K e. OP -> ( B e. dom U /\ B e. dom G ) ) $=
    ( vx.wal vy.tru wcel cdm w3a cv cfv wceq wbr co wral wa eqid cpo coc wi
    cops cple cjn cp1 cmee cp0 isopos simpl 3adantl1 sylbi ) DUDJDUAJZABKJZ
    ACKJZLHMZDUBNZNZAJUSURNUQOUQIMZDUENZPUTURNUSVAPUCLUQUSDUFNZQDUGNZOUQUSD
    UHNZQDUINZOLIARHARZSUOUPSZHAIBVCCVBDVAVDURVEEFGVATURTVBTVDTVETVCTUJUOUP
    VFVGUNVGVFUKULUM $.
  $}

  ${
    op0cl.h1 $e |- B = ( Base ` K ) $.
    op0cl.h2 $e |- .0. = ( 0. ` K ) $.
    $( An orthoposet has a zero element.  ( upstream label h0elch analog.)
       (Contributed by NM, 12-Oct-2011.) $)
    op0cl $p |- ( K e. OP -> .0. e. B ) $=
    ( cops wcel cglb cfv eqid p0val id club cdm op01dm simprd glbcl eqeltrd
    ) BFGZCABHIZIAATBFCDTJZEKSAATBFDUASLSABMIZNGATNGAUBTBDUBJUAOPQR $.
  $}

  ${
    op1cl.h1 $e |- B = ( Base ` K ) $.
    op1cl.h2 $e |- .1. = ( 1. ` K ) $.
    $( An orthoposet has a unity element.  ( upstream label helch analog.)
       (Contributed by NM, 22-Oct-2011.) $)
    op1cl $p |- ( K e. OP -> .1. e. B ) $=
    ( cops wcel club cfv eqid p1val id cdm cglb op01dm simpld lubcl eqeltrd
    ) CFGZBACHIZIAATBCFDTJZEKSAATCFDUASLSATMGACNIZMGATUBCDUAUBJOPQR $.
  $}

  ${
    op0le.h1 $e |- B = ( Base ` K ) $.
    op0le.h2 $e |- .<_ = ( le ` K ) $.
    op0le.h3 $e |- .0. = ( 0. ` K ) $.
    $( Orthoposet zero is less than or equal to any element.  ( upstream
       label ch0le analog.)  (Contributed by NM, 12-Oct-2011.) $)
    op0le $p |- ( ( K e. OP /\ X e. B ) -> .0. .<_ X ) $=
    ( cops wcel wa cglb cfv eqid simpl simpr cdm club op01dm simprd adantr
    p0le ) BIJZDAJZKABLMZBCIDEFUENZGHUCUDOUCUDPUCAUEQJZUDUCABRMZQJUGAUHUEBF
    UHNUFSTUAUB $.
  $}

  ${
    ople0.h1 $e |- B = ( Base ` K ) $.
    ople0.h2 $e |- .<_ = ( le ` K ) $.
    ople0.h3 $e |- .0. = ( 0. ` K ) $.
    $( An element less than or equal to zero equals zero.  ( upstream label
       chle0 analog.)  (Contributed by NM, 21-Oct-2011.) $)
    ople0 $p |- ( ( K e. OP /\ X e. B ) -> ( X .<_ .0. <-> X = .0. ) ) $=
    ( cops wcel wa wbr wceq op0le biantrud cpo wb opposet adantr simpr
    op0cl posasymb syl3anc bitrd ) BIJZDAJZKZDECLZUHEDCLZKZDEMZUGUIUHABCDEF
    GHNOUGBPJZUFEAJZUJUKQUEULUFBRSUEUFTUEUMUFABEFHUASABCDEFGUBUCUD $.
  $}

  ${
    opnlen0.h1 $e |- B = ( Base ` K ) $.
    opnlen0.h2 $e |- .<_ = ( le ` K ) $.
    opnlen0.h3 $e |- .0. = ( 0. ` K ) $.
    $( An element not less than another is nonzero.  TODO:  Look for uses
       of ~ necon3bd and ~ op0le to see if this is useful elsewhere.
       (Contributed by NM, 5-May-2013.) $)
    opnlen0 $p |- ( ( ( K e. OP /\ X e. B /\ Y e. B ) /\ -. X .<_ Y ) -> X =/=
  .0. ) $=
    ( cops wcel w3a wbr wn wne wceq op0le 3adant2 breq1 syl5ibrcom necon3bd
    imp ) BJKZDAKZEAKZLZDECMZNDFOUFUGDFUFUGDFPFECMZUCUEUHUDABCEFGHIQRDFECST
    UAUB $.
  $}

  ${
    $d .0. x $.  $d .0. z $.  $d K x $.  $d K y $.  $d K z $.  $d x y $.
    $d x z $.  $d y z $.
    lub0N.h1 $e |- .1. = ( lub ` K ) $.
    lub0N.h2 $e |- .0. = ( 0. ` K ) $.
    $( The least upper bound of the empty set is the zero element.
       (Contributed by NM, 15-Sep-2013.)  (New usage is discouraged.) $)
    lub0N $p |- ( K e. OP -> ( .1. ` (/) ) = .0. ) $=
    ( vy.tru vx.wal vz cops wcel c0 cfv cv cple wbr wral wi wa eqid ral0 id
    cbs crio biid wss 0ss a1i lubval op0cl wceq a1bi ralbii biantrur adantr
    bitri breq2 rspcv syl ople0 sylibd op0le adantlr ex breq1 biimprcd syl6
    com23 ralrimdv impbid bitr3id riota5 eqtrd ) BIJZKALFMZGMZBNLZOZFKPZVNH
    MZVPOZFKPZVOVSVPOZQZHBUBLZPZRZGWDUCCVMWFGWDFHKABVPIWDSZVPSZDWFUDVMUAKWD
    UEVMWDUFUGUHVMWFGWDCWDBCWGEUIZWFWBHWDPZVMVOWDJZRZVOCUJZWJWEWFWBWCHWDWAW
    BVTFTUKULVRWEVQFTUMUOWLWJWMWLWJVOCVPOZWMWLCWDJZWJWNQVMWOWKWIUNWBWNHCWDV
    SCVOVPUPUQURWDBVPVOCWGWHEUSUTWLWMWBHWDWLVSWDJZWMWBWLWPCVSVPOZWMWBQWLWPW
    QVMWPWQWKWDBVPVSCWGWHEVAVBVCWMWBWQVOCVSVPVDVEVFVGVHVIVJVKVL $.
  $}

  ${
    opltn0.h1 $e |- B = ( Base ` K ) $.
    opltn0.h2 $e |- .< = ( lt ` K ) $.
    opltn0.h3 $e |- .0. = ( 0. ` K ) $.
    $( A lattice element greater than zero is nonzero.  TODO: is this
       needed?  (Contributed by NM, 1-Jun-2012.) $)
    opltn0 $p |- ( ( K e. OP /\ X e. B ) -> ( .0. .< X <-> X =/= .0. ) ) $=
    ( cops wcel wa wbr cple cfv wne wb simpl op0cl adantr simpr eqid pltval
    syl3anc necom op0le biantrurd bitr2id bitrd ) CIJZDAJZKZEDBLZEDCMNZLZED
    OZKZDEOZUKUIEAJZUJULUPPUIUJQUIURUJACEFHRSUIUJTIAABCUMEDUMUAZGUBUCUQUOUK
    UPDEUDUKUNUOACUMDEFUSHUEUFUGUH $.
  $}

  ${
    ople1.h1 $e |- B = ( Base ` K ) $.
    ople1.h2 $e |- .<_ = ( le ` K ) $.
    ople1.h3 $e |- .1. = ( 1. ` K ) $.
    $( Any element is less than the orthoposet unity.  ( upstream label
       chss analog.)  (Contributed by NM, 23-Oct-2011.) $)
    ople1 $p |- ( ( K e. OP /\ X e. B ) -> X .<_ .1. ) $=
    ( cops wcel wa club cfv eqid simpl simpr cdm cglb op01dm simpld adantr
    ple1 ) CIJZEAJZKACLMZBCDIEFUENZGHUCUDOUCUDPUCAUEQJZUDUCUGACRMZQJAUEUHCF
    UFUHNSTUAUB $.
  $}

  ${
    op1le.h1 $e |- B = ( Base ` K ) $.
    op1le.h2 $e |- .<_ = ( le ` K ) $.
    op1le.h3 $e |- .1. = ( 1. ` K ) $.
    $( If the orthoposet unity is less than or equal to an element, the
       element equals the unit.  ( upstream label chle0 analog.)
       (Contributed by NM, 5-Dec-2011.) $)
    op1le $p |- ( ( K e. OP /\ X e. B ) -> ( .1. .<_ X <-> X = .1. ) ) $=
    ( cops wcel wa wbr wceq ople1 biantrurd cpo wb opposet adantr simpr
    op1cl posasymb syl3anc bitrd ) CIJZEAJZKZBEDLZEBDLZUHKZEBMZUGUIUHABCDEF
    GHNOUGCPJZUFBAJZUJUKQUEULUFCRSUEUFTUEUMUFABCFHUASACDEBFGUBUCUD $.
  $}

  ${
    $d .1. x $.  $d .1. z $.  $d K x $.  $d K y $.  $d K z $.  $d x y $.
    $d x z $.  $d y z $.
    glb0N.h1 $e |- G = ( glb ` K ) $.
    glb0N.h2 $e |- .1. = ( 1. ` K ) $.
    $( The greatest lower bound of the empty set is the unity element.
       (Contributed by NM, 5-Dec-2011.)  (New usage is discouraged.) $)
    glb0N $p |- ( K e. OP -> ( G ` (/) ) = .1. ) $=
    ( vx.wal vy.tru vz cops wcel c0 cfv cv cple wbr wral wi wa eqid ral0 id
    cbs crio biid wss 0ss a1i glbval op1cl wceq a1bi ralbii biantrur adantr
    bitri breq1 rspcv syl op1le sylibd ople1 adantlr ex breq2 biimprcd syl6
    com23 ralrimdv impbid bitr3id riota5 eqtrd ) CIJZKBLFMZGMZCNLZOZGKPZHMZ
    VOVPOZGKPZVSVNVPOZQZHCUBLZPZRZFWDUCAVMWFFWDGHKBCVPIWDSZVPSZDWFUDVMUAKWD
    UEVMWDUFUGUHVMWFFWDAWDACWGEUIZWFWBHWDPZVMVNWDJZRZVNAUJZWJWEWFWBWCHWDWAW
    BVTGTUKULVRWEVQGTUMUOWLWJWMWLWJAVNVPOZWMWLAWDJZWJWNQVMWOWKWIUNWBWNHAWDV
    SAVNVPUPUQURWDACVPVNWGWHEUSUTWLWMWBHWDWLVSWDJZWMWBWLWPVSAVPOZWMWBQWLWPW
    QVMWPWQWKWDACVPVSWGWHEVAVBVCWMWBWQVNAVSVPVDVEVFVGVHVIVJVKVL $.
  $}

  ${
    opoccl.h1 $e |- B = ( Base ` K ) $.
    opoccl.h2 $e |- ._|_ = ( oc ` K ) $.
    $( Closure of orthocomplement operation.  ( upstream label choccl
       analog.)  (Contributed by NM, 20-Oct-2011.) $)
    opoccl $p |- ( ( K e. OP /\ X e. B ) -> ( ._|_ ` X ) e. B ) $=
    ( cops wcel wa cfv wceq cple wbr wi w3a cjn co cp1 eqid simp1d cmee cp0
    oposlem 3anidm23 ) BGHZDAHZIZDCJZAHZUHCJDKZDDBLJZMUHUHUKMNZUGUIUJULOZDU
    HBPJZQBRJZKZDUHBUAJZQBUBJZKZUEUFUMUPUSOAUOUNBUKUQCDDUREUKSFUNSUQSURSUOS
    UCUDTT $.
  $}

  ${
    opococ.h1 $e |- B = ( Base ` K ) $.
    opococ.h2 $e |- ._|_ = ( oc ` K ) $.
    $( Double negative law for orthoposets.  ( upstream label ococ analog.)
       (Contributed by NM, 13-Sep-2011.) $)
    opococ $p |- ( ( K e. OP /\ X e. B ) -> ( ._|_ ` ( ._|_ ` X ) ) = X ) $=
    ( cops wcel wa cfv wceq cple wbr wi w3a cjn co cp1 cmee eqid cp0 simp1d
    oposlem 3anidm23 simp2d ) BGHZDAHZIZDCJZAHZUICJDKZDDBLJZMUIUIULMNZUHUJU
    KUMOZDUIBPJZQBRJZKZDUIBSJZQBUAJZKZUFUGUNUQUTOAUPUOBULURCDDUSEULTFUOTURT
    USTUPTUCUDUBUE $.
  $}

  ${
    opcon3b.h1 $e |- B = ( Base ` K ) $.
    opcon3b.h2 $e |- ._|_ = ( oc ` K ) $.
    $( Contraposition law for orthoposets.  ( upstream label chcon3i
       analog.)  (Contributed by NM, 8-Nov-2011.) $)
    opcon3b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( X = Y <-> ( ._|_ ` Y )
      =
  ( ._|_ ` X ) ) ) $=
    ( cops wcel w3a wceq cfv eqcoms opococ 3adant3 3adant2 eqeq12d imbitrid
    fveq2 impbid2 ) BHIZDAIZEAIZJZDEKZECLZDCLZKZUHEDEDCSMUHUGCLZUFCLZKZUDUE
    UKUGUFUGUFCSMUDUIDUJEUAUBUIDKUCABCDFGNOUAUCUJEKUBABCEFGNPQRT $.
  $}

  ${
    opcon2b.h1 $e |- B = ( Base ` K ) $.
    opcon2b.h2 $e |- ._|_ = ( oc ` K ) $.
    $( Orthocomplement contraposition law.  ( ~ negcon2 analog.)
       (Contributed by NM, 16-Jan-2012.) $)
    opcon2b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( X = ( ._|_ ` Y ) <-> Y
      =
  ( ._|_ ` X ) ) ) $=
    ( cops wcel w3a cfv wceq wb opoccl 3adant2 syld3an3 opococ eqeq1d bitrd
    opcon3b ) BHIZDAIZEAIZJZDECKZLZUECKZDCKZLZEUHLUAUBUCUEAIZUFUIMUAUCUJUBA
    BCEFGNOABCDUEFGTPUDUGEUHUAUCUGELUBABCEFGQORS $.
  $}

  ${
    opcon1b.h1 $e |- B = ( Base ` K ) $.
    opcon1b.h2 $e |- ._|_ = ( oc ` K ) $.
    $( Orthocomplement contraposition law.  ( ~ negcon1 analog.)
       (Contributed by NM, 24-Jan-2012.) $)
    opcon1b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( ( ._|_ ` X ) = Y <-> (
  ._|_ ` Y ) = X ) ) $=
    ( cops wcel w3a cfv wceq opcon2b eqcom 3bitr4g bicomd ) BHIDAIEAIJZECKZ
    DLZDCKZELZQDRLETLSUAABCDEFGMRDNTENOP $.
  $}

  ${
    oplecon3.h1 $e |- B = ( Base ` K ) $.
    oplecon3.h2 $e |- .<_ = ( le ` K ) $.
    oplecon3.h3 $e |- ._|_ = ( oc ` K ) $.
    $( Contraposition law for orthoposets.  (Contributed by NM,
       13-Sep-2011.) $)
    oplecon3 $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( X .<_ Y -> ( ._|_ ` Y
      )
  .<_ ( ._|_ ` X ) ) ) $=
    ( cops wcel w3a cfv wceq wbr wi cjn co cp1 eqid cmee cp0 oposlem simp1d
    simp3d ) BJKEAKFAKLZEDMZAKZUGDMENZEFCOFDMUGCOPZUFUHUIUJLEUGBQMZRBSMZNEU
    GBUAMZRBUBMZNAULUKBCUMDEFUNGHIUKTUMTUNTULTUCUDUE $.
  $}

  ${
    oplecon3b.h1 $e |- B = ( Base ` K ) $.
    oplecon3b.h2 $e |- .<_ = ( le ` K ) $.
    oplecon3b.h3 $e |- ._|_ = ( oc ` K ) $.
    $( Contraposition law for orthoposets.  ( upstream label chsscon3
       analog.)  (Contributed by NM, 4-Nov-2011.) $)
    oplecon3b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( X .<_ Y <-> ( ._|_ `
      Y
  ) .<_ ( ._|_ ` X ) ) ) $=
    ( cops wcel w3a wbr cfv oplecon3 opoccl 3adant2 3adant3 wceq opococ wi
    simp1 syl3anc breq12d sylibd impbid ) BJKZEAKZFAKZLZEFCMZFDNZEDNZCMZABC
    DEFGHIOUJUNUMDNZULDNZCMZUKUJUGULAKZUMAKZUNUQUAUGUHUIUBUGUIURUHABDFGIPQU
    GUHUSUIABDEGIPRABCDULUMGHIOUCUJUOEUPFCUGUHUOESUIABDEGITRUGUIUPFSUHABDFG
    ITQUDUEUF $.
  $}

  ${
    oplecon1b.h1 $e |- B = ( Base ` K ) $.
    oplecon1b.h2 $e |- .<_ = ( le ` K ) $.
    oplecon1b.h3 $e |- ._|_ = ( oc ` K ) $.
    $( Contraposition law for strict ordering in orthoposets.  ( upstream
       label chsscon1 analog.)  (Contributed by NM, 6-Nov-2011.) $)
    oplecon1b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( ( ._|_ ` X ) .<_ Y
      <->
  ( ._|_ ` Y ) .<_ X ) ) $=
    ( cops wcel w3a cfv wbr wb opoccl 3adant3 oplecon3b syld3an2 wceq bitrd
    opococ breq2d ) BJKZEAKZFAKZLZEDMZFCNZFDMZUHDMZCNZUJECNUDUHAKZUEUFUIULO
    UDUEUMUFABDEGIPQABCDUHFGHIRSUGUKEUJCUDUEUKETUFABDEGIUBQUCUA $.
  $}

  ${
    opoc1.h1 $e |- .0. = ( 0. ` K ) $.
    opoc1.h2 $e |- .1. = ( 1. ` K ) $.
    opoc1.h3 $e |- ._|_ = ( oc ` K ) $.
    $( Orthocomplement of orthoposet unity.  (Contributed by NM,
       24-Jan-2012.) $)
    opoc1 $p |- ( K e. OP -> ( ._|_ ` .1. ) = .0. ) $=
    ( cops wcel cfv cple wbr wceq cbs eqid op0cl opoccl mpdan ople1 wb
    op1cl oplecon1b mpd3an23 mpbird ople0 mpbid ) BHIZACJZDBKJZLZUHDMZUGUJD
    CJZAUILZUGULBNJZIZUMUGDUNIZUOUNBDUNOZEPZUNBCDUQGQRUNABUIULUQUIOZFSRUGAU
    NIZUPUJUMTUNABUQFUAZURUNBUICADUQUSGUBUCUDUGUHUNIZUJUKTUGUTVBVAUNBCAUQGQ
    RUNBUIUHDUQUSEUERUF $.
  $}

  ${
    opoc0.h1 $e |- .0. = ( 0. ` K ) $.
    opoc0.h2 $e |- .1. = ( 1. ` K ) $.
    opoc0.h3 $e |- ._|_ = ( oc ` K ) $.
    $( Orthocomplement of orthoposet zero.  (Contributed by NM,
       24-Jan-2012.) $)
    opoc0 $p |- ( K e. OP -> ( ._|_ ` .0. ) = .1. ) $=
    ( cops wcel cfv wceq opoc1 cbs eqid op1cl op0cl opcon1b mpd3an23 mpbid
    wb ) BHIZACJDKZDCJAKZABCDEFGLUAABMJZIDUDIUBUCTUDABUDNZFOUDBDUEEPUDBCADU
    EGQRS $.
  $}

  ${
    opltcon3b.h1 $e |- B = ( Base ` K ) $.
    opltcon3b.h2 $e |- .< = ( lt ` K ) $.
    opltcon3b.h3 $e |- ._|_ = ( oc ` K ) $.
    $( Contraposition law for strict ordering in orthoposets.  ( upstream
       label chpsscon3 analog.)  (Contributed by NM, 4-Nov-2011.) $)
    opltcon3b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( X .< Y <-> ( ._|_ `
      Y
  ) .< ( ._|_ ` X ) ) ) $=
    ( cops wcel w3a cfv wbr wn wa oplecon3b wb pltval3 opoccl 3com23 notbid
    cple eqid anbi12d cpo opposet syl3an1 3ad2ant1 3adant2 3adant3 syl3anc
    3bitr4d ) CJKZEAKZFAKZLZEFCUCMZNZFEURNZOZPZFDMZEDMZURNZVDVCURNZOZPZEFBN
    ZVCVDBNZUQUSVEVAVGACURDEFGURUDZIQUQUTVFUNUPUOUTVFRACURDFEGVKIQUAUBUEUNC
    UFKZUOUPVIVBRCUGZABCUREFGVKHSUHUQVLVCAKZVDAKZVJVHRUNUOVLUPVMUIUNUPVNUOA
    CDFGITUJUNUOVOUPACDEGITUKABCURVCVDGVKHSULUM $.
  $}

  ${
    opltcon1b.h1 $e |- B = ( Base ` K ) $.
    opltcon1b.h2 $e |- .< = ( lt ` K ) $.
    opltcon1b.h3 $e |- ._|_ = ( oc ` K ) $.
    $( Contraposition law for strict ordering in orthoposets.  ( upstream
       label chpsscon1 analog.)  (Contributed by NM, 5-Nov-2011.) $)
    opltcon1b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( ( ._|_ ` X ) .< Y
      <->
  ( ._|_ ` Y ) .< X ) ) $=
    ( cops wcel w3a cfv wbr wb opoccl 3adant3 opltcon3b syld3an2 wceq bitrd
    opococ breq2d ) CJKZEAKZFAKZLZEDMZFBNZFDMZUHDMZBNZUJEBNUDUHAKZUEUFUIULO
    UDUEUMUFACDEGIPQABCDUHFGHIRSUGUKEUJBUDUEUKETUFACDEGIUBQUCUA $.
  $}

  ${
    opltcon2b.h1 $e |- B = ( Base ` K ) $.
    opltcon2b.h2 $e |- .< = ( lt ` K ) $.
    opltcon2b.h3 $e |- ._|_ = ( oc ` K ) $.
    $( Contraposition law for strict ordering in orthoposets.  ( upstream
       label chsscon2 analog.)  (Contributed by NM, 5-Nov-2011.) $)
    opltcon2b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( X .< ( ._|_ ` Y )
      <->
  Y .< ( ._|_ ` X ) ) ) $=
    ( cops wcel w3a cfv wbr wb opoccl 3adant2 opltcon3b syld3an3 wceq bitrd
    opococ breq1d ) CJKZEAKZFAKZLZEFDMZBNZUHDMZEDMZBNZFUKBNUDUEUFUHAKZUIULO
    UDUFUMUEACDFGIPQABCDEUHGHIRSUGUJFUKBUDUFUJFTUEACDFGIUBQUCUA $.
  $}

  ${
    opexmid.h1 $e |- B = ( Base ` K ) $.
    opexmid.h2 $e |- ._|_ = ( oc ` K ) $.
    opexmid.h3 $e |- .\/ = ( join ` K ) $.
    opexmid.h4 $e |- .1. = ( 1. ` K ) $.
    $( Law of excluded middle for orthoposets.  ( upstream label chjo
       analog.)  (Contributed by NM, 13-Sep-2011.) $)
    opexmid $p |- ( ( K e. OP /\ X e. B ) -> ( X .\/ ( ._|_ ` X ) ) = .1. ) $=
    ( cops wcel wa cfv wceq cple wbr w3a co eqid wi cmee cp0 oposlem simp2d
    3anidm23 ) DKLZFALZMFENZALUIENFOFFDPNZQUIUIUJQUARZFUICSBOZFUIDUBNZSDUCN
    ZOZUGUHUKULUORABCDUJUMEFFUNGUJTHIUMTUNTJUDUFUE $.
  $}

  ${
    opnoncon.h1 $e |- B = ( Base ` K ) $.
    opnoncon.h2 $e |- ._|_ = ( oc ` K ) $.
    opnoncon.h3 $e |- ./\ = ( meet ` K ) $.
    opnoncon.h4 $e |- .0. = ( 0. ` K ) $.
    $( Law of contradiction for orthoposets.  ( upstream label chocin
       analog.)  (Contributed by NM, 13-Sep-2011.) $)
    opnoncon $p |- ( ( K e. OP /\ X e. B ) -> ( X ./\ ( ._|_ ` X ) ) = .0. ) $=
    ( cops wcel wa cfv wceq cple wbr w3a co eqid wi cjn cp1 3anidm23 simp3d
    oposlem ) BKLZEALZMEDNZALUIDNEOEEBPNZQUIUIUJQUARZEUIBUBNZSBUCNZOZEUICSF
    OZUGUHUKUNUORAUMULBUJCDEEFGUJTHULTIJUMTUFUDUE $.
  $}

  ${
    $d ._|_ x $.  $d ._|_ y $.  $d B x $.  $d B y $.  $d K x $.  $d K y $.
    $d ph y $.  $d ps x $.  $d x y $.
    riotaocN.h1 $e |- B = ( Base ` K ) $.
    riotaocN.h2 $e |- ._|_ = ( oc ` K ) $.
    riotaocN.h3 $e |- ( x = ( ._|_ ` y ) -> ( ph <-> ps ) ) $.
    $( The orthocomplement of the unique poset element such that ` ps ` .
       ( ~ riotaneg analog.)  (Contributed by NM, 16-Jan-2012.)
       (New usage is discouraged.) $)
    riotaocN $p |- ( ( K e. OP /\ E! x e. B ph ) -> ( iota_ x e. B ph ) = (
      ._|_
  ` ( iota_ y e. B ps ) ) ) $=
    ( cops wcel cv cfv crio nfcv nfriota1 nffv opoccl fveq2 opcon2b reuhypd
    riotaxfrd ) FKLZABCDEMZGNZEBEDOZGNEUGGEGPBEDQRDFGUEHISDFGUGHISJUEUGGTUD
    CUFCMZGNEDDFGUHHISDFGUHUEHIUAUBUC $.
  $}

  ${
    $d ./\ p $.  $d .\/ p $.  $d ._|_ p $.  $d B p $.  $d B x $.  $d B y $.
    $d K p $.  $d K x $.  $d K y $.  $d p x $.  $d p y $.  $d x y $.
    cmtfvalN.h1 $e |- B = ( Base ` K ) $.
    cmtfvalN.h2 $e |- .\/ = ( join ` K ) $.
    cmtfvalN.h3 $e |- ./\ = ( meet ` K ) $.
    cmtfvalN.h4 $e |- ._|_ = ( oc ` K ) $.
    cmtfvalN.h5 $e |- C = ( cm ` K ) $.
    $( Value of commutes relation.  (Contributed by NM, 6-Nov-2011.)
       (New usage is discouraged.) $)
    cmtfvalN $p |- ( K e. A -> C = { <. x , y >. | ( x e. B /\ y e. B /\ x = (
      (
  x ./\ y ) .\/ ( x ./\ ( ._|_ ` y ) ) ) ) } ) $=
    ( wcel co cfv wceq cbs fveq2 vp cvv cv w3a copab elex ccmtN coc eqtr4di
    cmee cjn eleq2d oveqd fveq1d oveq123d eqeq2d 3anbi123d opabbidv df-cmtN
    eqidd df-3an opabbii cxp fvexi xpex opabssxp ssexi eqeltri fvmpt eqtrid
    wa syl ) GBOGUBOZEAUCZCOZDUCZCOZVNVNVPHPZVNVPIQZHPZFPZRZUDZADUEZRGBUFVM
    EGUGQWDNUAGVNUAUCZSQZOZVPWFOZVNVNVPWEUJQZPZVNVPWEUHQZQZWIPZWEUKQZPZRZUD
    ZADUEWDUBUGWEGRZWQWCADWRWGVOWHVQWPWBWRWFCVNWRWFGSQCWEGSTJUIZULWRWFCVPWS
    ULWRWOWAVNWRWJVRWMVTWNFWRWNGUKQFWEGUKTKUIWRWIHVNVPWRWIGUJQHWEGUJTLUIZUM
    WRVNVNWLVSWIHWTWRVNUTWRVPWKIWRWKGUHQIWEGUHTMUIUNUOUOUPUQURADUAUSWDVOVQV
    KWBVKZADUEZUBWCXAADVOVQWBVAVBXBCCVCCCCGSJVDZXCVEWBACCDVFVGVHVIVJVL $.
  $}

  ${
    $d ./\ x $.  $d ./\ y $.  $d .\/ x $.  $d .\/ y $.  $d ._|_ x $.
    $d ._|_ y $.  $d B x $.  $d B y $.  $d K x $.  $d K y $.  $d X x $.
    $d X y $.  $d Y x $.  $d Y y $.  $d x y $.
    cmtvalN.h1 $e |- B = ( Base ` K ) $.
    cmtvalN.h2 $e |- .\/ = ( join ` K ) $.
    cmtvalN.h3 $e |- ./\ = ( meet ` K ) $.
    cmtvalN.h4 $e |- ._|_ = ( oc ` K ) $.
    cmtvalN.h5 $e |- C = ( cm ` K ) $.
    $( Equivalence for commutes relation.  Definition of commutes in
       [Kalmbach] p. 20.  ( upstream label cmbr analog.)  (Contributed by
       NM, 6-Nov-2011.)  (New usage is discouraged.) $)
    cmtvalN $p |- ( ( K e. A /\ X e. B /\ Y e. B ) -> ( X C Y <-> X = ( ( X ./\
      Y
  ) .\/ ( X ./\ ( ._|_ ` Y ) ) ) ) ) $=
    ( vx.wal vy.tru wcel wa co wceq w3a wbr cv cfv copab wb cmtfvalN df-3an
    opabbii eqtrdi breqd 3ad2ant1 cop df-br id oveq1 oveq12d eqeq12d oveq2d
    oveq2 fveq2 eqeq2d opelopab2 bitrid 3adant1 bitrd ) EAQZHBQZIBQZUAHICUB
    ZHIOUCZBQZPUCZBQZRVKVKVMFSZVKVMGUDZFSZDSZTZRZOPUEZUBZHHIFSZHIGUDZFSZDSZ
    TZVGVHVJWBUFVIVGCWAHIVGCVLVNVSUAZOPUEWAOABPCDEFGJKLMNUGWHVTOPVLVNVSUHUI
    UJUKULVHVIWBWGUFVGWBHIUMWAQVHVIRWGHIWAUNVSHHVMFSZHVPFSZDSZTWGOHIPBBVKHT
    ZVKHVRWKWLUOWLVOWIVQWJDVKHVMFUPVKHVPFUPUQURVMITZWKWFHWMWIWCWJWEDVMIHFUT
    WMVPWDHFVMIGVAUSUQVBVCVDVEVF $.
  $}

  ${
    $( The predicate "is an ortholattice."  (Contributed by NM,
       18-Sep-2011.) $)
    isolat $p |- ( K e. OL <-> ( K e. Lat /\ K e. OP ) ) $=
    ( clat cops col df-ol elin2 ) ABCDEF $.
  $}

  ${
    $( An ortholattice is a lattice.  (Contributed by NM, 18-Sep-2011.) $)
    ollat $p |- ( K e. OL -> K e. Lat ) $=
    ( col wcel clat cops isolat simplbi ) ABCADCAECAFG $.
  $}

  ${
    $( An ortholattice is an orthoposet.  (Contributed by NM,
       18-Sep-2011.) $)
    olop $p |- ( K e. OL -> K e. OP ) $=
    ( col wcel clat cops isolat simprbi ) ABCADCAECAFG $.
  $}

  ${
    $( An ortholattice is a poset.  (Contributed by NM, 16-Oct-2011.)
       (New usage is discouraged.) $)
    olposN $p |- ( K e. OL -> K e. Poset ) $=
    ( col wcel cops cpo olop opposet syl ) ABCADCAECAFAGH $.
  $}

  ${
    isolatiN.h1 $e |- K e. Lat $.
    isolatiN.h2 $e |- K e. OP $.
    $( Properties that determine an ortholattice.  (Contributed by NM,
       18-Sep-2011.)  (New usage is discouraged.) $)
    isolatiN $p |- K e. OL $=
    ( col wcel clat cops isolat mpbir2an ) ADEAFEAGEBCAHI $.
  $}

  ${
    oldmm1.h1 $e |- B = ( Base ` K ) $.
    oldmm1.h2 $e |- .\/ = ( join ` K ) $.
    oldmm1.h3 $e |- ./\ = ( meet ` K ) $.
    oldmm1.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for meet in an ortholattice.  ( upstream label
       chdmm1 analog.)  (Contributed by NM, 6-Nov-2011.) $)
    oldmm1 $p |- ( ( K e. OL /\ X e. B /\ Y e. B ) -> ( ._|_ ` ( X ./\ Y ) ) =
      (
  ( ._|_ ` X ) .\/ ( ._|_ ` Y ) ) ) $=
    ( wcel cfv syl3an1 opoccl syl3anc wbr wb oplecon1b mpbid cple eqid clat
    col w3a co ollat 3ad2ant1 cops olop latmcl syl2anc sylan 3adant3 latjcl
    3adant2 latlej1 simp2 latlej2 simp3 latlem12 syl13anc latmle1 oplecon3b
    wa mpbi2and latmle2 latjle12 latasymd ) CUDLZFALZGALZUEZACCUAMZFGDUFZEM
    ZFEMZGEMZBUFZHVNUBZVJVKCUCLZVLCUGZUHZVMCUILZVOALZVPALZVJVKWDVLCUJZUHZVJ
    WAVKVLWEWBACDFGHJUKNZACEVOHKOULZVMWAVQALZVRALZVSALZWCVJVKWKVLVJWDVKWKWG
    ACEFHKOUMUNZVJVLWLVKVJWDVLWLWGACEGHKOUMUPZABCVQVRHIUOPZVMVSEMZVOVNQZVPV
    SVNQZVMWQFVNQZWQGVNQZWRVMVQVSVNQZWTVMWAWKWLXBWCWNWOABCVNVQVRHVTIUQPVMWD
    VKWMXBWTRWHVJVKVLURZWPACVNEFVSHVTKSPTVMVRVSVNQZXAVMWAWKWLXDWCWNWOABCVNV
    QVRHVTIUSPVMWDVLWMXDXARWHVJVKVLUTZWPACVNEGVSHVTKSPTVMWAWQALZVKVLWTXAVEW
    RRWCVMWDWMXFWHWPACEVSHKOULXCXEACVNDWQFGHVTJVAVBVFVMWDWMWEWRWSRWHWPWIACV
    NEVSVOHVTKSPTVMVQVPVNQZVRVPVNQZVSVPVNQZVMVOFVNQZXGVJWAVKVLXJWBACVNDFGHV
    TJVCNVMWDWEVKXJXGRWHWIXCACVNEVOFHVTKVDPTVMVOGVNQZXHVJWAVKVLXKWBACVNDFGH
    VTJVGNVMWDWEVLXKXHRWHWIXEACVNEVOGHVTKVDPTVMWAWKWLWFXGXHVEXIRWCWNWOWJABC
    VNVQVRVPHVTIVHVBVFVI $.
  $}

  ${
    oldmm2.h1 $e |- B = ( Base ` K ) $.
    oldmm2.h2 $e |- .\/ = ( join ` K ) $.
    oldmm2.h3 $e |- ./\ = ( meet ` K ) $.
    oldmm2.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for meet in an ortholattice.  ( upstream label
       chdmm2 analog.)  (Contributed by NM, 6-Nov-2011.) $)
    oldmm2 $p |- ( ( K e. OL /\ X e. B /\ Y e. B ) -> ( ._|_ ` ( ( ._|_ ` X )
      ./\
  Y ) ) = ( X .\/ ( ._|_ ` Y ) ) ) $=
    ( col wcel w3a cfv co wceq cops sylan 3adant3 olop opoccl oldmm1 opococ
    syld3an2 oveq1d eqtrd ) CLMZFAMZGAMZNZFEOZGDPEOZULEOZGEOZBPZFUOBPUHULAM
    ZUIUJUMUPQUHUIUQUJUHCRMZUIUQCUAZACEFHKUBSTABCDEULGHIJKUCUEUKUNFUOBUHUIU
    NFQZUJUHURUIUTUSACEFHKUDSTUFUG $.
  $}

  ${
    oldmm3N.h1 $e |- B = ( Base ` K ) $.
    oldmm3N.h2 $e |- .\/ = ( join ` K ) $.
    oldmm3N.h3 $e |- ./\ = ( meet ` K ) $.
    oldmm3N.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for meet in an ortholattice.  ( upstream label
       chdmm3 analog.)  (Contributed by NM, 8-Nov-2011.)
       (New usage is discouraged.) $)
    oldmm3N $p |- ( ( K e. OL /\ X e. B /\ Y e. B ) -> ( ._|_ ` ( X ./\ ( ._|_
      `
  Y ) ) ) = ( ( ._|_ ` X ) .\/ Y ) ) $=
    ( col wcel w3a cfv co wceq cops olop syl2anc simp3 opoccl oldmm1 opococ
    3ad2ant1 syld3an3 oveq2d eqtrd ) CLMZFAMZGAMZNZFGEOZDPEOZFEOZUMEOZBPZUO
    GBPUIUJUKUMAMZUNUQQULCRMZUKURUIUJUSUKCSUEZUIUJUKUAZACEGHKUBTABCDEFUMHIJ
    KUCUFULUPGUOBULUSUKUPGQUTVAACEGHKUDTUGUH $.
  $}

  ${
    oldmm4.h1 $e |- B = ( Base ` K ) $.
    oldmm4.h2 $e |- .\/ = ( join ` K ) $.
    oldmm4.h3 $e |- ./\ = ( meet ` K ) $.
    oldmm4.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for meet in an ortholattice.  ( upstream label
       chdmm4 analog.)  (Contributed by NM, 6-Nov-2011.) $)
    oldmm4 $p |- ( ( K e. OL /\ X e. B /\ Y e. B ) -> ( ._|_ ` ( ( ._|_ ` X )
      ./\
  ( ._|_ ` Y ) ) ) = ( X .\/ Y ) ) $=
    ( col wcel w3a cfv co wceq cops sylan 3adant2 olop opoccl oldmm2 opococ
    syld3an3 oveq2d eqtrd ) CLMZFAMZGAMZNZFEOGEOZDPEOZFULEOZBPZFGBPUHUIUJUL
    AMZUMUOQUHUJUPUIUHCRMZUJUPCUAZACEGHKUBSTABCDEFULHIJKUCUEUKUNGFBUHUJUNGQ
    ZUIUHUQUJUSURACEGHKUDSTUFUG $.
  $}

  ${
    oldmj1.h1 $e |- B = ( Base ` K ) $.
    oldmj1.h2 $e |- .\/ = ( join ` K ) $.
    oldmj1.h3 $e |- ./\ = ( meet ` K ) $.
    oldmj1.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for join in an ortholattice.  ( upstream label
       chdmj1 analog.)  (Contributed by NM, 6-Nov-2011.) $)
    oldmj1 $p |- ( ( K e. OL /\ X e. B /\ Y e. B ) -> ( ._|_ ` ( X .\/ Y ) ) =
      (
  ( ._|_ ` X ) ./\ ( ._|_ ` Y ) ) ) $=
    ( col wcel w3a cfv co oldmm4 3ad2ant1 opoccl sylan cops wceq olop ollat
    fveq2d clat 3adant3 3adant2 latmcl syl3anc opococ syl2anc eqtr3d ) CLMZ
    FAMZGAMZNZFEOZGEOZDPZEOZEOZFGBPZEOUTUQVAVCEABCDEFGHIJKQUEUQCUAMZUTAMZVB
    UTUBUNUOVDUPCUCZRUQCUFMZURAMZUSAMZVEUNUOVGUPCUDRUNUOVHUPUNVDUOVHVFACEFH
    KSTUGUNUPVIUOUNVDUPVIVFACEGHKSTUHACDURUSHJUIUJACEUTHKUKULUM $.
  $}

  ${
    oldmj2.h1 $e |- B = ( Base ` K ) $.
    oldmj2.h2 $e |- .\/ = ( join ` K ) $.
    oldmj2.h3 $e |- ./\ = ( meet ` K ) $.
    oldmj2.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for join in an ortholattice.  ( upstream label
       chdmj2 analog.)  (Contributed by NM, 7-Nov-2011.) $)
    oldmj2 $p |- ( ( K e. OL /\ X e. B /\ Y e. B ) -> ( ._|_ ` ( ( ._|_ ` X )
      .\/
  Y ) ) = ( X ./\ ( ._|_ ` Y ) ) ) $=
    ( col wcel w3a cfv co wceq cops sylan 3adant3 olop opoccl oldmj1 opococ
    syld3an2 oveq1d eqtrd ) CLMZFAMZGAMZNZFEOZGBPEOZULEOZGEOZDPZFUODPUHULAM
    ZUIUJUMUPQUHUIUQUJUHCRMZUIUQCUAZACEFHKUBSTABCDEULGHIJKUCUEUKUNFUODUHUIU
    NFQZUJUHURUIUTUSACEFHKUDSTUFUG $.
  $}

  ${
    oldmj3.h1 $e |- B = ( Base ` K ) $.
    oldmj3.h2 $e |- .\/ = ( join ` K ) $.
    oldmj3.h3 $e |- ./\ = ( meet ` K ) $.
    oldmj3.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for join in an ortholattice.  ( upstream label
       chdmj3 analog.)  (Contributed by NM, 7-Nov-2011.) $)
    oldmj3 $p |- ( ( K e. OL /\ X e. B /\ Y e. B ) -> ( ._|_ ` ( X .\/ ( ._|_ `
      Y
  ) ) ) = ( ( ._|_ ` X ) ./\ Y ) ) $=
    ( col wcel w3a cfv co wceq cops olop syl2anc simp3 opoccl oldmj1 opococ
    3ad2ant1 syld3an3 oveq2d eqtrd ) CLMZFAMZGAMZNZFGEOZBPEOZFEOZUMEOZDPZUO
    GDPUIUJUKUMAMZUNUQQULCRMZUKURUIUJUSUKCSUEZUIUJUKUAZACEGHKUBTABCDEFUMHIJ
    KUCUFULUPGUODULUSUKUPGQUTVAACEGHKUDTUGUH $.
  $}

  ${
    oldmj4.h1 $e |- B = ( Base ` K ) $.
    oldmj4.h2 $e |- .\/ = ( join ` K ) $.
    oldmj4.h3 $e |- ./\ = ( meet ` K ) $.
    oldmj4.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for join in an ortholattice.  ( upstream label
       chdmj4 analog.)  (Contributed by NM, 7-Nov-2011.) $)
    oldmj4 $p |- ( ( K e. OL /\ X e. B /\ Y e. B ) -> ( ._|_ ` ( ( ._|_ ` X )
      .\/
  ( ._|_ ` Y ) ) ) = ( X ./\ Y ) ) $=
    ( col wcel w3a cfv co wceq cops sylan 3adant2 olop opoccl oldmj2 opococ
    syld3an3 oveq2d eqtrd ) CLMZFAMZGAMZNZFEOGEOZBPEOZFULEOZDPZFGDPUHUIUJUL
    AMZUMUOQUHUJUPUIUHCRMZUJUPCUAZACEGHKUBSTABCDEFULHIJKUCUEUKUNGFDUHUJUNGQ
    ZUIUHUQUJUSURACEGHKUDSTUFUG $.
  $}

  ${
    olj01.h1 $e |- B = ( Base ` K ) $.
    olj01.h2 $e |- .\/ = ( join ` K ) $.
    olj01.h3 $e |- .0. = ( 0. ` K ) $.
    $( An ortholattice element joined with zero equals itself.  ( upstream
       label chj0 analog.)  (Contributed by NM, 19-Oct-2011.) $)
    olj01 $p |- ( ( K e. OL /\ X e. B ) -> ( X .\/ .0. ) = X ) $=
    ( col wcel co wceq cops olop op0cl syl syl3an1 wbr sylan 3adant3 adantr
    w3a cple eqid clat ollat 3ad2ant1 latjcl simp2 latref op0le wa wb simp3
    cfv latjle12 syl13anc mpbi2and latlej1 latasymd mpd3an3 ) CIJZDAJZEAJZD
    EBKZDLVBVDVCVBCMJZVDCNZACEFHOPUAVBVCVDUBZACCUCUOZVEDFVIUDZVBVCCUEJZVDCU
    FZUGZVBVKVCVDVEAJVLABCDEFGUHQVBVCVDUIZVHDDVIRZEDVIRZVEDVIRZVBVCVOVDVBVK
    VCVOVLACVIDFVJUJSTVBVCVPVDVBVFVCVPVGACVIDEFVJHUKSTVHVKVCVDVCVOVPULVQUMV
    MVNVBVCVDUNVNABCVIDEDFVJGUPUQURVBVKVCVDDVEVIRVLABCVIDEFVJGUSQUTVA $.
  $}

  ${
    olj02.h1 $e |- B = ( Base ` K ) $.
    olj02.h2 $e |- .\/ = ( join ` K ) $.
    olj02.h3 $e |- .0. = ( 0. ` K ) $.
    $( An ortholattice element joined with zero equals itself.
       (Contributed by NM, 28-Jan-2012.) $)
    olj02 $p |- ( ( K e. OL /\ X e. B ) -> ( .0. .\/ X ) = X ) $=
    ( col wcel wa co clat wceq ollat adantr cops olop op0cl syl simpr olj01
    latjcom syl3anc eqtrd ) CIJZDAJZKZEDBLZDEBLZDUHCMJZEAJZUGUIUJNUFUKUGCOP
    UFULUGUFCQJULCRACEFHSTPUFUGUAABCEDFGUCUDABCDEFGHUBUE $.
  $}

  ${
    olm11.h1 $e |- B = ( Base ` K ) $.
    olm11.h2 $e |- ./\ = ( meet ` K ) $.
    olm11.h3 $e |- .1. = ( 1. ` K ) $.
    $( The meet of an ortholattice element with one equals itself.
       ( upstream label chm1i analog.)  (Contributed by NM,
       22-May-2012.) $)
    olm11 $p |- ( ( K e. OL /\ X e. B ) -> ( X ./\ .1. ) = X ) $=
    ( col wcel wa coc cfv cjn co cp0 wceq eqid syl sylan cops adantr oveq2d
    olop opoc1 opoccl olj01 syldan eqtrd fveq2d op1cl oldmj4 mpd3an3 opococ
    3eqtr3d ) CIJZEAJZKZECLMZMZBUSMZCNMZOZUSMZUTUSMZEBDOZEURVCUTUSURVCUTCPM
    ZVBOZUTURVAVGUTVBURCUAJZVAVGQUPVIUQCUDZUBZBCUSVGVGRZHUSRZUESUCUPUQUTAJZ
    VHUTQUPVIUQVNVJACUSEFVMUFTAVBCUTVGFVBRZVLUGUHUIUJUPUQBAJZVDVFQURVIVPVKA
    BCFHUKSAVBCDUSEBFVOGVMULUMUPVIUQVEEQVJACUSEFVMUNTUO $.
  $}

  ${
    olm12.h1 $e |- B = ( Base ` K ) $.
    olm12.h2 $e |- ./\ = ( meet ` K ) $.
    olm12.h3 $e |- .1. = ( 1. ` K ) $.
    $( The meet of an ortholattice element with one equals itself.
       (Contributed by NM, 22-May-2012.) $)
    olm12 $p |- ( ( K e. OL /\ X e. B ) -> ( .1. ./\ X ) = X ) $=
    ( col wcel wa co clat wceq ollat adantr cops olop op1cl syl simpr olm11
    latmcom syl3anc eqtrd ) CIJZEAJZKZBEDLZEBDLZEUHCMJZBAJZUGUIUJNUFUKUGCOP
    UHCQJZULUFUMUGCRPABCFHSTUFUGUAACDBEFGUCUDABCDEFGHUBUE $.
  $}

  ${
    latmassOLD.h1 $e |- B = ( Base ` K ) $.
    latmassOLD.h2 $e |- ./\ = ( meet ` K ) $.
    $( Ortholattice meet is associative.  (This can also be proved for
       lattices with a longer proof.)  ( ~ inass analog.)  (Contributed by
       NM, 7-Nov-2011.)  (Proof modification is discouraged.)
       (New usage is discouraged.) $)
    latmassOLD $p |- ( ( K e. OL /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X
      ./\
  Y ) ./\ Z ) = ( X ./\ ( Y ./\ Z ) ) ) $=
    ( col wcel co cfv wceq adantr eqid opoccl syl2anc latjcl syl3anc oldmj4
    w3a wa coc cjn simpl clat cops olop simpr1 simpr2 simpr3 oldmj3 latjass
    ollat syl13anc fveq2d 3adant3r3 oveq1d 3eqtr3rd oldmj2 3adant3r1 oveq2d
    3eqtrd ) BIJZDAJZEAJZFAJZUAZUBZDECKZFCKZDBUCLZLZEVLLZFVLLZBUDLZKZVPKZVL
    LZDVQVLLZCKZDEFCKZCKVIVMVNVPKZVOVPKZVLLZWCVLLZFCKZVSVKVIVDWCAJZVGWEWGMV
    DVHUEZVIBUFJZVMAJZVNAJZWHVDWJVHBUNNZVIBUGJZVEWKVDWNVHBUHNZVDVEVFVGUIZAB
    VLDGVLOZPQZVIWNVFWLWOVDVEVFVGUJABVLEGWQPQZAVPBVMVNGVPOZRSVDVEVFVGUKZAVP
    BCVLWCFGWTHWQULSVIWDVRVLVIWJWKWLVOAJZWDVRMWMWRWSVIWNVGXBWOXAABVLFGWQPQZ
    AVPBVMVNVOGWTUMUOUPVIWFVJFCVDVEVFWFVJMVGAVPBCVLDEGWTHWQTUQURUSVIVDVEVQA
    JZVSWAMWIWPVIWJWLXBXDWMWSXCAVPBVNVOGWTRSAVPBCVLDVQGWTHWQUTSVIVTWBDCVDVF
    VGVTWBMVEAVPBCVLEFGWTHWQTVAVBVC $.
  $}

  ${
    latm12.h1 $e |- B = ( Base ` K ) $.
    latm12.h2 $e |- ./\ = ( meet ` K ) $.
    $( A rearrangement of lattice meet.  ( ~ in12 analog.)  (Contributed by
       NM, 8-Nov-2011.) $)
    latm12 $p |- ( ( K e. OL /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X ./\ ( Y
  ./\ Z ) ) = ( Y ./\ ( X ./\ Z ) ) ) $=
    ( col wcel w3a wa co clat wceq ollat adantr simpr1 simpr2 latmassOLD
    latmcom syl3anc oveq1d simpr3 3jca syldan 3eqtr3d ) BIJZDAJZEAJZFAJZKZL
    ZDECMZFCMEDCMZFCMZDEFCMCMEDFCMCMZUMUNUOFCUMBNJZUIUJUNUOOUHURULBPQUHUIUJ
    UKRZUHUIUJUKSZABCDEGHUAUBUCABCDEFGHTUHULUJUIUKKUPUQOUMUJUIUKUTUSUHUIUJU
    KUDUEABCEDFGHTUFUG $.
  $}

  ${
    latm32.h1 $e |- B = ( Base ` K ) $.
    latm32.h2 $e |- ./\ = ( meet ` K ) $.
    $( A rearrangement of lattice meet.  ( ~ in12 analog.)  (Contributed by
       NM, 13-Nov-2012.) $)
    latm32 $p |- ( ( K e. OL /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X ./\ Y
      )
  ./\ Z ) = ( ( X ./\ Z ) ./\ Y ) ) $=
    ( col wcel w3a wa wceq clat ollat latmcom syl3an1 3adant3r1 latmassOLD
    co oveq2d simpl simpr1 simpr3 simpr2 syl13anc 3eqtr4d ) BIJZDAJZEAJZFAJ
    ZKZLZDEFCTZCTDFECTZCTZDECTFCTDFCTECTZUMUNUODCUHUJUKUNUOMZUIUHBNJUJUKURB
    OABCEFGHPQRUAABCDEFGHSUMUHUIUKUJUQUPMUHULUBUHUIUJUKUCUHUIUJUKUDUHUIUJUK
    UEABCDFEGHSUFUG $.
  $}

  ${
    latmrot.h1 $e |- B = ( Base ` K ) $.
    latmrot.h2 $e |- ./\ = ( meet ` K ) $.
    $( Rotate lattice meet of 3 classes.  (Contributed by NM,
       9-Oct-2012.) $)
    latmrot $p |- ( ( K e. OL /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X ./\
      Y
  ) ./\ Z ) = ( ( Z ./\ X ) ./\ Y ) ) $=
    ( col wcel w3a wa co clat wceq ollat adantr simpr1 simpr2 syl3anc simpl
    latmcl simpr3 latmcom latmassOLD syl13anc eqtr4d ) BIJZDAJZEAJZFAJZKZLZ
    DECMZFCMZFUNCMZFDCMECMZUMBNJZUNAJZUKUOUPOUHURULBPQZUMURUIUJUSUTUHUIUJUK
    RZUHUIUJUKSZABCDEGHUBTUHUIUJUKUCZABCUNFGHUDTUMUHUKUIUJUQUPOUHULUAVCVAVB
    ABCFDEGHUEUFUG $.
  $}

  ${
    latm4.h1 $e |- B = ( Base ` K ) $.
    latm4.h2 $e |- ./\ = ( meet ` K ) $.
    $( Rearrangement of lattice meet of 4 classes.  ( ~ in4 analog.)
       (Contributed by NM, 8-Nov-2011.) $)
    latm4 $p |- ( ( K e. OL /\ ( X e. B /\ Y e. B ) /\ ( Z e. B /\ W e. B ) )
      ->
  ( ( X ./\ Y ) ./\ ( Z ./\ W ) ) = ( ( X ./\ Z ) ./\ ( Y ./\ W ) ) ) $=
    ( col wcel wa w3a co wceq simp1 syl13anc latmcl syl3anc latmassOLD clat
    simp2r simp3l simp3r latm12 oveq2d simp2l ollat 3ad2ant1 3eqtr4d ) BJKZ
    EAKZFAKZLZGAKZDAKZLZMZEFGDCNZCNZCNZEGFDCNZCNZCNZEFCNUSCNZEGCNVBCNZURUTV
    CECURUKUMUOUPUTVCOUKUNUQPZUKULUMUQUBZUKUNUOUPUCZUKUNUOUPUDZABCFGDHIUEQU
    FURUKULUMUSAKZVEVAOVGUKULUMUQUGZVHURBUAKZUOUPVKUKUNVMUQBUHUIZVIVJABCGDH
    IRSABCEFUSHITQURUKULUOVBAKZVFVDOVGVLVIURVMUMUPVOVNVHVJABCFDHIRSABCEGVBH
    ITQUJ $.
  $}

  ${
    latmmdiN.h1 $e |- B = ( Base ` K ) $.
    latmmdiN.h2 $e |- ./\ = ( meet ` K ) $.
    $( Lattice meet distributes over itself.  ( ~ inindi analog.)
       (Contributed by NM, 8-Nov-2011.)  (New usage is discouraged.) $)
    latmmdiN $p |- ( ( K e. OL /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( X ./\ (
      Y
  ./\ Z ) ) = ( ( X ./\ Y ) ./\ ( X ./\ Z ) ) ) $=
    ( col wcel w3a wa co clat wceq ollat adantr simpr1 latmidm syl2anc
    oveq1d simpl simpr2 simpr3 latm4 syl122anc eqtr3d ) BIJZDAJZEAJZFAJZKZL
    ZDDCMZEFCMZCMZDUOCMDECMDFCMCMZUMUNDUOCUMBNJZUIUNDOUHURULBPQUHUIUJUKRZAB
    CDGHSTUAUMUHUIUIUJUKUPUQOUHULUBUSUSUHUIUJUKUCUHUIUJUKUDABCFDDEGHUEUFUG
    $.
  $}

  ${
    latmmdir.h1 $e |- B = ( Base ` K ) $.
    latmmdir.h2 $e |- ./\ = ( meet ` K ) $.
    $( Lattice meet distributes over itself.  ( ~ inindir analog.)
       (Contributed by NM, 6-Jun-2012.) $)
    latmmdir $p |- ( ( K e. OL /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X ./\
      Y
  ) ./\ Z ) = ( ( X ./\ Z ) ./\ ( Y ./\ Z ) ) ) $=
    ( col wcel w3a wa co clat wceq ollat adantr simpr3 latmidm syl2anc
    oveq2d simpl simpr1 simpr2 latm4 syl122anc eqtr3d ) BIJZDAJZEAJZFAJZKZL
    ZDECMZFFCMZCMZUNFCMDFCMEFCMCMZUMUOFUNCUMBNJZUKUOFOUHURULBPQUHUIUJUKRZAB
    CFGHSTUAUMUHUIUJUKUKUPUQOUHULUBUHUIUJUKUCUHUIUJUKUDUSUSABCFDEFGHUEUFUG
    $.
  $}

  ${
    olm01.h1 $e |- B = ( Base ` K ) $.
    olm01.h2 $e |- ./\ = ( meet ` K ) $.
    olm01.h3 $e |- .0. = ( 0. ` K ) $.
    $( Meet with lattice zero is zero.  ( upstream label chm0 analog.)
       (Contributed by NM, 8-Nov-2011.) $)
    olm01 $p |- ( ( K e. OL /\ X e. B ) -> ( X ./\ .0. ) = .0. ) $=
    ( col wcel wa cple cfv co eqid clat ollat adantr syl3anc wbr simpr cops
    olop op0cl syl latmcl latmle2 op0le latref syl2anc wb latlem12 syl13anc
    sylan mpbi2and latasymd ) BIJZDAJZKZABBLMZDECNZEFUTOZUQBPJZURBQRZUSVCUR
    EAJZVAAJVDUQURUAZUSBUBJZVEUQVGURBUCZRABEFHUDUEZABCDEFGUFSVIUSVCURVEVAEU
    TTVDVFVIABUTCDEFVBGUGSUSEDUTTZEEUTTZEVAUTTZUQVGURVJVHABUTDEFVBHUHUNUSVC
    VEVKVDVIABUTEFVBUIUJUSVCVEURVEVJVKKVLUKVDVIVFVIABUTCEDEFVBGULUMUOUP $.
  $}

  ${
    olm02.h1 $e |- B = ( Base ` K ) $.
    olm02.h2 $e |- ./\ = ( meet ` K ) $.
    olm02.h3 $e |- .0. = ( 0. ` K ) $.
    $( Meet with lattice zero is zero.  (Contributed by NM, 9-Oct-2012.) $)
    olm02 $p |- ( ( K e. OL /\ X e. B ) -> ( .0. ./\ X ) = .0. ) $=
    ( col wcel wa co clat wceq ollat adantr simpr cops olop op0cl syl olm01
    latmcom syl3anc eqtr3d ) BIJZDAJZKZDECLZEDCLZEUHBMJZUGEAJZUIUJNUFUKUGBO
    PUFUGQUHBRJZULUFUMUGBSPABEFHTUAABCDEFGUCUDABCDEFGHUBUE $.
  $}

  ${
    $d ./\ k $.  $d .<_ k $.  $d .\/ k $.  $d ._|_ k $.  $d B k $.
    $d B x $.  $d B y $.  $d K k $.  $d K x $.  $d K y $.  $d k x $.
    $d k y $.  $d x y $.
    isoml.h1 $e |- B = ( Base ` K ) $.
    isoml.h2 $e |- .<_ = ( le ` K ) $.
    isoml.h3 $e |- .\/ = ( join ` K ) $.
    isoml.h4 $e |- ./\ = ( meet ` K ) $.
    isoml.h5 $e |- ._|_ = ( oc ` K ) $.
    $( The predicate "is an orthomodular lattice."  (Contributed by NM,
       18-Sep-2011.) $)
    isoml $p |- ( K e. OML <-> ( K e. OL /\ A. x e. B A. y e. B ( x .<_ y -> y
      =
  ( x .\/ ( y ./\ ( ._|_ ` x ) ) ) ) ) ) $=
    ( vk cv cfv co wral fveq2 eqtr4di cple wbr coc cmee cjn wceq wi cbs col
    coml breqd eqidd fveq1d oveq123d eqeq2d imbi12d raleqbidv df-oml elrab2
    ) AOZCOZNOZUAPZUBZVAUTVAUTVBUCPZPZVBUDPZQZVBUEPZQZUFZUGZCVBUHPZRZAVMRUT
    VAFUBZVAUTVAUTHPZGQZDQZUFZUGZCBRZABRNEUIUJVBEUFZVNWAAVMBWBVMEUHPBVBEUHS
    ITZWBVLVTCVMBWCWBVDVOVKVSWBVCFUTVAWBVCEUAPFVBEUASJTUKWBVJVRVAWBUTUTVHVQ
    VIDWBVIEUEPDVBEUESKTWBUTULWBVAVAVFVPVGGWBVGEUDPGVBEUDSLTWBVAULWBUTVEHWB
    VEEUCPHVBEUCSMTUMUNUNUOUPUQUQACNURUS $.
  $}

  ${
    $d B x $.  $d B y $.  $d K x $.  $d K y $.  $d x y $.
    isomliN.h1 $e |- K e. OL $.
    isomliN.h2 $e |- B = ( Base ` K ) $.
    isomliN.h3 $e |- .<_ = ( le ` K ) $.
    isomliN.h4 $e |- .\/ = ( join ` K ) $.
    isomliN.h5 $e |- ./\ = ( meet ` K ) $.
    isomliN.h6 $e |- ._|_ = ( oc ` K ) $.
    isomliN.h7 $e |- ( ( x e. B /\ y e. B ) -> ( x .<_ y -> y = ( x .\/ ( y ./\
      (
  ._|_ ` x ) ) ) ) ) $.
    $( Properties that determine an orthomodular lattice.  (Contributed by
       NM, 18-Sep-2011.)  (New usage is discouraged.) $)
    isomliN $p |- K e. OML $=
    ( coml wcel cv co wral col wbr cfv wceq wi rgen2 isoml mpbir2an ) EPQEU
    AQARZCRZFUBUJUIUJUIHUCGSDSUDUEZCBTABTIUKABBCOUFABCDEFGHJKLMNUGUH $.
  $}

  ${
    $d K x $.  $d K y $.  $d x y $.
    $( An orthomodular lattice is an ortholattice.  (Contributed by NM,
       18-Sep-2011.) $)
    omlol $p |- ( K e. OML -> K e. OL ) $=
    ( vx.wal vy.tru coml wcel col cv cple cfv wbr coc cmee co cjn wceq wral
    wi cbs eqid isoml simplbi ) ADEAFEBGZCGZAHIZJUCUBUCUBAKIZIALIZMANIZMOQC
    ARIZPBUHPBUHCUGAUDUFUEUHSUDSUGSUFSUESTUA $.
  $}

  ${
    $( An orthomodular lattice is an orthoposet.  (Contributed by NM,
       6-Nov-2011.) $)
    omlop $p |- ( K e. OML -> K e. OP ) $=
    ( coml wcel col cops omlol olop syl ) ABCADCAECAFAGH $.
  $}

  ${
    $( An orthomodular lattice is a lattice.  (Contributed by NM,
       6-Nov-2011.) $)
    omllat $p |- ( K e. OML -> K e. Lat ) $=
    ( coml wcel col clat omlol ollat syl ) ABCADCAECAFAGH $.
  $}

  ${
    $d ./\ x $.  $d ./\ y $.  $d .<_ x $.  $d .<_ y $.  $d .\/ x $.
    $d .\/ y $.  $d ._|_ x $.  $d ._|_ y $.  $d B x $.  $d B y $.
    $d K x $.  $d K y $.  $d X x $.  $d X y $.  $d Y y $.  $d x y $.
    omllaw.h1 $e |- B = ( Base ` K ) $.
    omllaw.h2 $e |- .<_ = ( le ` K ) $.
    omllaw.h3 $e |- .\/ = ( join ` K ) $.
    omllaw.h4 $e |- ./\ = ( meet ` K ) $.
    omllaw.h5 $e |- ._|_ = ( oc ` K ) $.
    $( The orthomodular law.  (Contributed by NM, 18-Sep-2011.) $)
    omllaw $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X .<_ Y -> Y = ( X .\/
      (
  Y ./\ ( ._|_ ` X ) ) ) ) ) $=
    ( vx.wal vy.tru wcel wbr co wceq wi coml cfv cv wral wa col isoml breq1
    simprbi fveq2 oveq2d oveq12d eqeq2d imbi12d breq2 oveq1 eqeq12d syl5com
    id rspc2v 3impib ) CUAPZGAPZHAPZGHDQZHGHGFUBZERZBRZSZTZVBNUCZOUCZDQZVLV
    KVLVKFUBZERZBRZSZTZOAUDNAUDZVCVDUEVJVBCUFPVSNAOBCDEFIJKLMUGUIVRVJGVLDQZ
    VLGVLVFERZBRZSZTNGHOAAVKGSZVMVTVQWCVKGVLDUHWDVPWBVLWDVKGVOWABWDUSWDVNVF
    VLEVKGFUJUKULUMUNVLHSZVTVEWCVIVLHGDUOWEVLHWBVHWEUSWEWAVGGBVLHVFEUPUKUQU
    NUTURVA $.
  $}

  ${
    omllaw2N.h1 $e |- B = ( Base ` K ) $.
    omllaw2N.h2 $e |- .<_ = ( le ` K ) $.
    omllaw2N.h3 $e |- .\/ = ( join ` K ) $.
    omllaw2N.h4 $e |- ./\ = ( meet ` K ) $.
    omllaw2N.h5 $e |- ._|_ = ( oc ` K ) $.
    $( Variation of orthomodular law.  Definition of OML law in [Kalmbach]
       p. 22.  ( upstream label pjoml2i analog.)  (Contributed by NM,
       6-Nov-2011.)  (New usage is discouraged.) $)
    omllaw2N $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X .<_ Y -> ( X .\/ (
      (
  ._|_ ` X ) ./\ Y ) ) = Y ) ) $=
    ( coml wcel w3a wbr cfv co wceq omllaw eqcom clat omllat 3ad2ant1 omlop
    opoccl sylan 3adant3 simp3 latmcom syl3anc oveq2d eqeq2d bitrid sylibrd
    cops ) CNOZGAOZHAOZPZGHDQHGHGFRZESZBSZTZGVBHESZBSZHTZABCDEFGHIJKLMUAVHH
    VGTVAVEVGHUBVAVGVDHVAVFVCGBVACUCOZVBAOZUTVFVCTURUSVIUTCUDUEURUSVJUTURCU
    QOUSVJCUFACFGIMUGUHUIURUSUTUJACEVBHILUKULUMUNUOUP $.
  $}

  ${
    omllaw3.h1 $e |- B = ( Base ` K ) $.
    omllaw3.h2 $e |- .<_ = ( le ` K ) $.
    omllaw3.h3 $e |- ./\ = ( meet ` K ) $.
    omllaw3.h4 $e |- ._|_ = ( oc ` K ) $.
    omllaw3.h5 $e |- .0. = ( 0. ` K ) $.
    $( Orthomodular law equivalent.  Theorem 2(ii) of [Kalmbach] p. 22.
       ( upstream label pjoml analog.)  (Contributed by NM,
       19-Oct-2011.) $)
    omllaw3 $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( ( X .<_ Y /\ ( Y ./\
      (
  ._|_ ` X ) ) = .0. ) -> X = Y ) ) $=
    ( coml wcel w3a cfv co wceq wa wbr cjn oveq2 col omlol eqid olj01 sylan
    adantl 3adant3 adantr eqtr2d adantrl omllaw imp adantrr eqtr4d ex ) BNO
    ZFAOZGAOZPZFGCUAZGFEQDRZHSZTZFGSVBVFTFFVDBUBQZRZGVBVEFVHSVCVBVETVHFHVGR
    ZFVEVHVISVBVDHFVGUCUIVBVIFSZVEUSUTVJVAUSBUDOUTVJBUEAVGBFHIVGUFZMUGUHUJU
    KULUMVBVCGVHSZVEVBVCVLAVGBCDEFGIJVKKLUNUOUPUQUR $.
  $}

  ${
    omllaw4.h1 $e |- B = ( Base ` K ) $.
    omllaw4.h2 $e |- .<_ = ( le ` K ) $.
    omllaw4.h3 $e |- ./\ = ( meet ` K ) $.
    omllaw4.h4 $e |- ._|_ = ( oc ` K ) $.
    $( Orthomodular law equivalent.  Remark in [Holland95] p. 223.
       (Contributed by NM, 19-Oct-2011.) $)
    omllaw4 $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X .<_ Y -> ( ( ._|_ `
      (
  ( ._|_ ` X ) ./\ Y ) ) ./\ Y ) = X ) ) $=
    ( wcel cfv wbr co wceq 3ad2ant1 opoccl syl2anc syl3anc w3a cjn wi simp1
    coml cops omlop simp3 simp2 eqid omllaw oplecon3b syl3an1 omllat latmcl
    wb clat opcon3b latjcom omlol oldmm2 opococ oveq2d 3eqtr4d eqeq2d bitrd
    col 3imtr4d ) BUELZFALZGALZUAZGEMZFEMZCNZVNVMVNVMEMZDOZBUBMZOZPZFGCNZVN
    GDOZEMZGDOZFPZVLVIVMALZVNALZVOVTUCVIVJVKUDVLBUFLZVKWFVIVJWHVKBUGZQZVIVJ
    VKUHZABEGHKRSZVLWHVJWGWJVIVJVKUIZABEFHKRSZAVRBCDEVMVNHIVRUJZJKUKTVIWHVJ
    VKWAVOUPWIABCEFGHIKULUMVLWEVNWDEMZPZVTVLWHWDALZVJWEWQUPWJVLBUQLZWCALZVK
    WRVIVJWSVKBUNQZVLWHWBALZWTWJVLWSWGVKXBXAWNWKABDVNGHJUOTZABEWBHKRSWKABDW
    CGHJUOTWMABEWDFHKURTVLWPVSVNVLWBVMVROZVMWBVROZWPVSVLWSXBWFXDXEPXAXCWLAV
    RBWBVMHWOUSTVLBVGLZXBVKWPXDPVIVJXFVKBUTQXCWKAVRBDEWBGHWOJKVATVLVQWBVMVR
    VLVPGVNDVLWHVKVPGPWJWKABEGHKVBSVCVCVDVEVFVH $.
  $}

  ${
    omllaw5N.h1 $e |- B = ( Base ` K ) $.
    omllaw5N.h2 $e |- .\/ = ( join ` K ) $.
    omllaw5N.h3 $e |- ./\ = ( meet ` K ) $.
    omllaw5N.h4 $e |- ._|_ = ( oc ` K ) $.
    $( The orthomodular law.  Remark in [Kalmbach] p. 22.  ( upstream label
       pjoml5 analog.)  (Contributed by NM, 14-Nov-2011.)
       (New usage is discouraged.) $)
    omllaw5N $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X .\/ ( ( ._|_ ` X )
  ./\ ( X .\/ Y ) ) ) = ( X .\/ Y ) ) $=
    ( coml wcel w3a co cple cfv wbr wceq syl3an1 simp1 simp2 clat 3jca eqid
    omllat latjcl latlej1 omllaw2N sylc ) CLMZFAMZGAMZNZUKULFGBOZAMZNFUOCPQ
    ZRZFFEQUODOBOUOSUNUKULUPUKULUMUAUKULUMUBUKCUCMZULUMUPCUFZABCFGHIUGTUDUK
    USULUMURUTABCUQFGHUQUEZIUHTABCUQDEFUOHVAIJKUIUJ $.
  $}

  ${
    cmtcomlemN.h1 $e |- B = ( Base ` K ) $.
    cmtcomlemN.h2 $e |- C = ( cm ` K ) $.
    $( Lemma for ~ cmtcomN .  ( upstream label cmcmlem analog.)
       (Contributed by NM, 7-Nov-2011.)  (New usage is discouraged.) $)
    cmtcomlemN $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X C Y -> Y C X ) )
  $=
    ( coml wcel w3a cfv co wceq 3ad2ant1 eqid opoccl syl3anc syl3an1 adantr
    wbr cmee coc wa cple clat omllat cops omlop sylan 3adant3 simp3 latlej2
    cjn latjcl latleeqm2 mpbid oveq2d col omlol syl2anc latmassOLD syl13anc
    oldmm1 oveq1d 3eqtr4rd oldmj4 oldmj2 oveq12d eqeq2d fveq2d eqtr2d eqtrd
    biimpar simp1 latmcl 3jca latmle2 omllaw2N sylc latmcom 3eqtr3d cmtvalN
    wb ex 3com23 3imtr4d ) CHIZDAIZEAIZJZDDECUAKZLZDECUBKZKZWKLZCUMKZLZMZEE
    DWKLZEDWMKZWKLZWPLZMZDEBTEDBTZWJWRXCWJWRUCZWLWLWMKZEWKLZWPLZWLWTEWKLZWP
    LZEXBXEXGXIWLWPXEXGWTWNWPLZWTEWPLZWKLZEWKLZXIWJXGXNMWRWJXKXLEWKLZWKLZXK
    EWKLXNXGWJXOEXKWKWJEXLCUDKZTZXOEMZWJCUEIZWTAIZWIXRWGWHXTWICUFZNZWGWHYAW
    IWGCUGIZWHYACUHZACWMDFWMOZPUIUJZWGWHWIUKZAWPCXQWTEFXQOZWPOZULQWJXTWIXLA
    IZXRXSWCYCYHWJXTYAWIYKYCYGYHAWPCWTEFYJUNQZACXQWKEXLFYIWKOZUOQUPUQWJCURI
    ZXKAIZYKWIXNXPMWGWHYNWICUSZNZWJXTYAWNAIZYOYCYGWJYDWIYRWGWHYDWIYENYHACWM
    EFYFPUTAWPCWTWNFYJUNQZYLYHACWKXKXLEFYMVAVBWJXFXKEWKWGYNWHWIXFXKMYPAWPCW
    KWMDEFYJYMYFVCRVDVESXEXMWTEWKXEWTXKWMKZXLWMKZWPLZWMKZXMXEDUUBWMWJDUUBMW
    RWJUUBWQDWJYTWLUUAWOWPWGYNWHWIYTWLMYPAWPCWKWMDEFYJYMYFVFRWGYNWHWIUUAWOM
    YPAWPCWKWMDEFYJYMYFVGRVHVIVMVJWJUUCXMMZWRWJYNYOYKUUDYQYSYLAWPCWKWMXKXLF
    YJYMYFVFQSVKVDVLUQWJXHEMZWRWJWGWLAIZWIJWLEXQTZUUEWJWGUUFWIWGWHWIVNWGXTW
    HWIUUFYBACWKDEFYMVORYHVPWGXTWHWIUUGYBACXQWKDEFYIYMVQRAWPCXQWKWMWLEFYIYJ
    YMYFVRVSSWJXJXBMWRWJWLWSXIXAWPWGXTWHWIWLWSMYBACWKDEFYMVTRWJXTYAWIXIXAMY
    CYGYHACWKWTEFYMVTQVHSWAWDHABWPCWKWMDEFYJYMYFGWBWGWIWHXDXCWCHABWPCWKWMED
    FYJYMYFGWBWEWF $.
  $}

  ${
    cmtcomN.h1 $e |- B = ( Base ` K ) $.
    cmtcomN.h2 $e |- C = ( cm ` K ) $.
    $( Commutation is symmetric.  Theorem 2(v) in [Kalmbach] p. 22.
       ( upstream label cmcmi analog.)  (Contributed by NM, 7-Nov-2011.)
       (New usage is discouraged.) $)
    cmtcomN $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X C Y <-> Y C X ) )
      $=
    ( coml wcel w3a wbr cmtcomlemN wi 3com23 impbid ) CHIZDAIZEAIZJDEBKZEDB
    KZABCDEFGLPRQTSMABCEDFGLNO $.
  $}

  ${
    cmt2N.h1 $e |- B = ( Base ` K ) $.
    cmt2N.h2 $e |- ._|_ = ( oc ` K ) $.
    cmt2N.h3 $e |- C = ( cm ` K ) $.
    $( Commutation with orthocomplement.  Theorem 2.3(i) of [Beran] p. 39.
       ( upstream label cmcm2i analog.)  (Contributed by NM, 8-Nov-2011.)
       (New usage is discouraged.) $)
    cmt2N $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X C Y <-> X C ( ._|_ `
      Y
  ) ) ) $=
    ( coml wcel cfv co wceq wbr 3ad2ant1 eqid latmcl syl2anc syl3anc omllat
    w3a cmee cjn clat syl3an1 simp2 cops omlop opoccl latjcom opococ oveq2d
    simp3 eqtr4d eqeq2d cmtvalN wb syld3an3 3bitr4d ) CJKZEAKZFAKZUBZEEFCUC
    LZMZEFDLZVEMZCUDLZMZNEVHEVGDLZVEMZVIMZNZEFBOEVGBOZVDVJVMEVDVJVHVFVIMZVM
    VDCUEKZVFAKZVHAKZVJVPNVAVBVQVCCUAZPZVAVQVBVCVRVTACVEEFGVEQZRUFVDVQVBVGA
    KZVSWAVAVBVCUGVDCUHKZVCWCVAVBWDVCCUIPZVAVBVCUNZACDFGHUJSZACVEEVGGWBRTAV
    ICVFVHGVIQZUKTVDVLVFVHVIVDVKFEVEVDWDVCVKFNWEWFACDFGHULSUMUMUOUPJABVICVE
    DEFGWHWBHIUQVAVBVCWCVOVNURWGJABVICVEDEVGGWHWBHIUQUSUT $.
  $}

  ${
    cmt3N.h1 $e |- B = ( Base ` K ) $.
    cmt3N.h2 $e |- ._|_ = ( oc ` K ) $.
    cmt3N.h3 $e |- C = ( cm ` K ) $.
    $( Commutation with orthocomplement.  Remark in [Kalmbach] p. 23.
       ( upstream label cmcm4i analog.)  (Contributed by NM, 8-Nov-2011.)
       (New usage is discouraged.) $)
    cmt3N $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X C Y <-> ( ._|_ ` X )
      C
  Y ) ) $=
    ( coml wcel w3a wbr cfv wb cmt2N 3com23 cmtcomN cops omlop simp2 opoccl
    3ad2ant1 syl2anc syld3an2 3bitr4d ) CJKZEAKZFAKZLZFEBMZFEDNZBMZEFBMULFB
    MZUGUIUHUKUMOABCDFEGHIPQABCEFGIRUGULAKZUHUIUNUMOUJCSKZUHUOUGUHUPUICTUCU
    GUHUIUAACDEGHUBUDABCULFGIRUEUF $.
  $}

  ${
    cmt4N.h1 $e |- B = ( Base ` K ) $.
    cmt4N.h2 $e |- ._|_ = ( oc ` K ) $.
    cmt4N.h3 $e |- C = ( cm ` K ) $.
    $( Commutation with orthocomplement.  Remark in [Kalmbach] p. 23.
       ( upstream label cmcm4i analog.)  (Contributed by NM, 8-Nov-2011.)
       (New usage is discouraged.) $)
    cmt4N $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X C Y <-> ( ._|_ ` X )
      C
  ( ._|_ ` Y ) ) ) $=
    ( coml wcel w3a wbr cfv cmt2N wb cops omlop 3ad2ant1 simp3 opoccl cmt3N
    syl2anc syld3an3 bitrd ) CJKZEAKZFAKZLZEFBMEFDNZBMZEDNUJBMZABCDEFGHIOUF
    UGUHUJAKZUKULPUICQKZUHUMUFUGUNUHCRSUFUGUHTACDFGHUAUCABCDEUJGHIUBUDUE $.
  $}

  ${
    cmtbr2N.h1 $e |- B = ( Base ` K ) $.
    cmtbr2N.h2 $e |- .\/ = ( join ` K ) $.
    cmtbr2N.h3 $e |- ./\ = ( meet ` K ) $.
    cmtbr2N.h4 $e |- ._|_ = ( oc ` K ) $.
    cmtbr2N.h5 $e |- C = ( cm ` K ) $.
    $( Alternate definition of the commutes relation.  Remark in [Kalmbach]
       p. 23.  ( upstream label cmbr2i analog.)  (Contributed by NM,
       8-Nov-2011.)  (New usage is discouraged.) $)
    cmtbr2N $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X C Y <-> X = ( ( X
      .\/
  Y ) ./\ ( X .\/ ( ._|_ ` Y ) ) ) ) ) $=
    ( wcel cfv co wceq wb 3ad2ant1 syl3anc coml w3a cmt4N simp1 omlop simp2
    wbr opoccl syl2anc simp3 cmtvalN eqcom a1i omllat latjcl syl3an1 latmcl
    cops clat opcon3b col omlol oldmm1 oldmj1 oveq12d eqeq2d 3bitrrd 3bitrd
    eqtrd ) DUANZGANZHANZUBZGHBUGGFOZHFOZBUGZVNVNVOEPZVNVOFOEPZCPZQZGGHCPZG
    VOCPZEPZQZABDFGHILMUCVMVJVNANZVOANZVPVTRVJVKVLUDVMDURNZVKWEVJVKWGVLDUES
    ZVJVKVLUFZADFGILUHUIVMWGVLWFWHVJVKVLUJADFHILUHUIZUAABCDEFVNVOIJKLMUKTVM
    WDWCGQZVNWCFOZQZVTWDWKRVMGWCULUMVMWGWCANZVKWKWMRWHVMDUSNZWAANZWBANZWNVJ
    VKWOVLDUNZSZVJWOVKVLWPWRACDGHIJUOUPZVMWOVKWFWQWSWIWJACDGVOIJUOTZADEWAWB
    IKUQTWIADFWCGILUTTVMWLVSVNVMWLWAFOZWBFOZCPZVSVMDVANZWPWQWLXDQVJVKXEVLDV
    BZSZWTXAACDEFWAWBIJKLVCTVMXBVQXCVRCVJXEVKVLXBVQQXFACDEFGHIJKLVDUPVMXEVK
    WFXCVRQXGWIWJACDEFGVOIJKLVDTVEVIVFVGVH $.
  $}

  ${
    cmtbr3N.h1 $e |- B = ( Base ` K ) $.
    cmtbr3N.h2 $e |- .\/ = ( join ` K ) $.
    cmtbr3N.h3 $e |- ./\ = ( meet ` K ) $.
    cmtbr3N.h4 $e |- ._|_ = ( oc ` K ) $.
    cmtbr3N.h5 $e |- C = ( cm ` K ) $.
    $( Alternate definition for the commutes relation.  Lemma 3 of
       [Kalmbach] p. 23.  ( upstream label cmbr3 analog.)  (Contributed by
       NM, 8-Nov-2011.)  (New usage is discouraged.) $)
    cmtbr3N $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X C Y <-> ( X ./\ ( (
  ._|_ ` X ) .\/ Y ) ) = ( X ./\ Y ) ) ) $=
    ( wcel wbr cfv co wceq 3ad2ant1 syl3anc coml w3a cmtcomN cmtbr2N 3com23
    wb bitrd wa oveq2 adantl col omlol simp2 clat omllat simp3 latjcl omlop
    opoccl syl2anc latmassOLD syl13anc latjcom oveq2d latabs2 syl3an1 eqtrd
    cops oveq12d eqtr3d adantr eqtr2d ex sylbid cple simp1 latmcl 3jca eqid
    latmle1 omllaw2N sylc oldmm3N latmcom eqeq1d oveq1 biimtrdi imp cmtvalN
    sylibrd impbid ) DUANZGANZHANZUBZGHBOZGGFPZHCQZEQZGHEQZRZWOWPHHGCQZHWQC
    QZEQZRZXAWOWPHGBOZXEABDGHIMUCWLWNWMXFXEUFABCDEFHGIJKLMUDUEUGWOXEXAWOXEU
    HWTGXDEQZWSXEWTXGRWOHXDGEUIUJWOXGWSRXEWOGXBEQZXCEQZXGWSWODUKNZWMXBANZXC
    ANZXIXGRWLWMXJWNDULZSWLWMWNUMZWODUNNZWNWMXKWLWMXOWNDUOZSZWLWMWNUPZXNACD
    HGIJUQTWOXOWNWQANZXLXQXRWODVHNZWMXSWLWMXTWNDURSZXNADFGILUSUTZACDHWQIJUQ
    TADEGXBXCIKVAVBWOXHGXCWREWOXHGGHCQZEQZGWOXBYCGEWOXOWNWMXBYCRXQXRXNACDHG
    IJVCTVDWLXOWMWNYDGRXPACDEGHIJKVEVFVGWOXOWNXSXCWRRXQXRYBACDHWQIJVCTVIVJV
    KVLVMVNWOXAGWTGHFPZEQZCQZRZWPWOXAYHWOXAUHGYFFPZGEQZYFCQZYGWOGYKRXAWOYFY
    JCQZGYKWOWLYFANZWMUBYFGDVOPZOZYLGRWOWLYMWMWLWMWNVPWOXOWMYEANZYMXQXNWOXT
    WNYPYAXRADFHILUSUTZADEGYEIKVQTZXNVRWOXOWMYPYOXQXNYQADYNEGYEIYNVSZKVTTAC
    DYNEFYFGIYSJKLWAWBWOXOYMYJANZYLYKRXQYRWOXOYIANZWMYTXQWOXTYMUUAYAYRADFYF
    ILUSUTZXNADEYIGIKVQTACDYFYJIJVCTVJVKWOXAYKYGRZWOXAYJWTRUUCWOWSYJWTWOGYI
    EQZWSYJWOYIWRGEWLXJWMWNYIWRRXMACDEFGHIJKLWCVFVDWOXOWMUUAUUDYJRXQXNUUBAD
    EGYIIKWDTVJWEYJWTYFCWFWGWHVGVMUAABCDEFGHIJKLMWIWJWK $.
  $}

  ${
    cmtbr4N.h1 $e |- B = ( Base ` K ) $.
    cmtbr4N.h2 $e |- .<_ = ( le ` K ) $.
    cmtbr4N.h3 $e |- .\/ = ( join ` K ) $.
    cmtbr4N.h4 $e |- ./\ = ( meet ` K ) $.
    cmtbr4N.h5 $e |- ._|_ = ( oc ` K ) $.
    cmtbr4N.h6 $e |- C = ( cm ` K ) $.
    $( Alternate definition for the commutes relation.  ( upstream label
       cmbr4i analog.)  (Contributed by NM, 10-Nov-2011.)
       (New usage is discouraged.) $)
    cmtbr4N $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X C Y <-> ( X ./\ ( (
  ._|_ ` X ) .\/ Y ) ) .<_ Y ) ) $=
    ( wcel wbr co syl3an1 syl3anc coml w3a wceq cmtbr3N clat omllat latmle2
    cfv breq1 syl5ibrcom wa 3ad2ant1 simp2 cops omlop opoccl syl2anc latjcl
    simp3 latmle1 anim1i ex wb latmcl latlem12 syl13anc latlej2 wi latmlem2
    sylibd mpd jctird latasymb impbid bitrd ) DUAPZHAPZIAPZUBZHIBQHHGUHZICR
    ZFRZHIFRZUCZWBIEQZABCDFGHIJLMNOUDVSWDWEVSWEWDWCIEQZVPDUEPZVQVRWFDUFZADE
    FHIJKMUGSWBWCIEUIUJVSWEWBWCEQZWCWBEQZUKZWDVSWEWIWJVSWEWBHEQZWEUKZWIVSWE
    WMVSWLWEVSWGVQWAAPZWLVPVQWGVRWHULZVPVQVRUMZVSWGVTAPZVRWNWOVSDUNPZVQWQVP
    VQWRVRDUOULWPADGHJNUPUQZVPVQVRUSZACDVTIJLURTZADEFHWAJKMUTTVAVBVSWGWBAPZ
    VQVRWMWIVCWOVSWGVQWNXBWOWPXAADFHWAJMVDTZWPWTADEFWBHIJKMVEVFVJVSIWAEQZWJ
    VSWGWQVRXDWOWSWTACDEVTIJKLVGTVSWGVRWNVQXDWJVHWOWTXAWPADEFIWAHJKMVIVFVKV
    LVSWGXBWCAPZWKWDVCWOXCVPWGVQVRXEWHADFHIJMVDSADEWBWCJKVMTVJVNVO $.
  $}

  ${
    lecmtN.h1 $e |- B = ( Base ` K ) $.
    lecmtN.h2 $e |- .<_ = ( le ` K ) $.
    lecmtN.h3 $e |- C = ( cm ` K ) $.
    $( Ordered elements commute.  ( upstream label lecmi analog.)
       (Contributed by NM, 10-Nov-2011.)  (New usage is discouraged.) $)
    lecmtN $p |- ( ( K e. OML /\ X e. B /\ Y e. B ) -> ( X .<_ Y -> X C Y ) )
      $=
    ( coml wcel w3a wbr coc cfv cjn co 3ad2ant1 eqid syl3anc cmee clat cops
    omllat simp2 omlop opoccl syl2anc simp3 latjcl wa latmcl lattr syl13anc
    latmle1 wi mpand cmtbr4N sylibrd ) CJKZEAKZFAKZLZEFDMZEECNOZOZFCPOZQZCU
    AOZQZFDMZEFBMVCVJEDMZVDVKVCCUBKZVAVHAKZVLUTVAVMVBCUDRZUTVAVBUEZVCVMVFAK
    ZVBVNVOVCCUCKZVAVQUTVAVRVBCUFRVPACVEEGVESZUGUHUTVAVBUIZAVGCVFFGVGSZUJTZ
    ACDVIEVHGHVISZUOTVCVMVJAKZVAVBVLVDUKVKUPVOVCVMVAVNWDVOVPWBACVIEVHGWCULT
    VPVTACDVJEFGHUMUNUQABVGCDVIVEEFGHWAWCVSIURUS $.
  $}

  ${
    cmtidN.h1 $e |- B = ( Base ` K ) $.
    cmtidN.h2 $e |- C = ( cm ` K ) $.
    $( Any element commutes with itself.  ( upstream label cmidi analog.)
       (Contributed by NM, 6-Dec-2013.)  (New usage is discouraged.) $)
    cmtidN $p |- ( ( K e. OML /\ X e. B ) -> X C X ) $=
    ( coml wcel wa cple cfv wbr clat omllat latref sylan wi lecmtN 3anidm23
    eqid mpd ) CGHZDAHZIDDCJKZLZDDBLZUBCMHUCUECNACUDDEUDTZOPUBUCUEUFQABCUDD
    DEUGFRSUA $.
  $}

  ${
    omlfh1N.h1 $e |- B = ( Base ` K ) $.
    omlfh1N.h2 $e |- .\/ = ( join ` K ) $.
    omlfh1N.h3 $e |- ./\ = ( meet ` K ) $.
    omlfh1N.h4 $e |- C = ( cm ` K ) $.
    $( Foulis-Holland Theorem, part 1.  If any 2 pairs in a triple of
       orthomodular lattice elements commute, the triple is distributive.
       Part of Theorem 5 in [Kalmbach] p. 25.  ( upstream label fh1
       analog.)  (Contributed by NM, 8-Nov-2011.)
       (New usage is discouraged.) $)
    omlfh1N $p |- ( ( K e. OML /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ ( X C Y /\
      X
  C Z ) ) -> ( X ./\ ( Y .\/ Z ) ) = ( ( X ./\ Y ) .\/ ( X ./\ Z ) ) ) $=
    ( wcel wbr co cfv wceq 3adant3 syl3anc latmcl coml w3a wa cple coc clat
    cp0 omllat latledi sylan adantr simpr1 simpr2 simpr3 latjcl latmcom col
    eqid omlol oldmj1 oldmm1 oveq12d eqtrd omlop opoccl latmassOLD syl13anc
    syl2anc wb cmt2N 3adant3r3 simpl cmtbr3N bitrd biimpa adantrr 3adant3r2
    cops 3impa adantrl latmmdiN 3eqtr4d oveq2d latm12 3eqtrd opnoncon olm01
    eqtr3d wi omllaw3 mp2and eqcomd ) DUAMZFAMZGAMZHAMZUBZFGBNZFHBNZUCZUBZF
    GEOZFHEOZCOZFGHCOZEOZXAXDXFDUDPZNZXFXDDUEPZPZEOZDUGPZQZXDXFQZWMWQXHWTWM
    DUFMZWQXHDUHZACDXGEFGHIXGURZJKUIUJRXAXKXEFEOZFXIPZGXIPZCOZXSHXIPZCOZEOZ
    EOZFXEXTYBEOZEOZEOZXLWMWQXKYEQWTWMWQUCZXFXRXJYDEYIXOWNXEAMZXFXRQWMXOWQX
    PUKZWMWNWOWPULZYIXOWOWPYJYKWMWNWOWPUMZWMWNWOWPUNZACDGHIJUOSZADEFXEIKUPS
    YIXJXBXIPZXCXIPZEOZYDYIDUQMZXBAMZXCAMZXJYRQWMYSWQDUSUKZYIXOWNWOYTYKYLYM
    ADEFGIKTSZYIXOWNWPUUAYKYLYNADEFHIKTSZACDEXIXBXCIJKXIURZUTSYIYPYAYQYCEYI
    YSWNWOYPYAQUUBYLYMACDEXIFGIJKUUEVASYIYSWNWPYQYCQUUBYLYNACDEXIFHIJKUUEVA
    SVBVCVBRXAYEXEFYDEOZEOZXEFYFEOZEOZYHWMWQYEUUGQZWTYIYSYJWNYDAMZUUJUUBYOY
    LYIXOYAAMZYCAMZUUKYKYIXOXSAMZXTAMZUULYKYIDVRMZWNUUNWMUUPWQDVDUKZYLADXIF
    IUUEVEVHZYIUUPWOUUOUUQYMADXIGIUUEVEVHZACDXSXTIJUOSZYIXOUUNYBAMZUUMYKUUR
    YIUUPWPUVAUUQYNADXIHIUUEVEVHZACDXSYBIJUOSZADEYAYCIKTSADEXEFYDIKVFVGRXAU
    UFUUHXEEXAFYAEOZFYCEOZEOZFXTEOZFYBEOZEOZUUFUUHXAUVDUVGUVEUVHEWMWQWTUVDU
    VGQZYIWRUVJWSYIWRUVJYIWRFXTBNZUVJWMWNWOWRUVKVIWPABDXIFGIUUELVJVKYIWMWNU
    UOUVKUVJVIWMWQVLZYLUUSABCDEXIFXTIJKUUELVMSVNVOVPVSWMWQWTUVEUVHQZYIWSUVM
    WRYIWSUVMYIWSFYBBNZUVMWMWNWPWSUVNVIWOABDXIFHIUUELVJVQYIWMWNUVAUVNUVMVIU
    VLYLUVBABCDEXIFYBIJKUUELVMSVNVOVTVSVBWMWQUUFUVFQZWTYIYSWNUULUUMUVOUUBYL
    UUTUVCADEFYAYCIKWAVGRWMWQUUHUVIQZWTYIYSWNUUOUVAUVPUUBYLUUSUVBADEFXTYBIK
    WAVGRWBWCWMWQUUIYHQZWTYIYSYJWNYFAMZUVQUUBYOYLYIXOUUOUVAUVRYKUUSUVBADEXT
    YBIKTSADEXEFYFIKWDVGRWEWMWQYHXLQWTYIYHFXLEOZXLYIYGXLFEYIXEXEXIPZEOZYGXL
    YIUVTYFXEEYIYSWOWPUVTYFQUUBYMYNACDEXIGHIJKUUEUTSWCYIUUPYJUWAXLQUUQYOADE
    XIXEXLIUUEKXLURZWFVHWHWCYIYSWNUVSXLQUUBYLADEFXLIKUWBWGVHVCRWEWMWQXHXMUC
    XNWIZWTYIWMXDAMZXFAMZUWCUVLYIXOYTUUAUWDYKUUCUUDACDXBXCIJUOSYIXOWNYJUWEY
    KYLYOADEFXEIKTSADXGEXIXDXFXLIXQKUUEUWBWJSRWKWL $.
  $}

  ${
    omlfh3N.h1 $e |- B = ( Base ` K ) $.
    omlfh3N.h2 $e |- .\/ = ( join ` K ) $.
    omlfh3N.h3 $e |- ./\ = ( meet ` K ) $.
    omlfh3N.h4 $e |- C = ( cm ` K ) $.
    $( Foulis-Holland Theorem, part 3.  Dual of ~ omlfh1N .  (Contributed
       by NM, 8-Nov-2011.)  (New usage is discouraged.) $)
    omlfh3N $p |- ( ( K e. OML /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ ( X C Y /\
      X
  C Z ) ) -> ( X .\/ ( Y ./\ Z ) ) = ( ( X .\/ Y ) ./\ ( X .\/ Z ) ) ) $=
    ( wcel w3a wbr wa cfv co wceq syl3anc coml coc eqid 3adant3r3 3adant3r2
    wb cmt4N anbi12d wi simpl cops omlop adantr simpr1 opoccl simpr2 simpr3
    syl2anc 3jca omlfh1N fveq2d 3exp sylc sylbid 3impia omlol omllat latjcl
    clat oldmm2 oldmj4 oveq2d eqtr2d 3adant3 latmcl oldmj1 oveq12d 3eqtr4d
    col oldmm4 ) DUAMZFAMZGAMZHAMZNZFGBOZFHBOZPZNFDUBQZQZGWIQZHWIQZCRZERZWI
    QZWJWKERZWJWLERZCRZWIQZFGHERZCRZFGCRZFHCRZERZWAWEWHWOWSSZWAWEPZWHWJWKBO
    ZWJWLBOZPZXEXFWFXGWGXHWAWBWCWFXGUFWDABDWIFGIWIUCZLUGUDWAWBWDWGXHUFWCABD
    WIFHIXJLUGUEUHXFWAWJAMZWKAMZWLAMZNZXIXEUIWAWEUJXFXKXLXMXFDUKMZWBXKWAXOW
    EDULUMZWAWBWCWDUNZADWIFIXJUOURZXFXOWCXLXPWAWBWCWDUPZADWIGIXJUOURZXFXOWD
    XMXPWAWBWCWDUQZADWIHIXJUOURZUSWAXNXIXEWAXNXINWNWRWIABCDEWJWKWLIJKLUTVAV
    BVCVDVEWAWEXAWOSWHXFWOFWMWIQZCRZXAXFDVSMZWBWMAMZWOYDSWAYEWEDVFUMZXQXFDV
    IMZXLXMYFWAYHWEDVGUMZXTYBACDWKWLIJVHTACDEWIFWMIJKXJVJTXFYCWTFCXFYEWCWDY
    CWTSYGXSYAACDEWIGHIJKXJVKTVLVMVNWAWEXDWSSWHXFWSWPWIQZWQWIQZERZXDXFYEWPA
    MZWQAMZWSYLSYGXFYHXKXLYMYIXRXTADEWJWKIKVOTXFYHXKXMYNYIXRYBADEWJWLIKVOTA
    CDEWIWPWQIJKXJVPTXFYJXBYKXCEXFYEWBWCYJXBSYGXQXSACDEWIFGIJKXJVTTXFYEWBWD
    YKXCSYGXQYAACDEWIFHIJKXJVTTVQVMVNVR $.
  $}

  ${
    omlmod1i2N.h1 $e |- B = ( Base ` K ) $.
    omlmod1i2N.h2 $e |- .<_ = ( le ` K ) $.
    omlmod1i2N.h3 $e |- .\/ = ( join ` K ) $.
    omlmod1i2N.h4 $e |- ./\ = ( meet ` K ) $.
    omlmod1i2N.h5 $e |- C = ( cm ` K ) $.
    $( Analogue of modular law ~ atmod1i2 that holds in any OML.
       (Contributed by NM, 6-Dec-2013.)  (New usage is discouraged.) $)
    omlmod1i2N $p |- ( ( K e. OML /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ ( X .<_
      Z
  /\ Y C Z ) ) -> ( X .\/ ( Y ./\ Z ) ) = ( ( X .\/ Y ) ./\ Z ) ) $=
    ( wcel wbr co wceq syl3anc wb coml wa simp1 simp23 simp21 simp22 simp3l
    w3a wi lecmtN mpd cmtcomN simp3r omlfh1N syl132anc clat omllat 3ad2ant1
    mpbid latjcl latmcom latleeqm2 oveq12d 3eqtr3rd ) DUAOZGAOZHAOZIAOZUHZG
    IEPZHIBPZUBZUHZIGHCQZFQZIGFQZIHFQZCQZVNIFQZGHIFQZCQVMVEVHVFVGIGBPZIHBPZ
    VOVRRVEVIVLUCZVEVFVGVHVLUDZVEVFVGVHVLUEZVEVFVGVHVLUFZVMGIBPZWAVMVJWGVEV
    IVJVKUGZVMVEVFVHVJWGUIWCWEWDABDEGIJKNUJSUKVMVEVFVHWGWATWCWEWDABDGIJNULS
    USVMVKWBVEVIVJVKUMVMVEVGVHVKWBTWCWFWDABDHIJNULSUSABCDFIGHJLMNUNUOVMDUPO
    ZVHVNAOZVOVSRVEVIWIVLDUQURZWDVMWIVFVGWJWKWEWFACDGHJLUTSADFIVNJMVASVMVPG
    VQVTCVMVJVPGRZWHVMWIVFVHVJWLTWKWEWDADEFGIJKMVBSUSVMWIVHVGVQVTRWKWDWFADF
    IHJMVASVCVD $.
  $}

  ${
    omlspjN.h1 $e |- B = ( Base ` K ) $.
    omlspjN.h2 $e |- .<_ = ( le ` K ) $.
    omlspjN.h3 $e |- .\/ = ( join ` K ) $.
    omlspjN.h4 $e |- ./\ = ( meet ` K ) $.
    omlspjN.h5 $e |- ._|_ = ( oc ` K ) $.
    $( Contraction of a Sasaki projection.  (Contributed by NM,
       6-Dec-2013.)  (New usage is discouraged.) $)
    omlspjN $p |- ( ( K e. OML /\ ( X e. B /\ Y e. B ) /\ X .<_ Y ) -> ( ( X
      .\/
  ( ._|_ ` Y ) ) ./\ Y ) = X ) $=
    ( wcel wbr cfv co wceq 3ad2ant1 syl2anc coml wa w3a cp0 clat cops omlop
    omllat simp2r opoccl latmcom syl3anc opnoncon eqtrd oveq2d ccmtN simp2l
    eqid simp1 simp3 cmtidN wb cmt3N mpbid omlmod1i2N syl132anc omlol olj01
    col 3eqtr3d ) CUANZGANZHANZUBZGHDOZUCZGHFPZHEQZBQZGCUDPZBQZGVQBQHEQZGVP
    VRVTGBVPVRHVQEQZVTVPCUENZVQANZVMVRWCRVKVNWDVOCUHSVPCUFNZVMWEVKVNWFVOCUG
    SZVKVLVMVOUIZACFHIMUJTZWHACEVQHILUKULVPWFVMWCVTRWGWHACEFHVTIMLVTURZUMTU
    NUOVPVKVLWEVMVOVQHCUPPZOZVSWBRVKVNVOUSZVKVLVMVOUQZWIWHVKVNVOUTVPHHWKOZW
    LVPVKVMWOWMWHAWKCHIWKURZVATVPVKVMVMWOWLVBWMWHWHAWKCFHHIMWPVCULVDAWKBCDE
    GVQHIJKLWPVEVFVPCVINZVLWAGRVKVNWQVOCVGSWNABCGVTIKWJVHTVJ $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Atomic lattices with covering property
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
$(
  $c AtsLat $.
  $)
    $( Extend class notation with covers relation. $)
    ccvr $a class <o $.
  $}

  ${
    $( Extend class notation with atoms. $)
    catm $a class Atoms $.
  $}

  ${
    $( Extend class notation with atomic lattices. $)
    cal $a class AtLat $.
  $}

  ${
$( Extend class notation with atomistic lattices. $)
$(
  cas $a class AtsLat $.
  $)
    $( Extend class notation with lattices with the covering property. $)
    clc $a class CvLat $.
  $}

  ${
    $d a b $.  $d a p $.  $d a z $.  $d b p $.  $d b z $.  $d p z $.
    $( Define the covers relation ("is covered by") for posets.  " ` a ` is
       covered by ` b ` " means that ` a ` is strictly less than ` b ` and
       there is nothing in between.  See ~ cvrval for the relation form.
       (Contributed by NM, 18-Sep-2011.) $)
    df-covers $a |- <o = ( p e. _V |-> { <. a , b >. | ( ( a e. ( Base ` p ) /\
      b
  e. ( Base ` p ) ) /\ a ( lt ` p ) b /\ -. E. z e. ( Base ` p ) ( a ( lt ` p )
  z /\ z ( lt ` p ) b ) ) } ) $.
  $}

  ${
    $d a p $.
    $( Define the class of poset atoms.  (Contributed by NM,
       18-Sep-2011.) $)
    df-ats $a |- Atoms = ( p e. _V |-> { a e. ( Base ` p ) | ( 0. ` p ) ( <o `
      p
  ) a } ) $.
  $}

  ${
    $d .< p $.  $d B p $.  $d B x $.  $d B y $.  $d B z $.  $d K p $.
    $d K x $.  $d K y $.  $d K z $.  $d p x $.  $d p y $.  $d p z $.
    $d x y $.  $d x z $.  $d y z $.
    cvrfval.h1 $e |- B = ( Base ` K ) $.
    cvrfval.h2 $e |- .< = ( lt ` K ) $.
    cvrfval.h3 $e |- C = ( <o ` K ) $.
    $( Value of covers relation "is covered by".  (Contributed by NM,
       18-Sep-2011.) $)
    cvrfval $p |- ( K e. A -> C = { <. x , y >. | ( ( x e. B /\ y e. B ) /\ x
      .<
  y /\ -. E. z e. B ( x .< z /\ z .< y ) ) } ) $=
    ( vp wcel cvv cv wa wbr copab cfv cbs wrex wn wceq elex ccvr cplt fveq2
    w3a eqtr4di eleq2d anbi12d breqd rexeqbidv 3anbi123d opabbidv df-covers
    notbid 3anass opabbii cxp fvexi opabssxp ssexi eqeltri fvmpt eqtrid syl
    xpex ) HBMHNMZFAOZCMZDOZCMZPZVJVLGQZVJEOZGQZVPVLGQZPZECUAZUBZUHZADRZUCH
    BUDVIFHUESWCKLHVJLOZTSZMZVLWEMZPZVJVLWDUFSZQZVJVPWIQZVPVLWIQZPZEWEUAZUB
    ZUHZADRWCNUEWDHUCZWPWBADWQWHVNWJVOWOWAWQWFVKWGVMWQWECVJWQWEHTSCWDHTUGIU
    IZUJWQWECVLWRUJUKWQWIGVJVLWQWIHUFSGWDHUFUGJUIZULWQWNVTWQWMVSEWECWRWQWKV
    QWLVRWQWIGVJVPWSULWQWIGVPVLWSULUKUMUQUNUOELADUPWCVNVOWAPZPZADRZNWBXAADV
    NVOWAURUSXBCCUTCCCHTIVAZXCVHWTACCDVBVCVDVEVFVG $.
  $}

  ${
    $d .< x $.  $d .< y $.  $d B x $.  $d B y $.  $d B z $.  $d K x $.
    $d K y $.  $d K z $.  $d X x $.  $d X y $.  $d X z $.  $d Y x $.
    $d Y y $.  $d Y z $.  $d x y $.  $d x z $.  $d y z $.
    cvrval.h1 $e |- B = ( Base ` K ) $.
    cvrval.h2 $e |- .< = ( lt ` K ) $.
    cvrval.h3 $e |- C = ( <o ` K ) $.
    $( Binary relation expressing ` B ` covers ` A ` , which means that
       ` B ` is larger than ` A ` and there is nothing in between.
       Definition 3.2.18 of [PtakPulmannova] p. 68.  ( upstream label cvbr
       analog.)  (Contributed by NM, 18-Sep-2011.) $)
    cvrval $p |- ( ( K e. A /\ X e. B /\ Y e. B ) -> ( X C Y <-> ( X .< Y /\ -.
  E. z e. B ( X .< z /\ z .< Y ) ) ) ) $=
    ( vx.wal vy.tru wcel w3a wbr cv wa wrex wn copab cvrfval 3anass opabbii
    wb eqtrdi breqd 3ad2ant1 df-br wceq breq1 anbi1d rexbidv notbid anbi12d
    cop breq2 anbi2d opelopab2 bitrid 3adant1 bitrd ) FANZGBNZHBNZOGHDPZGHL
    QZBNMQZBNRZVGVHEPZVGCQZEPZVKVHEPZRZCBSZTZRZRZLMUAZPZGHEPZGVKEPZVKHEPZRZ
    CBSZTZRZVCVDVFVTUEVEVCDVSGHVCDVIVJVPOZLMUAVSLABMCDEFIJKUBWHVRLMVIVJVPUC
    UDUFUGUHVDVEVTWGUEVCVTGHUPVSNVDVERWGGHVSUIVQGVHEPZWBVMRZCBSZTZRWGLGHMBB
    VGGUJZVJWIVPWLVGGVHEUKWMVOWKWMVNWJCBWMVLWBVMVGGVKEUKULUMUNUOVHHUJZWIWAW
    LWFVHHGEUQWNWKWEWNWJWDCBWNVMWCWBVHHVKEUQURUMUNUOUSUTVAVB $.
  $}

  ${
    $d B z $.  $d K z $.  $d X z $.  $d Y z $.
    cvrlt.h1 $e |- B = ( Base ` K ) $.
    cvrlt.h2 $e |- .< = ( lt ` K ) $.
    cvrlt.h3 $e |- C = ( <o ` K ) $.
    $( The covers relation implies the less-than relation.  ( upstream
       label cvpss analog.)  (Contributed by NM, 8-Oct-2011.) $)
    cvrlt $p |- ( ( ( K e. A /\ X e. B /\ Y e. B ) /\ X C Y ) -> X .< Y ) $=
    ( vz wcel w3a wbr cv wa wrex wn cvrval simprbda ) EALFBLGBLMFGCNFGDNFKO
    ZDNUAGDNPKBQRABKCDEFGHIJST $.
  $}

  ${
    $d .< z $.  $d B z $.  $d K z $.  $d X z $.  $d Y z $.  $d Z z $.
    cvrnbtwn.h1 $e |- B = ( Base ` K ) $.
    cvrnbtwn.h2 $e |- .< = ( lt ` K ) $.
    cvrnbtwn.h3 $e |- C = ( <o ` K ) $.
    $( There is no element between the two arguments of the covers
       relation.  ( upstream label cvnbtwn analog.)  (Contributed by NM,
       18-Oct-2011.) $)
    cvrnbtwn $p |- ( ( K e. A /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ X C Y ) ->
      -.
  ( X .< Z /\ Z .< Y ) ) $=
    ( vz wcel w3a wbr wa wn cv wrex wb cvrval 3adant3r3 wi wral ralnex wceq
    breq2 breq1 anbi12d notbid rspcv biimtrrid adantld adantl sylbid 3impia
    3ad2ant3 ) EAMZFBMZGBMZHBMZNZFGCOZFHDOZHGDOZPZQZURVBPVCFGDOZFLRZDOZVIGD
    OZPZLBSQZPZVGURUSUTVCVNTVAABLCDEFGIJKUAUBVBVNVGUCZURVAUSVOUTVAVMVGVHVMV
    LQZLBUDVAVGVLLBUEVPVGLHBVIHUFZVLVFVQVJVDVKVEVIHFDUGVIHGDUHUIUJUKULUMUQU
    NUOUP $.
  $}

  ${
    ncvr1.h1 $e |- B = ( Base ` K ) $.
    ncvr1.h2 $e |- .1. = ( 1. ` K ) $.
    ncvr1.h3 $e |- C = ( <o ` K ) $.
    $( No element covers the lattice unity.  (Contributed by NM,
       8-Jul-2013.) $)
    ncvr1 $p |- ( ( K e. OP /\ X e. B ) -> -. .1. C X ) $=
    ( cops wcel wa wbr cplt cfv cple eqid ad2antrr simplr simpr syl31anc wn
    ople1 cpo opposet op1cl pltnle ex mt2d simpll cvrlt mtand ) DIJZEAJZKZC
    EBLZCEDMNZLZUNUQECDONZLZACDUREFURPZGUBUNUQUSUAZUNUQKDUCJZCAJZUMUQVAULVB
    UMUQDUDQULVCUMUQACDFGUEZQULUMUQRUNUQSAUPDURCEFUTUPPZUFTUGUHUNUOKULVCUMU
    OUQULUMUOUIULVCUMUOVDQULUMUORUNUOSIABUPDCEFVEHUJTUK $.
  $}

  ${
    cvrletrN.h1 $e |- B = ( Base ` K ) $.
    cvrletrN.h2 $e |- .<_ = ( le ` K ) $.
    cvrletrN.h3 $e |- .< = ( lt ` K ) $.
    cvrletrN.h4 $e |- C = ( <o ` K ) $.
    $( Property of an element above a covering.  (Contributed by NM,
       7-Dec-2012.)  (New usage is discouraged.) $)
    cvrletrN $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X
      C
  Y /\ Y .<_ Z ) -> X .< Z ) ) $=
    ( cpo wcel w3a wa wbr simpll simplr1 simplr2 simpr cvrlt pltletr adantr
    syl31anc wi mpand expimpd ) DMNZFANZGANZHANZOZPZFGBQZGHEQZFHCQZUNUOPZFG
    CQZUPUQURUIUJUKUOUSUIUMUORUJUKULUIUOSUJUKULUIUOTUNUOUAMABCDFGIKLUBUEUNU
    SUPPUQUFUOACDEFGHIJKUCUDUGUH $.
  $}

  ${
    $d A z $.  $d B z $.  $d K z $.  $d X z $.  $d Y z $.
    cvrval2.h1 $e |- B = ( Base ` K ) $.
    cvrval2.h2 $e |- .<_ = ( le ` K ) $.
    cvrval2.h3 $e |- .< = ( lt ` K ) $.
    cvrval2.h4 $e |- C = ( <o ` K ) $.
    $( Binary relation expressing ` Y ` covers ` X ` .  Definition of
       covers in [Kalmbach] p. 15.  ( upstream label cvbr2 analog.)
       (Contributed by NM, 16-Nov-2011.) $)
    cvrval2 $p |- ( ( K e. A /\ X e. B /\ Y e. B ) -> ( X C Y <-> ( X .< Y /\
      A.
  z e. B ( ( X .< z /\ z .<_ Y ) -> z = Y ) ) ) ) $=
    ( wcel wbr wa wn wral wb anbi2d w3a cv wrex wceq cvrval wne iman anbi2i
    df-ne xchbinxr anass pltval 3com23 3expa bitr4id notbid bitrid ralbidva
    wi ralnex bitrdi 3adant2 bitr4d ) FANZHBNZIBNZUAHIDOHIEOZHCUBZEOZVHIEOZ
    PZCBUCQZPZVGVIVHIGOZPZVHIUDZUSZCBRZPZABCDEFHIJLMUEVDVFVSVMSVEVDVFPZVRVL
    VGVTVRVKQZCBRVLVTVQWACBVQVOVHIUFZPZQVTVHBNZPZWAVQVOVPQZPWCVOVPUGWBWFVOV
    HIUIUHUJWEWCVKWEWCVIVNWBPZPVKVIVNWBUKWEVJWGVIVDVFWDVJWGSZVDWDVFWHABBEFG
    VHIKLULUMUNTUOUPUQURVKCBUTVATVBVC $.
  $}

  ${
    cvrnbtwn2.h1 $e |- B = ( Base ` K ) $.
    cvrnbtwn2.h2 $e |- .<_ = ( le ` K ) $.
    cvrnbtwn2.h3 $e |- .< = ( lt ` K ) $.
    cvrnbtwn2.h4 $e |- C = ( <o ` K ) $.
    $( The covers relation implies no in-betweenness.  ( upstream label
       cvnbtwn2 analog.)  (Contributed by NM, 17-Nov-2011.) $)
    cvrnbtwn2 $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ X C Y )
  -> ( ( X .< Z /\ Z .<_ Y ) <-> Z = Y ) ) $=
    ( cpo wcel w3a wbr wa wi wn 3impia wceq cvrnbtwn 3expia anass wne simpl
    iman wb simpr3 simpr2 pltval syl3anc df-ne anbi2i bitrdi anbi2d bitr4id
    notbid bitr2id sylibd cvrlt 3adant3r3 breq2 syl5ibrcom posref 3ad2antr2
    ex breq1 3adant3 jcad impbid ) DMNZFANZGANZHANZOZFGBPZOZFHCPZHGEPZQZHGU
    AZVLVPVQWAWBRZVLVPQZVQVSHGCPZQZSZWCVLVPVQWGMABCDFGHIKLUBUCWCWAWBSZQZSWD
    WGWAWBUGWDWIWFWDWIVSVTWHQZQWFVSVTWHUDWDWEWJVSWDWEVTHGUEZQZWJWDVLVOVNWEW
    LUHVLVPUFVLVMVNVOUIVLVMVNVOUJMAACDEHGJKUKULWKWHVTHGUMUNUOUPUQURUSUTTVRW
    BVSVTVRVSWBFGCPZVLVPVQWMVLVMVNVQWMRVOVLVMVNOVQWMMABCDFGIKLVAVGVBTHGFCVC
    VDVLVPWBVTRVQWDVTWBGGEPZVLVMVNWNVOADEGIJVEVFHGGEVHVDVIVJVK $.
  $}

  ${
    cvrnbtwn3.h1 $e |- B = ( Base ` K ) $.
    cvrnbtwn3.h2 $e |- .<_ = ( le ` K ) $.
    cvrnbtwn3.h3 $e |- .< = ( lt ` K ) $.
    cvrnbtwn3.h4 $e |- C = ( <o ` K ) $.
    $( The covers relation implies no in-betweenness.  ( upstream label
       cvnbtwn3 analog.)  (Contributed by NM, 4-Nov-2011.) $)
    cvrnbtwn3 $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ X C Y )
  -> ( ( X .<_ Z /\ Z .< Y ) <-> X = Z ) ) $=
    ( cpo wcel w3a wbr wa wn wi 3adant3 cvrnbtwn wb pltval 3adant3r2 anbi1d
    wceq wne notbid an32 df-ne anbi2i bitri notbii iman bitr4i bitrdi mpbid
    posref breq2 syl5ibcom 3ad2antr1 simp1 simp21 simp3 cvrlt syl31anc jcad
    simp22 breq1 impbid ) DMNZFANZGANZHANZOZFGBPZOZFHEPZHGCPZQZFHUFZVQFHCPZ
    VSQZRZVTWASZMABCDFGHIKLUAVQWDVRFHUGZQZVSQZRZWEVQWCWHVQWBWGVSVKVOWBWGUBZ
    VPVKVLVNWJVMMAACDEFHJKUCUDTUEUHWIVTWARZQZRWEWHWLWHVTWFQWLVRWFVSUIWFWKVT
    FHUJUKULUMVTWAUNUOUPUQVQWAVRVSVKVOWAVRSZVPVKVMVLWMVNVKVLQFFEPWAVRADEFIJ
    URFHFEUSUTVATVQFGCPZWAVSVQVKVLVMVPWNVKVOVPVBVKVLVMVNVPVCVKVLVMVNVPVHVKV
    OVPVDMABCDFGIKLVEVFFHGCVIUTVGVJ $.
  $}

  ${
    $d ._|_ x $.  $d ._|_ y $.  $d B x $.  $d B y $.  $d K x $.  $d K y $.
    $d X x $.  $d X y $.  $d Y x $.  $d Y y $.  $d x y $.
    cvrcon3b.h1 $e |- B = ( Base ` K ) $.
    cvrcon3b.h2 $e |- ._|_ = ( oc ` K ) $.
    cvrcon3b.h3 $e |- C = ( <o ` K ) $.
    $( Contraposition law for the covers relation.  ( upstream label cvcon3
       analog.)  (Contributed by NM, 4-Nov-2011.) $)
    cvrcon3b $p |- ( ( K e. OP /\ X e. B /\ Y e. B ) -> ( X C Y <-> ( ._|_ ` Y
      )
  C ( ._|_ ` X ) ) ) $=
    ( vx.wal vy.tru cops wcel cfv wbr wa wb syl3anc anbi12d opoccl w3a cplt
    cv wrex wn eqid opltcon3b simpl1 simpl2 simpr simpl3 wi 3ad2antl1 breq2
    breq1 rspcev ex syl ancomsd sylbid rexlimdva opltcon1b opltcon2b impbid
    wceq notbid cvrval simp1 3adant2 3adant3 3bitr4d ) CLMZEAMZFAMZUAZEFCUB
    NZOZEJUCZVPOZVRFVPOZPZJAUDZUEZPFDNZEDNZVPOZWDKUCZVPOZWGWEVPOZPZKAUDZUEZ
    PZEFBOWDWEBOZVOVQWFWCWLAVPCDEFGVPUFZHUGVOWBWKVOWBWKVOWAWKJAVOVRAMZPZWAV
    RDNZWEVPOZWDWRVPOZPWKWQVSWSVTWTWQVLVMWPVSWSQVLVMVNWPUHZVLVMVNWPUIVOWPUJ
    ZAVPCDEVRGWOHUGRWQVLWPVNVTWTQXAXBVLVMVNWPUKAVPCDVRFGWOHUGRSWQWTWSWKWQWR
    AMZWTWSPZWKULVLVMWPXCVNACDVRGHTUMXCXDWKWJXDKWRAWGWRVEWHWTWIWSWGWRWDVPUN
    WGWRWEVPUOSUPUQURUSUTVAVOWJWBKAVOWGAMZPZWJWGDNZFVPOZEXGVPOZPWBXFWHXHWIX
    IXFVLVNXEWHXHQVLVMVNXEUHZVLVMVNXEUKVOXEUJZAVPCDFWGGWOHVBRXFVLXEVMWIXIQX
    JXKVLVMVNXEUIAVPCDWGEGWOHVCRSXFXIXHWBXFXGAMZXIXHPZWBULVLVMXEXLVNACDWGGH
    TUMXLXMWBWAXMJXGAVRXGVEVSXIVTXHVRXGEVPUNVRXGFVPUOSUPUQURUSUTVAVDVFSLAJB
    VPCEFGWOIVGVOVLWDAMZWEAMZWNWMQVLVMVNVHVLVNXNVMACDFGHTVIVLVMXOVNACDEGHTV
    JLAKBVPCWDWEGWOIVGRVK $.
  $}

  ${
    cvrle.h1 $e |- B = ( Base ` K ) $.
    cvrle.h2 $e |- .<_ = ( le ` K ) $.
    cvrle.h3 $e |- C = ( <o ` K ) $.
    $( The covers relation implies the "less than or equal to" relation.
       (Contributed by NM, 12-Oct-2011.) $)
    cvrle $p |- ( ( ( K e. A /\ X e. B /\ Y e. B ) /\ X C Y ) -> X .<_ Y ) $=
    ( wcel w3a wbr cplt cfv eqid cvrlt wne pltval simprbda syldan ) DAKFBKG
    BKLZFGCMFGDNOZMZFGEMZABCUCDFGHUCPZJQUBUDUEFGRABBUCDEFGIUFSTUA $.
  $}

  ${
    cvrnbtwn4.h1 $e |- B = ( Base ` K ) $.
    cvrnbtwn4.h2 $e |- .<_ = ( le ` K ) $.
    cvrnbtwn4.h3 $e |- C = ( <o ` K ) $.
    $( The covers relation implies no in-betweenness.  Part of proof of
       Lemma 7.5.1 of [MaedaMaeda] p. 31.  ( upstream label cvnbtwn4
       analog.)  (Contributed by NM, 18-Oct-2011.) $)
    cvrnbtwn4 $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ X C Y )
  -> ( ( X .<_ Z /\ Z .<_ Y ) <-> ( X = Z \/ Z = Y ) ) ) $=
    ( cpo wcel w3a wbr wa wceq wn wi wb wne cplt eqid cvrnbtwn iman neanior
    cfv anbi2i an4 bitr3i pltval 3adant3r2 3com23 3adant3r1 anbi12d bitr4id
    wo notbid bitr2id 3adant3 mpbid posref 3ad2antr3 breq1 syl5ibrcom cvrle
    ex 3adant3r3 3impia breq2 jaod syl5ibcom jcad impbid ) CKLZEALZFALZGALZ
    MZEFBNZMZEGDNZGFDNZOZEGPZGFPZUPZVTEGCUAUFZNZGFWGNZOZQZWCWFRZKABWGCEFGHW
    GUBZJUCVNVRWKWLSVSWLWCWFQZOZQVNVROZWKWCWFUDWPWOWJWPWOWAEGTZOZWBGFTZOZOZ
    WJWOWCWQWSOZOXAXBWNWCEGGFUEUGWAWBWQWSUHUIWPWHWRWIWTVNVOVQWHWRSVPKAAWGCD
    EGIWMUJUKVNVPVQWIWTSZVOVNVQVPXCKAAWGCDGFIWMUJULUMUNUOUQURUSUTVTWFWAWBVT
    WDWAWEVTWAWDGGDNZVNVRXDVSVNVOVQXDVPACDGHIVAVBUSZEGGDVCVDVTWAWEEFDNZVNVR
    VSXFVNVOVPVSXFRVQVNVOVPMVSXFKABCDEFHIJVEVFVGVHZGFEDVIVDVJVTWDWBWEVTXFWD
    WBXGEGFDVCVKVTXDWEWBXEGFGDVIVKVJVLVM $.
  $}

  ${
    cvrnle.h1 $e |- B = ( Base ` K ) $.
    cvrnle.h2 $e |- .<_ = ( le ` K ) $.
    cvrnle.h3 $e |- C = ( <o ` K ) $.
    $( The covers relation implies the negation of the converse "less than
       or equal to" relation.  (Contributed by NM, 18-Oct-2011.) $)
    cvrnle $p |- ( ( ( K e. Poset /\ X e. B /\ Y e. B ) /\ X C Y ) -> -. Y .<_
      X
  ) $=
    ( cpo wcel w3a wbr cplt cfv wn eqid cvrlt pltnle syldan ) CJKEAKFAKLEFB
    MEFCNOZMFEDMPJABUACEFGUAQZIRAUACDEFGHUBST $.
  $}

  ${
    cvrne.h1 $e |- B = ( Base ` K ) $.
    cvrne.h2 $e |- C = ( <o ` K ) $.
    $( The covers relation implies inequality.  (Contributed by NM,
       13-Oct-2011.) $)
    cvrne $p |- ( ( ( K e. A /\ X e. B /\ Y e. B ) /\ X C Y ) -> X =/= Y ) $=
    ( wcel w3a wbr cplt cfv wne eqid cvrlt cple pltval simplbda syldan ) DA
    IEBIFBIJZEFCKEFDLMZKZEFNZABCUBDEFGUBOZHPUAUCEFDQMZKUDABBUBDUFEFUFOUERST
    $.
  $}

  ${
    cvrnrefN.h1 $e |- B = ( Base ` K ) $.
    cvrnrefN.h2 $e |- C = ( <o ` K ) $.
    $( The covers relation is not reflexive.  ( upstream label cvnref
       analog.)  (Contributed by NM, 1-Nov-2012.)
       (New usage is discouraged.) $)
    cvrnrefN $p |- ( ( K e. A /\ X e. B ) -> -. X C X ) $=
    ( wcel wa wceq wbr wn eqid wne simpll simplr simpr cvrne syl31anc ex
    necon2bd mpi ) DAHZEBHZIZEEJEECKZLEMUEUFEEUEUFEENZUEUFIUCUDUDUFUGUCUDUF
    OUCUDUFPZUHUEUFQABCDEEFGRSTUAUB $.
  $}

  ${
    cvrcmp.h1 $e |- B = ( Base ` K ) $.
    cvrcmp.h2 $e |- .<_ = ( le ` K ) $.
    cvrcmp.h3 $e |- C = ( <o ` K ) $.
    $( If two lattice elements that cover a third are comparable, then they
       are equal.  (Contributed by NM, 6-Feb-2012.) $)
    cvrcmp $p |- ( ( K e. Poset /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ ( Z C X /\
      Z
  C Y ) ) -> ( X .<_ Y <-> X = Y ) ) $=
    ( cpo wcel w3a wbr wa wceq wne simpl1 simpl23 syl31anc simpl21 cvrne wo
    simpl3l wi cvrle simpr wb simpl22 simpl3r cvrnbtwn4 mpbi2and neor sylib
    syl131anc mpd ex simp1 simp21 posref syl2anc breq2 syl5ibcom impbid ) C
    KLZEALZFALZGALZMZGEBNZGFBNZOZMZEFDNZEFPZVMVNVOVMVNOZGEQZVOVPVEVHVFVJVQV
    EVIVLVNRZVFVGVHVEVLVNSZVFVGVHVEVLVNUAZVJVKVEVIVNUDZKABCGEHJUBTVPGEPVOUC
    ZVQVOUEVPGEDNZVNWBVPVEVHVFVJWCVRVSVTWAKABCDGEHIJUFTVMVNUGVPVEVHVGVFVKWC
    VNOWBUHVRVSVFVGVHVEVLVNUIVTVJVKVEVIVNUJABCDGFEHIJUKUOULVOGEUMUNUPUQVMEE
    DNZVOVNVMVEVFWDVEVIVLURVEVFVGVHVLUSACDEHIUTVAEFEDVBVCVD $.
  $}

  ${
    cvrcmp2.h1 $e |- B = ( Base ` K ) $.
    cvrcmp2.h2 $e |- .<_ = ( le ` K ) $.
    cvrcmp2.h3 $e |- C = ( <o ` K ) $.
    $( If two lattice elements covered by a third are comparable, then they
       are equal.  (Contributed by NM, 20-Jun-2012.) $)
    cvrcmp2 $p |- ( ( K e. OP /\ ( X e. B /\ Y e. B /\ Z e. B ) /\ ( X C Z /\ Y
      C
  Z ) ) -> ( X .<_ Y <-> X = Y ) ) $=
    ( wcel w3a wbr wa cfv wceq wb opoccl syl2anc cvrcon3b cops coc 3ad2ant1
    cpo opposet simp1 simp22 eqid simp21 simp23 3adant3r2 3adant3r1 anbi12d
    biimp3a ancomd cvrcmp syl131anc oplecon3b syl3anc opcon3b 3bitr4d ) CUA
    KZEAKZFAKZGAKZLZEGBMZFGBMZNZLZFCUBOZOZEVKOZDMZVLVMPZEFDMZEFPZVJCUDKZVLA
    KZVMAKZGVKOZAKZWAVLBMZWAVMBMZNVNVOQVBVFVRVICUEUCVJVBVDVSVBVFVIUFZVBVCVD
    VEVIUGZACVKFHVKUHZRSVJVBVCVTWEVBVCVDVEVIUIZACVKEHWGRSVJVBVEWBWEVBVCVDVE
    VIUJACVKGHWGRSVJWDWCVBVFVIWDWCNVBVFNVGWDVHWCVBVCVEVGWDQVDABCVKEGHWGJTUK
    VBVDVEVHWCQVCABCVKFGHWGJTULUMUNUOABCDVLVMWAHIJUPUQVJVBVCVDVPVNQWEWHWFAC
    DVKEFHIWGURUSVJVBVCVDVQVOQWEWHWFACVKEFHWGUTUSVA $.
  $}

  ${
    $d .0. p $.  $d B p $.  $d B x $.  $d C p $.  $d K p $.  $d K x $.
    $d p x $.
    pats.h1 $e |- B = ( Base ` K ) $.
    pats.h2 $e |- .0. = ( 0. ` K ) $.
    pats.h3 $e |- C = ( <o ` K ) $.
    pats.h4 $e |- A = ( Atoms ` K ) $.
    $( The set of atoms in a poset.  (Contributed by NM, 18-Sep-2011.) $)
    pats $p |- ( K e. D -> A = { x e. B | .0. C x } ) $=
    ( vp wcel wbr cfv cp0 ccvr cbs fveq2 eqtr4di cvv cv crab wceq elex catm
    breqd breq1d bitrd rabeqbidv df-ats fvexi rabex fvmpt eqtrid syl ) FEMF
    UAMZBGAUBZDNZACUCZUDFEUEUQBFUFOUTKLFLUBZPOZURVAQOZNZAVAROZUCUTUAUFVAFUD
    ZVDUSAVECVFVEFROCVAFRSHTVFVDVBURDNUSVFVCDVBURVFVCFQODVAFQSJTUGVFVBGURDV
    FVBFPOGVAFPSITUHUIUJLAUKUSACCFRHULUMUNUOUP $.
  $}

  ${
    $d .0. x $.  $d B x $.  $d C x $.  $d K x $.  $d P x $.
    isat.h1 $e |- B = ( Base ` K ) $.
    isat.h2 $e |- .0. = ( 0. ` K ) $.
    isat.h3 $e |- C = ( <o ` K ) $.
    isat.h4 $e |- A = ( Atoms ` K ) $.
    $( The predicate "is an atom".  ( upstream label ela analog.)
       (Contributed by NM, 18-Sep-2011.) $)
    isat $p |- ( K e. D -> ( P e. A <-> ( P e. B /\ .0. C P ) ) ) $=
    ( vx.wal wcel cv wbr crab wa pats eleq2d breq2 elrab bitrdi ) FDMZEAMEG
    LNZCOZLBPZMEBMGECOZQUCAUFELABCDFGHIJKRSUEUGLEBUDEGCTUAUB $.
  $}

  ${
    isat2.h1 $e |- B = ( Base ` K ) $.
    isat2.h2 $e |- .0. = ( 0. ` K ) $.
    isat2.h3 $e |- C = ( <o ` K ) $.
    isat2.h4 $e |- A = ( Atoms ` K ) $.
    $( The predicate "is an atom".  ( upstream label elatcv0 analog.)
       (Contributed by NM, 18-Jun-2012.) $)
    isat2 $p |- ( ( K e. D /\ P e. B ) -> ( P e. A <-> .0. C P ) ) $=
    ( wcel wbr isat baibd ) FDLEALEBLGECMABCDEFGHIJKNO $.
  $}

  ${
    atcvr0.h1 $e |- .0. = ( 0. ` K ) $.
    atcvr0.h2 $e |- C = ( <o ` K ) $.
    atcvr0.h3 $e |- A = ( Atoms ` K ) $.
    $( An atom covers zero.  ( upstream label atcv0 analog.)  (Contributed
       by NM, 4-Nov-2011.) $)
    atcvr0 $p |- ( ( K e. D /\ P e. A ) -> .0. C P ) $=
    ( wcel cbs cfv wbr eqid isat simplbda ) ECJDAJDEKLZJFDBMAQBCDEFQNGHIOP
    $.
  $}

  ${
    atbase.h1 $e |- B = ( Base ` K ) $.
    atbase.h2 $e |- A = ( Atoms ` K ) $.
    $( An atom is a member of the lattice base set (i.e. a lattice
       element).  ( upstream label atelch analog.)  (Contributed by NM,
       10-Oct-2011.) $)
    atbase $p |- ( P e. A -> P e. B ) $=
    ( cvv wcel catm cfv c0 wceq n0i eqeq1i sylnib fvprc nsyl2 cp0 ccvr eqid
    wbr isat simprbda mpancom ) DGHZCAHZCBHZUFDIJZKLZUEUFAKLUIACMAUHKFNODIP
    QUEUFUGDRJZCDSJZUAABUKGCDUJEUJTUKTFUBUCUD $.
  $}

  ${
    $d A x $.  $d B x $.
    atssbase.h1 $e |- B = ( Base ` K ) $.
    atssbase.h2 $e |- A = ( Atoms ` K ) $.
    $( The set of atoms is a subset of the base set.  ( upstream label
       atssch analog.)  (Contributed by NM, 21-Oct-2011.) $)
    atssbase $p |- A C_ B $=
    ( vx.wal cv atbase ssriv ) FABABFGCDEHI $.
  $}

  ${
    0ltat.h1 $e |- .0. = ( 0. ` K ) $.
    0ltat.h2 $e |- .< = ( lt ` K ) $.
    0ltat.h3 $e |- A = ( Atoms ` K ) $.
    $( An atom is greater than zero.  (Contributed by NM, 4-Jul-2012.) $)
    0ltat $p |- ( ( K e. OP /\ P e. A ) -> .0. .< P ) $=
    ( cops wcel wa cbs cfv ccvr wbr simpl eqid op0cl adantr atbase syl31anc
    adantl atcvr0 cvrlt ) DIJZBAJZKUEEDLMZJZBUGJZEBDNMZOEBCOUEUFPUEUHUFUGDE
    UGQZFRSUFUIUEAUGBDUKHTUBAUJIBDEFUJQZHUCIUGUJCDEBUKGULUDUA $.
  $}

  ${
    leatb.h1 $e |- B = ( Base ` K ) $.
    leatb.h2 $e |- .<_ = ( le ` K ) $.
    leatb.h3 $e |- .0. = ( 0. ` K ) $.
    leatb.h4 $e |- A = ( Atoms ` K ) $.
    $( A poset element less than or equal to an atom equals either zero or
       the atom.  ( upstream label atss analog.)  (Contributed by NM,
       17-Nov-2011.) $)
    leatb $p |- ( ( K e. OP /\ X e. B /\ P e. A ) -> ( X .<_ P <-> ( X = P \/ X
      =
  .0. ) ) ) $=
    ( cops wcel w3a wbr wceq wo wa op0le bitrdi 3adant3 cpo ccvr wb opposet
    biantrurd 3ad2ant1 op0cl atbase id 3anim123i 3com23 eqid atcvr0 3adant2
    cfv cvrnbtwn4 syl3anc eqcom orbi1i bitrd orcom ) DLMZFBMZCAMZNZFCEOZFGP
    ZFCPZQZVIVHQVFVGGFEOZVGRZVJVFVKVGVCVDVKVEBDEFGHIJSUAUFVFVLGFPZVIQZVJVFD
    UBMZGBMZCBMZVDNZGCDUCUPZOZVLVNUDVCVDVOVEDUEUGVCVEVDVRVCVPVEVQVDVDBDGHJU
    HABCDHKUIVDUJUKULVCVEVTVDAVSLCDGJVSUMZKUNUOBVSDEGCFHIWAUQURVMVHVIGFUSUT
    TVAVHVIVBT $.
  $}

  ${
    leat.h1 $e |- B = ( Base ` K ) $.
    leat.h2 $e |- .<_ = ( le ` K ) $.
    leat.h3 $e |- .0. = ( 0. ` K ) $.
    leat.h4 $e |- A = ( Atoms ` K ) $.
    $( A poset element less than or equal to an atom equals either zero or
       the atom.  (Contributed by NM, 15-Oct-2013.) $)
    leat $p |- ( ( ( K e. OP /\ X e. B /\ P e. A ) /\ X .<_ P ) -> ( X = P \/ X
      =
  .0. ) ) $=
    ( cops wcel w3a wbr wceq wo leatb biimpa ) DLMFBMCAMNFCEOFCPFGPQABCDEFG
    HIJKRS $.
  $}

  ${
    leat2.h1 $e |- B = ( Base ` K ) $.
    leat2.h2 $e |- .<_ = ( le ` K ) $.
    leat2.h3 $e |- .0. = ( 0. ` K ) $.
    leat2.h4 $e |- A = ( Atoms ` K ) $.
    $( A nonzero poset element less than or equal to an atom equals the
       atom.  (Contributed by NM, 6-Mar-2013.) $)
    leat2 $p |- ( ( ( K e. OP /\ X e. B /\ P e. A ) /\ ( X =/= .0. /\ X .<_ P )
      )
  -> X = P ) $=
    ( cops wcel w3a wne wbr wceq wi wo leatb orcom neor bitri bitrdi biimpd
    com23 imp32 ) DLMFBMCAMNZFGOZFCEPZFCQZUHUJUIUKUHUJUIUKRZUHUJUKFGQZSZULA
    BCDEFGHIJKTUNUMUKSULUKUMUAUKFGUBUCUDUEUFUG $.
  $}

  ${
    leat3.h1 $e |- B = ( Base ` K ) $.
    leat3.h2 $e |- .<_ = ( le ` K ) $.
    leat3.h3 $e |- .0. = ( 0. ` K ) $.
    leat3.h4 $e |- A = ( Atoms ` K ) $.
    $( A poset element less than or equal to an atom is either an atom or
       zero.  (Contributed by NM, 2-Dec-2012.) $)
    leat3 $p |- ( ( ( K e. OP /\ X e. B /\ P e. A ) /\ X .<_ P ) -> ( X e. A \/
      X
  = .0. ) ) $=
    ( cops wcel w3a wbr wa wceq wo leat wi simpl3 eleq1a syl orim1d mpd ) D
    LMZFBMZCAMZNFCEOZPZFCQZFGQZRFAMZULRABCDEFGHIJKSUJUKUMULUJUHUKUMTUFUGUHU
    IUACAFUBUCUDUE $.
  $}

  ${
    meetat.h1 $e |- B = ( Base ` K ) $.
    meetat.h2 $e |- ./\ = ( meet ` K ) $.
    meetat.h3 $e |- .0. = ( 0. ` K ) $.
    meetat.h4 $e |- A = ( Atoms ` K ) $.
    $( The meet of any element with an atom is either the atom or zero.
       (Contributed by NM, 28-Aug-2012.) $)
    meetat $p |- ( ( K e. OL /\ X e. B /\ P e. A ) -> ( ( X ./\ P ) = P \/ ( X
  ./\ P ) = .0. ) ) $=
    ( col wcel w3a co cple cfv wceq 3ad2ant1 syl3anc clat ollat simp2 simp3
    wbr wo atbase syl eqid latmle2 cops wb olop latmcl leatb mpbid ) DLMZFB
    MZCAMZNZFCEOZCDPQZUEZVACRVAGRUFZUTDUAMZURCBMZVCUQURVEUSDUBSZUQURUSUCZUT
    USVFUQURUSUDZABCDHKUGUHZBDVBEFCHVBUIZIUJTUTDUKMZVABMZUSVCVDULUQURVLUSDU
    MSUTVEURVFVMVGVHVJBDEFCHIUNTVIABCDVBVAGHVKJKUOTUP $.
  $}

  ${
    meetat2.h1 $e |- B = ( Base ` K ) $.
    meetat2.h2 $e |- ./\ = ( meet ` K ) $.
    meetat2.h3 $e |- .0. = ( 0. ` K ) $.
    meetat2.h4 $e |- A = ( Atoms ` K ) $.
    $( The meet of any element with an atom is either the atom or zero.
       (Contributed by NM, 30-Aug-2012.) $)
    meetat2 $p |- ( ( K e. OL /\ X e. B /\ P e. A ) -> ( ( X ./\ P ) e. A \/ (
      X
  ./\ P ) = .0. ) ) $=
    ( col wcel w3a co wceq wo meetat wi eleq1a 3ad2ant3 orim1d mpd ) DLMZFB
    MZCAMZNZFCEOZCPZUHGPZQUHAMZUJQABCDEFGHIJKRUGUIUKUJUFUDUIUKSUECAUHTUAUBU
    C $.
  $}

  ${
    $d k p $.  $d k x $.  $d p x $.
    $( Define the class of atomic lattices, in which every nonzero element
       is greater than or equal to an atom.  We also ensure the existence
       of a lattice zero, since a lattice by itself may not have a zero.
       (Contributed by NM, 18-Sep-2011.)  (Revised by NM, 14-Sep-2018.) $)
    df-atl $a |- AtLat = { k e. Lat | ( ( Base ` k ) e. dom ( glb ` k ) /\ A. x
  e. ( Base ` k ) ( x =/= ( 0. ` k ) -> E. p e. ( Atoms ` k ) p ( le ` k ) x )
  ) } $.
  $}

  ${
    $d .0. k $.  $d .<_ k $.  $d A k $.  $d A y $.  $d B k $.  $d B x $.
    $d G k $.  $d K k $.  $d K x $.  $d K y $.  $d k x $.  $d k y $.
    $d x y $.
    isatl.h1 $e |- B = ( Base ` K ) $.
    isatl.h2 $e |- G = ( glb ` K ) $.
    isatl.h3 $e |- .<_ = ( le ` K ) $.
    isatl.h4 $e |- .0. = ( 0. ` K ) $.
    isatl.h5 $e |- A = ( Atoms ` K ) $.
    $( The predicate "is an atomic lattice".  Every nonzero element is less
       than or equal to an atom.  (Contributed by NM, 18-Sep-2011.)
       (Revised by NM, 14-Sep-2018.) $)
    isatl $p |- ( K e. AtLat <-> ( K e. Lat /\ B e. dom G /\ A. x e. B ( x =/=
  .0. -> E. y e. A y .<_ x ) ) ) $=
    ( vk wcel cv wa cfv fveq2 eqtr4di cal clat cdm wne wbr wrex wi wral w3a
    cbs cglb cp0 cple catm dmeqd eleq12d neeq2d rexeqbidv imbi12d raleqbidv
    wceq breqd anbi12d df-atl elrab2 3anass bitr4i ) FUAOFUBOZCEUCZOZAPZHUD
    ZDPZVKGUEZDBUFZUGZACUHZQZQVHVJVQUINPZUJRZVSUKRZUCZOZVKVSULRZUDZVMVKVSUM
    RZUEZDVSUNRZUFZUGZAVTUHZQVRNFUBUAVSFVAZWCVJWKVQWLVTCWBVIWLVTFUJRCVSFUJS
    ITZWLWAEWLWAFUKREVSFUKSJTUOUPWLWJVPAVTCWMWLWEVLWIVOWLWDHVKWLWDFULRHVSFU
    LSLTUQWLWGVNDWHBWLWHFUNRBVSFUNSMTWLWFGVMVKWLWFFUMRGVSFUMSKTVBURUSUTVCAN
    DVDVEVHVJVQVFVG $.
  $}

  ${
    $d K p $.  $d K x $.  $d p x $.
    $( An atomic lattice is a lattice.  (Contributed by NM,
       21-Oct-2011.) $)
    atllat $p |- ( K e. AtLat -> K e. Lat ) $=
    ( vx.wal vp cal wcel clat cbs cfv cglb cdm cv cp0 wne cple catm wrex wi
    wbr wral eqid isatl simp1bi ) ADEAFEAGHZAIHZJEBKZALHZMCKUEANHZRCAOHZPQB
    UCSBUHUCCUDAUGUFUCTUDTUGTUFTUHTUAUB $.
  $}

  ${
    $( An atomic lattice is a poset.  (Contributed by NM, 5-Nov-2012.) $)
    atlpos $p |- ( K e. AtLat -> K e. Poset ) $=
    ( cal wcel clat cpo atllat latpos syl ) ABCADCAECAFAGH $.
  $}

  ${
    $d B x $.  $d B y $.  $d K x $.  $d K y $.  $d x y $.
    atl0dm.h1 $e |- B = ( Base ` K ) $.
    atl0dm.h2 $e |- U = ( lub ` K ) $.
    atl0dm.h3 $e |- G = ( glb ` K ) $.
    $( Condition necessary for zero element to exist.  (Contributed by NM,
       14-Sep-2018.) $)
    atl0dm $p |- ( K e. AtLat -> B e. dom G ) $=
    ( vx.wal vy.tru cal wcel clat cdm cv cp0 cfv wne cple wbr eqid wi isatl
    catm wrex wral simp2bi ) DJKDLKACMKHNZDOPZQINUGDRPZSIDUCPZUDUAHAUEHUJAI
    CDUIUHEGUITUHTUJTUBUF $.
  $}

  ${
    atl0cl.h1 $e |- B = ( Base ` K ) $.
    atl0cl.h2 $e |- .0. = ( 0. ` K ) $.
    $( An atomic lattice has a zero element.  We can use this in place of
       ~ op0cl for lattices without orthocomplements.  (Contributed by NM,
       5-Nov-2012.) $)
    atl0cl $p |- ( K e. AtLat -> .0. e. B ) $=
    ( cal wcel cglb cfv eqid p0val id club atl0dm glbcl eqeltrd ) BFGZCABHI
    ZIAARBFCDRJZEKQAARBFDSQLABMIZRBDTJSNOP $.
  $}

  ${
    atl0le.h1 $e |- B = ( Base ` K ) $.
    atl0le.h2 $e |- .<_ = ( le ` K ) $.
    atl0le.h3 $e |- .0. = ( 0. ` K ) $.
    $( Orthoposet zero is less than or equal to any element.  ( upstream
       label ch0le analog.)  (Contributed by NM, 12-Oct-2011.) $)
    atl0le $p |- ( ( K e. AtLat /\ X e. B ) -> .0. .<_ X ) $=
    ( cal wcel wa cglb cfv eqid simpl simpr cdm club atl0dm adantr p0le ) B
    IJZDAJZKABLMZBCIDEFUDNZGHUBUCOUBUCPUBAUDQJUCABRMZUDBFUFNUESTUA $.
  $}

  ${
    atlle0.h1 $e |- B = ( Base ` K ) $.
    atlle0.h2 $e |- .<_ = ( le ` K ) $.
    atlle0.h3 $e |- .0. = ( 0. ` K ) $.
    $( An element less than or equal to zero equals zero.  ( upstream label
       chle0 analog.)  (Contributed by NM, 21-Oct-2011.) $)
    atlle0 $p |- ( ( K e. AtLat /\ X e. B ) -> ( X .<_ .0. <-> X = .0. ) ) $=
    ( cal wcel wa wbr wceq atl0le biantrud cpo wb atlpos adantr simpr bitrd
    atl0cl posasymb syl3anc ) BIJZDAJZKZDECLZUHEDCLZKZDEMZUGUIUHABCDEFGHNOU
    GBPJZUFEAJZUJUKQUEULUFBRSUEUFTUEUMUFABEFHUBSABCDEFGUCUDUA $.
  $}

  ${
    atlltn0.h1 $e |- B = ( Base ` K ) $.
    atlltn0.h2 $e |- .< = ( lt ` K ) $.
    atlltn0.h3 $e |- .0. = ( 0. ` K ) $.
    $( A lattice element greater than zero is nonzero.  (Contributed by NM,
       1-Jun-2012.) $)
    atlltn0 $p |- ( ( K e. AtLat /\ X e. B ) -> ( .0. .< X <-> X =/= .0. ) ) $=
    ( cal wcel wa wbr cple cfv wne wb simpl atl0cl adantr simpr eqid pltval
    syl3anc necom atl0le biantrurd bitr2id bitrd ) CIJZDAJZKZEDBLZEDCMNZLZE
    DOZKZDEOZUKUIEAJZUJULUPPUIUJQUIURUJACEFHRSUIUJTIAABCUMEDUMUAZGUBUCUQUOU
    KUPDEUDUKUNUOACUMDEFUSHUEUFUGUH $.
  $}

  ${
    $d .0. x $.  $d B x $.  $d K x $.  $d P x $.
    isat3.h1 $e |- B = ( Base ` K ) $.
    isat3.h2 $e |- .<_ = ( le ` K ) $.
    isat3.h3 $e |- .0. = ( 0. ` K ) $.
    isat3.h4 $e |- A = ( Atoms ` K ) $.
    $( The predicate "is an atom".  ( upstream label elat2 analog.)
       (Contributed by NM, 27-Apr-2014.) $)
    isat3 $p |- ( K e. AtLat -> ( P e. A <-> ( P e. B /\ P =/= .0. /\ A. x e. B
      (
  x .<_ P -> ( x = P \/ x = .0. ) ) ) ) ) $=
    ( cal wcel wne wbr wceq wo wi wral wa cv w3a ccvr cfv eqid isat cplt wb
    simpl atl0cl adantr simpr cvrval2 syl3anc atlltn0 adantlr imbi1d imbi2d
    impexp bi2.04 bitri orcom neor imbi2i 3bitr4g ralbidva anbi12d pm5.32da
    bitr2d bitr4d 3anass bitr4di ) ELMZDBMZDCMZDGNZAUAZDFOZVQDPZVQGPZQZRZAC
    SZTZTZVOVPWCUBVMVNVOGDEUCUDZOZTWEBCWFLDEGHJWFUEZKUFVMVOWDWGVMVOTZWGGDEU
    GUDZOZGVQWJOZVRTVSRZACSZTZWDWIVMGCMZVOWGWOUHVMVOUIVMWPVOCEGHJUJUKVMVOUL
    LCAWFWJEFGDHIWJUEZWHUMUNWIWKVPWNWCCWJEDGHWQJUOWIWMWBACWIVQCMZTZVRWLVSRZ
    RZVRVQGNZVSRZRWMWBWSWTXCVRWSWLXBVSVMWRWLXBUHVOCWJEVQGHWQJUOUPUQURWMWLVR
    VSRRXAWLVRVSUSWLVRVSUTVAWAXCVRWAVTVSQXCVSVTVBVSVQGVCVAVDVEVFVGVIVHVJVOV
    PWCVKVL $.
  $}

  ${
    $d .0. x $.  $d K x $.  $d P x $.
    atn0.h1 $e |- .0. = ( 0. ` K ) $.
    atn0.h2 $e |- A = ( Atoms ` K ) $.
    $( An atom is not zero.  ( upstream label atne0 analog.)  (Contributed
       by NM, 5-Nov-2012.) $)
    atn0 $p |- ( ( K e. AtLat /\ P e. A ) -> P =/= .0. ) $=
    ( vx.wal cal wcel wne cbs cfv cv cple wbr wceq wo wi wral eqid biimtrdi
    w3a isat3 simp2 imp ) CHIZBAIZBDJZUFUGBCKLZIZUHGMZBCNLZOUKBPUKDPQRGUISZ
    UBUHGAUIBCULDUITULTEFUCUJUHUMUDUAUE $.
  $}

  ${
    atnle0.h1 $e |- .<_ = ( le ` K ) $.
    atnle0.h2 $e |- .0. = ( 0. ` K ) $.
    atnle0.h3 $e |- A = ( Atoms ` K ) $.
    $( An atom is not less than or equal to zero.  (Contributed by NM,
       17-Oct-2011.) $)
    atnle0 $p |- ( ( K e. AtLat /\ P e. A ) -> -. P .<_ .0. ) $=
    ( cal wcel wa cpo cbs cfv ccvr wbr wn atlpos adantr eqid atl0cl atbase
    adantl atcvr0 cvrnle syl31anc ) CIJZBAJZKCLJZECMNZJZBUJJZEBCONZPBEDPQUG
    UIUHCRSUGUKUHUJCEUJTZGUASUHULUGAUJBCUNHUBUCAUMIBCEGUMTZHUDUJUMCDEBUNFUO
    UEUF $.
  $}

  ${
    atlen0.h1 $e |- B = ( Base ` K ) $.
    atlen0.h2 $e |- .<_ = ( le ` K ) $.
    atlen0.h3 $e |- .0. = ( 0. ` K ) $.
    atlen0.h4 $e |- A = ( Atoms ` K ) $.
    $( A lattice element is nonzero if an atom is under it.  (Contributed
       by NM, 26-May-2012.) $)
    atlen0 $p |- ( ( ( K e. AtLat /\ X e. B /\ P e. A ) /\ P .<_ X ) -> X =/=
      .0.
  ) $=
    ( cal wcel w3a wbr wa cplt cfv syl eqid wne simpl1 atl0cl simpl2 simpl3
    3jca ccvr atbase atcvr0 syl2anc cvrlt syl31anc simpr cpo atlpos pltletr
    wi syl13anc mp2and pltne sylc necomd ) DLMZFBMZCAMZNZCFEOZPZGFVHVCGBMZV
    DNGFDQRZOZGFUAVHVCVIVDVCVDVEVGUBZVHVCVIVLBDGHJUCSZVCVDVEVGUDZUFVHGCVJOZ
    VGVKVHVCVICBMZGCDUGRZOZVOVLVMVHVEVPVCVDVEVGUEZABCDHKUHSZVHVCVEVRVLVSAVQ
    LCDGJVQTZKUIUJLBVQVJDGCHVJTZWAUKULVFVGUMVHDUNMZVIVPVDVOVGPVKUQVHVCWCVLD
    UOSVMVTVNBVJDEGCFHIWBUPURUSLBBVJDGFWBUTVAVB $.
  $}

  ${
    atcmp.h1 $e |- .<_ = ( le ` K ) $.
    atcmp.h2 $e |- A = ( Atoms ` K ) $.
    $( If two atoms are comparable, they are equal.  ( upstream label
       atsseq analog.)  (Contributed by NM, 13-Oct-2011.) $)
    atcmp $p |- ( ( K e. AtLat /\ P e. A /\ Q e. A ) -> ( P .<_ Q <-> P = Q ) )
  $=
    ( cal wcel w3a cpo cbs cfv cp0 ccvr wbr 3ad2ant1 eqid atbase atcvr0 wb
    wceq atlpos 3ad2ant2 3ad2ant3 atl0cl 3adant3 3adant2 cvrcmp syl132anc )
    DHIZBAIZCAIZJDKIZBDLMZIZCUOIZDNMZUOIZURBDOMZPZURCUTPZBCEPBCUBUAUKULUNUM
    DUCQULUKUPUMAUOBDUORZGSUDUMUKUQULAUOCDVCGSUEUKULUSUMUODURVCURRZUFQUKULV
    AUMAUTHBDURVDUTRZGTUGUKUMVBULAUTHCDURVDVEGTUHUOUTDEBCURVCFVEUIUJ $.
  $}

  ${
    atncmp.h1 $e |- .<_ = ( le ` K ) $.
    atncmp.h2 $e |- A = ( Atoms ` K ) $.
    $( Frequently-used variation of ~ atcmp .  (Contributed by NM,
       29-Jun-2012.) $)
    atncmp $p |- ( ( K e. AtLat /\ P e. A /\ Q e. A ) -> ( -. P .<_ Q <-> P =/=
      Q
  ) ) $=
    ( cal wcel w3a wbr atcmp necon3bbid ) DHIBAICAIJBCEKBCABCDEFGLM $.
  $}

  ${
    atnlt.h1 $e |- .< = ( lt ` K ) $.
    atnlt.h2 $e |- A = ( Atoms ` K ) $.
    $( Two atoms cannot satisfy the less than relation.  (Contributed by
       NM, 7-Feb-2012.) $)
    atnlt $p |- ( ( K e. AtLat /\ P e. A /\ Q e. A ) -> -. P .< Q ) $=
    ( cal wcel w3a wbr wceq pltirr 3adant3 breq2 notbid syl5ibcom cple cfv
    wn eqid pltle atcmp sylibd necon3ad pm2.61dne ) EHIZBAIZCAIZJZBCDKZTZBC
    UJBBDKZTZBCLZULUGUHUNUIHADEBFMNUOUMUKBCBDOPQUJUKBCUJUKBCERSZKUOHAADEUPB
    CUPUAZFUBABCEUPUQGUCUDUEUF $.
  $}

  ${
    atcvreq0.h1 $e |- B = ( Base ` K ) $.
    atcvreq0.h2 $e |- .<_ = ( le ` K ) $.
    atcvreq0.h3 $e |- .0. = ( 0. ` K ) $.
    atcvreq0.h4 $e |- C = ( <o ` K ) $.
    atcvreq0.h5 $e |- A = ( Atoms ` K ) $.
    $( An element covered by an atom must be zero.  ( upstream label
       atcveq0 analog.)  (Contributed by NM, 4-Nov-2011.) $)
    atcvreq0 $p |- ( ( K e. AtLat /\ X e. B /\ P e. A ) -> ( X C P <-> X = .0.
      )
  ) $=
    ( cal wcel wbr wceq wa cfv adantr cple cplt atl0le 3adant3 atbase cvrlt
    w3a eqid syl3anl3 cpo wb atlpos 3ad2ant1 atl0cl 3ad2ant3 simpl2 3adant2
    atcvr0 cvrnbtwn3 syl131anc mpbi2and eqcomd ex breq1 syl5ibrcom impbid )
    ENOZGBOZDAOZUGZGDCPZGHQZVJVKVLVJVKRZHGVMHGEUASZPZGDEUBSZPZHGQZVJVOVKVGV
    HVOVIBEVNGHIVNUHZKUCUDTVIVGVHDBOZVKVQABDEIMUEZNBCVPEGDIVPUHZLUFUIVMEUJO
    ZHBOZVTVHHDCPZVOVQRVRUKVJWCVKVGVHWCVIEULUMTVJWDVKVGVHWDVIBEHIKUNUMTVJVT
    VKVIVGVTVHWAUOTVGVHVIVKUPVJWEVKVGVIWEVHACNDEHKLMURUQZTBCVPEVNHDGIVSWBLU
    SUTVAVBVCVJVKVLWEWFGHDCVDVEVF $.
  $}

  ${
    atncvrN.h1 $e |- C = ( <o ` K ) $.
    atncvrN.h2 $e |- A = ( Atoms ` K ) $.
    $( Two atoms cannot satisfy the covering relation.  (Contributed by NM,
       7-Feb-2012.)  (New usage is discouraged.) $)
    atncvrN $p |- ( ( K e. AtLat /\ P e. A /\ Q e. A ) -> -. P C Q ) $=
    ( cal wcel w3a wbr wn cp0 cfv wne eqid atn0 3adant3 cbs wceq wb syl3an2
    atbase cple atcvreq0 necon3bbid mpbird ) EHIZCAIZDAIZJZCDBKZLCEMNZOZUHU
    IUNUJACEUMUMPZGQRUKULCUMUIUHCESNZIUJULCUMTUAAUPCEUPPZGUCAUPBDEEUDNZCUMU
    QURPUOFGUEUBUFUG $.
  $}

  ${
    $d .0. x $.  $d .<_ x $.  $d A x $.  $d A y $.  $d B x $.  $d K x $.
    $d K y $.  $d X x $.  $d X y $.  $d x y $.
    atlex.h1 $e |- B = ( Base ` K ) $.
    atlex.h2 $e |- .<_ = ( le ` K ) $.
    atlex.h3 $e |- .0. = ( 0. ` K ) $.
    atlex.h4 $e |- A = ( Atoms ` K ) $.
    $( Every nonzero element of an atomic lattice is greater than or equal
       to an atom.  ( upstream label hatomic analog.)  (Contributed by NM,
       21-Oct-2011.) $)
    atlex $p |- ( ( K e. AtLat /\ X e. B /\ X =/= .0. ) -> E. y e. A y .<_ X )
      $=
    ( vx.wal cal wcel wne cv wbr wrex wi wral clat cglb cfv eqid isatl wceq
    cdm simp3bi neeq1 breq2 rexbidv imbi12d rspccv syl 3imp ) DMNZFBNZFGOZC
    PZFEQZCARZUPLPZGOZUSVBEQZCARZSZLBTZUQURVASZSUPDUANBDUBUCZUGNVGLABCVIDEG
    HVIUDIJKUEUHVFVHLFBVBFUFZVCURVEVAVBFGUIVJVDUTCAVBFUSEUJUKULUMUNUO $.
  $}

  ${
    $d ./\ y $.  $d .0. y $.  $d .<_ y $.  $d A y $.  $d B y $.  $d K y $.
    $d P y $.  $d X y $.
    atnle.h1 $e |- B = ( Base ` K ) $.
    atnle.h2 $e |- .<_ = ( le ` K ) $.
    atnle.h3 $e |- ./\ = ( meet ` K ) $.
    atnle.h4 $e |- .0. = ( 0. ` K ) $.
    atnle.h5 $e |- A = ( Atoms ` K ) $.
    $( Two ways of expressing "an atom is not less than or equal to a
       lattice element."  ( upstream label atnssm0 analog.)  (Contributed
       by NM, 5-Nov-2012.) $)
    atnle $p |- ( ( K e. AtLat /\ P e. A /\ X e. B ) -> ( -. P .<_ X <-> ( P
      ./\
  X ) = .0. ) ) $=
    ( vy.tru wcel wbr wceq wa syl3anc wi cal w3a wn co wne wrex simpl1 clat
    cv atllat 3ad2ant1 atbase 3ad2ant2 simp3 latmcl adantr simpr syl adantl
    atlex simpl2 simpl3 latlem12 syl13anc atcmp breq1 biimtrdi impd sylbird
    wb biimpd adantlr rexlimdva mpd necon1bd atn0 3adant3 latleeqm1 biimpcd
    ex eqeq1 sylbid necon3ad mpid impbid ) DUAOZCAOZGBOZUBZCGEPZUCZCGFUDZHQ
    ZWIWJWLHWIWLHUEZWJWIWNRZNUIZWLEPZNAUFZWJWOWFWLBOZWNWRWFWGWHWNUGWIWSWNWI
    DUHOZCBOZWHWSWFWGWTWHDUJZUKZWGWFXAWHABCDIMULZUMZWFWGWHUNZBDFCGIKUOSUPWI
    WNUQABNDEWLHIJLMUTSWOWQWJNAWIWPAOZWQWJTWNWIXGRZWQWPCEPZWPGEPZRZWJXHWTWP
    BOZXAWHXKWQVJXHWFWTWFWGWHXGUGZXBURXGXLWIABWPDIMULUSXHWGXAWFWGWHXGVAZXDU
    RWFWGWHXGVBBDEFWPCGIJKVCVDXHXIXJWJXHXIWPCQZXJWJTXHWFXGWGXIXOVJXMWIXGUQX
    NAWPCDEJMVESXOXJWJWPCGEVFVKVGVHVIVLVMVNVTVOWIWMCHUEZWKWFWGXPWHACDHLMVPV
    QWIWMXPWKTWIWMRZWJCHXQWJWLCQZCHQZWIWJXRVJZWMWIWTXAWHXTXCXEXFBDEFCGIJKVR
    SUPWMXRXSTWIXRWMXSWLCHWAVSUSWBWCVTWDWE $.
  $}

  ${
    atnem0.h1 $e |- ./\ = ( meet ` K ) $.
    atnem0.h2 $e |- .0. = ( 0. ` K ) $.
    atnem0.h3 $e |- A = ( Atoms ` K ) $.
    $( The meet of distinct atoms is zero.  ( upstream label atnemeq0
       analog.)  (Contributed by NM, 5-Nov-2012.) $)
    atnem0 $p |- ( ( K e. AtLat /\ P e. A /\ Q e. A ) -> ( P =/= Q <-> ( P ./\
      Q
  ) = .0. ) ) $=
    ( cal wcel w3a cple cfv wbr wn wne co wceq eqid atncmp cbs atbase atnle
    wb syl3an3 bitr3d ) DJKZBAKZCAKZLBCDMNZOPZBCQBCERFSZABCDUKUKTZIUAUJUHUI
    CDUBNZKULUMUEAUOCDUOTZIUCAUOBDUKECFUPUNGHIUDUFUG $.
  $}

  ${
    $d .1. x $.  $d .<_ x $.  $d .<_ y $.  $d A x $.  $d A y $.  $d B x $.
    $d B y $.  $d K x $.  $d X x $.  $d X y $.  $d x y $.
    atlatmstc.h1 $e |- B = ( Base ` K ) $.
    atlatmstc.h2 $e |- .<_ = ( le ` K ) $.
    atlatmstc.h3 $e |- .1. = ( lub ` K ) $.
    atlatmstc.h4 $e |- A = ( Atoms ` K ) $.
    $( An atomic, complete, orthomodular lattice is atomistic i.e. every
       element is the join of the atoms under it.  See remark before
       Proposition 1 in [Kalmbach] p. 140; also remark in
       [BeltramettiCassinelli] p. 98.  ( upstream label hatomistici
       analog.)  (Contributed by NM, 5-Nov-2012.) $)
    atlatmstc $p |- ( ( ( K e. OML /\ K e. CLat /\ K e. AtLat ) /\ X e. B ) ->
      (
  .1. ` { y e. A | y .<_ X } ) = X ) $=
    ( vx.wal wcel wa wbr cfv wceq wss adantr wb coml ccla cal w3a crab cmee
    cv coc co cp0 simpl2 ssrab2 atssbase rabss2 ax-mp lubss mp3an23 syl cpo
    3ad2ant3 simpl simpr lubid sylan breqtrd wrex wn wi breq1 elrab simpll2
    atlpos sstri mp3an3 sylancom ex biimtrrid expdimp wne simpll3 eqid atn0
    lubel simpl3 atllat atbase adantl clatlubcl sylancl simpl1 omlop opoccl
    clat cops syl2anc latlem12 syl13anc opnoncon breq2d ople0 syl2an 3bitrd
    biimpa expr necon3ad mpd imnan sylib simplr mtbid nrexdv latmcl syl3anc
    syld atlex necon1bd omllaw3 mp2and ) EUAMZEUBMZEUCMZUDZGBMZNZCUGZGFOZCA
    UEZDPZGFOZGYHEUHPZPZEUFPZUIZEUJPZQZYHGQZYDYHYFCBUEZDPZGFYDXTYHYRFOZXSXT
    YAYCUKZXTYQBRYGYQRZYSYFCBULABRUUAABEHKUMZYFCABUNUOBYGYQDEFHIJUPUQURYBEU
    SMZYCYRGQYAXSUUCXTEVLUTUUCYCNBCDEFGHIJUUCYCVAUUCYCVBVCVDVEYDLUGZYMFOZLA
    VFZVGYOYDUUELAYDUUDAMZNZUUDGFOZUUDYKFOZNZUUEUUHUUIUUJVGZVHUUKVGUUHUUIUU
    DYHFOZUULYDUUGUUIUUMUUGUUINUUDYGMZYDUUMYFUUICUUDAYEUUDGFVIVJYDUUNUUMYDU
    UNXTUUMXSXTYAYCUUNVKXTUUNYGBRZUUMYGABYFCAULUUBVMZBYGDEFUUDHIJWCVNVOVPVQ
    VRUUHUUMUULUUHUUMNZUUDYNVSZUULUUHUURUUMYDUUGYAUURXSXTYAYCUUGVTAUUDEYNYN
    WAZKWBVOSUUQUUJUUDYNUUHUUMUUJUUDYNQZUUHUUMUUJNZUUTUUHUVAUUDYHYKYLUIZFOZ
    UUDYNFOZUUTUUHEWMMZUUDBMZYHBMZYKBMZUVAUVCTYDUVEUUGYDYAUVEXSXTYAYCWDEWEU
    RZSZUUGUVFYDABUUDEHKWFZWGZYDUVGUUGYDXTUUOUVGYTUUPBYGDEHJWHWIZSYDUVHUUGY
    DEWNMZUVGUVHYDXSUVNXSXTYAYCWJZEWKURZUVMBEYJYHHYJWAZWLWOZSZBEFYLUUDYHYKH
    IYLWAZWPWQYDUVCUVDTUUGYDUVBYNUUDFYDUVNUVGUVBYNQUVPUVMBEYLYJYHYNHUVQUVTU
    USWRWOWSSYDUVNUVFUVDUUTTUUGUVPUVKBEFUUDYNHIUUSWTXAXBXCXDXEXFVPXNUUIUUJX
    GXHUUHUVEUVFYCUVHUUKUUETUVJUVLYBYCUUGXIUVSBEFYLUUDGYKHIUVTWPWQXJXKYDUUF
    YMYNYDYMYNVSZUUFYDUWANYAYMBMZUWAUUFXSXTYAYCUWAVTYDUWBUWAYDUVEYCUVHUWBUV
    IYBYCVBZUVRBEYLGYKHUVTXLXMSYDUWAVBABLEFYMYNHIUUSKXOXMVPXPXFYDXSUVGYCYIY
    ONYPVHUVOUVMUWCBEFYLYJYHGYNHIUVTUVQUUSXQXMXR $.
  $}

  ${
    $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.  $d Y p $.
    atlatle.h1 $e |- B = ( Base ` K ) $.
    atlatle.h2 $e |- .<_ = ( le ` K ) $.
    atlatle.h3 $e |- A = ( Atoms ` K ) $.
    $( The ordering of two Hilbert lattice elements is determined by the
       atoms under them.  ( upstream label chrelat3 analog.)  (Contributed
       by NM, 5-Nov-2012.) $)
    atlatle $p |- ( ( ( K e. OML /\ K e. CLat /\ K e. AtLat ) /\ X e. B /\ Y e.
      B
  ) -> ( X .<_ Y <-> A. p e. A ( p .<_ X -> p .<_ Y ) ) ) $=
    ( wcel w3a wbr wi wa crab wss cfv wceq atlatmstc coml ccla cal wral cpo
    simpl13 atlpos syl atbase adantl simpl2 simpl3 postr syl13anc ralrimdva
    expcomd ss2rab club simpl12 ssrab2 atssbase sstri lubss mp3an2 sylancom
    cv eqid ex 3adant3 3adant2 breq12d sylibd biimtrrid impbid ) CUAKZCUBKZ
    CUCKZLZEBKZFBKZLZEFDMZGVFZEDMZWCFDMZNZGAUDZWAWBWFGAWAWCAKZOZWDWBWEWICUE
    KZWCBKZVSVTWDWBOWENWIVQWJVOVPVQVSVTWHUFCUGUHWHWKWAABWCCHJUIUJVRVSVTWHUK
    VRVSVTWHULBCDWCEFHIUMUNUPUOWGWDGAPZWEGAPZQZWAWBWDWEGAUQWAWNWLCURRZRZWMW
    ORZDMZWBWAWNWRWAWNVPWRVOVPVQVSVTWNUSVPWMBQWNWRWMABWEGAUTABCHJVAVBBWLWMW
    OCDHIWOVGZVCVDVEVHWAWPEWQFDVRVSWPESVTABGWOCDEHIWSJTVIVRVTWQFSVSABGWOCDF
    HIWSJTVJVKVLVMVN $.
  $}

  ${
    $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.  $d Y p $.
    atlrelat1.h1 $e |- B = ( Base ` K ) $.
    atlrelat1.h2 $e |- .<_ = ( le ` K ) $.
    atlrelat1.h3 $e |- .< = ( lt ` K ) $.
    atlrelat1.h4 $e |- A = ( Atoms ` K ) $.
    $( An atomistic lattice with 0 is relatively atomic.  Part of Lemma 7.2
       of [MaedaMaeda] p. 30.  ( upstream label chpssati , with ` /\ `
       swapped, analog.)  (Contributed by NM, 4-Dec-2011.) $)
    atlrelat1 $p |- ( ( ( K e. OML /\ K e. CLat /\ K e. AtLat ) /\ X e. B /\ Y
      e.
  B ) -> ( X .< Y -> E. p e. A ( -. p .<_ X /\ p .<_ Y ) ) ) $=
    ( coml wcel w3a wbr wn wa wi wral ccla cal cv wrex simp13 atlpos pltnle
    cpo syl ex syld3an1 iman ancom xchbinx ralbii wb atlatle 3com23 biimprd
    biimtrrid con3d dfrex2 imbitrrdi syld ) DMNZDUANZDUBNZOZFBNZGBNZOZFGCPZ
    GFEPZQZHUCZFEPZQZVOGEPZRZHAUDZDUHNZVIVHVJVLVNSVKVGWAVEVFVGVIVJUEDUFUIWA
    VIVJOVLVNBCDEFGIJKUGUJUKVKVNVSQZHATZQVTVKWCVMWCVRVPSZHATZVKVMWDWBHAWDVR
    VQRVSVRVPULVRVQUMUNUOVKVMWEVHVJVIVMWEUPABDEGFHIJLUQURUSUTVAVSHAVBVCVD
    $.
  $}

  ${
    $d a b $.  $d a c $.  $d a k $.  $d b c $.  $d b k $.  $d c k $.
$( Define the class of lattices with the covering property. $)
$(
    df-cvlat $a |- CvLat = { l e. AtLat | A. a e. ( Base ` l )
       A. p e. ( Atoms ` l ) ( ( a ( meet ` l ) p ) = ( 0. ` l )
          -> a ( <o ` l ) ( a ( join ` l ) p ) ) } $.
    $)
    $( Define the class of atomic lattices with the covering property.
       (This is actually the exchange property, but they are equivalent.
       The literature usually uses the covering property terminology.)
       (Contributed by NM, 5-Nov-2012.) $)
    df-cvlat $a |- CvLat = { k e. AtLat | A. a e. ( Atoms ` k ) A. b e. ( Atoms
      `
  k ) A. c e. ( Base ` k ) ( ( -. a ( le ` k ) c /\ a ( le ` k ) ( c ( join ` k
  ) b ) ) -> b ( le ` k ) ( c ( join ` k ) a ) ) } $.
  $}

  ${
    $d .<_ k $.  $d .\/ k $.  $d A k $.  $d A p $.  $d A q $.  $d B k $.
    $d B x $.  $d K k $.  $d K p $.  $d K q $.  $d K x $.  $d k p $.
    $d k q $.  $d k x $.  $d p q $.  $d p x $.  $d q x $.
    iscvlat.h1 $e |- B = ( Base ` K ) $.
    iscvlat.h2 $e |- .<_ = ( le ` K ) $.
    iscvlat.h3 $e |- .\/ = ( join ` K ) $.
    iscvlat.h4 $e |- A = ( Atoms ` K ) $.
$(
  @{
    @d l y A @.  @d l x B @.  @d l C @.  @d l .\/ @.  @d l x y K @.
    @d l ./\ @.  @d l .0. @.
    iscvlat.1 @e |- B = ( Base ` K ) @.
    iscvlat.2 @e |- .\/ = ( join ` K ) @.
    iscvlat.3 @e |- ./\ = ( meet ` K ) @.
    iscvlat.4 @e |- .0. = ( 0. ` K ) @.
    iscvlat.5 @e |- C = ( <o ` K ) @.
    iscvlat.6 @e |- A = ( Atoms ` K ) @.
    @( The predicate "is a lattice with the covering property". @)
    iscvlat @p |- ( K e. CvLat <-> ( K e. AtLat
      /\ A. x e. B A. y e. A ( ( x ./\ y ) = .0. -> x C ( x .\/ y ) ) ) ) @=
      ( vl cv cmee cfv co cp0 wceq cjn ccvr wbr wi catm wral cbs cal clc fveq2
      eqtr4di oveqd eqeq12d wb breq syl breq2d bitrd imbi12d raleqbidv
      df-cvlat elrab2 ) AQZBQZPQZRSZTZVGUASZUBZVEVEVFVGUCSZTZVGUDSZUEZUFZBVGUGS
      ZUHZAVGUISZUHVEVFHTZIUBZVEVEVFFTZEUEZUFZBCUHZADUHPGUJUKVGGUBZVRWEAVSDWFVS
      GUISDVGGUIULJUMWFVPWDBVQCWFVQGUGSCVGGUGULOUMWFVKWAVOWCWFVIVTVJIWFVHHVEVFW
      FVHGRSHVGGRULLUMUNWFVJGUASIVGGUAULMUMUOWFVOVEVMEUEZWCWFVNEUBVOWGUPWFVNGUD
      SEVGGUDULNUMVEVMVNEUQURWFVMWBVEEWFVLFVEVFWFVLGUCSFVGGUCULKUMUNUSUTVAVBVBB
      APVCVD @.
      @( [18-Sep-2011] @)
  @}

  @{
    @d y A @.  @d x y B @.  @d x y K @.
    iscvlati.0 @e |- K e. AtLat @.
    iscvlati.1 @e |- B = ( Base ` K ) @.
    iscvlati.2 @e |- .\/ = ( join ` K ) @.
    iscvlati.3 @e |- ./\ = ( meet ` K ) @.
    iscvlati.4 @e |- .0. = ( 0. ` K ) @.
    iscvlati.5 @e |- C = ( <o ` K ) @.
    iscvlati.6 @e |- A = ( Atoms ` K ) @.
    iscvlati.7 @e |- ( ( x e. B /\ y e. A /\ ( x ./\ y ) = .0. )
                          -> x C ( x .\/ y ) ) @.
    @( Properties that a lattice with the covering property. @)
    iscvlati @p |- K e. CvLat @=
      ( clc wcel cal cv co wceq wbr wi wral iscvlat 3expia rgen2 mpbir2anOLD )
      GRS
      GTSAUAZBUAZHUBIUCZUKUKULFUBEUDZUEZBCUFADUFABCDEFGHIKLMNOPUGJUOABDCUKDSULC
      SUMUNQUHUIUJ @.
      @( [18-Sep-2011] @)
  @}
  $)
    $( The predicate "is an atomic lattice with the covering (or exchange)
       property".  (Contributed by NM, 5-Nov-2012.) $)
    iscvlat $p |- ( K e. CvLat <-> ( K e. AtLat /\ A. p e. A A. q e. A A. x e.
      B
  ( ( -. p .<_ x /\ p .<_ ( x .\/ q ) ) -> q .<_ ( x .\/ p ) ) ) ) $=
    ( vk cv cfv wbr co wral fveq2 eqtr4di cple wn cjn cbs catm cal clc wceq
    wa breqd notbid eqidd oveqd breq123d anbi12d imbi12d raleqbidv df-cvlat
    wi elrab2 ) HNZANZMNZUAOZPZUBZVAVBGNZVCUCOZQZVDPZUIZVGVBVAVHQZVDPZUSZAV
    CUDOZRZGVCUEOZRZHVQRVAVBFPZUBZVAVBVGDQZFPZUIZVGVBVADQZFPZUSZACRZGBRZHBR
    MEUFUGVCEUHZVRWHHVQBWIVQEUEOBVCEUESLTZWIVPWGGVQBWJWIVNWFAVOCWIVOEUDOCVC
    EUDSITWIVKWCVMWEWIVFVTVJWBWIVEVSWIVDFVAVBWIVDEUAOFVCEUASJTZUJUKWIVAVAVI
    WAVDFWIVAULWKWIVHDVBVGWIVHEUCODVCEUCSKTZUMUNUOWIVGVGVLWDVDFWIVGULWKWIVH
    DVBVAWLUMUNUPUQUQUQMHGAURUT $.
  $}

  ${
    $d A p $.  $d A q $.  $d A x $.  $d B x $.  $d K p $.  $d K q $.
    $d K x $.  $d p q $.  $d p x $.  $d q x $.
    iscvlat2N.h1 $e |- B = ( Base ` K ) $.
    iscvlat2N.h2 $e |- .<_ = ( le ` K ) $.
    iscvlat2N.h3 $e |- .\/ = ( join ` K ) $.
    iscvlat2N.h4 $e |- ./\ = ( meet ` K ) $.
    iscvlat2N.h5 $e |- .0. = ( 0. ` K ) $.
    iscvlat2N.h6 $e |- A = ( Atoms ` K ) $.
    $( The predicate "is an atomic lattice with the covering (or exchange)
       property".  (Contributed by NM, 5-Nov-2012.)
       (New usage is discouraged.) $)
    iscvlat2N $p |- ( K e. CvLat <-> ( K e. AtLat /\ A. p e. A A. q e. A A. x
      e.
  B ( ( ( p ./\ x ) = .0. /\ p .<_ ( x .\/ q ) ) -> q .<_ ( x .\/ p ) ) ) ) $=
    ( wcel cv wa wral clc cal wn co wi wceq iscvlat wb simpll simplrl simpr
    wbr atnle syl3anc anbi1d imbi1d ralbidva 2ralbidva pm5.32i bitri ) EUAQ
    EUBQZJRZARZFULUCZVBVCIRZDUDFULZSZVEVCVBDUDFULZUEZACTZIBTJBTZSVAVBVCGUDH
    UFZVFSZVHUEZACTZIBTJBTZSABCDEFIJKLMPUGVAVKVPVAVJVOJBBIVAVBBQZVEBQZSZSZV
    IVNACVTVCCQZSZVGVMVHWBVDVLVFWBVAVQWAVDVLUHVAVSWAUIVAVQVRWAUJVTWAUKBCVBE
    FGVCHKLNOPUMUNUOUPUQURUSUT $.
  $}

  ${
    $d K p $.  $d K q $.  $d K x $.  $d p q $.  $d p x $.  $d q x $.
    $( An atomic lattice with the covering property is an atomic lattice.
       (Contributed by NM, 5-Nov-2012.) $)
    cvlatl $p |- ( K e. CvLat -> K e. AtLat ) $=
    ( vp vx.wal vq clc wcel cal cv cple cfv wbr wn cjn co wa wral catm eqid
    wi cbs iscvlat simplbi ) AEFAGFBHZCHZAIJZKLUCUDDHZAMJZNUEKOUFUDUCUGNUEK
    SCATJZPDAQJZPBUIPCUIUHUGAUEDBUHRUERUGRUIRUAUB $.
  $}

  ${
    $( An atomic lattice with the covering property is a lattice.
       (Contributed by NM, 5-Nov-2012.) $)
    cvllat $p |- ( K e. CvLat -> K e. Lat ) $=
    ( clc wcel cal clat cvlatl atllat syl ) ABCADCAECAFAGH $.
  $}

  ${
    $( An atomic lattice with the covering property is a poset.
       (Contributed by NM, 5-Nov-2012.)  (New usage is discouraged.) $)
    cvlposN $p |- ( K e. CvLat -> K e. Poset ) $=
    ( clc wcel clat cpo cvllat latpos syl ) ABCADCAECAFAGH $.
  $}

  ${
    $d .<_ p $.  $d .<_ q $.  $d .<_ x $.  $d .\/ p $.  $d .\/ q $.
    $d .\/ x $.  $d A p $.  $d A q $.  $d B p $.  $d B q $.  $d B x $.
    $d K p $.  $d K q $.  $d K x $.  $d P p $.  $d P q $.  $d P x $.
    $d Q q $.  $d Q x $.  $d X x $.  $d p q $.  $d p x $.  $d q x $.
    cvlexch1.h1 $e |- B = ( Base ` K ) $.
    cvlexch1.h2 $e |- .<_ = ( le ` K ) $.
    cvlexch1.h3 $e |- .\/ = ( join ` K ) $.
    cvlexch1.h4 $e |- A = ( Atoms ` K ) $.
    $( An atomic covering lattice has the exchange property.  (Contributed
       by NM, 6-Nov-2011.) $)
    cvlexch1 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ X e. B ) /\ -. P .<_
      X
  ) -> ( P .<_ ( X .\/ Q ) -> Q .<_ ( X .\/ P ) ) ) $=
    ( vp vx.wal vq wcel wbr co wi wa clc w3a wn cv wral cal iscvlat simprbi
    wceq breq1 notbid anbi12d oveq2 breq2d imbi12d anbi2d breq2 oveq1 mpan9
    rspc3v exp4b 3imp ) FUAPZCAPDAPHBPUBZCHGQZUCZCHDERZGQZDHCERZGQZSVCVDVFV
    HVJVCMUDZNUDZGQZUCZVKVLOUDZERZGQZTZVOVLVKERZGQZSZNBUEOAUEMAUEZVDVFVHTZV
    JSZVCFUFPWBNABEFGOMIJKLUGUHWAWDCVLGQZUCZCVPGQZTZVOVLCERZGQZSWFCVLDERZGQ
    ZTZDWIGQZSMCDONHAABVKCUIZVRWHVTWJWOVNWFVQWGWOVMWEVKCVLGUJUKVKCVPGUJULWO
    VSWIVOGVKCVLEUMUNUOVODUIZWHWMWJWNWPWGWLWFWPVPWKCGVODVLEUMUNUPVODWIGUJUO
    VLHUIZWMWCWNVJWQWFVFWLVHWQWEVEVLHCGUQUKWQWKVGCGVLHDEURUNULWQWIVIDGVLHCE
    URUNUOUTUSVAVB $.
  $}

  ${
    cvlexch2.h1 $e |- B = ( Base ` K ) $.
    cvlexch2.h2 $e |- .<_ = ( le ` K ) $.
    cvlexch2.h3 $e |- .\/ = ( join ` K ) $.
    cvlexch2.h4 $e |- A = ( Atoms ` K ) $.
    $( An atomic covering lattice has the exchange property.  (Contributed
       by NM, 6-May-2012.) $)
    cvlexch2 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ X e. B ) /\ -. P .<_
      X
  ) -> ( P .<_ ( Q .\/ X ) -> Q .<_ ( P .\/ X ) ) ) $=
    ( wcel w3a wbr co wceq atbase syl latjcom clc wn cvlexch1 clat 3ad2ant1
    cvllat simp22 simp23 syl3anc breq2d simp21 3imtr4d ) FUAMZCAMZDAMZHBMZN
    ZCHGOUBZNZCHDEPZGODHCEPZGOCDHEPZGODCHEPZGOABCDEFGHIJKLUCUSVBUTCGUSFUDMZ
    DBMZUPVBUTQUMUQVDURFUFUEZUSUOVEUMUNUOUPURUGABDFILRSUMUNUOUPURUHZBEFDHIK
    TUIUJUSVCVADGUSVDCBMZUPVCVAQVFUSUNVHUMUNUOUPURUKABCFILRSVGBEFCHIKTUIUJU
    L $.
  $}

  ${
    cvlexchb1.h1 $e |- B = ( Base ` K ) $.
    cvlexchb1.h2 $e |- .<_ = ( le ` K ) $.
    cvlexchb1.h3 $e |- .\/ = ( join ` K ) $.
    cvlexchb1.h4 $e |- A = ( Atoms ` K ) $.
    $( An atomic covering lattice has the exchange property.  (Contributed
       by NM, 16-Nov-2011.) $)
    cvlexchb1 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ X e. B ) /\ -. P
      .<_
  X ) -> ( P .<_ ( X .\/ Q ) <-> ( X .\/ P ) = ( X .\/ Q ) ) ) $=
    ( wcel wbr wa adantr syl3anc 3adant3 wb mpbi2and clc w3a wn wceq cvllat
    co clat simpr3 simpr2 atbase syl latlej1 simpr simpr1 latjle12 syl13anc
    latjcl cvlexch1 imp latasymb ex wi latlej2 breq2 syl5ibcom impbid ) FUA
    MZCAMZDAMZHBMZUBZCHGNUCZUBZCHDEUFZGNZHCEUFZVNUDZVMVOVQVMVOOZVPVNGNZVNVP
    GNZVQVRHVNGNZVOVSVMWAVOVGVKWAVLVGVKOZFUGMZVJDBMZWAVGWCVKFUEPZVGVHVIVJUH
    ZWBVIWDVGVHVIVJUIABDFILUJUKZBEFGHDIJKULQRPVMVOUMVMWAVOOVSSZVOVGVKWHVLWB
    WCVJCBMZVNBMZWHWEWFWBVHWIVGVHVIVJUNABCFILUJUKZWBWCVJWDWJWEWFWGBEFHDIKUQ
    QZBEFGHCVNIJKUOUPRPTVRHVPGNZDVPGNZVTVMWMVOVGVKWMVLWBWCVJWIWMWEWFWKBEFGH
    CIJKULQRPVMVOWNABCDEFGHIJKLURUSVMWMWNOVTSZVOVGVKWOVLWBWCVJWDVPBMZWOWEWF
    WGWBWCVJWIWPWEWFWKBEFHCIKUQQZBEFGHDVPIJKUOUPRPTVMVSVTOVQSZVOVGVKWRVLWBW
    CWPWJWRWEWQWLBFGVPVNIJUTQRPTVAVGVKVQVOVBVLWBCVPGNZVQVOWBWCVJWIWSWEWFWKB
    EFGHCIJKVCQVPVNCGVDVERVF $.
  $}

  ${
    cvlexchb2.h1 $e |- B = ( Base ` K ) $.
    cvlexchb2.h2 $e |- .<_ = ( le ` K ) $.
    cvlexchb2.h3 $e |- .\/ = ( join ` K ) $.
    cvlexchb2.h4 $e |- A = ( Atoms ` K ) $.
    $( An atomic covering lattice has the exchange property.  (Contributed
       by NM, 22-Jun-2012.) $)
    cvlexchb2 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ X e. B ) /\ -. P
      .<_
  X ) -> ( P .<_ ( Q .\/ X ) <-> ( P .\/ X ) = ( Q .\/ X ) ) ) $=
    ( wcel w3a wbr co wceq atbase syl latjcom clc cvlexchb1 cvllat 3ad2ant1
    wn clat simp22 simp23 syl3anc breq2d simp21 eqeq12d 3bitr4d ) FUAMZCAMZ
    DAMZHBMZNZCHGOUEZNZCHDEPZGOHCEPZVAQCDHEPZGOCHEPZVCQABCDEFGHIJKLUBUTVCVA
    CGUTFUFMZDBMZUQVCVAQUNURVEUSFUCUDZUTUPVFUNUOUPUQUSUGABDFILRSUNUOUPUQUSU
    HZBEFDHIKTUIZUJUTVDVBVCVAUTVECBMZUQVDVBQVGUTUOVJUNUOUPUQUSUKABCFILRSVHB
    EFCHIKTUIVIULUM $.
  $}

  ${
    cvlexch3.h1 $e |- B = ( Base ` K ) $.
    cvlexch3.h2 $e |- .<_ = ( le ` K ) $.
    cvlexch3.h3 $e |- .\/ = ( join ` K ) $.
    cvlexch3.h4 $e |- ./\ = ( meet ` K ) $.
    cvlexch3.h5 $e |- .0. = ( 0. ` K ) $.
    cvlexch3.h6 $e |- A = ( Atoms ` K ) $.
    $( An atomic covering lattice has the exchange property.  ( upstream
       label atexch analog.)  (Contributed by NM, 5-Nov-2012.) $)
    cvlexch3 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ X e. B ) /\ ( P ./\
      X
  ) = .0. ) -> ( P .<_ ( X .\/ Q ) -> Q .<_ ( X .\/ P ) ) ) $=
    ( clc wcel co wbr w3a wi wa wn cal wb cvlatl adantr simpr1 simpr3 atnle
    wceq syl3anc cvlexch1 3expia sylbird 3impia ) FQRZCARZDARZIBRZUAZCIHSJU
    LZCIDESGTDICESGTUBZURVBUCZVCCIGTUDZVDVEFUERZUSVAVFVCUFURVGVBFUGUHURUSUT
    VAUIURUSUTVAUJABCFGHIJKLNOPUKUMURVBVFVDABCDEFGIKLMPUNUOUPUQ $.
  $}

  ${
    cvlexch4N.h1 $e |- B = ( Base ` K ) $.
    cvlexch4N.h2 $e |- .<_ = ( le ` K ) $.
    cvlexch4N.h3 $e |- .\/ = ( join ` K ) $.
    cvlexch4N.h4 $e |- ./\ = ( meet ` K ) $.
    cvlexch4N.h5 $e |- .0. = ( 0. ` K ) $.
    cvlexch4N.h6 $e |- A = ( Atoms ` K ) $.
    $( An atomic covering lattice has the exchange property.  Part of
       Definition 7.8 of [MaedaMaeda] p. 32.  (Contributed by NM,
       5-Nov-2012.)  (New usage is discouraged.) $)
    cvlexch4N $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ X e. B ) /\ ( P ./\
      X
  ) = .0. ) -> ( P .<_ ( X .\/ Q ) <-> ( X .\/ P ) = ( X .\/ Q ) ) ) $=
    ( wcel co wceq wbr clc w3a wb wa wn cvlatl adantr simpr1 simpr3 syl3anc
    cal atnle cvlexchb1 3expia sylbird 3impia ) FUAQZCAQZDAQZIBQZUBZCIHRJSZ
    CIDERZGTICERVCSUCZUQVAUDZVBCIGTUEZVDVEFUKQZURUTVFVBUCUQVGVAFUFUGUQURUSU
    TUHUQURUSUTUIABCFGHIJKLNOPULUJUQVAVFVDABCDEFGIKLMPUMUNUOUP $.
  $}

  ${
    cvlatexchb1.h1 $e |- .<_ = ( le ` K ) $.
    cvlatexchb1.h2 $e |- .\/ = ( join ` K ) $.
    cvlatexchb1.h3 $e |- A = ( Atoms ` K ) $.
    $( A version of ~ cvlexchb1 for atoms.  (Contributed by NM,
       5-Nov-2012.) $)
    cvlatexchb1 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/=
      R
  ) -> ( P .<_ ( R .\/ Q ) <-> ( R .\/ P ) = ( R .\/ Q ) ) ) $=
    ( clc wcel w3a wne co wbr wceq wb wa wn cal cvlatl adantr simpr1 simpr3
    atncmp syl3anc cbs cfv wi eqid atbase cvlexchb1 3expia syl3anr3 sylbird
    3impia ) FKLZBALZCALZDALZMZBDNZBDCEOZGPDBEOVDQRZURVBSZVCBDGPTZVEVFFUALZ
    USVAVGVCRURVHVBFUBUCURUSUTVAUDURUSUTVAUEABDFGHJUFUGVAUSURUTDFUHUIZLZVGV
    EUJAVIDFVIUKZJULURUSUTVJMVGVEAVIBCEFGDVKHIJUMUNUOUPUQ $.
  $}

  ${
    cvlatexchb2.h1 $e |- .<_ = ( le ` K ) $.
    cvlatexchb2.h2 $e |- .\/ = ( join ` K ) $.
    cvlatexchb2.h3 $e |- A = ( Atoms ` K ) $.
    $( A version of ~ cvlexchb2 for atoms.  (Contributed by NM,
       5-Nov-2012.) $)
    cvlatexchb2 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/=
      R
  ) -> ( P .<_ ( Q .\/ R ) <-> ( P .\/ R ) = ( Q .\/ R ) ) ) $=
    ( clc wcel w3a co wbr wceq atbase syl latjcom syl3anc wne clat 3ad2ant1
    cvlatexchb1 cbs cvllat simp22 eqid simp23 breq2d simp21 eqeq12d 3bitr4d
    cfv ) FKLZBALZCALZDALZMZBDUAZMZBDCENZGODBENZVBPBCDENZGOBDENZVDPABCDEFGH
    IJUDVAVDVBBGVAFUBLZCFUEUNZLZDVGLZVDVBPUOUSVFUTFUFUCZVAUQVHUOUPUQURUTUGA
    VGCFVGUHZJQRVAURVIUOUPUQURUTUIAVGDFVKJQRZVGEFCDVKISTZUJVAVEVCVDVBVAVFBV
    GLZVIVEVCPVJVAUPVNUOUPUQURUTUKAVGBFVKJQRVLVGEFBDVKISTVMULUM $.
  $}

  ${
    cvlatexch1.h1 $e |- .<_ = ( le ` K ) $.
    cvlatexch1.h2 $e |- .\/ = ( join ` K ) $.
    cvlatexch1.h3 $e |- A = ( Atoms ` K ) $.
    $( Atom exchange property.  (Contributed by NM, 5-Nov-2012.) $)
    cvlatexch1 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/=
      R
  ) -> ( P .<_ ( R .\/ Q ) -> Q .<_ ( R .\/ P ) ) ) $=
    ( clc wcel w3a wne co wbr wceq cvlatexchb1 atbase syl clat cbs 3ad2ant1
    cfv cvllat simp23 eqid simp22 latlej2 syl3anc breq2 syl5ibrcom sylbid )
    FKLZBALZCALZDALZMZBDNZMZBDCEOZGPDBEOZVAQZCVBGPZABCDEFGHIJRUTVDVCCVAGPZU
    TFUALZDFUBUDZLZCVGLZVEUNURVFUSFUEUCUTUQVHUNUOUPUQUSUFAVGDFVGUGZJSTUTUPV
    IUNUOUPUQUSUHAVGCFVJJSTVGEFGDCVJHIUIUJVBVACGUKULUM $.
  $}

  ${
    cvlatexch2.h1 $e |- .<_ = ( le ` K ) $.
    cvlatexch2.h2 $e |- .\/ = ( join ` K ) $.
    cvlatexch2.h3 $e |- A = ( Atoms ` K ) $.
    $( Atom exchange property.  (Contributed by NM, 5-Nov-2012.) $)
    cvlatexch2 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/=
      R
  ) -> ( P .<_ ( Q .\/ R ) -> Q .<_ ( P .\/ R ) ) ) $=
    ( wcel w3a co wbr wceq atbase syl latjcom syl3anc breq2d clc cvlatexch1
    wne clat cbs cfv cvllat 3ad2ant1 simp22 eqid simp23 simp21 3imtr4d ) FU
    AKZBAKZCAKZDAKZLZBDUCZLZBDCEMZGNCDBEMZGNBCDEMZGNCBDEMZGNABCDEFGHIJUBUTV
    CVABGUTFUDKZCFUEUFZKZDVFKZVCVAOUNURVEUSFUGUHZUTUPVGUNUOUPUQUSUIAVFCFVFU
    JZJPQUTUQVHUNUOUPUQUSUKAVFDFVJJPQZVFEFCDVJIRSTUTVDVBCGUTVEBVFKZVHVDVBOV
    IUTUOVLUNUOUPUQUSULAVFBFVJJPQVKVFEFBDVJIRSTUM $.
  $}

  ${
    cvlatexch3.h1 $e |- .<_ = ( le ` K ) $.
    cvlatexch3.h2 $e |- .\/ = ( join ` K ) $.
    cvlatexch3.h3 $e |- A = ( Atoms ` K ) $.
    $( Atom exchange property.  (Contributed by NM, 29-Nov-2012.) $)
    cvlatexch3 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P
      =/=
  Q /\ P =/= R ) ) -> ( P .<_ ( Q .\/ R ) -> ( P .\/ Q ) = ( P .\/ R ) ) ) $=
    ( wcel w3a wne wa co wceq wb biimpa syl atbase clc simp21 simp23 simp22
    wbr simp1 simp3l cvlatexchb1 syl131anc clat cbs cfv simpl1 simpl21 eqid
    cvllat simpl22 latjcom syl3anc cvlatexchb2 3adant3l 3eqtr4d ex ) FUAKZB
    AKZCAKZDAKZLZBCMZBDMZNZLZBCDEOZGUEZBCEOZBDEOZPVLVNNZCBEOZVMVOVPVLVNVRVM
    PZVLVDVEVGVFVIVNVSQVDVHVKUFVDVEVFVGVKUBVDVEVFVGVKUCVDVEVFVGVKUDVDVHVIVJ
    UGABDCEFGHIJUHUIRVQFUJKZBFUKULZKZCWAKZVOVRPVQVDVTVDVHVKVNUMFUPSVQVEWBVE
    VFVGVDVKVNUNAWABFWAUOZJTSVQVFWCVEVFVGVDVKVNUQAWACFWDJTSWAEFBCWDIURUSVLV
    NVPVMPZVDVHVJVNWEQVIABCDEFGHIJUTVARVBVC $.
  $}

  ${
    $d .<_ q $.  $d .<_ z $.  $d .\/ q $.  $d .\/ z $.  $d A q $.
    $d A z $.  $d B q $.  $d B z $.  $d K q $.  $d K z $.  $d P q $.
    $d P z $.  $d X q $.  $d X z $.  $d q z $.
    cvlcvr1.h1 $e |- B = ( Base ` K ) $.
    cvlcvr1.h2 $e |- .<_ = ( le ` K ) $.
    cvlcvr1.h3 $e |- .\/ = ( join ` K ) $.
    cvlcvr1.h4 $e |- C = ( <o ` K ) $.
    cvlcvr1.h5 $e |- A = ( Atoms ` K ) $.
    $( The covering property.  Proposition 1(ii) in [Kalmbach] p. 140 (and
       its converse).  ( upstream label chcv1 analog.)  (Contributed by NM,
       5-Nov-2012.) $)
    cvlcvr1 $p |- ( ( ( K e. OML /\ K e. CLat /\ K e. CvLat ) /\ X e. B /\ P e.
      A
  ) -> ( -. P .<_ X <-> X C ( X .\/ P ) ) ) $=
    ( vz wcel wbr wa wi syl3anc adantr vq coml ccla clc w3a wn co cplt wceq
    cfv cv wral clat wb simp13 cvllat syl simp2 atbase 3ad2ant3 eqid latnle
    biimpd simpl13 simprll simpl2 simpl3 latjcl simprrr simprrl cal simpl11
    wrex simpl12 cvlatl atlrelat1 syl311anc ad2antrl lattrd simpll3 simpll2
    mpd simprl cvlexch1 syl131anc simprlr cvlexchb1 mpbid latjle12 syl13anc
    pltle mpbi2and eqbrtrd rexlimddv latasymd imp ralrimdva cvrval2 sylibrd
    exp44 jcad simpr cvrlt syl31anc ex impbid ) FUBOZFUCOZFUDOZUEZHBOZDAOZU
    EZDHGPUFZHHDEUGZCPZXMXNHXOFUHUJZPZHNUKZXQPZXSXOGPZQZXSXOUIZRZNBULZQZXPX
    MXNXRYEXMXNXRXMFUMOZXKDBOZXNXRUNXMXIYGXGXHXIXKXLUOFUPZUQZXJXKXLURZXLXJY
    HXKABDFIMUSZUTZBXQEFGHDIJXQVAZKVBSZVCXMXNYDNBXMXSBOZXNYDRXMYPXNYBYCXMYP
    XNQZYBQZQZBFGXSXOIJYSXIYGXGXHXIXKXLYRVDZYIUQZXMYPXNYBVEZYSYGXKYHXOBOZUU
    AXJXKXLYRVFZYSXLYHXJXKXLYRVGYLUQBEFHDIKVHZSZXMYQXTYAVIZYSUAUKZHGPUFZUUH
    XSGPZQZXOXSGPUAAYSXTUUKUAAVMZXMYQXTYAVJZYSXGXHFVKOZXKYPXTUULRXGXHXIXKXL
    YRVLZXGXHXIXKXLYRVNYSXIUUNYTFVOUQUUDUUBABXQFGHXSUAIJYNMVPVQWBYSUUHAOZUU
    KQZQZXOHUUHEUGZXSGUURDUUSGPZXOUUSUIZUURUUHXOGPZUUTUURBFGUUHXSXOIJYSYGUU
    QUUATZUUPUUHBOZYSUUKABUUHFIMUSVRZYSYPUUQUUBTZYSUUCUUQUUFTYSUUPUUIUUJVIZ
    YSYAUUQUUGTVSUURXIUUPXLXKUUIUVBUUTRYSXIUUQYTTZYSUUPUUKWCZXJXKXLYRUUQVTZ
    XJXKXLYRUUQWAZYSUUPUUIUUJVJABUUHDEFGHIJKMWDWEWBUURXIXLUUPXKXNUUTUVAUNUV
    HUVJUVIUVKYSXNUUQXMYPXNYBWFTABDUUHEFGHIJKMWGWEWHUURHXSGPZUUJUUSXSGPZYSU
    VLUUQYSXTUVLUUMYSXGXKYPXTUVLRUUOUUDUUBUBBBXQFGHXSJYNWKSWBTUVGUURYGXKUVD
    YPUVLUUJQUVMUNUVCUVKUVEUVFBEFGHUUHXSIJKWIWJWLWMWNWOWTWPWQXAXMYGXKUUCXPY
    FUNYJYKXMYGXKYHUUCYJYKYMUUESZUMBNCXQFGHXOIJYNLWRSWSXMXPXRXNXMXPXRXMXPQY
    GXKUUCXPXRXMYGXPYJTXJXKXLXPVFXMUUCXPUVNTXMXPXBUMBCXQFHXOIYNLXCXDXEYOWSX
    F $.
  $}

  ${
    cvlcvrp.h1 $e |- B = ( Base ` K ) $.
    cvlcvrp.h2 $e |- .\/ = ( join ` K ) $.
    cvlcvrp.h3 $e |- ./\ = ( meet ` K ) $.
    cvlcvrp.h4 $e |- .0. = ( 0. ` K ) $.
    cvlcvrp.h5 $e |- C = ( <o ` K ) $.
    cvlcvrp.h6 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice satisfies the covering property of Definition 7.4
       of [MaedaMaeda] p. 31 and its converse.  ( upstream label cvp
       analog.)  (Contributed by NM, 5-Nov-2012.) $)
    cvlcvrp $p |- ( ( ( K e. OML /\ K e. CLat /\ K e. CvLat ) /\ X e. B /\ P e.
      A
  ) -> ( ( X ./\ P ) = .0. <-> X C ( X .\/ P ) ) ) $=
    ( wcel w3a co wceq wbr coml ccla clc cple cfv wn clat simp13 cvllat syl
    simp2 atbase 3ad2ant3 latmcom syl3anc eqeq1d wb cvlatl simp3 eqid atnle
    cal cvlcvr1 3bitr2d ) FUAPZFUBPZFUCPZQZHBPZDAPZQZHDGRZISDHGRZISZDHFUDUE
    ZTUFZHHDERCTVKVLVMIVKFUGPZVIDBPZVLVMSVKVGVQVEVFVGVIVJUHZFUIUJVHVIVJUKZV
    JVHVRVIABDFJOULUMBFGHDJLUNUOUPVKFVBPZVJVIVPVNUQVKVGWAVSFURUJVHVIVJUSVTA
    BDFVOGHIJVOUTZLMOVAUOABCDEFVOHJWBKNOVCVD $.
  $}

  ${
    cvlatcvr1.h1 $e |- .\/ = ( join ` K ) $.
    cvlatcvr1.h2 $e |- C = ( <o ` K ) $.
    cvlatcvr1.h3 $e |- A = ( Atoms ` K ) $.
    $( An atom is covered by its join with a different atom.  (Contributed
       by NM, 5-Nov-2012.) $)
    cvlatcvr1 $p |- ( ( ( K e. OML /\ K e. CLat /\ K e. CvLat ) /\ P e. A /\ Q
      e.
  A ) -> ( P =/= Q <-> P C ( P .\/ Q ) ) ) $=
    ( coml wcel ccla clc w3a wne cmee cfv co wb eqid cp0 wceq simp13 cvlatl
    wbr cal syl atnem0 syld3an1 cbs atbase cvlcvrp syl3an2 bitrd ) FJKZFLKZ
    FMKZNZCAKZDAKZNZCDOZCDFPQZRFUAQZUBZCCDERBUEZFUFKZUSURUTVBVESVAUQVGUOUPU
    QUSUTUCFUDUGACDFVCVDVCTZVDTZIUHUIUSURCFUJQZKUTVEVFSAVJCFVJTZIUKAVJBDEFV
    CCVDVKGVHVIHIULUMUN $.
  $}

  ${
    cvlatcvr2.h1 $e |- .\/ = ( join ` K ) $.
    cvlatcvr2.h2 $e |- C = ( <o ` K ) $.
    cvlatcvr2.h3 $e |- A = ( Atoms ` K ) $.
    $( An atom is covered by its join with a different atom.  (Contributed
       by NM, 5-Nov-2012.) $)
    cvlatcvr2 $p |- ( ( ( K e. OML /\ K e. CLat /\ K e. CvLat ) /\ P e. A /\ Q
      e.
  A ) -> ( P =/= Q <-> P C ( Q .\/ P ) ) ) $=
    ( coml wcel ccla clc w3a wne co wbr cvlatcvr1 clat atbase simp13 cvllat
    cbs cfv wceq syl eqid 3ad2ant2 3ad2ant3 latjcom syl3anc breq2d bitrd )
    FJKZFLKZFMKZNZCAKZDAKZNZCDOCCDEPZBQCDCEPZBQABCDEFGHIRUTVAVBCBUTFSKZCFUC
    UDZKZDVDKZVAVBUEUTUPVCUNUOUPURUSUAFUBUFURUQVEUSAVDCFVDUGZITUHUSUQVFURAV
    DDFVGITUIVDEFCDVGGUJUKULUM $.
  $}

  ${
    cvlsupr2.h1 $e |- A = ( Atoms ` K ) $.
    cvlsupr2.h2 $e |- .<_ = ( le ` K ) $.
    cvlsupr2.h3 $e |- .\/ = ( join ` K ) $.
    $( Two equivalent ways of expressing that ` R ` is a superposition of
       ` P ` and ` Q ` .  (Contributed by NM, 5-Nov-2012.) $)
    cvlsupr2 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/= Q
      )
  -> ( ( P .\/ R ) = ( Q .\/ R ) <-> ( R =/= P /\ R =/= Q /\ R .<_ ( P .\/ Q )
  ) ) ) $=
    ( wcel wne co wceq wbr wa wb oveq2 syl syl3anc clc simpl3 necomd simplr
    w3a eqeq12d eqcom bitrdi adantl clat cbs cfv simpl1 cvllat simpl21 eqid
    mpbid atbase latjidm syl2anc adantr eqtrd ex latleeqj1 cal cvlatl atcmp
    simpl22 bitr3d sylibd necon3d simpl23 latlej1 simpr breqtrrd cvlatexch1
    mpd wi syl131anc simpr3 latjcom breq2d simpr2 simpr1 cvlatexchb2 sylbid
    3jca impbida ) FUAKZBAKZCAKZDAKZUEZBCLZUEZBDEMZCDEMZNZDBLZDCLZDBCEMZGOZ
    UEZWOWRPZWSWTXBXDCBLZWSXDBCWIWMWNWRUBZUCZXDDBCBXDDBNZCBEMZBNZCBNZXDXHXJ
    XDXHPZXIBBEMZBXLWRXIXMNZWOWRXHUDXHWRXNQXDXHWRXMXINXNXHWPXMWQXIDBBERDBCE
    RUFXMXIUGUHUIUQXDXMBNZXHXDFUJKZBFUKULZKZXOXDWIXPWIWMWNWRUMZFUNZSZXDWJXR
    WJWKWLWIWNWRUOZAXQBFXQUPZHURZSZXQEFBYCJUSUTVAVBVCXDCBGOZXJXKXDXPCXQKZXR
    YFXJQYAXDWKYGWJWKWLWIWNWRVHZAXQCFYCHURZSZYEXQEFGCBYCIJVDTXDFVEKZWKWJYFX
    KQXDWIYKXSFVFSZYHYBACBFGIHVGTVIVJVKVQXDWNWTXFXDDCBCXDDCNZXACNZBCNZXDYMY
    NXDYMPZXACCEMZCYPWRXAYQNZWOWRYMUDYMWRYRQXDYMWPXAWQYQDCBERDCCERUFUIUQXDY
    QCNZYMXDXPYGYSYAYJXQEFCYCJUSUTVAVBVCXDBCGOZYNYOXDXPXRYGYTYNQYAYEYJXQEFG
    BCYCIJVDTXDYKWJWKYTYOQYLYBYHABCFGIHVGTVIVJVKVQXDCWPGOZXBXDCWQWPGXDXPYGD
    XQKZCWQGOYAYJXDWLUUBWJWKWLWIWNWRVLZAXQDFYCHURSXQEFGCDYCIJVMTWOWRVNVOXDW
    IWKWLWJXEUUAXBVRXSYHUUCYBXGACDBEFGIJHVPVSVQWGWOXCPZXBWRWOWSWTXBVTUUDXBD
    XIGOZWRUUDXAXIDGUUDXPXRYGXAXINUUDWIXPWIWMWNXCUMZXTSUUDWJXRWJWKWLWIWNXCU
    OZYDSUUDWKYGWJWKWLWIWNXCVHZYISXQEFBCYCJWATWBUUDUUEBWQGOZWRUUDWIWLWJWKWT
    UUEUUIVRUUFWJWKWLWIWNXCVLZUUGUUHWOWSWTXBWCADBCEFGIJHVPVSUUDWIWJWKWLBDLU
    UIWRQUUFUUGUUHUUJUUDDBWOWSWTXBWDUCABCDEFGIJHWEVSVJWFVQWH $.
  $}

  ${
    cvlsupr3.h1 $e |- A = ( Atoms ` K ) $.
    cvlsupr3.h2 $e |- .<_ = ( le ` K ) $.
    cvlsupr3.h3 $e |- .\/ = ( join ` K ) $.
    $( Two equivalent ways of expressing that ` R ` is a superposition of
       ` P ` and ` Q ` , which can replace the superposition part of
       ~ ishlat1 ,
` ( x =/= y -> E. z e. A ( z =/= x /\ z =/= y /\ z .<_ ( x .\/ y ) ) `
       ` ) ` , with the simpler ` E. z e. A ( x .\/ z ) = ( y .\/ z ) ` as
       shown in ~ ishlat3N .  (Contributed by NM, 5-Nov-2012.) $)
    cvlsupr3 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) ) -> ( ( P
  .\/ R ) = ( Q .\/ R ) <-> ( P =/= Q -> ( R =/= P /\ R =/= Q /\ R .<_ ( P .\/
  Q ) ) ) ) ) $=
    ( co wceq wne wi clc wcel w3a wa wbr wn df-ne imbi1i biantrur pm4.83 wb
    oveq1 3bitrri cvlsupr2 3expia pm5.74d bitrid ) BDEKCDEKLZBCMZULNZFOPZBA
    PCAPDAPQZRZUMDBMDCMDBCEKGSQZNUNBCLZTZULNZUSULNZVARULUMUTULBCUAUBVBVABCD
    EUFUCUSULUDUGUQUMULURUOUPUMULURUEABCDEFGHIJUHUIUJUK $.
  $}

  ${
    cvlsupr4.h1 $e |- A = ( Atoms ` K ) $.
    cvlsupr4.h2 $e |- .<_ = ( le ` K ) $.
    cvlsupr4.h3 $e |- .\/ = ( join ` K ) $.
    $( Consequence of superposition condition
       ` ( P .\/ R ) = ( Q .\/ R ) ` .  (Contributed by NM, 9-Nov-2012.) $)
    cvlsupr4 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/=
      Q
  /\ ( P .\/ R ) = ( Q .\/ R ) ) ) -> R .<_ ( P .\/ Q ) ) $=
    ( clc wcel w3a wne co wceq wa wbr wi cvlsupr2 simp3 biimtrdi 3exp imp4a
    3imp ) FKLZBALCALDALMZBCNZBDEOCDEOPZQDBCEOGRZUFUGUHUIUJUFUGUHUIUJSUFUGU
    HMUIDBNZDCNZUJMUJABCDEFGHIJTUKULUJUAUBUCUDUE $.
  $}

  ${
    cvlsupr5.h1 $e |- A = ( Atoms ` K ) $.
    cvlsupr5.h2 $e |- .\/ = ( join ` K ) $.
    $( Consequence of superposition condition
       ` ( P .\/ R ) = ( Q .\/ R ) ` .  (Contributed by NM, 9-Nov-2012.) $)
    cvlsupr5 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/=
      Q
  /\ ( P .\/ R ) = ( Q .\/ R ) ) ) -> R =/= P ) $=
    ( clc wcel w3a wne co wceq wa wi cple cfv wbr eqid cvlsupr2 simp1 imp4a
    biimtrdi 3exp 3imp ) FIJZBAJCAJDAJKZBCLZBDEMCDEMNZODBLZUGUHUIUJUKUGUHUI
    UJUKPUGUHUIKUJUKDCLZDBCEMFQRZSZKUKABCDEFUMGUMTHUAUKULUNUBUDUEUCUF $.
  $}

  ${
    cvlsupr6.h1 $e |- A = ( Atoms ` K ) $.
    cvlsupr6.h2 $e |- .\/ = ( join ` K ) $.
    $( Consequence of superposition condition
       ` ( P .\/ R ) = ( Q .\/ R ) ` .  (Contributed by NM, 9-Nov-2012.) $)
    cvlsupr6 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/=
      Q
  /\ ( P .\/ R ) = ( Q .\/ R ) ) ) -> R =/= Q ) $=
    ( clc wcel w3a wne co wceq wa wi cple cfv wbr eqid cvlsupr2 simp2 imp4a
    biimtrdi 3exp 3imp ) FIJZBAJCAJDAJKZBCLZBDEMCDEMNZODCLZUGUHUIUJUKUGUHUI
    UJUKPUGUHUIKUJDBLZUKDBCEMFQRZSZKUKABCDEFUMGUMTHUAULUKUNUBUDUEUCUF $.
  $}

  ${
    cvlsupr7.h1 $e |- A = ( Atoms ` K ) $.
    cvlsupr7.h2 $e |- .\/ = ( join ` K ) $.
    $( Consequence of superposition condition
       ` ( P .\/ R ) = ( Q .\/ R ) ` .  (Contributed by NM,
       24-Nov-2012.) $)
    cvlsupr7 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/=
      Q
  /\ ( P .\/ R ) = ( Q .\/ R ) ) ) -> ( P .\/ Q ) = ( R .\/ Q ) ) $=
    ( clc wcel w3a co wceq cfv wbr eqid atbase syl syl3anc breqtrd wne cple
    wa clat cbs cvllat 3ad2ant1 simp21 simp23 latlej1 simp3r simp22 latjcom
    wb simp1 simp3l cvlatexchb2 syl131anc mpbid ) FIJZBAJZCAJZDAJZKZBCUAZBD
    ELZCDELZMZUCZKZBDCELZFUBNZOZBCELVKMZVJBVGVKVLVJBVFVGVLVJFUDJZBFUENZJZDV
    PJZBVFVLOUTVDVOVIFUFUGZVJVAVQUTVAVBVCVIUHZAVPBFVPPZGQRVJVCVRUTVAVBVCVIU
    IZAVPDFWAGQRZVPEFVLBDWAVLPZHUJSUTVDVEVHUKTVJVOCVPJZVRVGVKMVSVJVBWEUTVAV
    BVCVIULZAVPCFWAGQRWCVPEFCDWAHUMSTVJUTVAVCVBVEVMVNUNUTVDVIUOVTWBWFUTVDVE
    VHUPABDCEFVLWDHGUQURUS $.
  $}

  ${
    cvlsupr8.h1 $e |- A = ( Atoms ` K ) $.
    cvlsupr8.h2 $e |- .\/ = ( join ` K ) $.
    $( Consequence of superposition condition
       ` ( P .\/ R ) = ( Q .\/ R ) ` .  (Contributed by NM,
       24-Nov-2012.) $)
    cvlsupr8 $p |- ( ( K e. CvLat /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/=
      Q
  /\ ( P .\/ R ) = ( Q .\/ R ) ) ) -> ( P .\/ Q ) = ( P .\/ R ) ) $=
    ( clc wcel w3a wne co wceq wa clat cbs cfv atbase syl 3ad2ant1 cvlsupr7
    cvllat simp22 eqid simp23 latjcom syl3anc simp3r 3eqtr4rd ) FIJZBAJZCAJ
    ZDAJZKZBCLZBDEMZCDEMZNZOZKZURDCEMZUQBCEMVAFPJZCFQRZJZDVDJZURVBNUKUOVCUT
    FUCUAVAUMVEUKULUMUNUTUDAVDCFVDUEZGSTVAUNVFUKULUMUNUTUFAVDDFVGGSTVDEFCDV
    GHUGUHUKUOUPUSUIABCDEFGHUBUJ $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Hilbert lattices
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend class notation with Hilbert lattices. $)
    chlt $a class HL $.
  $}

  ${
    $d a b $.  $d a c $.  $d a l $.  $d b c $.  $d b l $.  $d c l $.
    $( Define the class of Hilbert lattices, which are complete, atomic
       lattices satisfying the superposition principle and minimum height.
       (Contributed by NM, 5-Nov-2012.) $)
    df-hlat $a |- HL = { l e. ( ( OML i^i CLat ) i^i CvLat ) | ( A. a e. (
      Atoms
  ` l ) A. b e. ( Atoms ` l ) ( a =/= b -> E. c e. ( Atoms ` l ) ( c =/= a /\ c
  =/= b /\ c ( le ` l ) ( a ( join ` l ) b ) ) ) /\ E. a e. ( Base ` l ) E. b
  e. ( Base ` l ) E. c e. ( Base ` l ) ( ( ( 0. ` l ) ( lt ` l ) a /\ a ( lt `
  l ) b ) /\ ( b ( lt ` l ) c /\ c ( lt ` l ) ( 1. ` l ) ) ) ) } $.
  $}

  ${
    $d .0. k $.  $d .1. k $.  $d .< k $.  $d .<_ k $.  $d .\/ k $.
    $d A k $.  $d A x $.  $d A y $.  $d A z $.  $d B k $.  $d B x $.
    $d B y $.  $d B z $.  $d K k $.  $d K x $.  $d K y $.  $d K z $.
    $d k x $.  $d k y $.  $d k z $.  $d x y $.  $d x z $.  $d y z $.
    ishlat1.h1 $e |- B = ( Base ` K ) $.
    ishlat1.h2 $e |- .<_ = ( le ` K ) $.
    ishlat1.h3 $e |- .< = ( lt ` K ) $.
    ishlat1.h4 $e |- .\/ = ( join ` K ) $.
    ishlat1.h5 $e |- .0. = ( 0. ` K ) $.
    ishlat1.h6 $e |- .1. = ( 1. ` K ) $.
    ishlat1.h7 $e |- A = ( Atoms ` K ) $.
    $( The predicate "is a Hilbert lattice", which is: is orthomodular
       ( ` K e. OML ` ), complete ( ` K e. CLat ` ), atomic and satisfies
       the exchange (or covering) property ( ` K e. CvLat ` ), satisfies
       the superposition principle, and has a minimum height of 4
       (witnessed here by 0, x, y, z, 1).  (Contributed by NM,
       5-Nov-2012.) $)
    ishlat1 $p |- ( K e. HL <-> ( ( K e. OML /\ K e. CLat /\ K e. CvLat ) /\ (
      A.
  x e. A A. y e. A ( x =/= y -> E. z e. A ( z =/= x /\ z =/= y /\ z .<_ ( x .\/
  y ) ) ) /\ E. x e. B E. y e. B E. z e. B ( ( .0. .< x /\ x .< y ) /\ ( y .< z
  /\ z .< .1. ) ) ) ) ) $=
    ( wbr cfv vk chlt wcel coml ccla cin clc cv wne co w3a wrex wi wral cjn
    wa cple catm cp0 cplt cp1 wceq fveq2 eqtr4di breqd oveqd breq2d 3anbi3d
    cbs bitrd rexeqbidv imbi2d raleqbidv breq1d anbi12d df-hlat elrab2 elin
    anbi1i df-3an 3bitr4ri bitr4i ) IUBUCIUDUEUFZUGUFZUCZAUHZDUHZUIZEUHZWFU
    IZWIWGUIZWIWFWGHUJZJSZUKZEBULZUMZDBUNZABUNZKWFFSZWFWGFSZUPZWGWIFSZWIGFS
    ZUPZUPZECULZDCULZACULZUPZUPIUDUCZIUEUCZIUGUCZUKZXIUPWHWJWKWIWFWGUAUHZUO
    TZUJZXNUQTZSZUKZEXNURTZULZUMZDXTUNZAXTUNZXNUSTZWFXNUTTZSZWFWGYFSZUPZWGW
    IYFSZWIXNVATZYFSZUPZUPZEXNVITZULZDYOULZAYOULZUPXIUAIWDUBXNIVBZYDWRYRXHY
    SYCWQAXTBYSXTIURTBXNIURVCRVDZYSYBWPDXTBYTYSYAWOWHYSXSWNEXTBYTYSXRWMWJWK
    YSXRWIXPJSWMYSXQJWIXPYSXQIUQTJXNIUQVCMVDVEYSXPWLWIJYSXOHWFWGYSXOIUOTHXN
    IUOVCOVDVFVGVJVHVKVLVMVMYSYQXGAYOCYSYOIVITCXNIVIVCLVDZYSYPXFDYOCUUAYSYN
    XEEYOCUUAYSYIXAYMXDYSYGWSYHWTYSYGYEWFFSWSYSYFFYEWFYSYFIUTTFXNIUTVCNVDZV
    EYSYEKWFFYSYEIUSTKXNIUSVCPVDVNVJYSYFFWFWGUUBVEVOYSYJXBYLXCYSYFFWGWIUUBV
    EYSYLWIYKFSXCYSYFFWIYKUUBVEYSYKGWIFYSYKIVATGXNIVAVCQVDVGVJVOVOVKVKVKVOA
    DEUAVPVQXMWEXIIWCUCZXLUPXJXKUPZXLUPWEXMUUCUUDXLIUDUEVRVSIWCUGVRXJXKXLVT
    WAVSWB $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.  $d y z $.
    ishlat2.h1 $e |- B = ( Base ` K ) $.
    ishlat2.h2 $e |- .<_ = ( le ` K ) $.
    ishlat2.h3 $e |- .< = ( lt ` K ) $.
    ishlat2.h4 $e |- .\/ = ( join ` K ) $.
    ishlat2.h5 $e |- .0. = ( 0. ` K ) $.
    ishlat2.h6 $e |- .1. = ( 1. ` K ) $.
    ishlat2.h7 $e |- A = ( Atoms ` K ) $.
    $( The predicate "is a Hilbert lattice".  Here we replace
       ` K e. CvLat ` with the weaker ` K e. AtLat ` and show the exchange
       property explicitly.  (Contributed by NM, 5-Nov-2012.) $)
    ishlat2 $p |- ( K e. HL <-> ( ( K e. OML /\ K e. CLat /\ K e. AtLat ) /\ (
      A.
  x e. A A. y e. A ( ( x =/= y -> E. z e. A ( z =/= x /\ z =/= y /\ z .<_ ( x
  .\/ y ) ) ) /\ A. z e. B ( ( -. x .<_ z /\ x .<_ ( z .\/ y ) ) -> y .<_ ( z
  .\/ x ) ) ) /\ E. x e. B E. y e. B E. z e. B ( ( .0. .< x /\ x .< y ) /\ ( y
  .< z /\ z .< .1. ) ) ) ) ) $=
    ( wbr wa chlt wcel coml ccla clc w3a cv wne co wrex wi wral cal ishlat1
    iscvlat anass df-3an anbi1i 3bitr4ri bitri ancom r19.26-2 bitr4i bitr3i
    wn 3anbi3i anbi2i 3bitri ) IUAUBIUCUBZIUDUBZIUEUBZUFZAUGZDUGZUHEUGZVMUH
    VOVNUHVOVMVNHUIJSUFEBUJUKZDBULABULZKVMFSVMVNFSTVNVOFSVOGFSTTECUJDCUJACU
    JZTZTVIVJIUMUBZUFZVMVOJSVEVMVOVNHUIJSTVNVOVMHUIJSUKECULZDBULABULZTZVSTZ
    WAVPWBTDBULABULZVRTZTZABCDEFGHIJKLMNOPQRUNVLWDVSVLVIVJVTWCTZUFZWDVKWIVI
    VJEBCHIJDALMORUOVFVIVJTZVTTZWCTWKWITWDWJWKVTWCUPWAWLWCVIVJVTUQURVIVJWIU
    QUSUTURWEWAWCVSTZTWHWAWCVSUPWMWGWAWMWCVQTZVRTWGWCVQVRUPWNWFVRWNVQWCTWFW
    CVQVAVPWBABBDVBVCURVDVGUTVH $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.  $d y z $.
    ishlat3N.h1 $e |- B = ( Base ` K ) $.
    ishlat3N.h2 $e |- .<_ = ( le ` K ) $.
    ishlat3N.h3 $e |- .< = ( lt ` K ) $.
    ishlat3N.h4 $e |- .\/ = ( join ` K ) $.
    ishlat3N.h5 $e |- .0. = ( 0. ` K ) $.
    ishlat3N.h6 $e |- .1. = ( 1. ` K ) $.
    ishlat3N.h7 $e |- A = ( Atoms ` K ) $.
    $( The predicate "is a Hilbert lattice".  Note that the superposition
       principle is expressed in the compact form
       ` E. z e. A ( x .\/ z ) = ( y .\/ z ) ` .  The exchange property and
       atomicity are provided by ` K e. CvLat ` , and "minimum height 4" is
       shown explicitly.  (Contributed by NM, 8-Nov-2012.)
       (New usage is discouraged.) $)
    ishlat3N $p |- ( K e. HL <-> ( ( K e. OML /\ K e. CLat /\ K e. CvLat ) /\ (
  A. x e. A A. y e. A E. z e. A ( x .\/ z ) = ( y .\/ z ) /\ E. x e. B E. y e.
  B E. z e. B ( ( .0. .< x /\ x .< y ) /\ ( y .< z /\ z .< .1. ) ) ) ) ) $=
    ( wcel wa chlt coml ccla clc w3a cv wne co wrex wi wral wceq ishlat1 wb
    wbr simpll3 simplrl simplrr cvlsupr3 syl13anc rexbidva c0 ne0i ad2antrl
    simpr r19.37zv syl bitr2d 2ralbidva anbi1d pm5.32i bitri ) IUASIUBSZIUC
    SZIUDSZUEZAUFZDUFZUGZEUFZVQUGVTVRUGVTVQVRHUHJUOUEZEBUIUJZDBUKABUKZKVQFU
    OVQVRFUOTVRVTFUOVTGFUOTTECUIDCUIACUIZTZTVPVQVTHUHVRVTHUHULZEBUIZDBUKABU
    KZWDTZTABCDEFGHIJKLMNOPQRUMVPWEWIVPWCWHWDVPWBWGABBDVPVQBSZVRBSZTZTZWGVS
    WAUJZEBUIZWBWMWFWNEBWMVTBSZTVOWJWKWPWFWNUNVMVNVOWLWPUPVPWJWKWPUQVPWJWKW
    PURWMWPVEBVQVRVTHIJRMOUSUTVAWMBVBUGZWOWBUNWJWQVPWKBVQVCVDVSWAEBVFVGVHVI
    VJVKVL $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.  $d y z $.
    ishlatiN.h1 $e |- K e. OML $.
    ishlatiN.h2 $e |- K e. CLat $.
    ishlatiN.h3 $e |- K e. AtLat $.
    ishlatiN.h4 $e |- B = ( Base ` K ) $.
    ishlatiN.h5 $e |- .<_ = ( le ` K ) $.
    ishlatiN.h6 $e |- .< = ( lt ` K ) $.
    ishlatiN.h7 $e |- .\/ = ( join ` K ) $.
    ishlatiN.h8 $e |- .0. = ( 0. ` K ) $.
    ishlatiN.h9 $e |- .1. = ( 1. ` K ) $.
    ishlatiN.h10 $e |- A = ( Atoms ` K ) $.
    ishlatiN.h11 $e |- A. x e. A A. y e. A ( ( x =/= y -> E. z e. A ( z =/= x
      /\
  z =/= y /\ z .<_ ( x .\/ y ) ) ) /\ A. z e. B ( ( -. x .<_ z /\ x .<_ ( z .\/
  y ) ) -> y .<_ ( z .\/ x ) ) ) $.
    ishlatiN.h12 $e |- E. x e. B E. y e. B E. z e. B ( ( .0. .< x /\ x .< y )
      /\
  ( y .< z /\ z .< .1. ) ) $.
    $( Properties that determine a Hilbert lattice.  (Contributed by NM,
       13-Nov-2011.)  (New usage is discouraged.) $)
    ishlatiN $p |- K e. HL $=
    ( chlt wcel coml ccla cal w3a cv wne co wbr wrex wi wral 3pm3.2i pm3.2i
    wn wa ishlat2 mpbir2an ) IUDUEIUFUEZIUGUEZIUHUEZUIAUJZDUJZUKEUJZVFUKVHV
    GUKVHVFVGHULJUMUIEBUNUOVFVHJUMUSVFVHVGHULJUMUTVGVHVFHULJUMUOECUPUTDBUPA
    BUPZKVFFUMVFVGFUMUTVGVHFUMVHGFUMUTUTECUNDCUNACUNZUTVCVDVELMNUQVIVJUBUCU
    RABCDEFGHIJKOPQRSTUAVAVB $.
  $}

  ${
    $d K x $.  $d K y $.  $d K z $.  $d x y $.  $d x z $.  $d y z $.
    $( A Hilbert lattice is orthomodular, complete, and has the covering
       (exchange) property.  (Contributed by NM, 5-Nov-2012.) $)
    hlomcmcv $p |- ( K e. HL -> ( K e. OML /\ K e. CLat /\ K e. CvLat ) ) $=
    ( vx.wal vy.tru vz chlt wcel coml ccla clc w3a cv wne cjn cfv wrex wral
    co wbr wa eqid cple catm wi cp0 cplt cp1 cbs ishlat1 simplbi ) AEFAGFAH
    FAIFJBKZCKZLDKZUJLULUKLULUJUKAMNZQAUANZRJDAUBNZOUCCUOPBUOPAUDNZUJAUENZR
    UJUKUQRSUKULUQRULAUFNZUQRSSDAUGNZOCUSOBUSOSBUOUSCDUQURUMAUNUPUSTUNTUQTU
    MTUPTURTUOTUHUI $.
  $}

  ${
    $( A Hilbert lattice is orthomodular.  (Contributed by NM,
       20-Oct-2011.) $)
    hloml $p |- ( K e. HL -> K e. OML ) $=
    ( chlt wcel coml ccla clc hlomcmcv simp1d ) ABCADCAECAFCAGH $.
  $}

  ${
    $( A Hilbert lattice is complete.  (Contributed by NM, 20-Oct-2011.) $)
    hlclat $p |- ( K e. HL -> K e. CLat ) $=
    ( chlt wcel coml ccla clc hlomcmcv simp2d ) ABCADCAECAFCAGH $.
  $}

  ${
    $( A Hilbert lattice is an atomic lattice with the covering property.
       (Contributed by NM, 5-Nov-2012.) $)
    hlcvl $p |- ( K e. HL -> K e. CvLat ) $=
    ( chlt wcel coml ccla clc hlomcmcv simp3d ) ABCADCAECAFCAGH $.
  $}

  ${
    $( A Hilbert lattice is atomic.  (Contributed by NM, 20-Oct-2011.) $)
    hlatl $p |- ( K e. HL -> K e. AtLat ) $=
    ( chlt wcel clc cal hlcvl cvlatl syl ) ABCADCAECAFAGH $.
  $}

  ${
    $( A Hilbert lattice is an ortholattice.  (Contributed by NM,
       20-Oct-2011.) $)
    hlol $p |- ( K e. HL -> K e. OL ) $=
    ( chlt wcel coml col hloml omlol syl ) ABCADCAECAFAGH $.
  $}

  ${
    $( A Hilbert lattice is an orthoposet.  (Contributed by NM,
       20-Oct-2011.) $)
    hlop $p |- ( K e. HL -> K e. OP ) $=
    ( chlt wcel col cops hlol olop syl ) ABCADCAECAFAGH $.
  $}

  ${
    $( A Hilbert lattice is a lattice.  (Contributed by NM,
       20-Oct-2011.) $)
    hllat $p |- ( K e. HL -> K e. Lat ) $=
    ( chlt wcel cal clat hlatl atllat syl ) ABCADCAECAFAGH $.
  $}

  ${
    hllatd.h1 $e |- ( ph -> K e. HL ) $.
    $( Deduction form of ~ hllat .  A Hilbert lattice is a lattice.
       (Contributed by BJ, 14-Aug-2022.) $)
    hllatd $p |- ( ph -> K e. Lat ) $=
    ( chlt wcel clat hllat syl ) ABDEBFECBGH $.
  $}

  ${
    $( A Hilbert lattice is orthomodular, complete, and atomic.
       (Contributed by NM, 5-Nov-2012.) $)
    hlomcmat $p |- ( K e. HL -> ( K e. OML /\ K e. CLat /\ K e. AtLat ) ) $=
    ( chlt wcel coml ccla cal hloml hlclat hlatl 3jca ) ABCADCAECAFCAGAHAIJ
    $.
  $}

  ${
    $( A Hilbert lattice is a poset.  (Contributed by NM, 20-Oct-2011.) $)
    hlpos $p |- ( K e. HL -> K e. Poset ) $=
    ( chlt wcel clat cpo hllat latpos syl ) ABCADCAECAFAGH $.
  $}

  ${
    hlatjcl.h1 $e |- B = ( Base ` K ) $.
    hlatjcl.h2 $e |- .\/ = ( join ` K ) $.
    hlatjcl.h3 $e |- A = ( Atoms ` K ) $.
    $( Closure of join operation.  Frequently-used special case of ~ latjcl
       for atoms.  (Contributed by NM, 15-Jun-2012.) $)
    hlatjcl $p |- ( ( K e. HL /\ X e. A /\ Y e. A ) -> ( X .\/ Y ) e. B ) $=
    ( chlt wcel clat co hllat atbase latjcl syl3an ) DJKDLKEAKEBKFAKFBKEFCM
    BKDNABEDGIOABFDGIOBCDEFGHPQ $.
  $}

  ${
    hlatjcom.h1 $e |- .\/ = ( join ` K ) $.
    hlatjcom.h2 $e |- A = ( Atoms ` K ) $.
    $( Commutatitivity of join operation.  Frequently-used special case of
       ~ latjcom for atoms.  (Contributed by NM, 15-Jun-2012.) $)
    hlatjcom $p |- ( ( K e. HL /\ X e. A /\ Y e. A ) -> ( X .\/ Y ) = ( Y .\/ X
      )
  ) $=
    ( chlt wcel clat cbs cfv co wceq hllat eqid atbase latjcom syl3an ) CHI
    CJIDAIDCKLZIEAIETIDEBMEDBMNCOATDCTPZGQATECUAGQTBCDEUAFRS $.
  $}

  ${
    hlatjidm.h1 $e |- .\/ = ( join ` K ) $.
    hlatjidm.h2 $e |- A = ( Atoms ` K ) $.
$( TODO: Use in place of ~ latjcom when it shortens proofs $)
    $( Idempotence of join operation.  Frequently-used special case of
       ~ latjcom for atoms.  (Contributed by NM, 15-Jul-2012.) $)
    hlatjidm $p |- ( ( K e. HL /\ X e. A ) -> ( X .\/ X ) = X ) $=
    ( chlt wcel clat cbs cfv co wceq hllat eqid atbase latjidm syl2an ) CGH
    CIHDCJKZHDDBLDMDAHCNASDCSOZFPSBCDTEQR $.
  $}

  ${
    hlatjass.h1 $e |- .\/ = ( join ` K ) $.
    hlatjass.h2 $e |- A = ( Atoms ` K ) $.
    $( Lattice join is associative.  Frequently-used special case of
       ~ latjass for atoms.  (Contributed by NM, 27-Jul-2012.) $)
    hlatjass $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) ) -> ( ( P .\/
      Q
  ) .\/ R ) = ( P .\/ ( Q .\/ R ) ) ) $=
    ( chlt wcel w3a wa clat cbs cfv co wceq hllat atbase syl adantr latjass
    simpr1 eqid simpr2 simpr3 syl13anc ) FIJZBAJZCAJZDAJZKZLZFMJZBFNOZJZCUO
    JZDUOJZBCEPDEPBCDEPEPQUHUNULFRUAUMUIUPUHUIUJUKUCAUOBFUOUDZHSTUMUJUQUHUI
    UJUKUEAUOCFUSHSTUMUKURUHUIUJUKUFAUODFUSHSTUOEFBCDUSGUBUG $.
  $}

  ${
    hlatj12.h1 $e |- .\/ = ( join ` K ) $.
    hlatj12.h2 $e |- A = ( Atoms ` K ) $.
    $( Swap 1st and 2nd members of lattice join.  Frequently-used special
       case of ~ latj32 for atoms.  (Contributed by NM, 4-Jun-2012.) $)
    hlatj12 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) ) -> ( P .\/ (
      Q
  .\/ R ) ) = ( Q .\/ ( P .\/ R ) ) ) $=
    ( chlt wcel w3a wa wceq hlatjcom 3adant3r3 oveq1d hlatjass simpl simpr2
    co simpr1 simpr3 syl13anc 3eqtr3d ) FIJZBAJZCAJZDAJZKZLZBCETZDETCBETZDE
    TZBCDETETCBDETETZUJUKULDEUEUFUGUKULMUHAEFBCGHNOPABCDEFGHQUJUEUGUFUHUMUN
    MUEUIRUEUFUGUHSUEUFUGUHUAUEUFUGUHUBACBDEFGHQUCUD $.
  $}

  ${
    hlatj32.h1 $e |- .\/ = ( join ` K ) $.
    hlatj32.h2 $e |- A = ( Atoms ` K ) $.
    $( Swap 2nd and 3rd members of lattice join.  Frequently-used special
       case of ~ latj32 for atoms.  (Contributed by NM, 21-Jul-2012.) $)
    hlatj32 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) ) -> ( ( P .\/
      Q
  ) .\/ R ) = ( ( P .\/ R ) .\/ Q ) ) $=
    ( chlt wcel w3a wa clat cbs cfv co wceq hllat atbase syl adantr simpr1
    eqid simpr2 simpr3 latj32 syl13anc ) FIJZBAJZCAJZDAJZKZLZFMJZBFNOZJZCUO
    JZDUOJZBCEPDEPBDEPCEPQUHUNULFRUAUMUIUPUHUIUJUKUBAUOBFUOUCZHSTUMUJUQUHUI
    UJUKUDAUOCFUSHSTUMUKURUHUIUJUKUEAUODFUSHSTUOEFBCDUSGUFUG $.
  $}

  ${
    hlatjrot.h1 $e |- .\/ = ( join ` K ) $.
    hlatjrot.h2 $e |- A = ( Atoms ` K ) $.
    $( Rotate lattice join of 3 classes.  Frequently-used special case of
       ~ latjrot for atoms.  (Contributed by NM, 2-Aug-2012.) $)
    hlatjrot $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) ) -> ( ( P .\/
      Q
  ) .\/ R ) = ( ( R .\/ P ) .\/ Q ) ) $=
    ( chlt wcel w3a wa co hlatj32 wceq hlatjcom 3adant3r2 oveq1d eqtrd ) FI
    JZBAJZCAJZDAJZKLZBCEMDEMBDEMZCEMDBEMZCEMABCDEFGHNUDUEUFCETUAUCUEUFOUBAE
    FBDGHPQRS $.
  $}

  ${
    hlatj4.h1 $e |- .\/ = ( join ` K ) $.
    hlatj4.h2 $e |- A = ( Atoms ` K ) $.
    $( Rearrangement of lattice join of 4 classes.  Frequently-used special
       case of ~ latj4 for atoms.  (Contributed by NM, 9-Aug-2012.) $)
    hlatj4 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A ) )
      ->
  ( ( P .\/ Q ) .\/ ( R .\/ S ) ) = ( ( P .\/ R ) .\/ ( Q .\/ S ) ) ) $=
    ( chlt wcel wa w3a clat cbs cfv co wceq atbase syl 3ad2ant1 simp2l eqid
    hllat simp2r simp3l simp3r latj4 syl122anc ) GJKZBAKZCAKZLZDAKZEAKZLZMZ
    GNKZBGOPZKZCUSKZDUSKZEUSKZBCFQDEFQFQBDFQCEFQFQRUJUMURUPGUDUAUQUKUTUJUKU
    LUPUBAUSBGUSUCZISTUQULVAUJUKULUPUEAUSCGVDISTUQUNVBUJUMUNUOUFAUSDGVDISTU
    QUOVCUJUMUNUOUGAUSEGVDISTUSFGEBCDVDHUHUI $.
  $}

  ${
    hlatlej1.h1 $e |- .<_ = ( le ` K ) $.
    hlatlej1.h2 $e |- .\/ = ( join ` K ) $.
    hlatlej1.h3 $e |- A = ( Atoms ` K ) $.
    $( A join's first argument is less than or equal to the join.  Special
       case of ~ latlej1 to show an atom is on a line.  (Contributed by NM,
       15-May-2013.) $)
    hlatlej1 $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> P .<_ ( P .\/ Q ) ) $=
    ( chlt wcel clat cbs cfv co wbr hllat eqid atbase latlej1 syl3an ) EJKE
    LKBAKBEMNZKCAKCUBKBBCDOFPEQAUBBEUBRZISAUBCEUCISUBDEFBCUCGHTUA $.
  $}

  ${
    hlatlej2.h1 $e |- .<_ = ( le ` K ) $.
    hlatlej2.h2 $e |- .\/ = ( join ` K ) $.
    hlatlej2.h3 $e |- A = ( Atoms ` K ) $.
    $( A join's second argument is less than or equal to the join.  Special
       case of ~ latlej2 to show an atom is on a line.  (Contributed by NM,
       15-May-2013.) $)
    hlatlej2 $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> Q .<_ ( P .\/ Q ) ) $=
    ( chlt wcel w3a co wbr hlatlej1 3com23 hlatjcom breqtrrd ) EJKZBAKZCAKZ
    LCCBDMZBCDMFSUATCUBFNACBDEFGHIOPADEBCHIQR $.
  $}

  ${
    $d ._|_ t $.  $d ._|_ u $.  $d ._|_ v $.  $d ._|_ w $.  $d ._|_ x $.
    $d ._|_ y $.  $d ._|_ z $.  $d B t $.  $d B u $.  $d B v $.  $d B w $.
    $d B x $.  $d B y $.  $d B z $.  $d K t $.  $d K u $.  $d K v $.
    $d K w $.  $d K y $.  $d K z $.  $d S t $.  $d S u $.  $d S v $.
    $d S w $.  $d S x $.  $d S y $.  $d S z $.  $d t u $.  $d t v $.
    $d t w $.  $d t x $.  $d t y $.  $d t z $.  $d u v $.  $d u w $.
    $d u x $.  $d u y $.  $d u z $.  $d v w $.  $d v x $.  $d v y $.
    $d v z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.
    $d y z $.
    glbconN.h1 $e |- B = ( Base ` K ) $.
    glbconN.h2 $e |- U = ( lub ` K ) $.
    glbconN.h3 $e |- G = ( glb ` K ) $.
    glbconN.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for GLB and LUB. This holds in any complete
       ortholattice, although we assume ` HL ` for convenience.
       (Contributed by NM, 17-Jan-2012.)  New ~ df-riota .  (Revised by SN,
       3-Jan-2025.)  (New usage is discouraged.) $)
    glbconN $p |- ( ( K e. HL /\ S C_ B ) -> ( G ` S ) = ( ._|_ ` ( U ` { x e.
      B
  | ( ._|_ ` x ) e. S } ) ) ) $=
    ( vz vu wcel cfv wceq wbr wral wi wa vy.tru vw vv wss chlt crab sseqin2
    vt cv cin biimpi dfin5 eqtr3di fveq2d cple crio eqid biid id ssrab2 a1i
    glbval cops wreu hlop cdm hlclat clatglbcl2 syl2anc glbeu breq1 ralbidv
    ccla breq2 imbi2d anbi12d riotaocN ad2antrr opoccl sylancom wrex opococ
    eqcomd fveq2 rspceeqv eleq1 imbi12d adantl ralxfrd simpr simplr syl3anc
    wb oplecon3b ralbidva bitr4d ralrab eleq1d 3bitr4g ad3antrrr riotabidva
    weq simpl lubval mpan2 eqtr4d 3eqtrd sylan9eqr ) CBUDZFUENZCEOAUIZCNZAB
    UFZEOZXKGOZCNZABUFZDOZGOZXICXMEXIBCUJZCXMXIXTCPCBUGUKABCULUMUNXJXNUAUIZ
    LUIZFUOOZQZLXMRZUBUIZYBYCQZLXMRZYFYAYCQZSZUBBRZTZUABUPZUCUIZGOZYBYCQZLX
    MRZYHYFYOYCQZSZUBBRZTZUCBUPZGOZXSXJYLUABLUBXMEFYCUEHYCUQZJYLURZXJUSZXMB
    UDZXJXLABUTVAZVBXJFVCNZYLUABVDYMUUCPFVEZXJYLUABLUBXMEFYCUEHUUDJUUEUUFXJ
    FVMNUUGXMEVFNFVGUUHBXMEFHJVHVIVJYLUUAUABUCFGHKYAYOPZYEYQYKYTUUKYDYPLXMY
    AYOYBYCVKVLUUKYJYSUBBUUKYIYRYHYAYOYFYCVNVOVLVPVQVIXJUUBXRGXJUUBMUIZYNYC
    QZMXQRZUULUHUIZYCQZMXQRZYNUUOYCQZSZUHBRZTZUCBUPZXRXJUUAUVAUCBXJYNBNZTZY
    QUUNYTUUTUVDYBCNZYPSZLBRZUULGOZCNZUUMSZMBRZYQUUNUVDUVGUVIYOUVHYCQZSZMBR
    UVKUVDUVFUVMLUVHBMBUVDUULBNZUUIUVHBNZXJUUIUVCUVNUUJVRZBFGUULHKVSZVTUVDY
    BBNZTZYBGOZBNZYBUVTGOZPZYBUVHPZMBWAZUVDUVRUUIUWAXJUUIUVCUVRUUJVRZBFGYBH
    KVSZVTUVSUWBYBUVDUVRUUIUWBYBPZUWFBFGYBHKWBZVTWCMUVTBUVHUWBYBUULUVTGWDWE
    ZVIUWDUVFUVMWMUVDUWDUVEUVIYPUVLYBUVHCWFZYBUVHYOYCVNWGWHWIUVDUVJUVMMBUVD
    UVNTZUUMUVLUVIUWLUUIUVNUVCUUMUVLWMUVPUVDUVNWJXJUVCUVNWKBFYCGUULYNHUUDKW
    NWLVOWOWPXLUVEYPLBAXKYBCWFZWQXPUVIUUMMBAAMXBXOUVHCXKUULGWDWRZWQWSUVDYTU
    UOGOZYBYCQZLXMRZUWOYOYCQZSZUHBRUUTUVDYSUWSUBUWOBUHBUVDUUOBNZUUIUWOBNXJU
    UIUVCUWTUUJVRZBFGUUOHKVSVTUVDYFBNZTZYFGOZBNZYFUXDGOZPYFUWOPZUHBWAUVDUXB
    UUIUXEXJUUIUVCUXBUUJVRZBFGYFHKVSVTUXCUXFYFUVDUXBUUIUXFYFPUXHBFGYFHKWBVT
    WCUHUXDBUWOUXFYFUUOUXDGWDWEVIUXGYSUWSWMUVDUXGYHUWQYRUWRUXGYGUWPLXMYFUWO
    YBYCVKVLYFUWOYOYCVKWGWHWIUVDUUSUWSUHBUVDUWTTZUUQUWQUURUWRUXIUVIUUPSZMBR
    ZUVEUWPSZLBRZUUQUWQUXIUXKUVIUWOUVHYCQZSZMBRUXMUXIUXJUXOMBUXIUVNTZUUPUXN
    UVIUXPUUIUVNUWTUUPUXNWMXJUUIUVCUWTUVNUUJWTZUXIUVNWJUVDUWTUVNWKBFYCGUULU
    UOHUUDKWNWLVOWOUXIUXLUXOLUVHBMBUXIUVNUUIUVOUXQUVQVTUXIUVRTZUWAUWCUWEUXI
    UVRUUIUWAXJUUIUVCUWTUVRUUJWTZUWGVTUXRUWBYBUXIUVRUUIUWHUXSUWIVTWCUWJVIUW
    DUXLUXOWMUXIUWDUVEUVIUWPUXNUWKYBUVHUWOYCVNWGWHWIWPXPUVIUUPMBAUWNWQXLUVE
    UWPLBAUWMWQWSUXIUUIUVCUWTUURUWRWMUXAXJUVCUWTWKUVDUWTWJBFYCGYNUUOHUUDKWN
    WLWGWOWPVPXAXJXQBUDZXRUVBPXPABUTXJUXTTUVAUCBMUHXQDFYCUEHUUDIUVAURXJUXTX
    CXJUXTWJXDXEXFUNXGXH $.
  $}

  ${
    $d ._|_ i $.  $d ._|_ x $.  $d ._|_ y $.  $d B i $.  $d B x $.
    $d B y $.  $d I x $.  $d I y $.  $d K i $.  $d K y $.  $d S x $.
    $d S y $.  $d i x $.  $d i y $.  $d x y $.
    glbconxN.h1 $e |- B = ( Base ` K ) $.
    glbconxN.h2 $e |- U = ( lub ` K ) $.
    glbconxN.h3 $e |- G = ( glb ` K ) $.
    glbconxN.h4 $e |- ._|_ = ( oc ` K ) $.
    $( De Morgan's law for GLB and LUB. Index-set version of ~ glbconN ,
       where we read ` S ` as ` S ( i ) ` .  (Contributed by NM,
       17-Jan-2012.)  (New usage is discouraged.) $)
    glbconxN $p |- ( ( K e. HL /\ A. i e. I S e. B ) -> ( G ` { x | E. i e. I x
      =
  S } ) = ( ._|_ ` ( U ` { x | E. i e. I x = ( ._|_ ` S ) } ) ) ) $=
    ( vy.tru wcel wa wceq wrex cab cfv chlt wral crab wss vex eqeq1 rexbidv
    cv elab nfra1 nfv rsp eleq1a syl6 rexlimd biimtrid ssrdv glbconN sylan2
    wi fvex rabbii df-rab eqtri nfan wb rspa cops opoccl sylan syl pm4.71rd
    hlop opcon2b syl3an1 3expa eqcom bitr3di pm5.32da bitrd anassrs rexbida
    r19.42v bitr2di abbidv cbvabv eqtrdi eqtrid fveq2d eqtrd ) HUAOZCBOZEGU
    BZPZAUHZCQZEGRZASZFTZNUHZITZWROZNBUCZDTZITZWOCITZQZEGRZASZDTZITWMWKWRBU
    DWSXEQWMNWRBWTWROWTCQZEGRZWMWTBOZWQXLAWTNUEWOWTQWPXKEGWOWTCUFUGUIWMXKXM
    EGWLEGUJZXMEUKWMEUHGOZWLXKXMUTWLEGULCBWTUMUNUOUPUQNBWRDFHIJKLMURUSWNXDX
    JIWNXCXIDWNXCXMXACQZEGRZPZNSZXIXCXQNBUCXSXBXQNBWQXQAXAWTIVAWOXAQWPXPEGW
    OXACUFUGUIVBXQNBVCVDWNXSWTXFQZEGRZNSXIWNXRYANWNYAXMXPPZEGRXRWNXTYBEGWKW
    MEWKEUKXNVEWKWMXOXTYBVFZWMXOPWKWLYCWLEGVGWKWLPZXTXMXTPYBYDXTXMYDXFBOZXT
    XMUTWKHVHOZWLYEHVMZBHICJMVIVJXFBWTUMVKVLYDXMXTXPYDXMPCXAQZXTXPWKWLXMYHX
    TVFZWKYFWLXMYIYGBHICWTJMVNVOVPCXAVQVRVSVTUSWAWBXMXPEGWCWDWEYAXHNAWTWOQX
    TXGEGWTWOXFUFUGWFWGWHWIWIWJ $.
  $}

  ${
    atnlej1.h1 $e |- .<_ = ( le ` K ) $.
    atnlej1.h2 $e |- .\/ = ( join ` K ) $.
    atnlej1.h3 $e |- A = ( Atoms ` K ) $.
    $( If an atom is not less than or equal to the join of two others, it
       is not equal to either.  (This also holds for non-atoms, but in this
       form it is convenient.)  (Contributed by NM, 8-Jan-2012.) $)
    atnlej1 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ -. P .<_ ( Q
  .\/ R ) ) -> P =/= Q ) $=
    ( chlt wcel w3a co wbr wn clat cbs atbase syl cfv hllat 3ad2ant1 simp21
    wne eqid simp22 simp23 simp3 latnlej1l syl131anc ) FKLZBALZCALZDALZMZBC
    DENGOPZMZFQLZBFRUAZLZCUTLZDUTLZUQBCUEULUPUSUQFUBUCURUMVAULUMUNUOUQUDAUT
    BFUTUFZJSTURUNVBULUMUNUOUQUGAUTCFVDJSTURUOVCULUMUNUOUQUHAUTDFVDJSTULUPU
    QUIUTEFGBCDVDHIUJUK $.
  $}

  ${
    atnlej2.h1 $e |- .<_ = ( le ` K ) $.
    atnlej2.h2 $e |- .\/ = ( join ` K ) $.
    atnlej2.h3 $e |- A = ( Atoms ` K ) $.
    $( If an atom is not less than or equal to the join of two others, it
       is not equal to either.  (This also holds for non-atoms, but in this
       form it is convenient.)  (Contributed by NM, 8-Jan-2012.) $)
    atnlej2 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ -. P .<_ ( Q
  .\/ R ) ) -> P =/= R ) $=
    ( chlt wcel w3a co wbr wn clat cbs atbase syl cfv hllat 3ad2ant1 simp21
    wne eqid simp22 simp23 simp3 latnlej1r syl131anc ) FKLZBALZCALZDALZMZBC
    DENGOPZMZFQLZBFRUAZLZCUTLZDUTLZUQBDUEULUPUSUQFUBUCURUMVAULUMUNUOUQUDAUT
    BFUTUFZJSTURUNVBULUMUNUOUQUGAUTCFVDJSTURUOVCULUMUNUOUQUHAUTDFVDJSTULUPU
    QUIUTEFGBCDVDHIUJUK $.
  $}

  ${
    $d .<_ x $.  $d .<_ y $.  $d .\/ x $.  $d .\/ y $.  $d A x $.
    $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.  $d K x $.
    $d K y $.  $d K z $.  $d P x $.  $d P y $.  $d P z $.  $d Q y $.
    $d Q z $.  $d x y $.  $d x z $.  $d y z $.
    hlsuprexch.h1 $e |- B = ( Base ` K ) $.
    hlsuprexch.h2 $e |- .<_ = ( le ` K ) $.
    hlsuprexch.h3 $e |- .\/ = ( join ` K ) $.
    hlsuprexch.h4 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the superposition and exchange properties.
       (Contributed by NM, 13-Nov-2011.) $)
    hlsuprexch $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> ( ( P =/= Q -> E. z
      e.
  A ( z =/= P /\ z =/= Q /\ z .<_ ( P .\/ Q ) ) ) /\ A. z e. B ( ( -. P .<_ z
  /\ P .<_ ( z .\/ Q ) ) -> Q .<_ ( z .\/ P ) ) ) ) $=
    ( vx.wal wcel wne co wbr wrex wi wa vy.tru chlt cv w3a wn wral coml cal
    ccla cp0 cfv cplt cp1 eqid ishlat2 simprl sylbi wceq neeq1 neeq2 breq2d
    oveq1 3anbi13d rexbidv imbi12d breq1 notbid anbi12d oveq2 anbi2d rspc2v
    ralbidv 3anbi23d mpan9 3impb ) GUBNZDANZEANZDEOZCUCZDOZVTEOZVTDEFPZHQZU
    DZCARZSZDVTHQZUEZDVTEFPZHQZTZEVTDFPZHQZSZCBUFZTZVPMUCZUAUCZOZVTWROZVTWS
    OZVTWRWSFPZHQZUDZCARZSZWRVTHQZUEZWRVTWSFPZHQZTZWSVTWRFPZHQZSZCBUFZTZUAA
    UFMAUFZVQVRTWQVPGUGNGUINGUHNUDZXRGUJUKZWRGULUKZQWRWSYAQTWSVTYAQVTGUMUKZ
    YAQTTCBRUABRMBRZTTXRMABUACYAYBFGHXTIJYAUNKXTUNYBUNLUOXSXRYCUPUQXQWQDWSO
    ZWAXBVTDWSFPZHQZUDZCARZSZWIDXJHQZTZWSWMHQZSZCBUFZTMDEUAAAWRDURZXGYIXPYN
    YOWTYDXFYHWRDWSUSYOXEYGCAYOXAWAXDYFXBWRDVTUTYOXCYEVTHWRDWSFVBVAVCVDVEYO
    XOYMCBYOXLYKXNYLYOXIWIXKYJYOXHWHWRDVTHVFVGWRDXJHVFVHYOXMWMWSHWRDVTFVIVA
    VEVLVHWSEURZYIWGYNWPYPYDVSYHWFWSEDUTYPYGWECAYPXBWBYFWDWAWSEVTUTYPYEWCVT
    HWSEDFVIVAVMVDVEYPYMWOCBYPYKWLYLWNYPYJWKWIYPXJWJDHWSEVTFVIVAVJWSEWMHVFV
    EVLVHVKVNVO $.
  $}

  ${
    hlexch1.h1 $e |- B = ( Base ` K ) $.
    hlexch1.h2 $e |- .<_ = ( le ` K ) $.
    hlexch1.h3 $e |- .\/ = ( join ` K ) $.
    hlexch1.h4 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the exchange property.  (Contributed by NM,
       13-Nov-2011.) $)
    hlexch1 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ -. P .<_ X )
  -> ( P .<_ ( X .\/ Q ) -> Q .<_ ( X .\/ P ) ) ) $=
    ( chlt wcel clc w3a wbr wn co wi hlcvl cvlexch1 syl3an1 ) FMNFONCANDANH
    BNPCHGQRCHDESGQDHCESGQTFUAABCDEFGHIJKLUBUC $.
  $}

  ${
    hlexch2.h1 $e |- B = ( Base ` K ) $.
    hlexch2.h2 $e |- .<_ = ( le ` K ) $.
    hlexch2.h3 $e |- .\/ = ( join ` K ) $.
    hlexch2.h4 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the exchange property.  (Contributed by NM,
       6-May-2012.) $)
    hlexch2 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ -. P .<_ X )
  -> ( P .<_ ( Q .\/ X ) -> Q .<_ ( P .\/ X ) ) ) $=
    ( chlt wcel clc w3a wbr wn co wi hlcvl cvlexch2 syl3an1 ) FMNFONCANDANH
    BNPCHGQRCDHESGQDCHESGQTFUAABCDEFGHIJKLUBUC $.
  $}

  ${
    hlexchb1.h1 $e |- B = ( Base ` K ) $.
    hlexchb1.h2 $e |- .<_ = ( le ` K ) $.
    hlexchb1.h3 $e |- .\/ = ( join ` K ) $.
    hlexchb1.h4 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the exchange property.  (Contributed by NM,
       16-Nov-2011.) $)
    hlexchb1 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ -. P .<_ X
      )
  -> ( P .<_ ( X .\/ Q ) <-> ( X .\/ P ) = ( X .\/ Q ) ) ) $=
    ( chlt wcel clc w3a wbr wn co wceq wb hlcvl cvlexchb1 syl3an1 ) FMNFONC
    ANDANHBNPCHGQRCHDESZGQHCESUETUAFUBABCDEFGHIJKLUCUD $.
  $}

  ${
    hlexchb2.h1 $e |- B = ( Base ` K ) $.
    hlexchb2.h2 $e |- .<_ = ( le ` K ) $.
    hlexchb2.h3 $e |- .\/ = ( join ` K ) $.
    hlexchb2.h4 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the exchange property.  (Contributed by NM,
       22-Jun-2012.) $)
    hlexchb2 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ -. P .<_ X
      )
  -> ( P .<_ ( Q .\/ X ) <-> ( P .\/ X ) = ( Q .\/ X ) ) ) $=
    ( chlt wcel clc w3a wbr wn co wceq wb hlcvl cvlexchb2 syl3an1 ) FMNFONC
    ANDANHBNPCHGQRCDHESZGQCHESUETUAFUBABCDEFGHIJKLUCUD $.
  $}

  ${
    $d A r $.  $d K r $.  $d P r $.  $d Q r $.
    hlsupr.h1 $e |- .<_ = ( le ` K ) $.
    hlsupr.h2 $e |- .\/ = ( join ` K ) $.
    hlsupr.h3 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the superposition property.  Theorem 13.2 in
       [Crawley] p. 107.  (Contributed by NM, 30-Jan-2012.) $)
    hlsupr $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ P =/= Q ) -> E. r e. A
      (
  r =/= P /\ r =/= Q /\ r .<_ ( P .\/ Q ) ) ) $=
    ( chlt wcel w3a wne cv co wbr wrex wi wn cbs cfv wral hlsuprexch simpld
    wa eqid imp ) EKLBALCALMZBCNZGOZBNUKCNUKBCDPFQMGARZUIUJULSBUKFQTBUKCDPF
    QUFCUKBDPFQSGEUAUBZUCAUMGBCDEFUMUGHIJUDUEUH $.
  $}

  ${
    $d A r $.  $d K r $.  $d P r $.  $d Q r $.
    hlsupr2.h1 $e |- .\/ = ( join ` K ) $.
    hlsupr2.h2 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the superposition property.  (Contributed by
       NM, 25-Nov-2012.) $)
    hlsupr2 $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> E. r e. A ( P .\/ r ) =
      (
  Q .\/ r ) ) $=
    ( chlt wcel w3a cv co wceq wrex wne cple wi wb syl cfv wbr hlsupr ex wa
    eqid clc simpl1 hlcvl simpl2 simpl3 simpr cvlsupr3 syl13anc rexbidva c0
    ne0i 3ad2ant2 r19.37zv bitrd mpbird ) EIJZBAJZCAJZKZBFLZDMCVFDMNZFAOZBC
    PZVFBPVFCPVFBCDMEQUAZUBKZFAOZRZVEVIVLABCDEVJFVJUFZGHUCUDVEVHVIVKRZFAOZV
    MVEVGVOFAVEVFAJZUEZEUGJZVCVDVQVGVOSVRVBVSVBVCVDVQUHEUITVBVCVDVQUJVBVCVD
    VQUKVEVQULABCVFDEVJHVNGUMUNUOVEAUPPZVPVMSVCVBVTVDABUQURVIVKFAUSTUTVA $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d K x $.  $d K y $.  $d K z $.
    $d x y $.  $d x z $.  $d y z $.
    hlhgt4.h1 $e |- B = ( Base ` K ) $.
    hlhgt4.h2 $e |- .< = ( lt ` K ) $.
    hlhgt4.h3 $e |- .0. = ( 0. ` K ) $.
    hlhgt4.h4 $e |- .1. = ( 1. ` K ) $.
    $( A Hilbert lattice has a height of at least 4.  (Contributed by NM,
       4-Dec-2011.) $)
    hlhgt4 $p |- ( K e. HL -> E. x e. B E. y e. B E. z e. B ( ( .0. .< x /\ x
      .<
  y ) /\ ( y .< z /\ z .< .1. ) ) ) $=
    ( wcel cv wne cfv co wbr wrex wa chlt coml ccla cal w3a cple catm wi wn
    cjn wral eqid ishlat2 simprr sylbi ) GUAMGUBMGUCMGUDMUEZANZCNZODNZUQOUS
    UROUSUQURGUJPZQGUFPZRUEDGUGPZSUHUQUSVARUIUQUSURUTQVARTURUSUQUTQVARUHDBU
    KTCVBUKAVBUKZHUQERUQURERTURUSERUSFERTTDBSCBSABSZTTVDAVBBCDEFUTGVAHIVAUL
    JUTULKLVBULUMUPVCVDUNUO $.
  $}

  ${
    $d .0. y $.  $d .0. z $.  $d .1. y $.  $d .1. z $.  $d .< y $.
    $d .< z $.  $d B x $.  $d B y $.  $d B z $.  $d K x $.  $d K y $.
    $d K z $.  $d x y $.  $d x z $.  $d y z $.
    hlhgt2.h1 $e |- B = ( Base ` K ) $.
    hlhgt2.h2 $e |- .< = ( lt ` K ) $.
    hlhgt2.h3 $e |- .0. = ( 0. ` K ) $.
    hlhgt2.h4 $e |- .1. = ( 1. ` K ) $.
    $( A Hilbert lattice has a height of at least 2.  (Contributed by NM,
       4-Dec-2011.) $)
    hlhgt2 $p |- ( K e. HL -> E. x e. B ( .0. .< x /\ x .< .1. ) ) $=
    ( vy.tru vz wcel cv wbr wa wrex wi ad3antrrr syl chlt hlhgt4 hlpos cops
    hlop op0cl simpllr simplr plttr syl13anc simpr op1cl rexlimdva reximdva
    cpo anim12d mpd ) EUAMZFKNZCOUSANZCOPZUTLNZCOVBDCOPZPZLBQZABQZKBQFUTCOZ
    UTDCOZPZABQZKBALCDEFGHIJUBURVFVJKBURUSBMZPZVEVIABVLUTBMZPZVDVILBVNVBBMZ
    PZVAVGVCVHVPEUOMZFBMZVKVMVAVGRURVQVKVMVOEUCSZVPEUDMZVRURVTVKVMVOEUESZBE
    FGIUFTURVKVMVOUGVLVMVOUHZBCEFUSUTGHUIUJVPVQVMVODBMZVCVHRVSWBVNVOUKVPVTW
    CWABDEGJULTBCEUTVBDGHUIUJUPUMUNUMUQ $.
  $}

  ${
    $d .0. x $.  $d .1. x $.  $d .< x $.  $d K x $.
    hl0lt1N.h1 $e |- .< = ( lt ` K ) $.
    hl0lt1N.h2 $e |- .0. = ( 0. ` K ) $.
    hl0lt1N.h3 $e |- .1. = ( 1. ` K ) $.
    $( Lattice 0 is less than lattice 1 in a Hilbert lattice.  (Contributed
       by NM, 4-Dec-2011.)  (New usage is discouraged.) $)
    hl0lt1N $p |- ( K e. HL -> .0. .< .1. ) $=
    ( vx.wal chlt wcel cv wbr wa cbs cfv wrex eqid hlhgt2 adantr syl cpo wi
    hlpos cops hlop op0cl simpr op1cl plttr syl13anc rexlimdva mpd ) CIJZDH
    KZALUNBALMZHCNOZPDBALZHUPABCDUPQZEFGRUMUOUQHUPUMUNUPJZMZCUAJZDUPJZUSBUP
    JZUOUQUBUMVAUSCUCSUTCUDJZVBUMVDUSCUESZUPCDURFUFTUMUSUGUTVDVCVEUPBCURGUH
    TUPACDUNBUREUIUJUKUL $.
  $}

  ${
    hlexch3.h1 $e |- B = ( Base ` K ) $.
    hlexch3.h2 $e |- .<_ = ( le ` K ) $.
    hlexch3.h3 $e |- .\/ = ( join ` K ) $.
    hlexch3.h4 $e |- ./\ = ( meet ` K ) $.
    hlexch3.h5 $e |- .0. = ( 0. ` K ) $.
    hlexch3.h6 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the exchange property.  ( upstream label
       atexch analog.)  (Contributed by NM, 15-Nov-2011.) $)
    hlexch3 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ ( P ./\ X )
      =
  .0. ) -> ( P .<_ ( X .\/ Q ) -> Q .<_ ( X .\/ P ) ) ) $=
    ( chlt wcel co wbr clc w3a wceq wi hlcvl cvlexch3 syl3an1 ) FQRFUARCARD
    ARIBRUBCIHSJUCCIDESGTDICESGTUDFUEABCDEFGHIJKLMNOPUFUG $.
  $}

  ${
    hlexch4N.h1 $e |- B = ( Base ` K ) $.
    hlexch4N.h2 $e |- .<_ = ( le ` K ) $.
    hlexch4N.h3 $e |- .\/ = ( join ` K ) $.
    hlexch4N.h4 $e |- ./\ = ( meet ` K ) $.
    hlexch4N.h5 $e |- .0. = ( 0. ` K ) $.
    hlexch4N.h6 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the exchange property.  Part of Definition 7.8
       of [MaedaMaeda] p. 32.  (Contributed by NM, 15-Nov-2011.)
       (New usage is discouraged.) $)
    hlexch4N $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ ( P ./\ X )
      =
  .0. ) -> ( P .<_ ( X .\/ Q ) <-> ( X .\/ P ) = ( X .\/ Q ) ) ) $=
    ( chlt wcel co wceq clc w3a wbr wb hlcvl cvlexch4N syl3an1 ) FQRFUARCAR
    DARIBRUBCIHSJTCIDESZGUCICESUHTUDFUEABCDEFGHIJKLMNOPUFUG $.
  $}

  ${
    hlatexchb1.h1 $e |- .<_ = ( le ` K ) $.
    hlatexchb1.h2 $e |- .\/ = ( join ` K ) $.
    hlatexchb1.h3 $e |- A = ( Atoms ` K ) $.
    $( A version of ~ hlexchb1 for atoms.  (Contributed by NM,
       15-Nov-2011.) $)
    hlatexchb1 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/= R )
  -> ( P .<_ ( R .\/ Q ) <-> ( R .\/ P ) = ( R .\/ Q ) ) ) $=
    ( chlt wcel clc w3a wne co wbr wceq wb hlcvl cvlatexchb1 syl3an1 ) FKLF
    MLBALCALDALNBDOBDCEPZGQDBEPUCRSFTABCDEFGHIJUAUB $.
  $}

  ${
    hlatexchb2.h1 $e |- .<_ = ( le ` K ) $.
    hlatexchb2.h2 $e |- .\/ = ( join ` K ) $.
    hlatexchb2.h3 $e |- A = ( Atoms ` K ) $.
    $( A version of ~ hlexchb2 for atoms.  (Contributed by NM,
       7-Feb-2012.) $)
    hlatexchb2 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/= R )
  -> ( P .<_ ( Q .\/ R ) <-> ( P .\/ R ) = ( Q .\/ R ) ) ) $=
    ( chlt wcel clc w3a wne co wbr wceq wb hlcvl cvlatexchb2 syl3an1 ) FKLF
    MLBALCALDALNBDOBCDEPZGQBDEPUCRSFTABCDEFGHIJUAUB $.
  $}

  ${
    hlatexch1.h1 $e |- .<_ = ( le ` K ) $.
    hlatexch1.h2 $e |- .\/ = ( join ` K ) $.
    hlatexch1.h3 $e |- A = ( Atoms ` K ) $.
    $( Atom exchange property.  (Contributed by NM, 7-Jan-2012.) $)
    hlatexch1 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/= R )
      ->
  ( P .<_ ( R .\/ Q ) -> Q .<_ ( R .\/ P ) ) ) $=
    ( chlt wcel clc w3a wne co wbr wi hlcvl cvlatexch1 syl3an1 ) FKLFMLBALC
    ALDALNBDOBDCEPGQCDBEPGQRFSABCDEFGHIJTUA $.
  $}

  ${
    hlatexch2.h1 $e |- .<_ = ( le ` K ) $.
    hlatexch2.h2 $e |- .\/ = ( join ` K ) $.
    hlatexch2.h3 $e |- A = ( Atoms ` K ) $.
    $( Atom exchange property.  (Contributed by NM, 8-Jan-2012.) $)
    hlatexch2 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/= R )
      ->
  ( P .<_ ( Q .\/ R ) -> Q .<_ ( P .\/ R ) ) ) $=
    ( chlt wcel clc w3a wne co wbr wi hlcvl cvlatexch2 syl3an1 ) FKLFMLBALC
    ALDALNBDOBCDEPGQCBDEPGQRFSABCDEFGHIJTUA $.
  $}

  ${
    $d .<_ y $.  $d A y $.  $d B y $.  $d X y $.
    hlatmstcOLDN.h1 $e |- B = ( Base ` K ) $.
    hlatmstcOLDN.h2 $e |- .<_ = ( le ` K ) $.
    hlatmstcOLDN.h3 $e |- U = ( lub ` K ) $.
    hlatmstcOLDN.h4 $e |- A = ( Atoms ` K ) $.
    $( An atomic, complete, orthomodular lattice is atomistic i.e. every
       element is the join of the atoms under it.  See remark before
       Proposition 1 in [Kalmbach] p. 140; also remark in
       [BeltramettiCassinelli] p. 98.  ( upstream label hatomistici
       analog.)  (Contributed by NM, 21-Oct-2011.)
       (New usage is discouraged.) $)
    hlatmstcOLDN $p |- ( ( K e. HL /\ X e. B ) -> ( U ` { y e. A | y .<_ X } )
      =
  X ) $=
    ( chlt wcel coml ccla cal w3a cv wbr crab wceq hlomcmat atlatmstc sylan
    cfv ) ELMENMEOMEPMQGBMCRGFSCATDUEGUAEUBABCDEFGHIJKUCUD $.
  $}

  ${
    $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.  $d Y p $.
    hlatle.h1 $e |- B = ( Base ` K ) $.
    hlatle.h2 $e |- .<_ = ( le ` K ) $.
    hlatle.h3 $e |- A = ( Atoms ` K ) $.
    $( The ordering of two Hilbert lattice elements is determined by the
       atoms under them.  ( upstream label chrelat3 analog.)  (Contributed
       by NM, 4-Nov-2011.) $)
    hlatle $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( X .<_ Y <-> A. p e. A (
      p
  .<_ X -> p .<_ Y ) ) ) $=
    ( chlt wcel coml ccla cal w3a wbr cv wi wral hlomcmat atlatle syl3an1
    wb ) CKLCMLCNLCOLPEBLFBLEFDQGRZEDQUEFDQSGATUDCUAABCDEFGHIJUBUC $.
  $}

  ${
    $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.  $d Y p $.
    hlateq.h1 $e |- B = ( Base ` K ) $.
    hlateq.h2 $e |- .<_ = ( le ` K ) $.
    hlateq.h3 $e |- A = ( Atoms ` K ) $.
    $( The equality of two Hilbert lattice elements is determined by the
       atoms under them.  ( upstream label chrelat4i analog.)  (Contributed
       by NM, 24-May-2012.) $)
    hlateq $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( A. p e. A ( p .<_ X <->
      p
  .<_ Y ) <-> X = Y ) ) $=
    ( chlt wcel w3a cv wbr wb wral wa wi hlatle wceq ralbiim 3com23 anbi12d
    bitr4id clat hllat latasymb syl3an1 bitrd ) CKLZEBLZFBLZMZGNZEDOZUOFDOZ
    PGAQZEFDOZFEDOZRZEFUAZUNURUPUQSGAQZUQUPSGAQZRVAUPUQGAUBUNUSVCUTVDABCDEF
    GHIJTUKUMULUTVDPABCDFEGHIJTUCUDUEUKCUFLULUMVAVBPCUGBCDEFHIUHUIUJ $.
  $}

  ${
    $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.  $d Y p $.
    hlrelat1.h1 $e |- B = ( Base ` K ) $.
    hlrelat1.h2 $e |- .<_ = ( le ` K ) $.
    hlrelat1.h3 $e |- .< = ( lt ` K ) $.
    hlrelat1.h4 $e |- A = ( Atoms ` K ) $.
    $( An atomistic lattice with 0 is relatively atomic.  Part of Lemma 7.2
       of [MaedaMaeda] p. 30.  ( upstream label chpssati , with ` /\ `
       swapped, analog.)  (Contributed by NM, 4-Dec-2011.) $)
    hlrelat1 $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( X .< Y -> E. p e. A (
  -. p .<_ X /\ p .<_ Y ) ) ) $=
    ( chlt wcel coml ccla cal w3a wbr cv wn wrex hlomcmat atlrelat1 syl3an1
    wa wi ) DMNDONDPNDQNRFBNGBNFGCSHTZFESUAUHGESUFHAUBUGDUCABCDEFGHIJKLUDUE
    $.
  $}

  ${
    $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.  $d Y p $.
    hlrelat5N.h1 $e |- B = ( Base ` K ) $.
    hlrelat5N.h2 $e |- .<_ = ( le ` K ) $.
    hlrelat5N.h3 $e |- .< = ( lt ` K ) $.
    hlrelat5N.h4 $e |- .\/ = ( join ` K ) $.
    hlrelat5N.h5 $e |- A = ( Atoms ` K ) $.
    $( An atomistic lattice with 0 is relatively atomic, using the
       definition in Remark 2 of [Kalmbach] p. 149.  (Contributed by NM,
       21-Oct-2011.)  (New usage is discouraged.) $)
    hlrelat5N $p |- ( ( ( K e. HL /\ X e. B /\ Y e. B ) /\ X .< Y ) -> E. p e.
      A
  ( X .< ( X .\/ p ) /\ p .<_ Y ) ) $=
    ( wcel w3a wbr wa wb bitr4d chlt cv co wrex wn hlrelat1 imp clat atbase
    hllat id wne cvv pltval syl3an3 latlej1 biantrurd wceq latleeqj1 3com23
    ovexd latjcom eqeq1d notbid nesym bitr4di syl3an 3expa rexbidva 3adant3
    anbi1d adantr mpbird ) EUAOZGBOZHBOZPZGHCQZRGGIUBZDUCZCQZVSHFQZRZIAUDZV
    SGFQZUEZWBRZIAUDZVQVRWHABCEFGHIJKLNUFUGVQWDWHSZVRVNVOWIVPVNVORZWCWGIAWJ
    VSAOZRWAWFWBVNVOWKWAWFSZVNEUHOZVOVOWKVSBOZWLEUJVOUKABVSEJNUIWMVOWNPZWAG
    VTULZWFWOWAGVTFQZWPRZWPWNWMVOVTUMOWAWRSWNGVSDVAUHBUMCEFGVTKLUNUOWOWQWPB
    DEFGVSJKMUPUQTWOWFVTGURZUEWPWOWEWSWOWEVSGDUCZGURZWSWMWNVOWEXASBDEFVSGJK
    MUSUTWOVTWTGBDEGVSJMVBVCTVDGVTVEVFTVGVHVKVIVJVLVM $.
  $}

  ${
    $d .< p $.  $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.
    $d Y p $.
    hlrelat.h1 $e |- B = ( Base ` K ) $.
    hlrelat.h2 $e |- .<_ = ( le ` K ) $.
    hlrelat.h3 $e |- .< = ( lt ` K ) $.
    hlrelat.h4 $e |- .\/ = ( join ` K ) $.
    hlrelat.h5 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice is relatively atomic.  Remark 2 of [Kalmbach]
       p. 149.  ( upstream label chrelati analog.)  (Contributed by NM,
       4-Feb-2012.) $)
    hlrelat $p |- ( ( ( K e. HL /\ X e. B /\ Y e. B ) /\ X .< Y ) -> E. p e. A
      (
  X .< ( X .\/ p ) /\ ( X .\/ p ) .<_ Y ) ) $=
    ( chlt wcel wbr wa wrex imp w3a cv hlrelat1 clat simpll1 hllatd simpll2
    wn co wb atbase adantl latnle syl3anc adantr biantrurd simpll3 latjle12
    pltle syl13anc bitrd anbi12d rexbidva mpbid ) EOPZGBPZHBPZUAZGHCQZRZIUB
    ZGFQUHZVKHFQZRZIASZGGVKDUIZCQZVPHFQZRZIASVHVIVOABCEFGHIJKLNUCTVJVNVSIAV
    JVKAPZRZVLVQVMVRWAEUDPZVFVKBPZVLVQUJWAEVEVFVGVIVTUEUFZVEVFVGVIVTUGZVTWC
    VJABVKEJNUKULZBCDEFGVKJKLMUMUNWAVMGHFQZVMRZVRWAWGVMVJWGVTVHVIWGOBBCEFGH
    KLUSTUOUPWAWBVFWCVGWHVRUJWDWEWFVEVFVGVIVTUQBDEFGVKHJKMURUTVAVBVCVD $.
  $}

  ${
    $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.  $d Y p $.
    hlrelat2.h1 $e |- B = ( Base ` K ) $.
    hlrelat2.h2 $e |- .<_ = ( le ` K ) $.
    hlrelat2.h3 $e |- A = ( Atoms ` K ) $.
    $( A consequence of relative atomicity.  ( upstream label chrelat2i
       analog.)  (Contributed by NM, 5-Feb-2012.) $)
    hlrelat2 $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( -. X .<_ Y <-> E. p
      e.
  A ( p .<_ X /\ -. p .<_ Y ) ) ) $=
    ( wcel w3a wbr wn wa cfv wb eqid wi syl13anc chlt cv wrex cmee co hllat
    cplt latnlemlt syl3an1 cjn simp1 latmcl simp2 hlrelat ex syl3anc simpl1
    clat hllatd adantr atbase adantl simpl2 latjle12 simpr biimtrrdi simpl3
    adantld latlem12 notbid latnle bitrd anbi12d pm3.21 orcom imor 3bitr4ri
    wo pm4.55 sylib con2i adantrl jcad reximdva syld wral lattr exp4b com34
    sylbid com23 ralrimdv iman ralbii ralnex bitri imbitrdi con2d impbid )
    CUAKZEBKZFBKZLZEFDMZNZGUBZEDMZXFFDMZNZOZGAUCZXCXEEFCUDPZUEZECUGPZMZXKWT
    CURKZXAXBXEXOQCUFZBXNCDXLEFHIXNRZXLRZUHUIXCXOXMXMXFCUJPZUEZXNMZYAEDMZOZ
    GAUCZXKXCWTXMBKZXAXOYESWTXAXBUKWTXPXAXBYFXQBCXLEFHXSULUIZWTXAXBUMWTYFXA
    LXOYEABXNXTCDXMEGHIXRXTRZJUNUOUPXCYDXJGAXCXFAKZOZYDXGXIYJYCXGYBYJYCXMED
    MZXGOZXGYJXPYFXFBKZXAYLYCQYJCWTXAXBYIUQUSZXCYFYIYGUTZYIYMXCABXFCHJVAVBZ
    WTXAXBYIVCZBXTCDXMXFEHIYHVDTZYKXGVEVFVHYJYDXGXHOZNZYLOXIYJYTYBYLYCYJYTX
    FXMDMZNZYBYJYSUUAYJXPYMXAXBYSUUAQYNYPYQWTXAXBYIVGZBCDXLXFEFHIXSVITVJYJX
    PYFYMUUBYBQYNYOYPBXNXTCDXMXFHIXRYHVKUPVLYRVMYTXGXIYKXHYTXGOZXHXGYSSZUUD
    NZXHXGVNYSXGNZVRUUGYSVRUUFUUEYSUUGVOYSXGVSXGYSVPVQVTWAWBVFWCWDWEWJXCXDX
    KXCXDXGXHSZGAWFZXKNZXCXDUUHGAXCYIXDUUHXCYIXGXDXHXCYIXGXDXHYJXPYMXAXBXGX
    DOXHSYNYPYQUUCBCDXFEFHIWGTWHWIWKWLUUIXJNZGAWFUUJUUHUUKGAXGXHWMWNXJGAWOW
    PWQWRWS $.
  $}

  ${
    exatleN.h1 $e |- B = ( Base ` K ) $.
    exatleN.h2 $e |- .<_ = ( le ` K ) $.
    exatleN.h3 $e |- .\/ = ( join ` K ) $.
    exatleN.h4 $e |- A = ( Atoms ` K ) $.
    $( A condition for an atom to be less than or equal to a lattice
       element.  Part of proof of Lemma A in [Crawley] p. 112.
       (Contributed by NM, 28-Apr-2012.)  (New usage is discouraged.) $)
    exatleN $p |- ( ( ( K e. HL /\ X e. B ) /\ ( P e. A /\ Q e. A /\ R e. A )
      /\
  ( P .<_ X /\ -. Q .<_ X /\ R .<_ ( P .\/ Q ) ) ) -> ( R .<_ X <-> R = P ) )
  $=
    ( wcel wa w3a wbr wn atbase syl chlt co wceq wne simpl32 simp11l hllatd
    simp122 clat simp121 simp123 latjcl syl3anc simp11r 3jca hlatexch1 sylc
    simp2 simp133 simp131 simp3 wb latjle12 syl13anc mpbi2and lattrd 3expia
    mtod ex necon4ad simp31 breq1 syl5ibrcom impbid ) GUANZIBNZOZCANZDANZEA
    NZPZCIHQZDIHQZRZECDFUBHQZPZPZEIHQZECUCZWGWHECWGECUDZWHRWGWJOWHWCWBWDWEV
    QWAWJUEWGWJWHWCWGWJWHPZBGHDCEFUBZIJKWKGVOVPWAWFWJWHUFZUGZWKVSDBNVRVSVTV
    QWFWJWHUHZABDGJMSTWKGUINZCBNZEBNZWLBNWNWKVRWQVRVSVTVQWFWJWHUJZABCGJMSTZ
    WKVTWRVRVSVTVQWFWJWHUKZABEGJMSTZBFGCEJLULUMVOVPWAWFWJWHUNZWKVOVTVSVRPZW
    JPWEDWLHQWKVOXDWJWMWKVTVSVRXAWOWSUOWGWJWHURUOWBWDWEVQWAWJWHUSAEDCFGHKLM
    UPUQWKWBWHWLIHQZWBWDWEVQWAWJWHUTWGWJWHVAWKWPWQWRVPWBWHOXEVBWNWTXBXCBFGH
    CEIJKLVCVDVEVFVGVHVIVJWGWHWIWBVQWAWBWDWEVKECIHVLVMVN $.
  $}

  ${
    $d A p $.  $d A q $.  $d A x $.  $d K p $.  $d K q $.  $d K x $.
    $d p q $.  $d p x $.  $d q x $.
    hl2at.h1 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has at least 2 atoms.  (Contributed by NM,
       5-Dec-2011.) $)
    hl2at $p |- ( K e. HL -> E. p e. A E. q e. A p =/= q ) $=
    ( vx.wal chlt wcel cp0 cfv cv wbr wa wrex eqid wn syl hlrelat1 reximi
    wi cplt cp1 cbs hlhgt2 cple simpl cops adantr op0cl simpr syl3anc op1cl
    wne hlop mpd3an3 anim12d reeanv nbrne2 ad2ant2lr sylbir syl6 rexlimdva
    mpd ) BGHZBIJZFKZBUAJZLZVFBUBJZVGLZMZFBUCJZNDKZCKZUMZCANZDANZFVLVGVIBVE
    VLOZVGOZVEOZVIOZUDVDVKVQFVLVDVFVLHZMZVKVMVEBUEJZLPZVMVFWDLZMZDANZVNVFWD
    LPZVNVIWDLZMZCANZMZVQWCVHWHVJWLWCVDVEVLHZWBVHWHTVDWBUFWCBUGHZWNVDWOWBBU
    NUHZVLBVEVRVTUIQVDWBUJAVLVGBWDVEVFDVRWDOZVSERUKVDWBVIVLHZVJWLTWCWOWRWPV
    LVIBVRWAULQAVLVGBWDVFVICVRWQVSERUOUPWMWGWKMZCANZDANVQWGWKDAACUQWTVPDAWS
    VOCAWFWIVOWEWJVMVNVFWDURUSSSUTVAVBVC $.
  $}

  ${
    $d A p $.  $d A q $.  $d K p $.  $d K q $.  $d p q $.
    atex.h1 $e |- A = ( Atoms ` K ) $.
    $( At least one atom exists.  (Contributed by NM, 15-Jul-2012.) $)
    atex $p |- ( K e. HL -> A =/= (/) ) $=
    ( vp vq chlt wcel cv wex c0 wne wrex hl2at wa df-rex exsimpl syl sylibr
    sylbi n0 ) BFGZDHZAGZDIZAJKUAUBEHKEALZDALZUDABEDCMUFUCUENDIUDUEDAOUCUED
    PSQDATR $.
  $}

  ${
    intnatN.h1 $e |- B = ( Base ` K ) $.
    intnatN.h2 $e |- .<_ = ( le ` K ) $.
    intnatN.h3 $e |- ./\ = ( meet ` K ) $.
    intnatN.h4 $e |- A = ( Atoms ` K ) $.
    $( If the intersection with a non-majorizing element is an atom, the
       intersecting element is not an atom.  (Contributed by NM,
       26-Jun-2012.)  (New usage is discouraged.) $)
    intnatN $p |- ( ( ( K e. HL /\ X e. B /\ Y e. B ) /\ ( -. Y .<_ X /\ ( X
      ./\
  Y ) e. A ) ) -> -. Y e. A ) $=
    ( chlt wcel w3a wn co wa ex wceq syl3anc wbr cp0 cfv wne hlatl 3ad2ant1
    ad2antrr eqid atn0 sylancom clat simpll1 hllatd simpll2 simpll3 latmcom
    cal simplr wb syl simpr atnle mpbid eqtrd necon3ad syld impr ) CLMZFBMZ
    GBMZNZGFDUAOZFGEPZAMZGAMZOZVKVLQZVNVMCUBUCZUDZVPVQVNVSVQVNCUQMZVSVKVTVL
    VNVHVIVTVJCUEZUFUGAVMCVRVRUHZKUIUJRVQVOVMVRVQVOVMVRSVQVOQZVMGFEPZVRWCCU
    KMVIVJVMWDSWCCVHVIVJVLVOULZUMVHVIVJVLVOUNZVHVIVJVLVOUOBCEFGHJUPTWCVLWDV
    RSZVKVLVOURWCVTVOVIVLWGUSWCVHVTWEWAUTVQVOVAWFABGCDEFVRHIJWBKVBTVCVDRVEV
    FVG $.
  $}

  ${
    2llnne2N.h1 $e |- .<_ = ( le ` K ) $.
    2llnne2N.h2 $e |- .\/ = ( join ` K ) $.
    2llnne2N.h3 $e |- A = ( Atoms ` K ) $.
    $( Condition implying that two intersecting lines are different.
       (Contributed by NM, 13-Jun-2012.)  (New usage is discouraged.) $)
    2llnne2N $p |- ( ( K e. HL /\ ( P e. A /\ R e. A ) /\ -. P .<_ ( R .\/ Q )
      )
  -> ( R .\/ P ) =/= ( R .\/ Q ) ) $=
    ( chlt wcel wa co wbr wn wne wceq simpl simprr simprl syl3anc syl5ibcom
    hlatlej2 breq2 necon3bd 3impia ) FKLZBALZDALZMZBDCENZGOZPDBENZULQUHUKMZ
    UMUNULUOBUNGOZUNULRUMUOUHUJUIUPUHUKSUHUIUJTUHUIUJUAADBEFGHIJUDUBUNULBGU
    EUCUFUG $.
  $}

  ${
    2llnneN.h1 $e |- .<_ = ( le ` K ) $.
    2llnneN.h2 $e |- .\/ = ( join ` K ) $.
    2llnneN.h3 $e |- A = ( Atoms ` K ) $.
    $( Condition implying that two intersecting lines are different.
       (Contributed by NM, 29-May-2012.)  (New usage is discouraged.) $)
    2llnneN $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/= Q /\
  -. R .<_ ( P .\/ Q ) ) ) -> ( R .\/ P ) =/= ( R .\/ Q ) ) $=
    ( chlt wcel w3a wne co wbr wn simp21 simp23 wi wa simp22 3jca hlatexch2
    simp1 syld3an2 con3d 3exp imp4a 3imp 2llnne2N syl121anc ) FKLZBALZCALZD
    ALZMZBCNZDBCEOGPZQZUAZMUMUNUPBDCEOZGPZQZDBEOVBNUMUQVAUEUMUNUOUPVARUMUNU
    OUPVASUMUQVAVDUMUQURUTVDUMUQURUTVDTUMUQURMZVCUSUMUNUPUOMUQURVCUSTVEUNUP
    UOUMUNUOUPURRUMUNUOUPURSUMUNUOUPURUBUCABDCEFGHIJUDUFUGUHUIUJABCDEFGHIJU
    KUL $.
  $}

  ${
    cvr1.h1 $e |- B = ( Base ` K ) $.
    cvr1.h2 $e |- .<_ = ( le ` K ) $.
    cvr1.h3 $e |- .\/ = ( join ` K ) $.
    cvr1.h4 $e |- C = ( <o ` K ) $.
    cvr1.h5 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice has the covering property.  Proposition 1(ii) in
       [Kalmbach] p. 140 (and its converse).  ( upstream label chcv1
       analog.)  (Contributed by NM, 17-Nov-2011.) $)
    cvr1 $p |- ( ( K e. HL /\ X e. B /\ P e. A ) -> ( -. P .<_ X <-> X C ( X
      .\/
  P ) ) ) $=
    ( chlt wcel coml ccla clc w3a wbr wn co wb hlomcmcv cvlcvr1 syl3an1 ) F
    NOFPOFQOFROSHBODAODHGTUAHHDEUBCTUCFUDABCDEFGHIJKLMUEUF $.
  $}

  ${
    cvr2N.h1 $e |- B = ( Base ` K ) $.
    cvr2N.h2 $e |- .< = ( lt ` K ) $.
    cvr2N.h3 $e |- .\/ = ( join ` K ) $.
    cvr2N.h4 $e |- C = ( <o ` K ) $.
    cvr2N.h5 $e |- A = ( Atoms ` K ) $.
    $( Less-than and covers equivalence in a Hilbert lattice.  ( upstream
       label chcv2 analog.)  (Contributed by NM, 7-Feb-2012.)
       (New usage is discouraged.) $)
    cvr2N $p |- ( ( K e. HL /\ X e. B /\ P e. A ) -> ( X .< ( X .\/ P ) <-> X C
      (
  X .\/ P ) ) ) $=
    ( chlt wcel w3a cple cfv wbr wn co hllat 3ad2ant1 simp2 atbase 3ad2ant3
    clat wb eqid latnle syl3anc cvr1 bitr3d ) GNOZHBOZDAOZPZDHGQRZSTZHHDFUA
    ZESZHUTCSUQGUGOZUODBOZUSVAUHUNUOVBUPGUBUCUNUOUPUDUPUNVCUOABDGIMUEUFBEFG
    URHDIURUIZJKUJUKABCDFGURHIVDKLMULUM $.
  $}

  ${
    $d .< p $.  $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.
    $d Y p $.
    hlrelat3.h1 $e |- B = ( Base ` K ) $.
    hlrelat3.h2 $e |- .<_ = ( le ` K ) $.
    hlrelat3.h3 $e |- .< = ( lt ` K ) $.
    hlrelat3.h4 $e |- .\/ = ( join ` K ) $.
    hlrelat3.h5 $e |- C = ( <o ` K ) $.
    hlrelat3.h6 $e |- A = ( Atoms ` K ) $.
    $( The Hilbert lattice is relatively atomic.  Stronger version of
       ~ hlrelat .  (Contributed by NM, 2-May-2012.) $)
    hlrelat3 $p |- ( ( ( K e. HL /\ X e. B /\ Y e. B ) /\ X .< Y ) -> E. p e. A
      (
  X C ( X .\/ p ) /\ ( X .\/ p ) .<_ Y ) ) $=
    ( chlt wcel wbr wa w3a cv wn wrex co hlrelat1 simp3l wb simp1l1 simp1l2
    imp simp2 cvr1 mpbid simp1l simp1r pltle sylc simp3r clat hllatd atbase
    syl3anc syl simp1l3 latjle12 syl13anc mpbi2and jca 3exp reximdvai mpd )
    FQRZHBRZIBRZUAZHIDSZTZJUBZHGSUCZVSIGSZTZJAUDZHHVSEUEZCSZWDIGSZTZJAUDVPV
    QWCABDFGHIJKLMPUFUKVRWBWGJAVRVSARZWBWGVRWHWBUAZWEWFWIVTWEVRWHVTWAUGWIVM
    VNWHVTWEUHVMVNVOVQWHWBUIZVMVNVOVQWHWBUJZVRWHWBULZABCVSEFGHKLNOPUMVCUNWI
    HIGSZWAWFWIVPVQWMVPVQWHWBUOVPVQWHWBUPQBBDFGHILMUQURVRWHVTWAUSWIFUTRVNVS
    BRZVOWMWATWFUHWIFWJVAWKWIWHWNWLABVSFKPVBVDVMVNVOVQWHWBVEBEFGHVSIKLNVFVG
    VHVIVJVKVL $.
  $}

  ${
    $d .<_ p $.  $d A p $.  $d B p $.  $d C p $.  $d K p $.  $d X p $.
    $d Y p $.
    cvrval3.h1 $e |- B = ( Base ` K ) $.
    cvrval3.h2 $e |- .<_ = ( le ` K ) $.
    cvrval3.h3 $e |- .\/ = ( join ` K ) $.
    cvrval3.h4 $e |- C = ( <o ` K ) $.
    cvrval3.h5 $e |- A = ( Atoms ` K ) $.
    $( Binary relation expressing ` Y ` covers ` X ` .  (Contributed by NM,
       16-Jun-2012.) $)
    cvrval3 $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( X C Y <-> E. p e. A (
      -.
  p .<_ X /\ ( X .\/ p ) = Y ) ) ) $=
    ( chlt wcel w3a wbr wa syl3anc cv wn wceq wrex cplt eqid cvrlt hlrelat3
    co cfv syldan simp3l wb simp1l1 simp1l2 simp2 cvr1 mpbird hllatd atbase
    clat 3ad2ant2 latjcl syl31anc simp3r cpo hlpos simp1l3 simp1r cvrnbtwn2
    syl syl131anc mpbi2and jca reximdvai mpd ex simp11 simp12 mpbid breqtrd
    3exp rexlimdv3a impbid ) EOPZGBPZHBPZQZGHCRZIUAZGFRUBZGWJDUIZHUCZSZIAUD
    ZWHWIWOWHWISZGWLCRZWLHFRZSZIAUDZWOWHWIGHEUEUJZRWTOBCXAEGHJXAUFZMUGABCXA
    DEFGHIJKXBLMNUHUKWPWSWNIAWPWJAPZWSWNWPXCWSQZWKWMXDWKWQWPXCWQWRULZXDWEWF
    XCWKWQUMZWEWFWGWIXCWSUNZWEWFWGWIXCWSUOZWPXCWSUPABCWJDEFGJKLMNUQZTURXDGW
    LXARZWRWMXDWEWFWLBPZWQXJXGXHXDEVAPWFWJBPZXKXDEXGUSXHXCWPXLWSABWJEJNUTVB
    BDEGWJJLVCTZXEOBCXAEGWLJXBMUGVDWPXCWQWRVEXDEVFPZWFWGXKWIXJWRSWMUMXDWEXN
    XGEVGVKXHWEWFWGWIXCWSVHXMWHWIXCWSVIBCXAEFGHWLJKXBMVJVLVMVNWBVOVPVQWHWNW
    IIAWHXCWNQZGWLHCXOWKWQWHXCWKWMULXOWEWFXCXFWEWFWGXCWNVRWEWFWGXCWNVSWHXCW
    NUPXITVTWHXCWKWMVEWAWCWD $.
  $}

  ${
    $d .< p $.  $d A p $.  $d B p $.  $d C p $.  $d K p $.  $d X p $.
    $d Y p $.
    cvrval4N.h1 $e |- B = ( Base ` K ) $.
    cvrval4N.h2 $e |- .< = ( lt ` K ) $.
    cvrval4N.h3 $e |- .\/ = ( join ` K ) $.
    cvrval4N.h4 $e |- C = ( <o ` K ) $.
    cvrval4N.h5 $e |- A = ( Atoms ` K ) $.
    $( Binary relation expressing ` Y ` covers ` X ` .  (Contributed by NM,
       16-Jun-2012.)  (New usage is discouraged.) $)
    cvrval4N $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( X C Y <-> ( X .< Y /\
  E. p e. A ( X .\/ p ) = Y ) ) ) $=
    ( chlt wcel w3a wbr wrex wa cv co wceq cvrlt cple wn eqid cvrval3 simpr
    cfv reximi biimtrdi imp jca ex simp1r simp3 breqtrrd wb simp1l1 simp1l2
    simp2 cvr1 syl3anc cvr2N bitr4d mpbird reximdvai expimpd sylibrd impbid
    3exp ) FOPZGBPZHBPZQZGHCRZGHDRZGIUAZEUBZHUCZIASZTZVPVQWCVPVQTVRWBOBCDFG
    HJKMUDVPVQWBVPVQVSGFUEUJZRUFZWATZIASZWBABCEFWDGHIJWDUGZLMNUHZWFWAIAWEWA
    UIUKULUMUNUOVPWCWGVQVPVRWBWGVPVRTZWAWFIAWJVSAPZWAWFWJWKWAQZWEWAWLWEGVTD
    RZWLGHVTDVPVRWKWAUPWJWKWAUQZURWLWEGVTCRZWMWLVMVNWKWEWOUSVMVNVOVRWKWAUTZ
    VMVNVOVRWKWAVAZWJWKWAVBZABCVSEFWDGJWHLMNVCVDWLVMVNWKWMWOUSWPWQWRABCVSDE
    FGJKLMNVEVDVFVGWNUNVLVHVIWIVJVK $.
  $}

  ${
    $d ./\ p $.  $d .<_ p $.  $d A p $.  $d B p $.  $d C p $.  $d K p $.
    $d X p $.  $d Y p $.
    cvrval5.h1 $e |- B = ( Base ` K ) $.
    cvrval5.h2 $e |- .<_ = ( le ` K ) $.
    cvrval5.h3 $e |- .\/ = ( join ` K ) $.
    cvrval5.h4 $e |- ./\ = ( meet ` K ) $.
    cvrval5.h5 $e |- C = ( <o ` K ) $.
    cvrval5.h6 $e |- A = ( Atoms ` K ) $.
    $( Binary relation expressing ` X ` covers ` X ./\ Y ` .  (Contributed
       by NM, 7-Dec-2012.) $)
    cvrval5 $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( ( X ./\ Y ) C X <-> E.
      p
  e. A ( -. p .<_ Y /\ ( p .\/ ( X ./\ Y ) ) = X ) ) ) $=
    ( wcel co wbr wa chlt w3a cv wn wceq wrex wb simp1 hllat latmcl syl3an1
    simp2 cvrval3 syl3anc 3ad2ant1 ad2antrr atbase ad2antlr latlej2 breqtrd
    clat simpr biantrurd simpll2 simpll3 latlem12 syl13anc bitr2d notbid ex
    pm5.32rd adantr adantl latjcom eqeq1d anbi2d bitrd rexbidva ) EUAQZHBQZ
    IBQZUBZHIGRZHCSZJUCZWCFSZUDZWCWEDRZHUEZTZJAUFZWEIFSZUDZWEWCDRZHUEZTZJAU
    FWBVSWCBQZVTWDWKUGVSVTWAUHVSEVAQZVTWAWQEUIZBEGHIKNUJUKZVSVTWAULABCDEFWC
    HJKLMOPUMUNWBWJWPJAWBWEAQZTZWJWMWITWPXBWIWGWMXBWIWGWMUGXBWITZWFWLXCWLWE
    HFSZWLTZWFXCXDWLXCWEWHHFXCWRWQWEBQZWEWHFSWBWRXAWIVSVTWRWAWSUOZUPZWBWQXA
    WIWTUPXAXFWBWIABWEEKPUQZURZBDEFWCWEKLMUSUNXBWIVBUTVCXCWRXFVTWAXEWFUGXHX
    JVSVTWAXAWIVDVSVTWAXAWIVEBEFGWEHIKLNVFVGVHVIVJVKXBWIWOWMXBWHWNHXBWRWQXF
    WHWNUEWBWRXAXGVLWBWQXAWTVLXAXFWBXIVMBDEWCWEKMVNUNVOVPVQVRVQ $.
  $}

  ${
    cvrp.h1 $e |- B = ( Base ` K ) $.
    cvrp.h2 $e |- .\/ = ( join ` K ) $.
    cvrp.h3 $e |- ./\ = ( meet ` K ) $.
    cvrp.h4 $e |- .0. = ( 0. ` K ) $.
    cvrp.h5 $e |- C = ( <o ` K ) $.
    cvrp.h6 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice satisfies the covering property of Definition 7.4
       of [MaedaMaeda] p. 31 and its converse.  ( upstream label cvp
       analog.)  (Contributed by NM, 18-Nov-2011.) $)
    cvrp $p |- ( ( K e. HL /\ X e. B /\ P e. A ) -> ( ( X ./\ P ) = .0. <-> X C
      (
  X .\/ P ) ) ) $=
    ( chlt wcel coml ccla co clc w3a wceq wbr wb hlomcmcv cvlcvrp syl3an1 )
    FPQFRQFSQFUAQUBHBQDAQHDGTIUCHHDETCUDUEFUFABCDEFGHIJKLMNOUGUH $.
  $}

  ${
    atcvr1.h1 $e |- .\/ = ( join ` K ) $.
    atcvr1.h2 $e |- C = ( <o ` K ) $.
    atcvr1.h3 $e |- A = ( Atoms ` K ) $.
    $( An atom is covered by its join with a different atom.  (Contributed
       by NM, 7-Feb-2012.) $)
    atcvr1 $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> ( P =/= Q <-> P C ( P .\/
      Q
  ) ) ) $=
    ( chlt wcel coml ccla clc w3a wne co wbr wb hlomcmcv cvlatcvr1 syl3an1
    ) FJKFLKFMKFNKOCAKDAKCDPCCDEQBRSFTABCDEFGHIUAUB $.
  $}

  ${
    atcvr2.h1 $e |- .\/ = ( join ` K ) $.
    atcvr2.h2 $e |- C = ( <o ` K ) $.
    atcvr2.h3 $e |- A = ( Atoms ` K ) $.
    $( An atom is covered by its join with a different atom.  (Contributed
       by NM, 7-Feb-2012.) $)
    atcvr2 $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> ( P =/= Q <-> P C ( Q .\/
      P
  ) ) ) $=
    ( chlt wcel coml ccla clc w3a wne co wbr wb hlomcmcv cvlatcvr2 syl3an1
    ) FJKFLKFMKFNKOCAKDAKCDPCDCEQBRSFTABCDEFGHIUAUB $.
  $}

  ${
    $d ./\ p $.  $d .\/ p $.  $d B p $.  $d C p $.  $d K p $.  $d X p $.
    $d Y p $.
    cvrexchlem.h1 $e |- B = ( Base ` K ) $.
    cvrexchlem.h2 $e |- .\/ = ( join ` K ) $.
    cvrexchlem.h3 $e |- ./\ = ( meet ` K ) $.
    cvrexchlem.h4 $e |- C = ( <o ` K ) $.
    $( Lemma for ~ cvrexch .  ( upstream label cvexchlem analog.)
       (Contributed by NM, 18-Nov-2011.) $)
    cvrexchlem $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( ( X ./\ Y ) C Y ->
      X
  C ( X .\/ Y ) ) ) $=
    ( vp wcel w3a co wbr wa wi syl3anc wceq chlt cv cple cfv catm wrex cplt
    wn clat hllat latmcl syl3an1 eqid cvrlt ex syld3an2 hlrelat1 imp simpl1
    syld wb hllatd atbase adantl simpl2 simpl3 latlem12 biimpd expcomd con3
    syl13anc syl6 com23 a1d imp4d cvr1 sylibd latjass latabs1 adantr oveq1d
    simpr eqtr3d latnle latmle2 biantrurd latjle12 bitrd anbi12d cpo latjcl
    hlpos 3jca cvrnbtwn2 3exp sylc sylbid imp32 oveq2d sylanl2 breqtrd expr
    syl an32s rexlimdva mpd ) DUAMZFAMZGAMZNZFGEOZGBPZFFGCOZBPZXJXLQZLUBZXK
    DUCUDZPZUHZXPGXQPZQZLDUEUDZUFZXNXJXLYCXJXLXKGDUGUDZPZYCXGXKAMZXHXIXLYER
    XGDUIMZXHXIYFDUJZADEFGHJUKZULZXGYFXINXLYEUAABYDDXKGHYDUMZKUNUOUPXGYFXHX
    IYEYCRYJYBAYDDXQXKGLHXQUMZYKYBUMZUQUPUTURXOYAXNLYBXJXPYBMZXLYAXNRXJYNQZ
    XLYAXNYOXLYAQZQFFXPCOZXMBYOYPFYQBPZYOYPXPFXQPZUHZYRYOXLXSXTYTYOXSXTYTRR
    XLYOXTXSYTYOXTYSXRRXSYTRYOYSXTXRYOYSXTQZXRYOYGXPAMZXHXIUUAXRVAYODXGXHXI
    YNUSZVBYNUUBXJYBAXPDHYMVCZVDXGXHXIYNVEZXGXHXIYNVFADXQEXPFGHYLJVGVKVHVIY
    SXRVJVLVMVNVOYOXGXHYNYTYRVAUUCUUEXJYNWBYBABXPCDXQFHYLIKYMVPSVQURYNXJUUB
    YPYQXMTUUDXJUUBQZYPQZFXKXPCOZCOZYQXMUUFUUIYQTYPUUFFXKCOZXPCOZUUIYQUUFYG
    XHYFUUBUUKUUITUUFDXGXHXIUUBUSZVBZXGXHXIUUBVEZUUFYGXHXIYFUUMUUNXGXHXIUUB
    VFZYISZXJUUBWBZACDFXKXPHIVRVKUUFUUJFXPCXJUUJFTZUUBXGYGXHXIUURYHACDEFGHI
    JVSULVTWAWCVTUUGUUHGFCUUFXLYAUUHGTZUUFYAXLUUSUUFYAXKUUHYDPZUUHGXQPZQZXL
    UUSRUUFXSUUTXTUVAUUFYGYFUUBXSUUTVAUUMUUPUUQAYDCDXQXKXPHYLYKIWDSUUFXTXKG
    XQPZXTQZUVAUUFUVCXTUUFYGXHXIUVCUUMUUNUUOADXQEFGHYLJWESWFUUFYGYFUUBXIUVD
    UVAVAUUMUUPUUQUUOACDXQXKXPGHYLIWGVKWHWIUUFXLUVBUUSUUFDWJMZYFXIUUHAMZNZX
    LUVBUUSRZRUUFXGUVEUULDWLXCUUFYFXIUVFUUPUUOUUFYGYFUUBUVFUUMUUPUUQACDXKXP
    HIWKSWMUVEUVGXLUVHUVEUVGXLNUVBUUSABYDDXQXKGUUHHYLYKKWNVHWOWPVMWQVMWRWSW
    CWTXAXBXDXEXFUO $.
  $}

  ${
    cvrexch.h1 $e |- B = ( Base ` K ) $.
    cvrexch.h2 $e |- .\/ = ( join ` K ) $.
    cvrexch.h3 $e |- ./\ = ( meet ` K ) $.
    cvrexch.h4 $e |- C = ( <o ` K ) $.
    $( A Hilbert lattice satisfies the exchange axiom.  Proposition 1(iii)
       of [Kalmbach] p. 140 and its converse.  Originally proved by Garrett
       Birkhoff in 1933.  ( upstream label cvexchi analog.)  (Contributed
       by NM, 18-Nov-2011.) $)
    cvrexch $p |- ( ( K e. HL /\ X e. B /\ Y e. B ) -> ( ( X ./\ Y ) C Y <-> X
      C
  ( X .\/ Y ) ) ) $=
    ( wcel co wbr cvrexchlem cfv 3ad2ant1 syl3anc wceq syl3an1 chlt w3a coc
    wi simp1 cops hlop simp3 eqid opoccl syl2anc simp2 col hlol oldmj1 clat
    hllat latmcom eqtrd breq1d oldmm1 latjcom breq2d latjcl cvrcon3b latmcl
    3imtr4d wb impbid ) DUALZFALZGALZUBZFGEMZGBNZFFGCMZBNZABCDEFGHIJKOVMVPD
    UCPZPZFVRPZBNZGVRPZVNVRPZBNZVQVOVMWBVTEMZVTBNZWBWBVTCMZBNZWAWDVMVJWBALZ
    VTALZWFWHUDVJVKVLUEVMDUFLZVLWIVJVKWKVLDUGQZVJVKVLUHZADVRGHVRUIZUJUKZVMW
    KVKWJWLVJVKVLULZADVRFHWNUJUKZABCDEWBVTHIJKORVMVSWEVTBVMVSVTWBEMZWEVJDUM
    LZVKVLVSWRSDUNZACDEVRFGHIJWNUOTVMDUPLZWJWIWRWESVJVKXAVLDUQZQZWQWOADEVTW
    BHJURRUSUTVMWCWGWBBVMWCVTWBCMZWGVJWSVKVLWCXDSWTACDEVRFGHIJWNVATVMXAWJWI
    XDWGSXCWQWOACDVTWBHIVBRUSVCVGVMWKVKVPALZVQWAVHWLWPVJXAVKVLXEXBACDFGHIVD
    TABDVRFVPHWNKVERVMWKVNALZVLVOWDVHWLVJXAVKVLXFXBADEFGHJVFTWMABDVRVNGHWNK
    VERVGVI $.
  $}

  ${
    $d .< r $.  $d .\/ r $.  $d A r $.  $d B r $.  $d K r $.  $d P r $.
    $d Q r $.  $d X r $.
    cvratlem.h1 $e |- B = ( Base ` K ) $.
    cvratlem.h2 $e |- .< = ( lt ` K ) $.
    cvratlem.h3 $e |- .\/ = ( join ` K ) $.
    cvratlem.h4 $e |- .0. = ( 0. ` K ) $.
    cvratlem.h5 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ cvrat .  ( upstream label atcvatlem analog.)
       (Contributed by NM, 22-Nov-2011.) $)
    cvratlem $p |- ( ( ( K e. HL /\ ( X e. B /\ P e. A /\ Q e. A ) ) /\ ( X =/=
  .0. /\ X .< ( P .\/ Q ) ) ) -> ( -. P ( le ` K ) X -> X e. A ) ) $=
    ( wcel wa wbr wi adantr syl3anc vr chlt w3a wne co cple cfv wn wrex cal
    cv hlatl simpr1 eqid atlex 3expia syl2anc ccvr wb 3ad2ant1 simp22 simp3
    wceq atcmp breq1 biimprd biimtrdi com23 con3 syl6 simp1 atbase 3ad2ant3
    impd cvr1 sylibd imp clat syl latjcom breqtrrd adantrrl hlatlej1 biimpd
    hllat imp32 simprl simp21 simp23 latjcl pltle sylan adantrl hlpos postr
    cpo syl13anc mp2and adantrrr hlexch1 latjle12 mpbi2and latasymb biimpcd
    3jca breq2 ad2antll cvrnbtwn3 exp4a imp4b adantrr simpl3 eqeltrrd exp45
    mpd 3expa rexlimdva syld ) GUBOZHBOZCAOZDAOZUCZPZHIUDZHCDFUEZEQZCHGUFUG
    ZQZUHZHAOZRZYDYEUAUKZHYHQZUAAUIZYGYLRZYDGUJOZXTYEYORXSYQYCGULZSXSXTYAYB
    UMYQXTYEYOABUAGYHHIJYHUNZMNUOUPUQYDYNYPUAAXSYCYMAOZYNYPRXSYCYTUCZYNYGYJ
    YKUUAYNYGYJPZPZPZYMHAUUDYMCYMFUEZGURUGZQZHUUEEQZYMHVCZUUAYNYJUUGYGUUAYN
    YJPZPYMYMCFUEZUUEUUFUUAUUJYMUUKUUFQZUUAUUJCYMYHQZUHZUULUUAYNYJUUNUUAYNU
    UMYIRYJUUNRUUAUUMYNYIUUAUUMCYMVCZYNYIRZUUAYQYAYTUUMUUOUSXSYCYQYTYRUTZXS
    XTYAYBYTVAZXSYCYTVBZACYMGYHYSNVDTUUOYIYNCYMHYHVEVFVGVHUUMYIVIVJVNUUAXSY
    MBOZYAUUNUULUSXSYCYTVKZYTXSUUTYCABYMGJNVLVMZUURABUUFCFGYHYMJYSLUUFUNZNV
    OTVPVQUUAUUEUUKVCZUUJUUAGVROZCBOZUUTUVDXSYCUVEYTGWEUTZUUAYAUVFUURABCGJN
    VLVSZUVBBFGCYMJLVTTSWAWBUUDYFUUEVCZUUHUUDYFUUEYHQZUUEYFYHQZUVIUUDCUUEYH
    QZDUUEYHQZUVJUUAUVLUUCUUAXSYAYTUVLUVAUURUUSACYMFGYHYSLNWCTSUUDYMCYHQZUH
    ZYMYFYHQZUVMUUAYNYJUVOYGUUAYNYJUVOUUAYNUVNYIRYJUVORUUAUVNYNYIUUAUVNYMCV
    CZUUPUUAYQYTYAUVNUVQUSUUQUUSUURAYMCGYHYSNVDTUVQYNYIYMCHYHVEWDVGVHUVNYIV
    IVJWFWBUUAYNYGUVPYJUUAYNYGPZPYNHYFYHQZUVPUUAYNYGWGUUAYGUVSYNUUAXSXTYFBO
    ZUCZYGUVSUUAXSXTUVTUVAXSXTYAYBYTWHZUUAUVEUVFDBOZUVTUVGUVHUUAYBUWCXSXTYA
    YBYTWIZABDGJNVLVSZBFGCDJLWJTZXEUWAYGUVSUBBBEGYHHYFYSKWKVQWLWMUUAYNUVSPU
    VPRZUVRUUAGWPOZUUTXTUVTUWGXSYCUWHYTGWNUTZUVBUWBUWFBGYHYMHYFJYSWOWQSWRWS
    ZUUAUVOUVPPUVMRZUUCUUAXSYTYBUVFUWKUVAUUSUWDUVHXSYTYBUVFUCZPUVOUVPUVMXSU
    WLUVOUVPUVMRABYMDFGYHCJYSLNWTUPVNWQSWRUUAUVLUVMPUVJUSZUUCUUAUVEUVFUWCUU
    EBOZUWMUVGUVHUWEUUAUVEUVFUUTUWNUVGUVHUVBBFGCYMJLWJTZBFGYHCDUUEJYSLXAWQS
    XBUUDCYFYHQZUVPUVKUUAUWPUUCUUAXSYAYBUWPUVAUURUWDACDFGYHYSLNWCTSUWJUUAUW
    PUVPPUVKUSZUUCUUAUVEUVFUUTUVTUWQUVGUVHUVBUWFBFGYHCYMYFJYSLXAWQSXBUUDUVE
    UVTUWNUCZUVJUVKPUVIUSUUAUWRUUCUUAUVEUVTUWNUVGUWFUWOXESBGYHYFUUEJYSXCVSX
    BUUBUVIUUHRZUUAYNYGUWSYJUVIYGUUHYFUUEHEXFXDSXGXOUUAYNUUGUUHPUUIRUUBUUAY
    NUUGUUHUUIUUAUUGYNUUHUUIRUUAUUGYNUUHUUIUUAUWHUUTUWNXTUUGYNUUHPZUUIRZRUW
    IUVBUWOUWBUWHUUTUWNXTUCZUUGUXAUWHUXBUUGUCUWTUUIBUUFEGYHYMUUEHJYSKUVCXHW
    DUPWQXIVHXJXKWRXSYCYTUUCXLXMXNXPXQXRWF $.
  $}

  ${
    cvrat.h1 $e |- B = ( Base ` K ) $.
    cvrat.h2 $e |- .< = ( lt ` K ) $.
    cvrat.h3 $e |- .\/ = ( join ` K ) $.
    cvrat.h4 $e |- .0. = ( 0. ` K ) $.
    cvrat.h5 $e |- A = ( Atoms ` K ) $.
    $( A nonzero Hilbert lattice element less than the join of two atoms is
       an atom.  ( upstream label atcvati analog.)  (Contributed by NM,
       22-Nov-2011.) $)
    cvrat $p |- ( ( K e. HL /\ ( X e. B /\ P e. A /\ Q e. A ) ) -> ( ( X =/=
      .0.
  /\ X .< ( P .\/ Q ) ) -> X e. A ) ) $=
    ( wcel w3a wa wbr wn wi chlt wne co cple cfv cvratlem clat hllat adantr
    wceq simpr2 atbase simpr3 latjcom syl3anc breq2d anbi2d simpl simpr1 ex
    syl syl13anc sylbid imp wo cpo hlpos latjcl eqid pltnle latjle12 biimpd
    wb nsyld ianor imbitrdi adantrl mpjaod ) GUAOZHBOZCAOZDAOZPZQZHIUBZHCDF
    UCZERZQZHAOZWDWHQCHGUDUEZRZSZWIDHWJRZSZABCDEFGHIJKLMNUFWDWHWNWITZWDWHWE
    HDCFUCZERZQZWOWDWGWQWEWDWFWPHEWDGUGOZCBOZDBOZWFWPUJVSWSWCGUHUIZWDWAWTVS
    VTWAWBUKZABCGJNULVAZWDWBXAVSVTWAWBUMZABDGJNULVAZBFGCDJLUNUOUPUQWDVSVTWB
    WAWRWOTVSWCURVSVTWAWBUSZXEXCVSVTWBWAPQWRWOABDCEFGHIJKLMNUFUTVBVCVDWDWGW
    LWNVEZWEWDWGXHWDWGWKWMQZSXHWDWGWFHWJRZXIWDGVFOZVTWFBOZWGXJSZTVSXKWCGVGU
    IXGWDWSWTXAXLXBXDXFBFGCDJLVHUOXKVTXLPWGXMBEGWJHWFJWJVIZKVJUTUOWDXIXJWDW
    SWTXAVTXIXJVMXBXDXFXGBFGWJCDHJXNLVKVBVLVNWKWMVOVPVDVQVRUT $.
  $}

  ${
    ltltncvr.h1 $e |- B = ( Base ` K ) $.
    ltltncvr.h2 $e |- .< = ( lt ` K ) $.
    ltltncvr.h3 $e |- C = ( <o ` K ) $.
    $( A chained strong ordering is not a covers relation.  (Contributed by
       NM, 18-Jun-2012.) $)
    ltltncvr $p |- ( ( K e. A /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .< Y
  /\ Y .< Z ) -> -. X C Z ) ) $=
    ( wcel w3a wa wbr wn simpll simplr1 simplr3 simplr2 cvrnbtwn syl131anc
    simpr ex con2d ) EALZFBLZGBLZHBLZMZNZFHCOZFGDOGHDONZUKULUMPZUKULNUFUGUI
    UHULUNUFUJULQUGUHUIUFULRUGUHUIUFULSUGUHUIUFULTUKULUCABCDEFHGIJKUAUBUDUE
    $.
  $}

  ${
    ltcvrntr.h1 $e |- B = ( Base ` K ) $.
    ltcvrntr.h2 $e |- .< = ( lt ` K ) $.
    ltcvrntr.h3 $e |- C = ( <o ` K ) $.
    $( Non-transitive condition for the covers relation.  (Contributed by
       NM, 18-Jun-2012.) $)
    ltcvrntr $p |- ( ( K e. A /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X .< Y
  /\ Y C Z ) -> -. X C Z ) ) $=
    ( wcel w3a wa wbr wn wi cvrlt ex 3adant3r1 ltltncvr sylan2d ) EALZFBLZG
    BLZHBLZMNGHCOZGHDOZFGDOFHCOPUCUEUFUGUHQUDUCUEUFMUGUHABCDEGHIJKRSTABCDEF
    GHIJKUAUB $.
  $}

  ${
    cvrntr.h1 $e |- B = ( Base ` K ) $.
    cvrntr.h2 $e |- C = ( <o ` K ) $.
    $( The covers relation is not transitive.  ( upstream label cvntr
       analog.)  (Contributed by NM, 18-Jun-2012.) $)
    cvrntr $p |- ( ( K e. A /\ ( X e. B /\ Y e. B /\ Z e. B ) ) -> ( ( X C Y /\
      Y
  C Z ) -> -. X C Z ) ) $=
    ( wcel w3a wa wbr cplt cfv wn wi eqid cvrlt ex 3adant3r3 ltcvrntr
    syland ) DAJZEBJZFBJZGBJZKLEFCMZEFDNOZMZFGCMEGCMPUDUEUFUHUJQUGUDUEUFKUH
    UJABCUIDEFHUIRZISTUAABCUIDEFGHUKIUBUC $.
  $}

  ${
    atcvr0eq.h1 $e |- .\/ = ( join ` K ) $.
    atcvr0eq.h2 $e |- .0. = ( 0. ` K ) $.
    atcvr0eq.h3 $e |- C = ( <o ` K ) $.
    atcvr0eq.h4 $e |- A = ( Atoms ` K ) $.
    $( The covers relation is not transitive.  ( upstream label atcv0eq
       analog.)  (Contributed by NM, 29-Nov-2011.) $)
    atcvr0eq $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> ( .0. C ( P .\/ Q ) <->
      P
  = Q ) ) $=
    ( chlt wcel w3a co wbr wceq wne wa 3adant3 wn atcvr1 biantrurd bitrd wi
    atcvr0 cbs cfv simp1 cops hlop 3ad2ant1 eqid op0cl syl 3ad2ant2 hlatjcl
    atbase cvrntr syl13anc sylbid necon4ad hlatjidm breq2d syl5ibcom impbid
    breqtrrd oveq2 ) FLMZCAMZDAMZNZGCDEOZBPZCDQZVLVNCDVLCDRZGCBPZCVMBPZSZVN
    UAZVLVPVRVSABCDEFHJKUBVLVQVRVIVJVQVKABLCFGIJKUFTZUCUDVLVIGFUGUHZMZCWBMZ
    VMWBMVSVTUEVIVJVKUIVLFUJMZWCVIVJWEVKFUKULWBFGWBUMZIUNUOVJVIWDVKAWBCFWFK
    URUPAWBEFCDWFHKUQLWBBFGCVMWFJUSUTVAVBVLGCCEOZBPVOVNVLGCWGBWAVIVJWGCQVKA
    EFCHKVCTVGVOWGVMGBCDCEVHVDVEVF $.
  $}

  ${
    lnnat.h1 $e |- .\/ = ( join ` K ) $.
    lnnat.h2 $e |- A = ( Atoms ` K ) $.
    $( A line (the join of two distinct atoms) is not an atom.
       (Contributed by NM, 14-Jun-2012.) $)
    lnnat $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> ( P =/= Q <-> -. ( P .\/ Q
      )
  e. A ) ) $=
    ( chlt wcel w3a co wn wa cfv wbr eqid atcvr0 atbase syl wceq wne simpl1
    cp0 ccvr simpl2 syl2anc atcvr1 biimpa cbs wi cops hlop 3syl clat hllatd
    op0cl simpl3 latjcl syl3anc cvrntr syl13anc mp2and sylancom ex hlatjidm
    simpll1 mtand 3adant3 simp2 eqeltrd eleq1d syl5ibcom necon3bd impbid
    oveq2 ) EHIZBAIZCAIZJZBCUAZBCDKZAIZLZVSVTWCVSVTMZWBEUCNZWAEUDNZOZWDWEBW
    FOZBWAWFOZWGLZWDVPVQWHVPVQVRVTUBZVPVQVRVTUEZAWFHBEWEWEPZWFPZGQUFVSVTWIA
    WFBCDEFWNGUGUHWDVPWEEUINZIZBWOIZWAWOIZWHWIMWJUJWKWDVPEUKIWPWKEULWOEWEWO
    PZWMUPUMWDVQWQWLAWOBEWSGRSZWDEUNIWQCWOIZWRWDEWKUOWTWDVRXAVPVQVRVTUQAWOC
    EWSGRSWODEBCWSFURUSHWOWFEWEBWAWSWNUTVAVBWDWBVPWGVPVQVRVTWBVFAWFHWAEWEWM
    WNGQVCVGVDVSWBBCVSBBDKZAIBCTZWBVSXBBAVPVQXBBTVRADEBFGVEVHVPVQVRVIVJXCXB
    WAABCBDVOVKVLVMVN $.
  $}

  ${
    atcvrj0.h1 $e |- B = ( Base ` K ) $.
    atcvrj0.h2 $e |- .\/ = ( join ` K ) $.
    atcvrj0.h3 $e |- .0. = ( 0. ` K ) $.
    atcvrj0.h4 $e |- C = ( <o ` K ) $.
    atcvrj0.h5 $e |- A = ( Atoms ` K ) $.
    $( Two atoms covering the zero subspace are equal.  ( upstream label
       atcv1 analog.)  (Contributed by NM, 29-Nov-2011.) $)
    atcvrj0 $p |- ( ( K e. HL /\ ( X e. B /\ P e. A /\ Q e. A ) /\ X C ( P .\/
      Q
  ) ) -> ( X = .0. <-> P = Q ) ) $=
    ( wcel w3a wbr wceq wi wa breq1 biimpd adantl atcvr0eq 3adant3r1 adantr
    chlt co wb sylibd ex com23 3impia breq2d biimpac simpr3 hlatjidm syldan
    oveq1 cal simpr1 cple cfv eqid atcvreq0 syl3anc sylbid syl5 expd impbid
    hlatl ) GUGOZHBOZDAOZEAOZPZHDEFUHZCQZPHIRZDERZVLVPVRVSVTSVLVPTZVSVRVTWA
    VSVRVTSWAVSTVRIVQCQZVTVSVRWBSWAVSVRWBHIVQCUAUBUCWAWBVTUIZVSVLVNVOWCVMAC
    DEFGIKLMNUDUEUFUJUKULUMVLVPVRVTVSSWAVRVTVSVRVTTHEEFUHZCQZWAVSVTVRWEVTVQ
    WDHCDEEFUSUNUOWAWEHECQZVSWAWDEHCVLVPVOWDERVLVMVNVOUPZAFGEKNUQURUNWAWFVS
    WAGUTOZVMVOWFVSUIVLWHVPGVKUFVLVMVNVOVAWGABCEGGVBVCZHIJWIVDLMNVEVFUBVGVH
    VIUMVJ $.
  $}

  ${
    cvrat2.h1 $e |- B = ( Base ` K ) $.
    cvrat2.h2 $e |- .\/ = ( join ` K ) $.
    cvrat2.h3 $e |- C = ( <o ` K ) $.
    cvrat2.h4 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice element covered by the join of two distinct atoms
       is an atom.  ( upstream label atcvat2i analog.)  (Contributed by NM,
       30-Nov-2011.) $)
    cvrat2 $p |- ( ( K e. HL /\ ( X e. B /\ P e. A /\ Q e. A ) /\ ( P =/= Q /\
      X
  C ( P .\/ Q ) ) ) -> X e. A ) $=
    ( chlt wcel w3a wne wbr wa wi cfv co cp0 wceq wb eqid atcvrj0 necon3bid
    3expa cplt simpl simpr1 clat adantr simpr2 atbase simpr3 latjcl syl3anc
    hllat syl cvrlt ex cvrat expcomd syld imp sylbird com23 impd 3impia ) G
    MNZHBNZDANZEANZOZDEPZHDEFUAZCQZRHANZVKVORZVPVRVSVTVRVPVSVTVRVPVSSVTVRRZ
    VPHGUBTZPZVSWAHWBDEVKVOVRHWBUCDEUCUDABCDEFGHWBIJWBUEZKLUFUHUGVTVRWCVSSZ
    VTVRHVQGUITZQZWEVTVKVLVQBNZVRWGSVKVOUJVKVLVMVNUKVTGULNZDBNZEBNZWHVKWIVO
    GUSUMVTVMWJVKVLVMVNUNABDGILUOUTVTVNWKVKVLVMVNUPABEGILUOUTBFGDEIJUQURVKV
    LWHOVRWGMBCWFGHVQIWFUEZKVAVBURVTWCWGVSABDEWFFGHWBIWLJWDLVCVDVEVFVGVBVHV
    IVJ $.
  $}

  ${
    atcvrneN.h1 $e |- .\/ = ( join ` K ) $.
    atcvrneN.h2 $e |- C = ( <o ` K ) $.
    atcvrneN.h3 $e |- A = ( Atoms ` K ) $.
    $( Inequality derived from atom condition.  (Contributed by NM,
       7-Feb-2012.)  (New usage is discouraged.) $)
    atcvrneN $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P C ( Q .\/
      R
  ) ) -> Q =/= R ) $=
    ( chlt wcel w3a co wbr cp0 cfv wne eqid wceq hlatl 3ad2ant1 simp21 atn0
    cal syl2anc cbs wb simp1 atbase simp22 simp23 simp3 syl131anc necon3bid
    syl atcvrj0 mpbid ) GKLZCALZDALZEALZMZCDEFNBOZMZCGPQZRZDERVEGUELZUTVGUS
    VCVHVDGUAUBUSUTVAVBVDUCZACGVFVFSZJUDUFVECVFDEVEUSCGUGQZLZVAVBVDCVFTDETU
    HUSVCVDUIVEUTVLVIAVKCGVKSZJUJUPUSUTVAVBVDUKUSUTVAVBVDULUSVCVDUMAVKBDEFG
    CVFVMHVJIJUQUNUOUR $.
  $}

  ${
    atcvrj1.h1 $e |- .<_ = ( le ` K ) $.
    atcvrj1.h2 $e |- .\/ = ( join ` K ) $.
    atcvrj1.h3 $e |- C = ( <o ` K ) $.
    atcvrj1.h4 $e |- A = ( Atoms ` K ) $.
    $( Condition for an atom to be covered by the join of two others.
       (Contributed by NM, 7-Feb-2012.) $)
    atcvrj1 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/= R /\
      P
  .<_ ( Q .\/ R ) ) ) -> P C ( Q .\/ R ) ) $=
    ( wcel w3a co wbr cfv wb eqid mpbid chlt wne cmee cp0 wceq simp3l hlatl
    wa cal 3ad2ant1 simp21 simp23 atnem0 syl3anc cbs atbase syl cvrp simp3r
    simp1 hlatexchb2 3adant3r breqtrd ) GUAMZCAMZDAMZEAMZNZCEUBZCDEFOZHPZUH
    ZNZCCEFOZVJBVMCEGUCQZOGUDQZUEZCVNBPZVMVIVQVDVHVIVKUFVMGUIMZVEVGVIVQRVDV
    HVSVLGUGUJVDVEVFVGVLUKZVDVEVFVGVLULZACEGVOVPVOSZVPSZLUMUNTVMVDCGUOQZMZV
    GVQVRRVDVHVLUTVMVEWEVTAWDCGWDSZLUPUQWAAWDBEFGVOCVPWFJWBWCKLURUNTVMVKVNV
    JUEZVDVHVIVKUSVDVHVIVKWGRVKACDEFGHIJLVAVBTVC $.
  $}

  ${
    atcvrj2b.h1 $e |- .<_ = ( le ` K ) $.
    atcvrj2b.h2 $e |- .\/ = ( join ` K ) $.
    atcvrj2b.h3 $e |- C = ( <o ` K ) $.
    atcvrj2b.h4 $e |- A = ( Atoms ` K ) $.
    $( Condition for an atom to be covered by the join of two others.
       (Contributed by NM, 7-Feb-2012.) $)
    atcvrj2b $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) ) -> ( ( Q =/=
      R
  /\ P .<_ ( Q .\/ R ) ) <-> P C ( Q .\/ R ) ) ) $=
    ( wcel w3a wa wne wbr wceq wb atbase chlt simpl3l necomd simpl1 simpl23
    simpl22 atcvr2 syl3anc mpbid breq1 adantl mpbird simpl2 simpl3r atcvrj1
    co simpr syl112anc pm2.61dane 3expia cp0 cfv cal hlatl ad2antrr simplr1
    eqid syl2anc cbs simpll syl simplr2 simplr3 atcvrj0 syl131anc necon3bid
    atn0 clat hllat latjcl 3jca cvrle sylancom jca ex impbid ) GUAMZCAMZDAM
    ZEAMZNZOZDEPZCDEFUPZHQZOZCWNBQZWGWKWPWQWGWKWPNZWQCEWRCERZOZWQEWNBQZWTED
    PZXAWTDEWMWOWGWKWSUBUCWTWGWJWIXBXASWGWKWPWSUDWHWIWJWGWPWSUEWHWIWJWGWPWS
    UFABEDFGJKLUGUHUIWSWQXASWRCEWNBUJUKULWRCEPZOWGWKXCWOWQWGWKWPXCUDWGWKWPX
    CUMWRXCUQWMWOWGWKXCUNABCDEFGHIJKLUOURUSUTWLWQWPWLWQOZWMWOXDCGVAVBZPZWMX
    DGVCMZWHXFWGXGWKWQGVDVEWHWIWJWGWQVFZACGXEXEVGZLVQVHXDCXEDEXDWGCGVIVBZMZ
    WIWJWQCXERDERSWGWKWQVJZXDWHXKXHAXJCGXJVGZLTVKZWHWIWJWGWQVLZWHWIWJWGWQVM
    ZWLWQUQAXJBDEFGCXEXMJXIKLVNVOVPUIWLWQWGXKWNXJMZNWOXDWGXKXQXLXNXDGVRMZDX
    JMZEXJMZXQWGXRWKWQGVSVEXDWIXSXOAXJDGXMLTVKXDWJXTXPAXJEGXMLTVKXJFGDEXMJV
    TUHWAUAXJBGHCWNXMIKWBWCWDWEWF $.
  $}

  ${
    atcvrj2.h1 $e |- .<_ = ( le ` K ) $.
    atcvrj2.h2 $e |- .\/ = ( join ` K ) $.
    atcvrj2.h3 $e |- C = ( <o ` K ) $.
    atcvrj2.h4 $e |- A = ( Atoms ` K ) $.
    $( Condition for an atom to be covered by the join of two others.
       (Contributed by NM, 7-Feb-2012.) $)
    atcvrj2 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( Q =/= R /\
      P
  .<_ ( Q .\/ R ) ) ) -> P C ( Q .\/ R ) ) $=
    ( chlt wcel w3a wne co wbr wa atcvrj2b biimp3a ) GMNCANDANEANODEPCDEFQZ
    HRSCUBBRABCDEFGHIJKLTUA $.
  $}

  ${
    atleneN.h1 $e |- .<_ = ( le ` K ) $.
    atleneN.h2 $e |- .\/ = ( join ` K ) $.
    atleneN.h3 $e |- A = ( Atoms ` K ) $.
    $( Inequality derived from atom condition.  (Contributed by NM,
       7-Feb-2012.)  (New usage is discouraged.) $)
    atleneN $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/= R /\
      P
  .<_ ( Q .\/ R ) ) ) -> Q =/= R ) $=
    ( chlt wcel w3a wne co wbr wa ccvr cfv eqid atcvrj1 atcvrneN syld3an3 )
    FKLBALCALDALMBDNBCDEOZGPQBUDFRSZPCDNAUEBCDEFGHIUETZJUAAUEBCDEFIUFJUBUC
    $.
  $}

  ${
    atltcvr.h1 $e |- .< = ( lt ` K ) $.
    atltcvr.h2 $e |- .\/ = ( join ` K ) $.
    atltcvr.h3 $e |- A = ( Atoms ` K ) $.
    atltcvr.h4 $e |- C = ( <o ` K ) $.
    $( An equivalence of less-than ordering and covers relation.
       (Contributed by NM, 7-Feb-2012.) $)
    atltcvr $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) ) -> ( P .< ( Q
  .\/ R ) <-> P C ( Q .\/ R ) ) ) $=
    ( chlt wcel wa wbr wi adantr syl3anc syl w3a wceq oveq1 simpr3 hlatjidm
    co syldan sylan9eqr breq2d cal wn hlatl simpr1 atnlt pm2.21d sylbid wne
    cple cfv simpl clat hllat simpr2 eqid atbase latjcl pltle simpll simplr
    cbs simpr 3jca anassrs atcvrj2 ex syld pm2.61dane cvrlt impbid ) HMNZCA
    NZDANZEANZUAZOZCDEGUFZFPZCWFBPZWEWGWHQDEWEDEUBZOZWGCEFPZWHWJWFECFWIWEWF
    EEGUFZEDEEGUCVTWDWCWLEUBVTWAWBWCUDZAGHEJKUEUGUHUIWEWKWHQWIWEWKWHWEHUJNZ
    WAWCWKUKVTWNWDHULRVTWAWBWCUMZWMACEFHIKUNSUORUPWEDEUQZOZWGCWFHURUSZPZWHW
    EWGWSQZWPWEVTWAWFHVJUSZNZWTVTWDUTZWOWEHVANZDXANZEXANZXBVTXDWDHVBRWEWBXE
    VTWAWBWCVCAXADHXAVDZKVETWEWCXFWMAXAEHXGKVETXAGHDEXGJVFSZMAXAFHWRCWFWRVD
    ZIVGSRWQWSWHWQWSOVTWDWPWSOZUAZWHWEWPWSXKWEXJOVTWDXJVTWDXJVHVTWDXJVIWEXJ
    VKVLVMABCDEGHWRXIJLKVNTVOVPVQWEVTCXANZXBWHWGQXCWEWAXLWOAXACHXGKVETXHVTX
    LXBUAWHWGMXABFHCWFXGILVRVOSVS $.
  $}

  ${
    $d .0. p $.  $d .<_ p $.  $d A p $.  $d B p $.  $d K p $.  $d X p $.
    atle.h1 $e |- B = ( Base ` K ) $.
    atle.h2 $e |- .<_ = ( le ` K ) $.
    atle.h3 $e |- .0. = ( 0. ` K ) $.
    atle.h4 $e |- A = ( Atoms ` K ) $.
    $( Any nonzero element has an atom under it.  (Contributed by NM,
       28-Jun-2012.) $)
    atle $p |- ( ( K e. HL /\ X e. B /\ X =/= .0. ) -> E. p e. A p .<_ X ) $=
    ( chlt wcel cfv wbr wa wrex syl eqid syl2anc wne w3a cv cplt simp1 cops
    cjn co 3ad2ant1 op0cl simp2 simp3 wb opltn0 mpbird hlrelat syl31anc col
    hlop wceq simpl1 atbase adantl olj02 breq1d biimpd adantld reximdva mpd
    hlol ) CLMZEBMZEFUAZUBZFFGUCZCUGNZUHZCUDNZOZVQEDOZPZGAQZVOEDOZGAQVNVKFB
    MZVLFEVROZWBVKVLVMUEVNCUFMZWDVKVLWFVMCUSUIZBCFHJUJRVKVLVMUKZVNWEVMVKVLV
    MULVNWFVLWEVMUMWGWHBVRCEFHVRSZJUNTUOABVRVPCDFEGHIWIVPSZKUPUQVNWAWCGAVNV
    OAMZPZVTWCVSWLVTWCWLVQVOEDWLCURMZVOBMZVQVOUTWLVKWMVKVLVMWKVACVJRWKWNVNA
    BVOCHKVBVCBVPCVOFHWJJVDTVEVFVGVHVI $.
  $}

  ${
    atlt.h1 $e |- .< = ( lt ` K ) $.
    atlt.h2 $e |- .\/ = ( join ` K ) $.
    atlt.h3 $e |- A = ( Atoms ` K ) $.
    $( Two atoms are unequal iff their join is greater than one of them.
       (Contributed by NM, 6-May-2012.) $)
    atlt $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> ( P .< ( P .\/ Q ) <-> P
      =/=
  Q ) ) $=
    ( chlt wcel w3a co wbr ccvr cfv wne wb simp1 simp2 simp3 atltcvr atcvr1
    eqid syl13anc bitr4d ) FJKZBAKZCAKZLZBBCEMZDNZBUKFOPZNZBCQUJUGUHUHUIULU
    NRUGUHUISUGUHUITZUOUGUHUIUAAUMBBCDEFGHIUMUDZUBUEAUMBCEFHUPIUCUF $.
  $}

  ${
    atlelt.h1 $e |- B = ( Base ` K ) $.
    atlelt.h2 $e |- .<_ = ( le ` K ) $.
    atlelt.h3 $e |- .< = ( lt ` K ) $.
    atlelt.h4 $e |- A = ( Atoms ` K ) $.
    $( Transfer less-than relation from one atom to another.  (Contributed
       by NM, 7-May-2012.) $)
    atlelt $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ ( P .<_ X /\
      Q
  .< X ) ) -> P .< X ) $=
    ( chlt wcel w3a wbr wa wb syl3anc 3ad2ant1 wceq simp3r breq1 syl5ibrcom
    wne cjn cfv simp1 simp21 simp22 eqid atlt simp3l simp23 3jca pltle sylc
    co clat hllat atbase syl latjle12 syl13anc mpbi2and cpo wi hlpos latjcl
    pltletr mpan2d sylbird pm2.61dne ) FMNZCANZDANZHBNZOZCHGPZDHEPZQZOZCHEP
    ZCDWBWCCDUAVTVNVRVSVTUBZCDHEUCUDWBCDUEZCCDFUFUGZURZEPZWCWBVNVOVPWHWERVN
    VRWAUHZVNVOVPVQWAUIZVNVOVPVQWAUJZACDEWFFKWFUKZLULSWBWHWGHGPZWCWBVSDHGPZ
    WMVNVRVSVTUMWBVNVPVQOVTWNWBVNVPVQWIWKVNVOVPVQWAUNZUOWDMABEFGDHJKUPUQWBF
    USNZCBNZDBNZVQVSWNQWMRVNVRWPWAFUTTZWBVOWQWJABCFILVAVBZWBVPWRWKABDFILVAV
    BZWOBWFFGCDHIJWLVCVDVEWBFVFNZWQWGBNZVQWHWMQWCVGVNVRXBWAFVHTWTWBWPWQWRXC
    WSWTXABWFFCDIWLVISWOBEFGCWGHIJKVJVDVKVLVM $.
  $}

  ${
    $d .< q $.  $d A q $.  $d B q $.  $d K q $.  $d P q $.  $d X q $.
    2atlt.h1 $e |- B = ( Base ` K ) $.
    2atlt.h2 $e |- .< = ( lt ` K ) $.
    2atlt.h3 $e |- A = ( Atoms ` K ) $.
    $( Given an atom less than an element, there is another atom less than
       the element.  (Contributed by NM, 6-May-2012.) $)
    2atlt $p |- ( ( ( K e. HL /\ P e. A /\ X e. B ) /\ P .< X ) -> E. q e. A (
      q
  =/= P /\ q .< X ) ) $=
    ( wcel w3a wbr wa cfv co wrex eqid wb syl3anc chlt cjn cple wne hlrelat
    cv atbase syl3anl2 simp3l simp1l1 simp1l2 simp2 atltcvr syl13anc atcvr1
    ccvr mpbid mpbird necomd atlt clat hllatd syl 3ad2ant2 latjcom breqtrrd
    wceq simp3r cpo wi latjcl simp1l3 pltletr mp2and jca 3exp reximdvai mpd
    hlpos ) EUAKZCAKZFBKZLCFDMZNZCCGUFZEUBOZPZDMZWGFEUCOZMZNZGAQZWECUDZWEFD
    MZNZGAQWAVTCBKZWBWCWLABCEHJUGZABDWFEWICFGHWIRZIWFRZJUEUHWDWKWOGAWDWEAKZ
    WKWOWDWTWKLZWMWNXACWEXACWEUDZCWGEUPOZMZXAWHXDWDWTWHWJUIXAVTWAWAWTWHXDSV
    TWAWBWCWTWKUJZVTWAWBWCWTWKUKZXFWDWTWKULZAXCCCWEDWFEIWSJXCRZUMUNUQXAVTWA
    WTXBXDSXEXFXGAXCCWEWFEWSXHJUOTURUSZXAWEWGDMZWJWNXAWEWECWFPZWGDXAWEXKDMZ
    WMXIXAVTWTWAXLWMSXEXGXFAWECDWFEIWSJUTTURXAEVAKZWPWEBKZWGXKVGXAEXEVBZXAW
    AWPXFWQVCZWTWDXNWKABWEEHJUGVDZBWFECWEHWSVETVFWDWTWHWJVHXAEVIKZXNWGBKZWB
    XJWJNWNVJXAVTXRXEEVSVCXQXAXMWPXNXSXOXPXQBWFECWEHWSVKTVTWAWBWCWTWKVLBDEW
    IWEWGFHWRIVMUNVNVOVPVQVR $.
  $}

  ${
    atexchcvrN.h1 $e |- .\/ = ( join ` K ) $.
    atexchcvrN.h2 $e |- A = ( Atoms ` K ) $.
    atexchcvrN.h3 $e |- C = ( <o ` K ) $.
    $( Atom exchange property.  Version of ~ hlatexch2 with covers
       relation.  (Contributed by NM, 7-Feb-2012.)
       (New usage is discouraged.) $)
    atexchcvrN $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/= R )
  -> ( P C ( Q .\/ R ) -> Q C ( P .\/ R ) ) ) $=
    ( chlt wcel w3a co wbr cfv wa simpl1 atbase syl wne cple simpl21 hllatd
    cbs eqid clat simpl22 simpl23 latjcl syl3anc 3jca sylancom ex hlatexch2
    cvrle simpl3 simpr atcvrj2 syl132anc 3syld ) GKLZCALZDALZEALZMZCEUAZMZC
    DEFNZBOZCVIGUBPZOZDCEFNZVKOZDVMBOZVHVJVLVHVJVBCGUEPZLZVIVPLZMVLVHVJQZVB
    VQVRVBVFVGVJRZVSVCVQVCVDVEVBVGVJUCAVPCGVPUFZISTVSGUGLDVPLZEVPLZVRVSGVTU
    DVSVDWBVCVDVEVBVGVJUHAVPDGWAISTVSVEWCVCVDVEVBVGVJUIAVPEGWAISTVPFGDEWAHU
    JUKULKVPBGVKCVIWAVKUFZJUPUMUNACDEFGVKWDHIUOVHVNVOVHVNQVBVDVCVEVGVNVOVBV
    FVGVNRVCVDVEVBVGVNUHVCVDVEVBVGVNUCVCVDVEVBVGVNUIVBVFVGVNUQVHVNURABDCEFG
    VKWDHJIUSUTUNVA $.
  $}

  ${
    atexchltN.h1 $e |- .< = ( lt ` K ) $.
    atexchltN.h2 $e |- .\/ = ( join ` K ) $.
    atexchltN.h3 $e |- A = ( Atoms ` K ) $.
    $( Atom exchange property.  Version of ~ hlatexch2 with less-than
       ordering.  (Contributed by NM, 7-Feb-2012.)
       (New usage is discouraged.) $)
    atexchltN $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ P =/= R )
      ->
  ( P .< ( Q .\/ R ) -> Q .< ( P .\/ R ) ) ) $=
    ( chlt wcel w3a wne co ccvr wbr wb atltcvr 3adant3 cfv atexchcvrN simpl
    eqid wa simpr2 simpr1 simpr3 syl13anc 3imtr4d ) GKLZBALZCALZDALZMZBDNZM
    BCDFOZGPUAZQZCBDFOZURQZBUQEQZCUTEQZAURBCDFGIJURUDZUBUKUOVBUSRUPAURBCDEF
    GHIJVDSTUKUOVCVARZUPUKUOUEUKUMULUNVEUKUOUCUKULUMUNUFUKULUMUNUGUKULUMUNU
    HAURCBDEFGHIJVDSUITUJ $.
  $}

  ${
    cvrat3.h1 $e |- B = ( Base ` K ) $.
    cvrat3.h2 $e |- .<_ = ( le ` K ) $.
    cvrat3.h3 $e |- .\/ = ( join ` K ) $.
    cvrat3.h4 $e |- ./\ = ( meet ` K ) $.
    cvrat3.h5 $e |- A = ( Atoms ` K ) $.
    $( A condition implying that a certain lattice element is an atom.
       Part of Lemma 3.2.20 of [PtakPulmannova] p. 68.  ( upstream label
       atcvat3i analog.)  (Contributed by NM, 30-Nov-2011.) $)
    cvrat3 $p |- ( ( K e. HL /\ ( X e. B /\ P e. A /\ Q e. A ) ) -> ( ( P =/= Q
  /\ -. Q .<_ X /\ P .<_ ( X .\/ Q ) ) -> ( X ./\ ( P .\/ Q ) ) e. A ) ) $=
    ( wcel wa wbr co adantr syl3anc chlt w3a wne wn ccvr cfv eqid 3adant3r2
    wi cvr1 biimpa adantrr wceq clat hllat simpr2 atbase syl simpr3 latjcom
    wb oveq2d simpr1 latjass syl13anc eqtr4d latjcl eqbrtrd latjidm syl2anc
    latjlej2 imp breqtrd simpl hlatlej2 mpd latasymb mpbi2and breq2d mpbird
    adantrl cvrexch sylibrd latmcl cvrat2 3expia expdimp syld exp4b 3impd
    ex ) FUAOZIBOZCAOZDAOZUBZPZCDUCZDIGQUDZCIDERZGQZICDERZHRZAOZWQWRWSXAXDW
    QWRPWSXAPZXCXBFUEUFZQZXDWQXEXGUIWRWQXEIIXBERZXFQZXGWQXEXIWQXEPXIIWTXFQZ
    WQWSXJXAWQWSXJWLWMWOWSXJVAWNABXFDEFGIJKLXFUGZNUJUHUKULWQXAXIXJVAWSWQXAP
    ZXHWTIXFXLXHWTGQZWTXHGQZXHWTUMZXLXHWTWTERZWTGXLXHWTCERZXPGWQXHXQUMXAWQX
    HIDCERZERZXQWQXBXRIEWQFUNOZCBOZDBOZXBXRUMWLXTWPFUOSZWQWNYAWLWMWNWOUPZAB
    CFJNUQURZWQWOYBWLWMWNWOUSZABDFJNUQURZBEFCDJLUTTVBWQXTWMYBYAXQXSUMYCWLWM
    WNWOVCZYGYEBEFIDCJLVDVEVFSWQXAXQXPGQZWQXTYAWTBOZYJXAYIUIYCYEWQXTWMYBYJY
    CYHYGBEFIDJLVGTZYKBEFGCWTWTJKLVKVEVLVHWQXPWTUMZXAWQXTYJYLYCYKBEFWTJLVIV
    JSVMWQXNXAWQDXBGQZXNWQWLWNWOYMWLWPVNZYDYFACDEFGKLNVOTWQXTYBXBBOZWMYMXNU
    IYCYGWQXTYAYBYOYCYEYGBEFCDJLVGTZYHBEFGDXBIJKLVKVEVPSWQXMXNPXOVAZXAWQXTX
    HBOZYJYQYCWQXTWMYOYRYCYHYPBEFIXBJLVGTYKBFGXHWTJKVQTSVRVSWAVTWKWQWLWMYOX
    GXIVAYNYHYPBXFEFHIXBJLMXKWBTWCSWQWRXGXDWQWLXCBOZWNWOWRXGPZXDUIYNWQXTWMY
    OYSYCYHYPBFHIXBJMWDTYDYFWLYSWNWOUBYTXDABXFCDEFXCJLXKNWEWFVEWGWHWIWJ $.
  $}

  ${
    $d .<_ r $.  $d .\/ r $.  $d A r $.  $d B r $.  $d K r $.  $d P r $.
    $d Q r $.  $d X r $.
    cvrat4.h1 $e |- B = ( Base ` K ) $.
    cvrat4.h2 $e |- .<_ = ( le ` K ) $.
    cvrat4.h3 $e |- .\/ = ( join ` K ) $.
    cvrat4.h4 $e |- .0. = ( 0. ` K ) $.
    cvrat4.h5 $e |- A = ( Atoms ` K ) $.
$( TODO Change ( X .\/ Q ) to ( Q .\/ X ) to match books $)
    $( A condition implying existence of an atom with the properties shown.
       Lemma 3.2.20 in [PtakPulmannova] p. 68.  Also Lemma 9.2(delta) in
       [MaedaMaeda] p. 41.  ( upstream label atcvat4i analog.)
       (Contributed by NM, 30-Nov-2011.) $)
    cvrat4 $p |- ( ( K e. HL /\ ( X e. B /\ P e. A /\ Q e. A ) ) -> ( ( X =/=
      .0.
  /\ P .<_ ( X .\/ Q ) ) -> E. r e. A ( r .<_ X /\ P .<_ ( Q .\/ r ) ) ) ) $=
    ( wcel wa wceq wbr syl3anc chlt w3a wne co cv wrex wi cal adantr simpr1
    hlatl atlex 3exp sylc simpll simpr hlatlej1 breq1 imbitrrid expd impcom
    simplr3 anim2d expcomd reximdvai syld ex a1i com4l imp4a clat wb simpr3
    hllat atbase latleeqj2 biimpa breq2d expl simpr2 hlatlej2 jctird jctild
    syl simpl impl oveq2 anbi12d rspcev adantrl exp31 wo ioran df-ne anbi1i
    wn bitr4i cmee cfv eqid cvrat3 3expd imp4c latjcl latmle1 imp44 simplr2
    3jca atnle latmcom eqeq1d bitrd latmcl latmlem2 breqtrd breq2 syl5ibcom
    jca cops hlop syl2anc sylibd sylbid imp adantrr latmle2 latjcom hlexch3
    ople0 3expia syl3c jcad syl6 biimtrid syl7 ecase3d ) FUAPZHBPZCAPZDAPZU
    BZQZCDRZDHGSZHIUCZCHDEUDZGSZQZJUEZHGSZCDUUIEUDZGSZQZJAUFZUGUUBUUCUUEUUG
    UUNUUGUUBUUCUUEUUNUUBUUCUUEUUNUGZUGUGUUGUUBUUCUUOUUBUUCQZUUEUUJJAUFZUUN
    UUBUUEUUQUGZUUCUUBFUHPZYRUURYQUUSUUAFUKUIZYQYRYSYTUJZUUSYRUUEUUQABJFGHI
    KLNOULUMUNUIUUPUUJUUMJAUUPUUJUUIAPZUUMUUPUVBUULUUJUUCUUBUVBUULUGUUCUUBU
    VBUULUUBUVBQZUULUUCDUUKGSZUVCYQYTUVBUVDYQUUAUVBUOYRYSYTYQUVBVBUUBUVBUPA
    DUUIEFGLMOUQTCDUUKGURUSUTVAVCVDVEVFVGVHVIVJUUBUUDUUHUUNUUBUUDQZUUGUUNUU
    EUVEUUGQYSCHGSZCDCEUDZGSZQZQZUUNUUBUUDUUGUVJUUBUUDUUGQZUVIYSUUBUVKUVFUV
    HUUBUUDUUGUVFUVEUUGUVFUVEUUFHCGUUBUUDUUFHRZUUBFVKPZDBPZYRUUDUVLVLYQUVMU
    UAFVNZUIZUUBYTUVNYQYRYSYTVMZABDFKOVOWDZUVABEFGDHKLMVPTVQVRVQVSUUBYQYTYS
    UVHYQUUAWEUVQYQYRYSYTVTZADCEFGLMOWATWBUVSWCWFUUMUVIJCAUUICRZUUJUVFUULUV
    HUUICHGURUVTUUKUVGCGUUICDEWGVRWHWIWDWJWKUUHUUGUUBUUCUUDWLWPZUUNUUEUUGUP
    UWACDUCZUUDWPZQZUUBUUGUUNUGUWAUUCWPZUWCQUWDUUCUUDWMUWBUWEUWCCDWNWOWQUUB
    UWDUUGUUNUUBUWDUUGQZHCDEUDZFWRWSZUDZAPZUWIHGSZCDUWIEUDZGSZQZQUUNUUBUWFU
    WJUWNUUBUWBUWCUUGUWJUUBUWBUWCUUGUWJABCDEFGUWHHKLMUWHWTZOXAXBZXCUUBUWFUW
    NUUBUWFQZUWKUWMUUBUWKUWFUUBUVMYRUWGBPZUWKUVPUVAUUBUVMCBPZUVNUWRUVPUUBYS
    UWSUVSABCFKOVOWDZUVRBEFCDKMXDTZBFGUWHHUWGKLUWOXETZUIUWQYQUWJYSUVNUBZQZD
    UWIUWHUDZIRZUWIUVGGSZUWMUWQYQUXCYQUUAUWFUOUWQUWJYSUVNUUBUWBUWCUUGUWJUWP
    XFYRYSYTYQUWFXGUUBUVNUWFUVRUIXHXRUUBUWDUXFUUGUUBUWCUXFUWBUUBUWCUXFUUBUW
    CHDUWHUDZIRZUXFUUBUWCDHUWHUDZIRZUXIUUBUUSYTYRUWCUXKVLUUTUVQUVAABDFGUWHH
    IKLUWONOXITUUBUXJUXHIUUBUVMUVNYRUXJUXHRUVPUVRUVABFUWHDHKUWOXJTZXKXLUUBU
    XIUXEIGSZUXFUUBUXEUXHGSUXIUXMUUBUXEUXJUXHGUUBUVMUWIBPZYRUVNUBZQUWKUXEUX
    JGSUUBUVMUXOUVPUUBUXNYRUVNUUBUVMYRUWRUXNUVPUVAUXABFUWHHUWGKUWOXMTZUVAUV
    RXHXRUXBBFGUWHUWIHDKLUWOXNUNUXLXOUXHIUXEGXPXQUUBFXSPZUXEBPZUXMUXFVLYQUX
    QUUAFXTUIUUBUVMUVNUXNUXRUVPUVRUXPBFUWHDUWIKUWOXMTBFGUXEIKLNYIYAYBYCYDWJ
    YEUUBUXGUWFUUBUWIUWGUVGGUUBUVMYRUWRUWIUWGGSUVPUVAUXABFGUWHHUWGKLUWOYFTU
    UBUVMUWSUVNUWGUVGRUVPUWTUVRBEFCDKMYGTXOUIUXDUXFUWIDUWHUDZIRZUXGUWMUGZUX
    DUXEUXSIUXDUVMUVNUXNUXEUXSRYQUVMUXCUVOUIYQUWJYSUVNVMUXDUWJUXNYQUWJYSUVN
    UJABUWIFKOVOWDBFUWHDUWIKUWOXJTXKYQUXCUXTUYAABUWICEFGUWHDIKLMUWONOYHYJYC
    YKXRVGYLUUMUWNJUWIAUUIUWIRZUUJUWKUULUWMUUIUWIHGURUYBUUKUWLCGUUIUWIDEWGV
    RWHWIYMUTYNYOYP $.
  $}

  ${
    $d .<_ r $.  $d .\/ r $.  $d A r $.  $d B r $.  $d K r $.  $d P r $.
    $d Q r $.  $d X r $.
    cvrat42.h1 $e |- B = ( Base ` K ) $.
    cvrat42.h2 $e |- .<_ = ( le ` K ) $.
    cvrat42.h3 $e |- .\/ = ( join ` K ) $.
    cvrat42.h4 $e |- .0. = ( 0. ` K ) $.
    cvrat42.h5 $e |- A = ( Atoms ` K ) $.
    $( Commuted version of ~ cvrat4 .  (Contributed by NM, 28-Jan-2012.) $)
    cvrat42 $p |- ( ( K e. HL /\ ( X e. B /\ P e. A /\ Q e. A ) ) -> ( ( X =/=
  .0. /\ P .<_ ( X .\/ Q ) ) -> E. r e. A ( r .<_ X /\ P .<_ ( r .\/ Q ) ) ) )
  $=
    ( wcel wa co wbr wrex chlt w3a wne cv cvrat4 clat wceq ad2antrr simplr3
    hllat atbase syl adantl latjcom syl3anc breq2d anbi2d rexbidva sylibd )
    FUAPZHBPZCAPZDAPZUBZQZHIUCCHDERGSQJUDZHGSZCDVFERZGSZQZJATVGCVFDERZGSZQZ
    JATABCDEFGHIJKLMNOUEVEVJVMJAVEVFAPZQZVIVLVGVOVHVKCGVOFUFPZDBPZVFBPZVHVK
    UGUTVPVDVNFUJUHVOVCVQVAVBVCUTVNUIABDFKOUKULVNVRVEABVFFKOUKUMBEFDVFKMUNU
    OUPUQURUS $.
  $}

  ${
    2atjm.h1 $e |- B = ( Base ` K ) $.
    2atjm.h2 $e |- .<_ = ( le ` K ) $.
    2atjm.h3 $e |- .\/ = ( join ` K ) $.
    2atjm.h4 $e |- ./\ = ( meet ` K ) $.
    2atjm.h5 $e |- A = ( Atoms ` K ) $.
    $( The meet of a line (expressed with 2 atoms) and a lattice element.
       (Contributed by NM, 30-Jul-2012.) $)
    2atjm $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ ( P .<_ X /\
      -.
  Q .<_ X ) ) -> ( ( P .\/ Q ) ./\ X ) = P ) $=
    ( wcel w3a wbr wa co syl3anc chlt wceq hllat 3ad2ant1 simp21 atbase syl
    wn clat simp22 latlej1 simp3l wb simp1 hlatjcl simp23 latlem12 syl13anc
    mpbi2and hlatl latmcom 3jca nbrne2 3ad2ant3 simp3r latjcl lattrd cvrat3
    cal wne imp syl23anc eqeltrd atcmp mpbid eqcomd ) FUAOZCAOZDAOZIBOZPZCI
    GQZDIGQUHZRZPZCCDESZIHSZWECWGGQZCWGUBZWECWFGQZWBWHWEFUIOZCBOZDBOZWJVQWA
    WKWDFUCUDZWEVRWLVQVRVSVTWDUEZABCFJNUFUGZWEVSWMVQVRVSVTWDUJZABDFJNUFUGZB
    EFGCDJKLUKTVQWAWBWCULZWEWKWLWFBOZVTWJWBRWHUMWNWPWEVQVRVSWTVQWAWDUNZWOWQ
    ABEFCDJLNUOTZVQVRVSVTWDUPZBFGHCWFIJKMUQURUSWEFVIOZVRWGAOWHWIUMVQWAXDWDF
    UTUDWOWEWGIWFHSZAWEWKWTVTWGXEUBWNXBXCBFHWFIJMVATWEVQVTVRVSPZCDVJZWCCIDE
    SZGQZXEAOZXAWEVTVRVSXCWOWQVBWDVQXGWACDIGVCVDVQWAWBWCVEWEBFGCIXHJKWNWPXC
    WEWKVTWMXHBOWNXCWRBEFIDJLVFTWSWEWKVTWMIXHGQWNXCWRBEFGIDJKLUKTVGVQXFRXGW
    CXIPXJABCDEFGHIJKLMNVHVKVLVMACWGFGKNVNTVOVP $.
  $}

  ${
    atbtwn.h1 $e |- B = ( Base ` K ) $.
    atbtwn.h2 $e |- .<_ = ( le ` K ) $.
    atbtwn.h3 $e |- .\/ = ( join ` K ) $.
    atbtwn.h4 $e |- A = ( Atoms ` K ) $.
    $( Property of a 3rd atom ` R ` on a line ` P .\/ Q ` intersecting
       element ` X ` at ` P ` .  (Contributed by NM, 30-Jul-2012.) $)
    atbtwn $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ X e. B ) /\
      (
  P .<_ X /\ -. Q .<_ X /\ R .<_ ( P .\/ Q ) ) ) -> ( R =/= P <-> -. R .<_ X )
  ) $=
    ( wcel w3a wa wbr wn co syl chlt wne wceq cmee cfv simpl33 clat simpl11
    simpr wb hllatd simpl2l atbase simpl1 hlatjcl simpl2r latlem12 syl13anc
    eqid mpbi2and simpl12 simpl13 simpl31 simpl32 2atjm syl132anc cal hlatl
    breqtrd atcmp syl3anc mpbid ex necon3ad wi simp31 nbrne2 necomd impbid
    ) GUANZCANZDANZOZEANZIBNZPZCIHQZDIHQRZECDFSZHQZOZOZECUBZEIHQZRZWLWNECWL
    WNECUCZWLWNPZECHQZWPWQEWIIGUDUEZSZCHWQWJWNEWTHQZWGWHWJWCWFWNUFWLWNUIWQG
    UGNEBNZWIBNZWEWJWNPXAUJWQGVTWAWBWFWKWNUHZUKWQWDXBWDWEWCWKWNULZABEGJMUMT
    WQWCXCWCWFWKWNUNABFGCDJLMUOTWDWEWCWKWNUPZBGHWSEWIIJKWSUSZUQURUTWQVTWAWB
    WEWGWHWTCUCXDVTWAWBWFWKWNVAZVTWAWBWFWKWNVBXFWGWHWJWCWFWNVCWGWHWJWCWFWNV
    DABCDFGHWSIJKLXGMVEVFVIWQGVGNZWDWAWRWPUJWQVTXIXDGVHTXEXHAECGHKMVJVKVLVM
    VNWLWGWOWMVOWCWFWGWHWJVPWGWOWMWGWOPCECEIHVQVRVMTVS $.
  $}

  ${
    $d .<_ r $.  $d A r $.  $d B r $.  $d K r $.  $d P r $.  $d Q r $.
    $d X r $.
    atbtwnexOLDN.h1 $e |- B = ( Base ` K ) $.
    atbtwnexOLDN.h2 $e |- .<_ = ( le ` K ) $.
    atbtwnexOLDN.h3 $e |- .\/ = ( join ` K ) $.
    atbtwnexOLDN.h4 $e |- A = ( Atoms ` K ) $.
    $( There exists a 3rd atom ` r ` on a line ` P .\/ Q ` intersecting
       element ` X ` at ` P ` , such that ` r ` is different from ` Q ` and
       not in ` X ` .  (Contributed by NM, 30-Jul-2012.)
       (New usage is discouraged.) $)
    atbtwnexOLDN $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( X e. B /\ P .<_
      X
  /\ -. Q .<_ X ) ) -> E. r e. A ( r =/= Q /\ -. r .<_ X /\ r .<_ ( P .\/ Q ) )
  ) $=
    ( chlt wcel w3a wbr wn wne wrex wa cv co simpr2 simpr3 nbrne2 hlsupr wb
    syl2anc syldan simp32 simp31 simp1l simp2 simp1r1 simp1r2 simp33 atbtwn
    simp1r3 syl123anc mpbid 3jca 3exp reximdvai mpd ) FNOCAODAOPZHBOZCHGQZD
    HGQRZPZUAZIUBZCSZVLDSZVLCDEUCGQZPZIATZVNVLHGQRZVOPZIATVFVJCDSZVQVKVHVIV
    TVFVGVHVIUDVFVGVHVIUECDHGUFUIACDEFGIKLMUGUJVKVPVSIAVKVLAOZVPVSVKWAVPPZV
    NVRVOVKWAVMVNVOUKWBVMVRVKWAVMVNVOULWBVFWAVGVHVIVOVMVRUHVFVJWAVPUMVKWAVP
    UNVGVHVIVFWAVPUOVGVHVIVFWAVPUPVGVHVIVFWAVPUSVKWAVMVNVOUQZABCDVLEFGHJKLM
    URUTVAWCVBVCVDVE $.
  $}

  ${
    $d .<_ r $.  $d A r $.  $d B r $.  $d K r $.  $d P r $.  $d Q r $.
    $d X r $.
    atbtwnex.h1 $e |- B = ( Base ` K ) $.
    atbtwnex.h2 $e |- .<_ = ( le ` K ) $.
    atbtwnex.h3 $e |- .\/ = ( join ` K ) $.
    atbtwnex.h4 $e |- A = ( Atoms ` K ) $.
    $( Given atoms ` P ` in ` X ` and ` Q ` not in ` X ` , there exists an
       atom ` r ` not in ` X ` such that the line ` Q .\/ r ` intersects
       ` X ` at ` P ` .  (Contributed by NM, 1-Aug-2012.) $)
    atbtwnex $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( X e. B /\ P .<_ X
      /\
  -. Q .<_ X ) ) -> E. r e. A ( r =/= Q /\ -. r .<_ X /\ P .<_ ( Q .\/ r ) ) )
  $=
    ( wcel w3a wbr wn wne co wrex wa cv simpr2 simpr3 nbrne2 syl2anc hlsupr
    chlt syldan simp32 simp31 wb simp1l simp2 simp1r1 simp1r2 simp33 atbtwn
    simp1r3 syl123anc mpbid simp1l1 simp1l2 simp1l3 hlatexch2 syl131anc mpd
    wi wceq hlatjcom syl3anc breqtrrd 3jca 3exp reximdvai ) FUHNZCANZDANZOZ
    HBNZCHGPZDHGPQZOZUAZIUBZCRZWEDRZWECDESGPZOZIATZWGWEHGPQZCDWEESZGPZOZIAT
    VSWCCDRZWJWDWAWBWOVSVTWAWBUCVSVTWAWBUDCDHGUEUFACDEFGIKLMUGUIWDWIWNIAWDW
    EANZWIWNWDWPWIOZWGWKWMWDWPWFWGWHUJZWQWFWKWDWPWFWGWHUKWQVSWPVTWAWBWHWFWK
    ULVSWCWPWIUMWDWPWIUNZVTWAWBVSWPWIUOVTWAWBVSWPWIUPVTWAWBVSWPWIUSWDWPWFWG
    WHUQZABCDWEEFGHJKLMURUTVAWQCWEDESZWLGWQWHCXAGPZWTWQVPWPVQVRWGWHXBVHVPVQ
    VRWCWPWIVBZWSVPVQVRWCWPWIVCVPVQVRWCWPWIVDZWRAWECDEFGKLMVEVFVGWQVPVRWPWL
    XAVIXCXDWSAEFDWELMVJVKVLVMVNVOVG $.
  $}

  ${
    3noncolr2.h1 $e |- .<_ = ( le ` K ) $.
    3noncolr2.h2 $e |- .\/ = ( join ` K ) $.
    3noncolr2.h3 $e |- A = ( Atoms ` K ) $.
    $( Two ways to express 3 non-colinear atoms (rotated right 2 places).
       (Contributed by NM, 12-Jul-2012.) $)
    3noncolr2 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/= Q
      /\
  -. R .<_ ( P .\/ Q ) ) ) -> ( Q =/= R /\ -. P .<_ ( Q .\/ R ) ) ) $=
    ( chlt wcel w3a wne co wbr wn atbase syl syl131anc wa clat cbs 3ad2ant1
    hllat simp23 eqid simp21 simp22 simp3r latnlej1r necomd wi simp1 simp3l
    cfv hlatexch1 wceq hlatjcom syl3anc breq2d sylibrd mtod jca ) FKLZBALZC
    ALZDALZMZBCNZDBCEOZGPZQZUAZMZCDNBCDEOGPZQVODCVOFUBLZDFUCUPZLZBVRLZCVRLZ
    VMDCNVEVIVQVNFUEUDVOVHVSVEVFVGVHVNUFZAVRDFVRUGZJRSVOVFVTVEVFVGVHVNUHZAV
    RBFWCJRSVOVGWAVEVFVGVHVNUIZAVRCFWCJRSVEVIVJVMUJZVREFGDBCWCHIUKTULVOVPVL
    WFVOVPDCBEOZGPZVLVOVEVFVHVGVJVPWHUMVEVIVNUNZWDWBWEVEVIVJVMUOABDCEFGHIJU
    QTVOVKWGDGVOVEVFVGVKWGURWIWDWEAEFBCIJUSUTVAVBVCVD $.
  $}

  ${
    3noncolr1N.h1 $e |- .<_ = ( le ` K ) $.
    3noncolr1N.h2 $e |- .\/ = ( join ` K ) $.
    3noncolr1N.h3 $e |- A = ( Atoms ` K ) $.
    $( Two ways to express 3 non-colinear atoms (rotated right 1 place).
       (Contributed by NM, 12-Jul-2012.)  (New usage is discouraged.) $)
    3noncolr1N $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/= Q
  /\ -. R .<_ ( P .\/ Q ) ) ) -> ( R =/= P /\ -. Q .<_ ( R .\/ P ) ) ) $=
    ( chlt wcel w3a wne co wbr wn wa simp1 3noncolr2 simp22 simp23 simp21
    syl131anc ) FKLZBALZCALZDALZMZBCNDBCEOGPQRZMUEUGUHUFCDNBCDEOGPQRDBNCDBE
    OGPQRUEUIUJSUEUFUGUHUJUAUEUFUGUHUJUBUEUFUGUHUJUCABCDEFGHIJTACDBEFGHIJTU
    D $.
  $}

  ${
    hlatcon3.h1 $e |- .<_ = ( le ` K ) $.
    hlatcon3.h2 $e |- .\/ = ( join ` K ) $.
    hlatcon3.h3 $e |- A = ( Atoms ` K ) $.
$( TODO: replace with ~ 3noncolr2 ? $)
    $( Atom exchange combined with contraposition.  (Contributed by NM,
       13-Jun-2012.) $)
    hlatcon3 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/= Q
      /\
  -. R .<_ ( P .\/ Q ) ) ) -> -. P .<_ ( Q .\/ R ) ) $=
    ( chlt wcel w3a wne co wbr wn wa 3noncolr2 simprd ) FKLBALCALDALMBCNDBC
    EOGPQRMCDNBCDEOGPQABCDEFGHIJST $.
  $}

  ${
    hlatcon2.h1 $e |- .<_ = ( le ` K ) $.
    hlatcon2.h2 $e |- .\/ = ( join ` K ) $.
    hlatcon2.h3 $e |- A = ( Atoms ` K ) $.
    $( Atom exchange combined with contraposition.  (Contributed by NM,
       13-Jun-2012.) $)
    hlatcon2 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( P =/= Q
      /\
  -. R .<_ ( P .\/ Q ) ) ) -> -. P .<_ ( R .\/ Q ) ) $=
    ( chlt wcel w3a wne co wbr wn wa hlatcon3 wceq simp22 hlatjcom syl3anc
    simp1 simp23 breq2d mtbid ) FKLZBALZCALZDALZMZBCNDBCEOGPQRZMZBCDEOZGPBD
    CEOZGPABCDEFGHIJSUNUOUPBGUNUHUJUKUOUPTUHULUMUDUHUIUJUKUMUAUHUIUJUKUMUEA
    EFCDIJUBUCUFUG $.
  $}

  ${
    4noncolr3.h1 $e |- .<_ = ( le ` K ) $.
    4noncolr3.h2 $e |- .\/ = ( join ` K ) $.
    4noncolr3.h3 $e |- A = ( Atoms ` K ) $.
    $( A way to express 4 non-colinear atoms (rotated right 3 places).
       (Contributed by NM, 11-Jul-2012.) $)
    4noncolr3 $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A )
  /\ ( P =/= Q /\ -. R .<_ ( P .\/ Q ) /\ -. S .<_ ( ( P .\/ Q ) .\/ R ) ) ) ->
  ( Q =/= R /\ -. S .<_ ( Q .\/ R ) /\ -. P .<_ ( ( Q .\/ R ) .\/ S ) ) ) $=
    ( wcel w3a co wbr wn atbase syl syl131anc wceq chlt wa wne clat cbs cfv
    simp11 hllatd simp2l eqid simp12 simp13 simp32 latnlej1r necomd syl3anc
    simp2r latjcl simp33 hlatjass syl13anc breq2d mtbid latnlej2r wi simp31
    hlatexch1 latjcom sylibrd mtod hlexch1 oveq1d latj31 eqtrd sylibd 3jca
    ) GUALZBALZCALZMZDALZEALZUBZBCUCZDBCFNZHOZPZEWEDFNZHOZPZMZMZCDUCECDFNZH
    OPZBWMEFNHOZPWLDCWLGUDLZDGUEUFZLZBWQLZCWQLZWGDCUCWLGVQVRVSWCWKUGZUHZWLW
    AWRVTWAWBWKUIZAWQDGWQUJZKQRZWLVRWSVQVRVSWCWKUKZAWQBGXDKQRZWLVSWTVQVRVSW
    CWKULZAWQCGXDKQRZVTWCWDWGWJUMZWQFGHDBCXDIJUNSUOWLWPEWQLZWSWMWQLZEBWMFNZ
    HOZPWNXBWLWBXKVTWAWBWKUQZAWQEGXDKQRXGWLWPWTWRXLXBXIXEWQFGCDXDJURUPZWLWI
    XNVTWCWDWGWJUSZWLWHXMEHWLVQVRVSWAWHXMTXAXFXHXCABCDFGJKUTVAVBVCWQFGHEBWM
    XDIJVDSWLWOWIXQWLWOEWMBFNZHOZWIWLVQVRWBXLBWMHOZPWOXSVEXAXFXOXPWLXTWFXJW
    LXTDCBFNZHOZWFWLVQVRWAVSWDXTYBVEXAXFXCXHVTWCWDWGWJVFABDCFGHIJKVGSWLWEYA
    DHWLWPWSWTWEYATXBXGXIWQFGBCXDJVHUPVBVIVJAWQBEFGHWMXDIJKVKSWLXRWHEHWLXRD
    CFNZBFNZWHWLWMYCBFWLWPWTWRWMYCTXBXIXEWQFGCDXDJVHUPVLWLWPWRWTWSYDWHTXBXE
    XIXGWQFGDCBXDJVMVAVNVBVOVJVP $.
  $}

  ${
    4noncolr2.h1 $e |- .<_ = ( le ` K ) $.
    4noncolr2.h2 $e |- .\/ = ( join ` K ) $.
    4noncolr2.h3 $e |- A = ( Atoms ` K ) $.
    $( A way to express 4 non-colinear atoms (rotated right 2 places).
       (Contributed by NM, 11-Jul-2012.) $)
    4noncolr2 $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A )
  /\ ( P =/= Q /\ -. R .<_ ( P .\/ Q ) /\ -. S .<_ ( ( P .\/ Q ) .\/ R ) ) ) ->
  ( R =/= S /\ -. P .<_ ( R .\/ S ) /\ -. Q .<_ ( ( R .\/ S ) .\/ P ) ) ) $=
    ( chlt wcel w3a wa wne co wbr wn 4noncolr3 simp11 simp13 simp2l simp2r
    simp12 syl321anc ) GLMZBAMZCAMZNZDAMZEAMZOZBCPDBCFQZHRSEUNDFQHRSNZNUGUI
    UKULUHCDPECDFQZHRSBUPEFQHRSNDEPBDEFQZHRSCUQBFQHRSNUGUHUIUMUOUAUGUHUIUMU
    OUBUJUKULUOUCUJUKULUOUDUGUHUIUMUOUEABCDEFGHIJKTACDEBFGHIJKTUF $.
  $}

  ${
    4noncolr1.h1 $e |- .<_ = ( le ` K ) $.
    4noncolr1.h2 $e |- .\/ = ( join ` K ) $.
    4noncolr1.h3 $e |- A = ( Atoms ` K ) $.
    $( A way to express 4 non-colinear atoms (rotated right 1 places).
       (Contributed by NM, 11-Jul-2012.) $)
    4noncolr1 $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A )
  /\ ( P =/= Q /\ -. R .<_ ( P .\/ Q ) /\ -. S .<_ ( ( P .\/ Q ) .\/ R ) ) ) ->
  ( S =/= P /\ -. Q .<_ ( S .\/ P ) /\ -. R .<_ ( ( S .\/ P ) .\/ Q ) ) ) $=
    ( chlt wcel w3a wa wne co wbr wn simp11 simp13 simp2l simp2r 4noncolr3
    simp12 4noncolr2 syl321anc ) GLMZBAMZCAMZNZDAMZEAMZOZBCPDBCFQZHRSEUODFQ
    HRSNZNUHUJULUMUICDPECDFQZHRSBUQEFQHRSNEBPCEBFQZHRSDURCFQHRSNUHUIUJUNUPT
    UHUIUJUNUPUAUKULUMUPUBUKULUMUPUCUHUIUJUNUPUEABCDEFGHIJKUDACDEBFGHIJKUFU
    G $.
  $}

  ${
    $d .\/ r $.  $d .\/ s $.  $d .\/ x $.  $d .\/ y $.  $d .\/ z $.
    $d A p $.  $d A q $.  $d A r $.  $d A s $.  $d A x $.  $d A y $.
    $d A z $.  $d C x $.  $d C y $.  $d C z $.  $d K p $.  $d K q $.
    $d K r $.  $d K s $.  $d K x $.  $d K y $.  $d K z $.  $d p q $.
    $d p r $.  $d p s $.  $d p x $.  $d p y $.  $d p z $.  $d q r $.
    $d q s $.  $d q x $.  $d q y $.  $d q z $.  $d r s $.  $d r x $.
    $d r y $.  $d r z $.  $d s x $.  $d s y $.  $d s z $.  $d x y $.
    $d x z $.  $d y z $.
    athgt.h1 $e |- .\/ = ( join ` K ) $.
    athgt.h2 $e |- C = ( <o ` K ) $.
    athgt.h3 $e |- A = ( Atoms ` K ) $.
    $( A Hilbert lattice, whose height is at least 4, has a chain of 4
       successively covering atom joins.  (Contributed by NM,
       3-May-2012.) $)
    athgt $p |- ( K e. HL -> E. p e. A E. q e. A ( p C ( p .\/ q ) /\ E. r e. A
      (
  ( p .\/ q ) C ( ( p .\/ q ) .\/ r ) /\ E. s e. A ( ( p .\/ q ) .\/ r ) C ( (
  ( p .\/ q ) .\/ r ) .\/ s ) ) ) ) $=
    ( wcel cfv cv wbr wa wrex wi w3a syl vx.wal vy.tru vz chlt cp0 cplt cp1
    cbs co eqid hlhgt4 cple simpl1 cops hlop op0cl simpl2l simprll hlrelat3
    3syl syl31anc simp11 simp3 atcvr0 syl2anc col wceq hlol atbase 3ad2ant3
    wb olj02 breqtrrd biantrurd breq1d bitr3d 3expa rexbidva mpbid 3adant3r
    simp12r simp3r simp2lr cpo hlpos simp12l plelttr syl13anc mp2and hllatd
    clat simp3ll simp3lr latjcl syl3anc simp13 simp2l simp12 simp1ll simp3l
    simp2ll op1cl simp1r simp1lr simpl reximi 3exp ex 3adant2 3imp 3adant2l
    exp4a imp anim2d reximdva mpd 3expia expd reximdvai rexlimdv rexlimdvva
    3imp1 3exp1 ) EUDLZEUEMZUANZEUFMZOZYFUBNZYGOZPZYIUCNZYGOZYLEUGMZYGOZPZP
    ZUCEUHMZQZUBYRQUAYRQHNZYTGNZDUIZCOZUUBUUBFNZDUIZCOZUUEUUEBNDUIZCOZBAQZP
    ZFAQZPZGAQZHAQZUAYRUBUCYGYNEYEYRUJZYGUJZYEUJZYNUJZUKYDYSUUNUAYRYRUBYDYF
    YRLZYIYRLZPZPYQUUNUCYRYDUVAYLYRLZYQUUNRRYDUVAUVBYQUUNYDUVAUVBSZYQPZYTYF
    EULMZOZHAQZUUNUVDYEYEYTDUIZCOZUVHYFUVEOZPZHAQZUVGUVDYDYEYRLZUUSYHUVLYDU
    VAUVBYQUMZUVDYDEUNLZUVMUVNEUOZYREYEUUOUUQUPUTUUSUUTYDUVBYQUQUVCYHYJYPUR
    AYRCYGDEUVEYEYFHUUOUVEUJZUUPIJKUSVAUVDUVKUVFHAUVCYQYTALZUVKUVFVKUVCYQUV
    RSZUVJUVKUVFUVSUVIUVJUVSYEYTUVHCUVSYDUVRYEYTCOYDUVAUVBYQUVRVBZUVCYQUVRV
    CACUDYTEYEUUQJKVDVEUVSEVFLZYTYRLZUVHYTVGUVSYDUWAUVTEVHTUVRUVCUWBYQAYRYT
    EUUOKVIZVJZYRDEYTYEUUOIUUQVLVEZVMVNUVSUVHYTYFUVEUWEVOVPVQVRVSUVDUVFUUMH
    AUVDUVRUVFUUMUVCYQUVRUVFPZUUMUVCYQUWFSZUUCUUBYIUVEOZPZGAQZUUMUWGYDUWBUU
    TYTYIYGOZUWJYDUVAUVBYQUWFVBZUVCYQUVRUWBUVFUWDVTZUUSUUTYDUVBYQUWFWAZUWGU
    VFYJUWKUVCYQUVRUVFWBYHYJYPUVCUWFWCUWGEWDLZUWBUUSUUTUVFYJPUWKRUWGYDUWOUW
    LEWEZTUWMUUSUUTYDUVBYQUWFWFUWNYRYGEUVEYTYFYIUUOUVQUUPWGWHWIAYRCYGDEUVEY
    TYIGUUOUVQUUPIJKUSVAUVCYQUVRUWJUUMRZUVFUVCYPUVRUWQYKUVCYPUVRSZUWIUULGAU
    WRUUAALZPUWHUUKUUCUVCYPUVRUWSUWHUUKRZYDUUTUVBYPUVRUWSUWTRRRUUSYDUUTUVBS
    ZYPUVRUWSUWTUXAYPUVRUWSPZUWHUUKUXAYPUXBUWHPZUUKUXAYPUXCSZUUFUUEYLUVEOZP
    ZFAQZUUKUXDYDUUBYRLZUVBUUBYLYGOZUXGYDUUTUVBYPUXCVBZUXDEWKLZUWBUUAYRLZUX
    HUXDEUXJWJUXDUVRUWBUVRUWSUWHUXAYPWLUWCTUXDUWSUXLUVRUWSUWHUXAYPWMAYRUUAE
    UUOKVIZTYRDEYTUUAUUOIWNZWOZYDUUTUVBYPUXCWPZUXDUWHYMUXIUXAYPUXBUWHWBUXAY
    MYOUXCWQUXDUWOUXHUUTUVBUWHYMPUXIRUXDYDUWOUXJUWPTUXOYDUUTUVBYPUXCWRUXPYR
    YGEUVEUUBYIYLUUOUVQUUPWGWHWIAYRCYGDEUVEUUBYLFUUOUVQUUPIJKUSVAUXDUXFUUJF
    AUXDUUDALZPUXEUUIUUFUXDUXQUXEUUIRZUXAYOUXCUXQUXRRZYMUXAYOUXCUXSYDUVBYOU
    XCUXSRZRUUTYDUVBPZYOUXTUYAYOPZUXCUXQUXEUUIUYBUXCUXQUXEPZUUIUYBUXCUYCSZU
    UHUUGYNUVEOZPZBAQZUUIUYDYDUUEYRLZYNYRLZUUEYNYGOZUYGYDUVBYOUXCUYCWSZUYDU
    XKUXHUUDYRLZUYHUYDEUYKWJZUYDUXKUWBUXLUXHUYMUYDUVRUWBUVRUWSUWHUYBUYCXAUW
    CTUYDUWSUXLUVRUWSUWHUYBUYCWCUXMTUXNWOUYDUXQUYLUYBUXCUXQUXEWTAYRUUDEUUOK
    VITYRDEUUBUUDUUOIWNWOZUYDYDUVOUYIUYKUVPYRYNEUUOUURXBUTZUYDUXEYOUYJUYBUX
    CUXQUXEWBUYAYOUXCUYCXCUYDUWOUYHUVBUYIUXEYOPUYJRUYDYDUWOUYKUWPTUYNYDUVBY
    OUXCUYCXDUYOYRYGEUVEUUEYLYNUUOUVQUUPWGWHWIAYRCYGDEUVEUUEYNBUUOUVQUUPIJK
    USVAUYFUUHBAUUHUYEXEXFTXGXLXHXIXJXKXMXNXOXPXGXLXLXKYBXNXOXKVTXPXQXRXSXP
    YCXMXTYAXP $.
  $}

  ${
    $d .\/ r $.  $d .\/ s $.  $d A p $.  $d A q $.  $d A r $.  $d A s $.
    $d K p $.  $d K q $.  $d K r $.  $d K s $.  $d p q $.  $d p r $.
    $d p s $.  $d q r $.  $d q s $.  $d r s $.
    3dim0.h1 $e |- .\/ = ( join ` K ) $.
    3dim0.h2 $e |- .<_ = ( le ` K ) $.
    3dim0.h3 $e |- A = ( Atoms ` K ) $.
    $( There exists a 3-dimensional (height-4) element i.e. a volume.
       (Contributed by NM, 25-Jul-2012.) $)
    3dim0 $p |- ( K e. HL -> E. p e. A E. q e. A E. r e. A E. s e. A ( p =/= q
      /\
  -. r .<_ ( p .\/ q ) /\ -. s .<_ ( ( p .\/ q ) .\/ r ) ) ) $=
    ( wcel cv co wbr wn wrex wa wb syl3anc chlt wne w3a ccvr cfv eqid athgt
    df-3an simpll1 hlatjcl ad2antrr simplr cvr1 anbi2d clat hllatd ad2antlr
    atbase latjcl simpr anbi12d bitrid rexbidva r19.42v anass bitrdi atcvr1
    cbs bitri anbi1d bitrd 3expb 2rexbidva mpbird ) DUALZHMZGMZUBZFMZVPVQCN
    ZEOPZBMZVTVSCNZEOPZUCZBAQZFAQZGAQHAQVPVTDUDUEZOZVTWCWHOZWCWCWBCNWHOZBAQ
    ZRZFAQZRZGAQHAQABWHCDFGHIWHUFZKUGVOWGWOHAAGVOVPALZVQALZWGWOSVOWQWRUCZWG
    VRWNRZWOWSWGVRWMRZFAQWTWSWFXAFAWSVSALZRZWFVRWJRZWKRZBAQZXAXCWEXEBAWEVRW
    ARZWDRXCWBALZRZXEVRWAWDUHXIXGXDWDWKXIWAWJVRXIVOVTDVHUEZLZXBWAWJSVOWQWRX
    BXHUIZWSXKXBXHAXJCDVPVQXJUFZIKUJUKZWSXBXHULAXJWHVSCDEVTXMJIWPKUMTUNXIVO
    WCXJLZXHWDWKSXLXIDUOLXKVSXJLZXOXIDXLUPXNXBXPWSXHAXJVSDXMKURUQXJCDVTVSXM
    IUSTXCXHUTAXJWHWBCDEWCXMJIWPKUMTVAVBVCXFXDWLRXAXDWKBAVDVRWJWLVEVIVFVCVR
    WMFAVDVFWSVRWIWNAWHVPVQCDIWPKVGVJVKVLVMVN $.
  $}

  ${
    3dimlem1.h1 $e |- .\/ = ( join ` K ) $.
    3dimlem1.h2 $e |- .<_ = ( le ` K ) $.
    3dimlem1.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3dim1 .  (Contributed by NM, 25-Jul-2012.) $)
    3dimlem1 $p |- ( ( ( Q =/= R /\ -. S .<_ ( Q .\/ R ) /\ -. T .<_ ( ( Q .\/
      R
  ) .\/ S ) ) /\ P = Q ) -> ( P =/= R /\ -. S .<_ ( P .\/ R ) /\ -. T .<_ ( ( P
  .\/ R ) .\/ S ) ) ) $=
    ( wceq wne co wbr wn w3a breq2d notbid neeq1 oveq1d 3anbi123d biimparc
    oveq1 ) BCMZBDNZEBDGOZIPZQZFUHEGOZIPZQZRCDNZECDGOZIPZQZFUOEGOZIPZQZRUFU
    GUNUJUQUMUTBCDUAUFUIUPUFUHUOEIBCDGUEZSTUFULUSUFUKURFIUFUHUOEGVAUBSTUCUD
    $.
  $}

  ${
    3dimlem2.h1 $e |- .\/ = ( join ` K ) $.
    3dimlem2.h2 $e |- .<_ = ( le ` K ) $.
    3dimlem2.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3dim1 .  (Contributed by NM, 25-Jul-2012.) $)
    3dimlem2 $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ -. S .<_
      (
  Q .\/ R ) /\ -. T .<_ ( ( Q .\/ R ) .\/ S ) ) /\ ( P =/= Q /\ P .<_ ( Q .\/ R
  ) ) ) -> ( P =/= Q /\ -. S .<_ ( P .\/ Q ) /\ -. T .<_ ( ( P .\/ Q ) .\/ S )
  ) ) $=
    ( wcel w3a co wbr wn wceq breq2d mtbird chlt wne simp3l simp22 hlatjcom
    wa 3ad2ant1 simp3r wb simp11 simp12 simp21 simp13 syl131anc mpbid eqtrd
    hlatexchb1 simp23 oveq1d 3jca ) HUAMZBAMZCAMZNZDAMZECDGOZIPZQZFVFEGOZIP
    ZQZNZBCUBZBVFIPZUFZNZVMEBCGOZIPZQFVQEGOZIPZQVDVLVMVNUCZVPVRVGVDVEVHVKVO
    UDVPVQVFEIVPVQCBGOZVFVDVLVQWBRVOAGHBCJLUEUGVPVNWBVFRZVDVLVMVNUHVPVAVBVE
    VCVMVNWCUIVAVBVCVLVOUJVAVBVCVLVOUKVDVEVHVKVOULVAVBVCVLVOUMWAABDCGHIKJLU
    QUNUOUPZSTVPVTVJVDVEVHVKVOURVPVSVIFIVPVQVFEGWDUSSTUT $.
  $}

  ${
    3dimlem3a.h1 $e |- .\/ = ( join ` K ) $.
    3dimlem3a.h2 $e |- .<_ = ( le ` K ) $.
    3dimlem3a.h3 $e |- A = ( Atoms ` K ) $.
$( TODO - check if it is more efficient to eliminate this and
       use ~ 3dimlem3OLDN $)
    $( Lemma for ~ 3dim3 .  (Contributed by NM, 27-Jul-2012.) $)
    3dimlem3a $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A )
  /\ ( -. T .<_ ( ( Q .\/ R ) .\/ S ) /\ -. P .<_ ( Q .\/ R ) /\ P .<_ ( ( Q
  .\/ R ) .\/ S ) ) ) -> -. T .<_ ( ( P .\/ Q ) .\/ R ) ) $=
    ( wcel w3a co wbr wn wceq atbase syl chlt wa simp31 clat cbs cfv simp11
    hllatd simp13 eqid simp2l simp12 latjrot syl13anc simp33 simp2r hlatjcl
    wb syl3anc simp32 hlexchb1 syl131anc mpbid eqtr3d breq2d mtbird ) HUAMZ
    BAMZCAMZNZDAMZEAMZUBZFCDGOZEGOZIPZQZBVNIPQZBVOIPZNZNZFBCGODGOZIPVPVJVMV
    QVRVSUCWAWBVOFIWAVNBGOZWBVOWAHUDMCHUEUFZMZDWDMZBWDMZWCWBRWAHVGVHVIVMVTU
    GZUHWAVIWEVGVHVIVMVTUIZAWDCHWDUJZLSTWAVKWFVJVKVLVTUKZAWDDHWJLSTWAVHWGVG
    VHVIVMVTULZAWDBHWJLSTWDGHCDBWJJUMUNWAVSWCVORZVJVMVQVRVSUOWAVGVHVLVNWDMZ
    VRVSWMURWHWLVJVKVLVTUPWAVGVIVKWNWHWIWKAWDGHCDWJJLUQUSVJVMVQVRVSUTAWDBEG
    HIVNWJKJLVAVBVCVDVEVF $.
  $}

  ${
    3dimlem3.h1 $e |- .\/ = ( join ` K ) $.
    3dimlem3.h2 $e |- .<_ = ( le ` K ) $.
    3dimlem3.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3dim1 .  (Contributed by NM, 25-Jul-2012.) $)
    3dimlem3 $p |- ( ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A
      )
  /\ ( Q =/= R /\ -. T .<_ ( ( Q .\/ R ) .\/ S ) ) ) /\ ( P =/= Q /\ -. P .<_ (
  Q .\/ R ) /\ P .<_ ( ( Q .\/ R ) .\/ S ) ) ) -> ( P =/= Q /\ -. R .<_ ( P .\/
  Q ) /\ -. T .<_ ( ( P .\/ Q ) .\/ R ) ) ) $=
    ( chlt wcel w3a wa wne co wbr wn simpr1 simpl11 simpl2l simpl12 simpl13
    simpr2 simpl3l necomd hlatexch2 syl131anc wceq hlatjcom syl3anc sylibrd
    wi breq2d mtod simpl1 simpl2 simpl3r simpr3 3dimlem3a syl113anc 3jca )
    HMNZBANZCANZOZDANZEANZPZCDQZFCDGRZEGRZISTZPZOZBCQZBVMISZTZBVNISZOZPZVRD
    BCGRZISZTFWDDGRISTZVQVRVTWAUAWCWEVSVQVRVTWAUFZWCWEBDCGRZISZVSWCVEVIVFVG
    DCQWEWIUOVEVFVGVKVPWBUBZVIVJVHVPWBUCZVEVFVGVKVPWBUDVEVFVGVKVPWBUEZWCCDV
    LVOVHVKWBUGUHADBCGHIKJLUIUJWCVMWHBIWCVEVGVIVMWHUKWJWLWKAGHCDJLULUMUPUNU
    QWCVHVKVOVTWAWFVHVKVPWBURVHVKVPWBUSVLVOVHVKWBUTWGVQVRVTWAVAABCDEFGHIJKL
    VBVCVD $.
  $}

  ${
    3dimlem3OLDN.h1 $e |- .\/ = ( join ` K ) $.
    3dimlem3OLDN.h2 $e |- .<_ = ( le ` K ) $.
    3dimlem3OLDN.h3 $e |- A = ( Atoms ` K ) $.
$( See TODO above $)
    $( Lemma for ~ 3dim1 .  (Contributed by NM, 25-Jul-2012.)
       (Proof modification is discouraged.)  (New usage is discouraged.) $)
    3dimlem3OLDN $p |- ( ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S
      e.
  A ) /\ ( Q =/= R /\ -. T .<_ ( ( Q .\/ R ) .\/ S ) ) ) /\ ( P =/= Q /\ -. P
  .<_ ( Q .\/ R ) /\ P .<_ ( ( Q .\/ R ) .\/ S ) ) ) -> ( P =/= Q /\ -. R .<_ (
  P .\/ Q ) /\ -. T .<_ ( ( P .\/ Q ) .\/ R ) ) ) $=
    ( wcel w3a wa wne co wbr wn syl chlt wi simpl11 simpl2l simpl12 simpl13
    simpr1 simpr2 simpl3l hlatexch2 syl131anc wceq hlatjcom syl3anc sylibrd
    necomd breq2d mtod simpl3r cbs cfv hllat atbase latjrot syl13anc simpr3
    clat eqid wb simpl2r hlatjcl hlexchb1 mpbid eqtr3d mtbird 3jca ) HUAMZB
    AMZCAMZNZDAMZEAMZOZCDPZFCDGQZEGQZIRZSZOZNZBCPZBWEIRZSZBWFIRZNZOZWKDBCGQ
    ZIRZSFWQDGQZIRZSWJWKWMWNUGWPWRWLWJWKWMWNUHZWPWRBDCGQZIRZWLWPVQWAVRVSDCP
    WRXCUBVQVRVSWCWIWOUCZWAWBVTWIWOUDZVQVRVSWCWIWOUEZVQVRVSWCWIWOUFZWPCDWDW
    HVTWCWOUIUPADBCGHIKJLUJUKWPWEXBBIWPVQVSWAWEXBULXDXGXEAGHCDJLUMUNUQUOURW
    PWTWGWDWHVTWCWOUSWPWSWFFIWPWEBGQZWSWFWPHVGMZCHUTVAZMZDXJMZBXJMZXHWSULWP
    VQXIXDHVBTWPVSXKXGAXJCHXJVHZLVCTWPWAXLXEAXJDHXNLVCTWPVRXMXFAXJBHXNLVCTX
    JGHCDBXNJVDVEWPWNXHWFULZWJWKWMWNVFWPVQVRWBWEXJMZWMWNXOVIXDXFWAWBVTWIWOV
    JWPVQVSWAXPXDXGXEAXJGHCDXNJLVKUNXAAXJBEGHIWEXNKJLVLUKVMVNUQVOVP $.
  $}

  ${
    3dimlem4a.h1 $e |- .\/ = ( join ` K ) $.
    3dimlem4a.h2 $e |- .<_ = ( le ` K ) $.
    3dimlem4a.h3 $e |- A = ( Atoms ` K ) $.
$( TODO - check if it is more efficient to eliminate this and
       use ~ 3dimlem4OLDN $)
    $( Lemma for ~ 3dim3 .  (Contributed by NM, 27-Jul-2012.) $)
    3dimlem4a $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A )
  /\ ( -. S .<_ ( Q .\/ R ) /\ -. P .<_ ( Q .\/ R ) /\ -. P .<_ ( ( Q .\/ R )
  .\/ S ) ) ) -> -. S .<_ ( ( P .\/ Q ) .\/ R ) ) $=
    ( chlt wcel w3a wa co wbr wn atbase syl simp33 clat cbs cfv wceq simp11
    hllatd simp13 eqid simp2l simp12 latjrot syl13anc breq2d simp2r syl3anc
    wi latjcl simp31 hlexch1 syl131anc sylbird mtod ) GLMZBAMZCAMZNZDAMZEAM
    ZOZECDFPZHQRZBVKHQRZBVKEFPHQZRZNZNZEBCFPDFPZHQZVNVGVJVLVMVOUAVQVSEVKBFP
    ZHQZVNVQVTVREHVQGUBMZCGUCUDZMZDWCMZBWCMZVTVRUEVQGVDVEVFVJVPUFZUGZVQVFWD
    VDVEVFVJVPUHAWCCGWCUIZKSTZVQVHWEVGVHVIVPUJAWCDGWIKSTZVQVEWFVDVEVFVJVPUK
    ZAWCBGWIKSTWCFGCDBWIIULUMUNVQVDVIVEVKWCMZVLWAVNUQWGVGVHVIVPUOWLVQWBWDWE
    WMWHWJWKWCFGCDWIIURUPVGVJVLVMVOUSAWCEBFGHVKWIJIKUTVAVBVC $.
  $}

  ${
    3dimlem4.h1 $e |- .\/ = ( join ` K ) $.
    3dimlem4.h2 $e |- .<_ = ( le ` K ) $.
    3dimlem4.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3dim1 .  (Contributed by NM, 25-Jul-2012.) $)
    3dimlem4 $p |- ( ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A
      )
  /\ ( Q =/= R /\ -. S .<_ ( Q .\/ R ) ) ) /\ ( P =/= Q /\ -. P .<_ ( Q .\/ R )
  ) /\ -. P .<_ ( ( Q .\/ R ) .\/ S ) ) -> ( P =/= Q /\ -. R .<_ ( P .\/ Q ) /\
  -. S .<_ ( ( P .\/ Q ) .\/ R ) ) ) $=
    ( wcel w3a wa wne co wbr wn simp2l wi simp2r simp11 hlatexch2 syl131anc
    chlt simp12 simp13 simp3l necomd wceq hlatjcom syl3anc sylibrd 3ad2ant1
    breq2d mtod simp13r simp3 3dimlem4a syl113anc 3jca ) GUELZBALZCALZMZDAL
    ZEALZNZCDOZECDFPZHQRZNZMZBCOZBVJHQZRZNZBVJEFPHQRZMZVNDBCFPZHQZREVTDFPHQ
    RZVMVNVPVRSVSWAVOVMVNVPVRUAZVMVQWAVOTVRVMWABDCFPZHQZVOVMVBVFVCVDDCOWAWE
    TVBVCVDVHVLUBZVEVFVGVLSZVBVCVDVHVLUFVBVCVDVHVLUGZVMCDVEVHVIVKUHUIADBCFG
    HJIKUCUDVMVJWDBHVMVBVDVFVJWDUJWFWHWGAFGCDIKUKULUOUMUNUPVSVEVHVKVPVRWBVE
    VHVLVQVRUBVEVHVLVQVRUFVIVKVEVHVQVRUQWCVMVQVRURABCDEFGHIJKUSUTVA $.
  $}

  ${
    3dimlem4OLDN.h1 $e |- .\/ = ( join ` K ) $.
    3dimlem4OLDN.h2 $e |- .<_ = ( le ` K ) $.
    3dimlem4OLDN.h3 $e |- A = ( Atoms ` K ) $.
$( See TODO above $)
    $( Lemma for ~ 3dim1 .  (Contributed by NM, 25-Jul-2012.)
       (Proof modification is discouraged.)  (New usage is discouraged.) $)
    3dimlem4OLDN $p |- ( ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S
      e.
  A ) /\ ( Q =/= R /\ -. S .<_ ( Q .\/ R ) ) ) /\ ( P =/= Q /\ -. P .<_ ( Q .\/
  R ) ) /\ -. P .<_ ( ( Q .\/ R ) .\/ S ) ) -> ( P =/= Q /\ -. R .<_ ( P .\/ Q
  ) /\ -. S .<_ ( ( P .\/ Q ) .\/ R ) ) ) $=
    ( wcel w3a wa wne co wbr wn wi syl chlt simp2l hlatexch2 syl131anc wceq
    simp2r simp11 simp12 simp13 simp3l necomd hlatjcom syl3anc sylibrd mtod
    breq2d 3ad2ant1 simp3 clat cbs cfv eqid atbase latjrot syl13anc hlatjcl
    hllat simp3r hlexch1 sylbird 3jca ) GUALZBALZCALZMZDALZEALZNZCDOZECDFPZ
    HQRZNZMZBCOZBVTHQZRZNZBVTEFPHQZRZMZWDDBCFPZHQZREWKDFPZHQZRWCWDWFWIUBWJW
    LWEWCWDWFWIUFWCWGWLWESWIWCWLBDCFPZHQZWEWCVLVPVMVNDCOWLWPSVLVMVNVRWBUGZV
    OVPVQWBUBZVLVMVNVRWBUHZVLVMVNVRWBUIZWCCDVOVRVSWAUJUKADBCFGHJIKUCUDWCVTW
    OBHWCVLVNVPVTWOUEWQWTWRAFGCDIKULUMUPUNUQUOWJWNWHWCWGWIURWCWGWNWHSWIWCWN
    EVTBFPZHQZWHWCXAWMEHWCGUSLZCGUTVAZLZDXDLZBXDLZXAWMUEWCVLXCWQGVGTWCVNXEW
    TAXDCGXDVBZKVCTWCVPXFWRAXDDGXHKVCTWCVMXGWSAXDBGXHKVCTXDFGCDBXHIVDVEUPWC
    VLVQVMVTXDLZWAXBWHSWQVOVPVQWBUFWSWCVLVNVPXIWQWTWRAXDFGCDXHIKVFUMVOVRVSW
    AVHAXDEBFGHVTXHJIKVIUDVJUQUOVK $.
  $}

  ${
    $d .<_ q $.  $d .<_ r $.  $d .<_ s $.  $d .<_ u $.  $d .<_ v $.
    $d .<_ w $.  $d .\/ q $.  $d .\/ r $.  $d .\/ s $.  $d .\/ u $.
    $d .\/ v $.  $d .\/ w $.  $d A q $.  $d A r $.  $d A s $.  $d A u $.
    $d A v $.  $d A w $.  $d K u $.  $d K v $.  $d K w $.  $d P q $.
    $d P r $.  $d P s $.  $d P u $.  $d P v $.  $d P w $.  $d q r $.
    $d q s $.  $d q u $.  $d q v $.  $d q w $.  $d r s $.  $d r u $.
    $d r v $.  $d r w $.  $d s u $.  $d s v $.  $d s w $.  $d u v $.
    $d u w $.  $d v w $.
    3dim1lem5.h1 $e |- .\/ = ( join ` K ) $.
    3dim1lem5.h2 $e |- .<_ = ( le ` K ) $.
    3dim1lem5.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3dim1 .  (Contributed by NM, 26-Jul-2012.) $)
    3dim1lem5 $p |- ( ( ( u e. A /\ v e. A /\ w e. A ) /\ ( P =/= u /\ -. v .<_
      (
  P .\/ u ) /\ -. w .<_ ( ( P .\/ u ) .\/ v ) ) ) -> E. q e. A E. r e. A E. s
  e. A ( P =/= q /\ -. r .<_ ( P .\/ q ) /\ -. s .<_ ( ( P .\/ q ) .\/ r ) ) )
  $=
    ( cv co wbr wn w3a notbid wne neeq2 oveq2 breq2d oveq1d 3anbi123d breq1
    weq 3anbi23d 3anbi3d rspc3ev ) FKOZUAZJOZFULGPZIQZRZEOZUOUNGPZIQZRZSFDO
    ZUAZCOZFVBGPZIQZRZBOZVEVDGPZIQZRZSVCUNVEIQZRZURVEUNGPZIQZRZSVCVGURVIIQZ
    RZSKVBVDJEVHAAAKDUHZUMVCUQVMVAVPULVBFUBVSUPVLVSUOVEUNIULVBFGUCZUDTVSUTV
    OVSUSVNURIVSUOVEUNGVTUEUDTUFJCUHZVMVGVPVRVCWAVLVFUNVDVEIUGTWAVOVQWAVNVI
    URIUNVDVEGUCUDTUIEBUHZVRVKVCVGWBVQVJURVHVIIUGTUJUK $.
  $}

  ${
    $d .<_ q $.  $d .<_ r $.  $d .<_ s $.  $d .<_ t $.  $d .<_ u $.
    $d .<_ v $.  $d .<_ w $.  $d .\/ q $.  $d .\/ r $.  $d .\/ s $.
    $d .\/ t $.  $d .\/ u $.  $d .\/ v $.  $d .\/ w $.  $d A q $.
    $d A r $.  $d A s $.  $d A t $.  $d A u $.  $d A v $.  $d A w $.
    $d K t $.  $d K u $.  $d K v $.  $d K w $.  $d P q $.  $d P r $.
    $d P s $.  $d P t $.  $d P u $.  $d P v $.  $d P w $.  $d q r $.
    $d q s $.  $d q t $.  $d q u $.  $d q v $.  $d q w $.  $d r s $.
    $d r t $.  $d r u $.  $d r v $.  $d r w $.  $d s t $.  $d s u $.
    $d s v $.  $d s w $.  $d t u $.  $d t v $.  $d t w $.  $d u v $.
    $d u w $.  $d v w $.
    3dim1.h1 $e |- .\/ = ( join ` K ) $.
    3dim1.h2 $e |- .<_ = ( le ` K ) $.
    3dim1.h3 $e |- A = ( Atoms ` K ) $.
    $( Construct a 3-dimensional volume (height-4 element) on top of a
       given atom ` P ` .  (Contributed by NM, 25-Jul-2012.) $)
    3dim1 $p |- ( ( K e. HL /\ P e. A ) -> E. q e. A E. r e. A E. s e. A ( P
      =/=
  q /\ -. r .<_ ( P .\/ q ) /\ -. s .<_ ( ( P .\/ q ) .\/ r ) ) ) $=
    ( vt vu vv vw wa co wbr wn w3a chlt wcel cv wrex 3dim0 adantr wi simpl2
    wne wceq 3dimlem1 3ad2antl3 3dim1lem5 syl2anc simp13 simp22 simp23 3jca
    ad2antrr simp21 simp32 simp33 simplr simpr 3dimlem2 syl112anc simp1 jca
    simpll1 simp31 simplrl simplrr 3dimlem3 syl13anc simpl1 simpl21 simpl22
    simpl31 simpl32 3dimlem4 syl3anc pm2.61dan anassrs pm2.61dane 3exp impd
    3expd imp43 rexlimdvv rexlimdvva mpd ) EUAUBZCAUBZPZLUCZMUCZUIZNUCZWOWP
    DQZFRSZOUCZWSWRDQZFRSZTZOAUDNAUDZMAUDLAUDZCHUCZUIGUCZCXGDQZFRSBUCXIXHDQ
    FRSTBAUDGAUDHAUDZWLXFWMAODEFNMLIJKUEUFWNXEXJLAAMWNWOAUBZWPAUBZPPZXDXJNA
    AOXMWRAUBZXAAUBZXDXJUGZWLWMXKXLXNXOXPUGUGZWLWMXKXLXQUGWLWMXKTZXLXNXOXPX
    RXLXNXOTZXDXJXRXSXDTZXJCWOXTCWOUJZPXSCWPUIWRCWPDQZFRSXAYBWRDQFRSTZXJXRX
    SXDYAUHXDXRYAYCXSACWOWPWRXADEFIJKUKULAONMBCDEFGHIJKUMUNXTCWOUIZPZCWSFRZ
    XJYEYFPZXKXNXOTZYDWRCWODQZFRSXAYIWRDQFRSTZXJXTYHYDYFXTXKXNXOWLWMXKXSXDU
    OZXRXLXNXOXDUPZXRXLXNXOXDUQZURUSYGXRXLWTXCTZYDYFYJXRXSXDYDYFVIXTYNYDYFX
    TXLWTXCXRXLXNXOXDUTZXRXSWQWTXCVAXRXSWQWTXCVBZURUSXTYDYFVCYEYFVDACWOWPWR
    XADEFIJKVEVFAONLBCDEFGHIJKUMUNXTYDYFSZXJXTYDYQPZPZCXBFRZXJYSYTPZXKXLXOT
    ZYDWPYIFRSZXAYIWPDQZFRSTZXJXTUUBYRYTXTXKXLXOYKYOYMURUSUUAXRXLXNPZWQXCPZ
    TZYDYQYTUUEXTUUHYRYTXTXRUUFUUGXRXSXDVGXTXLXNYOYLVHXTWQXCXRXSWQWTXCVJYPV
    HURUSXTYDYQYTVKXTYDYQYTVLYSYTVDACWOWPWRXADEFIJKVMVNAOMLBCDEFGHIJKUMUNYS
    YTSZPZXKXLXNTZYDUUCWRUUDFRSTZXJXTUUKYRUUIXTXKXLXNYKYOYLURUSUUJXRUUFWQWT
    PZTZYRUUIUULYSUUNUUIYSXRUUFUUMXRXSXDYRVOYSXLXNXLXNXOXRXDYRVPXLXNXOXRXDY
    RVQVHYSWQWTWQWTXCXRXSYRVRWQWTXCXRXSYRVSVHURUFXTYRUUIVCYSUUIVDACWOWPWRDE
    FIJKVTWAANMLBCDEFGHIJKUMUNWBWCWBWDWEWGWEWHWFWIWJWK $.
  $}

  ${
    $d .<_ r $.  $d .<_ s $.  $d .<_ u $.  $d .<_ v $.  $d .<_ w $.
    $d .\/ r $.  $d .\/ s $.  $d .\/ u $.  $d .\/ v $.  $d .\/ w $.
    $d A r $.  $d A s $.  $d A u $.  $d A v $.  $d A w $.  $d K u $.
    $d K v $.  $d K w $.  $d P r $.  $d P s $.  $d P u $.  $d P v $.
    $d P w $.  $d Q r $.  $d Q s $.  $d Q u $.  $d Q v $.  $d Q w $.
    $d r s $.  $d r u $.  $d r v $.  $d r w $.  $d s u $.  $d s v $.
    $d s w $.  $d u v $.  $d u w $.  $d v w $.
    3dim2.h1 $e |- .\/ = ( join ` K ) $.
    3dim2.h2 $e |- .<_ = ( le ` K ) $.
    3dim2.h3 $e |- A = ( Atoms ` K ) $.
    $( Construct 2 new layers on top of 2 given atoms.  (Contributed by NM,
       27-Jul-2012.) $)
    3dim2 $p |- ( ( K e. HL /\ P e. A /\ Q e. A ) -> E. r e. A E. s e. A ( -. r
  .<_ ( P .\/ Q ) /\ -. s .<_ ( ( P .\/ Q ) .\/ r ) ) ) $=
    ( wcel w3a cv co wbr wn wa wceq notbid vu vv vw chlt wrex 3dim1 3adant2
    wne wi simpl21 simpl22 simp31 necomd adantr oveq1 simp11 simp13 syl2anc
    hlatjidm sylan9eqr breq2d wb cal hlatl syl simp21 atncmp syl3anc mpbird
    bitrd simpl32 oveq1d mtbird breq1 oveq2 anbi12d anbi2d syl112anc simp22
    rspc2ev simp23 jca ad2antrr simpll1 simp32 simp33 simplr simpr 3dimlem2
    3jca 3expa ad3antrrr simp1 simpllr 3dimlem3 syl13anc 3dimlem4 syl121anc
    3simpc pm2.61dan pm2.61dane 3exp 3expd imp32 rexlimdv rexlimdvva mpd )
    FUDLZCALZDALZMZDUANZUHZUBNZDXLEOZGPZQZUCNZXOXNEOZGPQZMZUCAUEZUBAUEUAAUE
    ZHNZCDEOZGPZQZBNZYEYDEOZGPZQZRZBAUEHAUEZXHXJYCXIAUCDEFGUBUAIJKUFUGXKYBY
    MUAAAUBXKXLALZXNALZRZRYAYMUCAXKYNYOXRALZYAYMUIZUIXKYNYOYQYRXKYNYOYQMZYA
    YMXKYSYAMZYMCDYTCDSZRZYNYOXLYEGPZQZXNYEXLEOZGPZQZYMYNYOYQXKYAUUAUJYNYOY
    QXKYAUUAUKUUBUUDXLDUHZYTUUHUUAYTDXLXKYSXMXQXTULZUMUNUUBUUDXLDGPZQZUUHUU
    BUUCUUJUUBYEDXLGUUAYTYEDDEOZDCDDEUOYTXHXJUULDSXHXIXJYSYAUPZXHXIXJYSYAUQ
    ZAEFDIKUSURUTZVATYTUUKUUHVBZUUAYTFVCLZYNXJUUPYTXHUUQUUMFVDVEXKYNYOYQYAV
    FZUUNAXLDFGJKVGVHUNVJVIUUBUUFXPXMXQXTXKYSUUAVKUUBUUEXOXNGUUBYEDXLEUUOVL
    VAVMYLUUDUUGRZUUDYHUUEGPZQZRZHXLXNBAAYDXLSZYGUUDYKUVAUVCYFUUCYDXLYEGVNT
    UVCYJUUTUVCYIUUEYHGYDXLYEEVOVATVPZYHXNSZUVAUUGUUDUVEUUTUUFYHXNUUEGVNTVQ
    VTZVRYTCDUHZRZCXOGPZYMUVHUVIRZYOYQRZXNYEGPZQZXRYEXNEOZGPZQZRZYMYTUVKUVG
    UVIYTYOYQXKYNYOYQYAVSZXKYNYOYQYAWAZWBWCUVJUVGUVMUVPMZUVQUVJXKYNXQXTMZUV
    GUVIUVTXKYSYAUVGUVIWDYTUWAUVGUVIYTYNXQXTUURXKYSXMXQXTWEZXKYSXMXQXTWFZWJ
    WCYTUVGUVIWGUVHUVIWHACDXLXNXREFGIJKWIVRUVGUVMUVPWSVEYOYQUVQYMYLUVQUVMYH
    UVNGPZQZRHXNXRBAAYDXNSZYGUVMYKUWEUWFYFUVLYDXNYEGVNTUWFYJUWDUWFYIUVNYHGY
    DXNYEEVOVATVPYHXRSZUWEUVPUVMUWGUWDUVOYHXRUVNGVNTVQVTWKURUVHUVIQZRZCXSGP
    ZYMUWIUWJRZYNYQRZUUDXRUUEGPZQZRZYMYTUWLUVGUWHUWJYTYNYQUURUVSWBWLUWKUVGU
    UDUWNMZUWOUWKXKYPXMXTRZMZUVGUWHUWJUWPYTUWRUVGUWHUWJYTXKYPUWQXKYSYAWMZYT
    YNYOUURUVRWBZYTXMXTUUIUWCWBWJWLYTUVGUWHUWJWNUVHUWHUWJWGUWIUWJWHACDXLXNX
    REFGIJKWOWPUVGUUDUWNWSVEYNYQUWOYMYLUWOUVBHXLXRBAAUVDUWGUVAUWNUUDUWGUUTU
    WMYHXRUUEGVNTVQVTWKURUWIUWJQZRZYPUUSYMYTYPUVGUWHUXAUWTWLUXBUVGUUDUUGMZU
    USUXBXKYPXMXQRZMZUVGUWHUXAUXCYTUXEUVGUWHUXAYTXKYPUXDUWSUWTYTXMXQUUIUWBW
    BWJWLYTUVGUWHUXAWNUVHUWHUXAWGUWIUXAWHACDXLXNEFGIJKWQWRUVGUUDUUGWSVEYNYO
    UUSYMUVFWKURWTWTXAXBXCXDXEXFXG $.
  $}

  ${
    $d .<_ s $.  $d .<_ v $.  $d .<_ w $.  $d .\/ s $.  $d .\/ v $.
    $d .\/ w $.  $d A s $.  $d A v $.  $d A w $.  $d K v $.  $d K w $.
    $d P s $.  $d P v $.  $d P w $.  $d Q s $.  $d Q v $.  $d Q w $.
    $d R s $.  $d R v $.  $d R w $.  $d s v $.  $d s w $.  $d v w $.
    3dim3.h1 $e |- .\/ = ( join ` K ) $.
    3dim3.h2 $e |- .<_ = ( le ` K ) $.
    3dim3.h3 $e |- A = ( Atoms ` K ) $.
    $( Construct a new layer on top of 3 given atoms.  (Contributed by NM,
       27-Jul-2012.) $)
    3dim3 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) ) -> E. s e. A -.
      s
  .<_ ( ( P .\/ Q ) .\/ R ) ) $=
    ( vv wcel wa co wbr wn wceq syl2anc ad2antrr vw chlt w3a wrex 3adant3r1
    3dim2 simpl2l simp3l simp1l simp1r2 hlatjidm oveq1d breq2d mtbird oveq1
    cv notbid biimparc sylan breq1 rspcev wne simp2l hlatjass 3ad2ant1 clat
    cbs cfv wb hllatd simp1r1 eqid atbase simp1r3 hlatjcl syl3anc latleeqj1
    syl 3jca adantr biimpa eqtrd simpl2r ad3antrrr jca simpl3r simplr simpr
    3dimlem3a syl113anc 3dimlem4a pm2.61dan pm2.61dane 3exp rexlimdvv mpd
    simpl3l ) GUBMZCAMZDAMZEAMZUCZNZLUPZDEFOZHPZQZUAUPZXEXDFOZHPQZNZUAAUDLA
    UDZBUPZCDFOZEFOZHPZQZBAUDZWRWTXAXLWSAUADEFGHLIJKUFUEXCXKXRLAAUAXCXDAMZX
    HAMZNZXKXRXCYAXKUCZXRCDYBCDRZNXSXDXOHPZQZXRXSXTXCXKYCUGYBXDDDFOZEFOZHPZ
    QZYCYEYBYHXFXCYAXGXJUHZYBYGXEXDHYBYFDEFYBWRWTYFDRWRXBYAXKUIZWSWTXAWRYAX
    KUJZAFGDIKUKSULUMUNYCYEYIYCYDYHYCXOYGXDHYCXNYFEFCDDFUOULUMUQURUSXQYEBXD
    AXMXDRXPYDXMXDXOHUTUQVAZSYBCDVBZNZCXEHPZXRYOYPNZXSYEXRYBXSYNYPXCXSXTXKV
    CZTYQYDXFYBXGYNYPYJTYQXOXEXDHYQXOCXEFOZXEYBXOYSRZYNYPXCYAYTXKACDEFGIKVD
    VETYOYPYSXERZYOGVFMZCGVGVHZMZXEUUCMZUCZYPUUAVIYBUUFYNYBUUBUUDUUEYBGYKVJ
    YBWSUUDWSWTXAWRYAXKVKZAUUCCGUUCVLZKVMVRYBWRWTXAUUEYKYLWSWTXAWRYAXKVNZAU
    UCFGDEUUHIKVOVPVSVTUUCFGHCXEUUHJIVQVRWAWBUMUNYMSYOYPQZNZCXIHPZXRUUKUULN
    ZXTXHXOHPZQZXRYOXTUUJUULXSXTXCXKYNWCTUUMWRWSWTUCZXAXSNZXJUUJUULUUOYBUUP
    YNUUJUULYBWRWSWTYKUUGYLVSZWDYBUUQYNUUJUULYBXAXSUUIYRWEZWDYOXJUUJUULXGXJ
    XCYAYNWFTYOUUJUULWGUUKUULWHACDEXDXHFGHIJKWIWJXQUUOBXHAXMXHRXPUUNXMXHXOH
    UTUQVASUUKUULQZNZXSYEXRYOXSUUJUUTXSXTXCXKYNUGTUVAUUPUUQXGUUJUUTYEYBUUPY
    NUUJUUTUURWDYBUUQYNUUJUUTUUSWDYOXGUUJUUTXGXJXCYAYNWQTYOUUJUUTWGUUKUUTWH
    ACDEXDFGHIJKWKWJYMSWLWLWMWNWOWP $.
  $}

  ${
    $d .\/ q $.  $d .\/ r $.  $d .\/ s $.  $d A q $.  $d A r $.  $d A s $.
    $d K q $.  $d K r $.  $d K s $.  $d P q $.  $d P r $.  $d P s $.
    $d q r $.  $d q s $.  $d r s $.
    2dim.h1 $e |- .\/ = ( join ` K ) $.
    2dim.h2 $e |- C = ( <o ` K ) $.
    2dim.h3 $e |- A = ( Atoms ` K ) $.
    $( Generate a height-3 element (2-dimensional plane) from an atom.
       (Contributed by NM, 3-May-2012.) $)
    2dim $p |- ( ( K e. HL /\ P e. A ) -> E. q e. A E. r e. A ( P C ( P .\/ q )
  /\ ( P .\/ q ) C ( ( P .\/ q ) .\/ r ) ) ) $=
    ( v.vs wcel wa cv wne wbr wn wrex wb syl3anc chlt co cple cfv w3a 3dim1
    eqid df-3an rexbii r19.42v bitri simplbi cal simplll syl simplr simpllr
    hlatl atncmp necom bitr2di cbs atbase cvr1 bitrd hlatjcl simpr imbitrid
    anbi12d reximdva mpd ) EUALZCALZMZCGNZOZFNZCVODUBZEUCUDZPQZKNVRVQDUBZVS
    PQZUEZKARZFARZGARCVRBPZVRWABPZMZFARZGARAKCDEVSFGHVSUGZJUFVNWEWIGAVNVOAL
    ZMZWDWHFAWDVPVTMZWLVQALZMZWHWDWMWBKARZWDWMWBMZKARWMWPMWCWQKAVPVTWBUHUIW
    MWBKAUJUKULWOVPWFVTWGWOVPVOCVSPQZWFWOWRVOCOZVPWOEUMLZWKVMWRWSSWOVLWTVLV
    MWKWNUNZEURUOVNWKWNUPZVLVMWKWNUQZAVOCEVSWJJUSTVOCUTVAWOVLCEVBUDZLZWKWRW
    FSXAWOVMXEXCAXDCEXDUGZJVCUOXBAXDBVODEVSCXFWJHIJVDTVEWOVLVRXDLZWNVTWGSXA
    WOVLVMWKXGXAXCXBAXDDECVOXFHJVFTWLWNVGAXDBVQDEVSVRXFWJHIJVDTVIVHVJVJVK
    $.
  $}

  ${
    $d .\/ q $.  $d .\/ r $.  $d A q $.  $d A r $.  $d C r $.  $d K q $.
    $d K r $.  $d P q $.  $d P r $.  $d q r $.
    1dimN.h1 $e |- .\/ = ( join ` K ) $.
    1dimN.h2 $e |- C = ( <o ` K ) $.
    1dimN.h3 $e |- A = ( Atoms ` K ) $.
    $( An atom is covered by a height-2 element (1-dimensional line).
       (Contributed by NM, 3-May-2012.)  (New usage is discouraged.) $)
    1dimN $p |- ( ( K e. HL /\ P e. A ) -> E. q e. A P C ( P .\/ q ) ) $=
    ( vr chlt wcel wa cv co wbr wrex 2dim r19.42v simplbi reximi syl ) EKLC
    ALMCCFNDOZBPZUCUCJNDOBPZMJAQZFAQUDFAQABCDEJFGHIRUFUDFAUFUDUEJAQUDUEJAST
    UAUB $.
  $}

  ${
    1cvrco.h1 $e |- B = ( Base ` K ) $.
    1cvrco.h2 $e |- .1. = ( 1. ` K ) $.
    1cvrco.h3 $e |- ._|_ = ( oc ` K ) $.
    1cvrco.h4 $e |- C = ( <o ` K ) $.
    1cvrco.h5 $e |- A = ( Atoms ` K ) $.
    $( The orthocomplement of an element covered by 1 is an atom.
       (Contributed by NM, 7-May-2012.) $)
    1cvrco $p |- ( ( K e. HL /\ X e. B ) -> ( X C .1. <-> ( ._|_ ` X ) e. A ) )
  $=
    ( chlt wcel wa wbr cfv wb adantr syl cp0 cops hlop simpr op1cl cvrcon3b
    syl3anc wceq eqid opoc1 breq1d opoccl sylan biantrurd 3bitrd bitr4d
    isat ) EMNZGBNZOZGDCPZGFQZBNZEUAQZVBCPZOZVBANZUTVADFQZVBCPZVEVFUTEUBNZU
    SDBNZVAVIRURVJUSEUCZSZURUSUDUTVJVKVMBDEHIUETBCEFGDHJKUFUGUTVHVDVBCUTVJV
    HVDUHVMDEFVDVDUIZIJUJTUKUTVCVEURVJUSVCVLBEFGHJULUMUNUOURVGVFRUSABCMVBEV
    DHVNKLUQSUP $.
  $}

  ${
    $d .1. p $.  $d .1. q $.  $d .1. r $.  $d .< p $.  $d .< q $.
    $d .< r $.  $d A p $.  $d A q $.  $d A r $.  $d B p $.  $d B q $.
    $d B r $.  $d C p $.  $d C q $.  $d C r $.  $d K p $.  $d K q $.
    $d K r $.  $d X p $.  $d X q $.  $d X r $.  $d p q $.  $d p r $.
    $d q r $.
    1cvratex.h1 $e |- B = ( Base ` K ) $.
    1cvratex.h2 $e |- .< = ( lt ` K ) $.
    1cvratex.h3 $e |- .1. = ( 1. ` K ) $.
    1cvratex.h4 $e |- C = ( <o ` K ) $.
    1cvratex.h5 $e |- A = ( Atoms ` K ) $.
    $( There exists an atom less than an element covered by 1.
       (Contributed by NM, 7-May-2012.)  (Revised by Mario Carneiro,
       13-Jun-2014.) $)
    1cvratex $p |- ( ( K e. HL /\ X e. B /\ X C .1. ) -> E. p e. A p .< X ) $=
    ( wcel wbr cfv wa syl2anc syl syl3anc vq vr chlt w3a coc cv cjn co wrex
    simp1 eqid 1cvrco biimp3a 2dim cple simp11 cops hlop clat hllatd simp12
    cp0 wne opoccl simp2l atbase latjcl simp2r op0le simp3r cvrlt opltcon3b
    syl31anc wb mpbid cpo wi hlpos op0cl plelttr syl13anc mp2and mpd necomd
    pltne atle simp3l opococ breqtrd adantr simpl11 adantl simpl12 reximdva
    wceq mpan2d 3exp rexlimdvv ) FUCNZGBNZGECOZUDZGFUEPZPZXDUAUFZFUGPZUHZCO
    ZXGXGUBUFZXFUHZCOZQZUBAUIUAAUIZHUFZGDOZHAUIZXBWSXDANZXMWSWTXAUJWSWTXAXQ
    ABCEFXCGIKXCUKZLMULUMACXDXFFUBUAXFUKZLMUNRXBXLXPUAAAUBXBXEANZXIANZQZXLX
    PXBYBXLUDZXNXGXCPZFUOPZOZHAUIZXPYCWSYDBNZYDFVBPZVCYGWSWTXAYBXLUPZYCFUQN
    ZXGBNZYHYCWSYKYJFURSZYCFUSNZXDBNZXEBNZYLYCFYJUTZYCYKWTYOYMWSWTXAYBXLVAZ
    BFXCGIXRVDRZYCXTYPXBXTYAXLVEABXEFIMVFSBXFFXDXEIXSVGTZBFXCXGIXRVDRZYCYIY
    DYCYIYDDOZYIYDVCZYCYIXJXCPZYEOZUUDYDDOZUUBYCYKUUDBNZUUEYMYCYKXJBNZUUGYM
    YCYNYLXIBNZUUHYQYTYCYAUUIXBXTYAXLVHABXIFIMVFSBXFFXGXIIXSVGTZBFXCXJIXRVD
    RZBFYEUUDYIIYEUKZYIUKZVIRYCXGXJDOZUUFYCWSYLUUHXKUUNYJYTUUJXBYBXHXKVJUCB
    CDFXGXJIJLVKVMYCYKYLUUHUUNUUFVNYMYTUUJBDFXCXGXJIJXRVLTVOYCFVPNZYIBNZUUG
    YHUUEUUFQUUBVQYCWSUUOYJFVRZSYCYKUUPYMBFYIIUUMVSSZUUKUUABDFYEYIUUDYDIUUL
    JVTWAWBYCWSUUPYHUUBUUCVQYJUURUUAUCBBDFYIYDJWETWCWDABFYEYDYIHIUULUUMMWFT
    YCYFXOHAYCXNANZQZYFYDGDOZXOYCUVAUUSYCYDXDXCPZGDYCXDXGDOZYDUVBDOZYCWSYOY
    LXHUVCYJYSYTXBYBXHXKWGUCBCDFXDXGIJLVKVMYCYKYOYLUVCUVDVNYMYSYTBDFXCXDXGI
    JXRVLTVOYCYKWTUVBGWOYMYRBFXCGIXRWHRWIWJUUTUUOXNBNZYHWTYFUVAQXOVQUUTWSUU
    OWSWTXAYBXLUUSWKUUQSUUSUVEYCABXNFIMVFWLYCYHUUSUUAWJWSWTXAYBXLUUSWMBDFYE
    XNYDGIUULJVTWAWPWNWCWQWRWC $.
  $}

  ${
    $d .1. q $.  $d .< q $.  $d .<_ q $.  $d A q $.  $d B q $.  $d C q $.
    $d K q $.  $d P q $.  $d X q $.
    1cvratlt.h1 $e |- B = ( Base ` K ) $.
    1cvratlt.h2 $e |- .<_ = ( le ` K ) $.
    1cvratlt.h3 $e |- .< = ( lt ` K ) $.
    1cvratlt.h4 $e |- .1. = ( 1. ` K ) $.
    1cvratlt.h5 $e |- C = ( <o ` K ) $.
    1cvratlt.h6 $e |- A = ( Atoms ` K ) $.
    $( An atom less than or equal to an element covered by 1 is less than
       the element.  (Contributed by NM, 7-May-2012.) $)
    1cvratlt $p |- ( ( ( K e. HL /\ P e. A /\ X e. B ) /\ ( X C .1. /\ P .<_ X
      )
  ) -> P .< X ) $=
    ( vq wcel w3a wbr wa chlt cv wrex simpl1 simpl3 simprl 1cvratex syl3anc
    simp1l1 simp1l2 simp2 simp1l3 simp1rr simp3 atlelt syl132anc rexlimdv3a
    mpd ) GUAQZDAQZIBQZRZIFCSZDIHSZTZTZPUBZIESZPAUCZDIESZVFUSVAVCVIUSUTVAVE
    UDUSUTVAVEUEVBVCVDUFABCEFGIPJLMNOUGUHVFVHVJPAVFVGAQZVHRUSUTVKVAVDVHVJUS
    UTVAVEVKVHUIUSUTVAVEVKVHUJVFVKVHUKUSUTVAVEVKVHULVCVDVBVKVHUMVFVKVHUNABD
    VGEGHIJKLOUOUPUQUR $.
  $}

  ${
    1cvrjat.h1 $e |- B = ( Base ` K ) $.
    1cvrjat.h2 $e |- .<_ = ( le ` K ) $.
    1cvrjat.h3 $e |- .\/ = ( join ` K ) $.
    1cvrjat.h4 $e |- .1. = ( 1. ` K ) $.
    1cvrjat.h5 $e |- C = ( <o ` K ) $.
    1cvrjat.h6 $e |- A = ( Atoms ` K ) $.
    $( An element covered by the lattice unity, when joined with an atom
       not under it, equals the lattice unity.  (Contributed by NM,
       30-Apr-2012.) $)
    1cvrjat $p |- ( ( ( K e. HL /\ X e. B /\ P e. A ) /\ ( X C .1. /\ -. P .<_
      X
  ) ) -> ( X .\/ P ) = .1. ) $=
    ( wcel wbr cfv wceq wb chlt w3a wn wa co coc cp0 simprr cvr1 mpbid cops
    adantr simpl1 hlop simpl2 clat hllatd simpl3 atbase latjcl syl3anc eqid
    syl cvrcon3b hlatl opoccl syl2anc opoc1 3syl simprl op1cl eqbrtrrd isat
    cal mpbir2and atcvreq0 fveq2d opococ opoc0 3eqtr3d ) GUAPZIBPZDAPZUBZIE
    CQZDIHQUCZUDZUDZIDFUEZGUFRZRZWJRZGUGRZWJRZWIEWHWKWMWJWHWKIWJRZCQZWKWMSZ
    WHIWICQZWPWHWFWRWDWEWFUHWDWFWRTWGABCDFGHIJKLNOUIULUJWHGUKPZWBWIBPZWRWPT
    WHWAWSWAWBWCWGUMZGUNZVCZWAWBWCWGUOZWHGUPPWBDBPZWTWHGXAUQXDWHWCXEWAWBWCW
    GURABDGJOUSVCBFGIDJLUTVAZBCGWJIWIJWJVBZNVDVAUJWHGVNPZWKBPZWOAPZWPWQTWHW
    AXHXAGVEVCWHWSWTXIXCXFBGWJWIJXGVFVGWHXJWOBPZWMWOCQZWHWSWBXKXCXDBGWJIJXG
    VFVGWHEWJRZWMWOCWHWAWSXMWMSXAXBEGWJWMWMVBZMXGVHVIWHWEXMWOCQZWDWEWFVJWHW
    SWBEBPZWEXOTXCXDWHWAWSXPXAXBBEGJMVKVIBCGWJIEJXGNVDVAUJVLWHWAXJXKXLUDTXA
    ABCUAWOGWMJXNNOVMVCVOABCWOGHWKWMJKXNNOVPVAUJVQWHWSWTWLWISXCXFBGWJWIJXGV
    RVGWHWAWSWNESXAXBEGWJWMXNMXGVSVIVT $.
  $}

  ${
    1cvrat.h1 $e |- B = ( Base ` K ) $.
    1cvrat.h2 $e |- .<_ = ( le ` K ) $.
    1cvrat.h3 $e |- .\/ = ( join ` K ) $.
    1cvrat.h4 $e |- ./\ = ( meet ` K ) $.
    1cvrat.h5 $e |- .1. = ( 1. ` K ) $.
    1cvrat.h6 $e |- C = ( <o ` K ) $.
    1cvrat.h7 $e |- A = ( Atoms ` K ) $.
    $( Create an atom under an element covered by the lattice unity.  Part
       of proof of Lemma B in [Crawley] p. 112.  (Contributed by NM,
       30-Apr-2012.) $)
    1cvrat $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ X e. B ) /\ ( P =/= Q /\
      X
  C .1. /\ -. P .<_ X ) ) -> ( ( P .\/ Q ) ./\ X ) e. A ) $=
    ( wcel co chlt w3a wne wn clat wceq hllat 3ad2ant1 simp21 atbase simp22
    wbr syl latjcom syl3anc oveq1d latjcl simp23 latmcom eqtrd simp1 simp31
    3jca necomd simp33 cops hlop ople1 syl2anc 1cvrjat syl32anc breqtrrd wa
    simp32 cvrat3 imp syl23anc eqeltrd ) HUASZDASZEASZKBSZUBZDEUCZKFCULZDKI
    ULUDZUBZUBZDEGTZKJTZKEDGTZJTZAWHWJWKKJTZWLWHWIWKKJWHHUESZDBSZEBSZWIWKUF
    VSWCWNWGHUGUHZWHVTWOVSVTWAWBWGUIZABDHLRUJUMZWHWAWPVSVTWAWBWGUKZABEHLRUJ
    UMZBGHDELNUNUOUPWHWNWKBSZWBWMWLUFWQWHWNWPWOXBWQXAWSBGHEDLNUQUOVSVTWAWBW
    GURZBHJWKKLOUSUOUTWHVSWBWAVTUBZEDUCZWFEKDGTZIULZWLASZVSWCWGVAZWHWBWAVTX
    CWTWRVCWHDEVSWCWDWEWFVBVDVSWCWDWEWFVEZWHEFXFIWHHVFSZWPEFIULVSWCXKWGHVGU
    HXABFHIELMPVHVIWHVSWBVTWEWFXFFUFXIXCWRVSWCWDWEWFVNXJABCDFGHIKLMNPQRVJVK
    VLVSXDVMXEWFXGUBXHABEDGHIJKLMNORVOVPVQVR $.
  $}

  ${
    ps-1.h1 $e |- .<_ = ( le ` K ) $.
    ps-1.h2 $e |- .\/ = ( join ` K ) $.
    ps-1.h3 $e |- A = ( Atoms ` K ) $.
    $( The join of two atoms ` R .\/ S ` (specifying a projective geometry
       line) is determined uniquely by any two atoms (specifying two
       points) less than or equal to that join.  Part of Lemma 16.4 of
       [MaedaMaeda] p. 69, showing projective space postulate PS1 in
       [MaedaMaeda] p. 67.  (Contributed by NM, 15-Nov-2011.) $)
    ps-1 $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ P =/= Q ) /\ ( R e. A /\ S
      e.
  A ) ) -> ( ( P .\/ Q ) .<_ ( R .\/ S ) <-> ( P .\/ Q ) = ( R .\/ S ) ) ) $=
    ( wcel wa co wbr wceq wi wb syl3anc hlatjcl wne w3a oveq1 breq2d eqeq2d
    chlt imbi12d eqcoms simp3 simp1 simp21 simp3l hlatjcom 3ad2ant1 cbs cfv
    clat hllat eqid atbase syl simp22 simp3r latjle12 syl13anc simpl adantr
    biimtrrdi simpl1 simpl21 simpl3r simpl3l simpr hlatexchb1 sylibd 3impia
    syl131anc eqtrd breqtrrd 3expia simp23 necomd imbitrid sylbird pm2.61ne
    syld latref syl2anc breq2 syl5ibcom impbid ) GUFLZBALZCALZBCUAZUBZDALZE
    ALZMZUBZBCFNZDEFNZHOZXAXBPZWTXCXDQZXABEFNZHOZXAXFPZQZBDXEXIRDBDBPZXCXGX
    DXHXJXBXFXAHDBEFUCZUDXJXBXFXAXKUEUGUHWTBDUAZXCXDWTXLXCUBZXABDFNZXBWTXLX
    CXAXNPZWTXLMZXCXAXNHOZXOWTXLXCXQXMXAXBXNHWTXLXCUIXMXNDBFNZXBWTXLXNXRPZX
    CWTWLWMWQXSWLWPWSUJZWLWMWNWOWSUKZWLWPWQWRULZAFGBDJKUMSUNWTXLXCXRXBPZXPX
    CBXBHOZYCWTXCYDQXLWTXCYDCXBHOZMZYDWTGUQLZBGUOUPZLZCYHLZXBYHLZYFXCRWLWPY
    GWSGURUNZWTWMYIYAAYHBGYHUSZKUTVAZWTWNYJWLWMWNWOWSVBZAYHCGYMKUTVAZWTWLWQ
    WRYKXTYBWLWPWQWRVCZAYHFGDEYMJKTSYHFGHBCXBYMIJVDVEYDYEVFVHVGXPWLWMWRWQXL
    YDYCRWLWPWSXLVIWMWNWOWLWSXLVJWQWRWLWPXLVKWQWRWLWPXLVLWTXLVMABEDFGHIJKVN
    VQVOVPVRZVSVTWTXQXOQXLWTXQBXNHOZCXNHOZMZXOWTYGYIYJXNYHLZUUAXQRYLYNYPWTW
    LWMWQUUBXTYAYBAYHFGBDYMJKTSYHFGHBCXNYMIJVDVEUUAYTWTXOYSYTVMWTWLWNWQWMCB
    UAZYTXORXTYOYBYAWTBCWLWMWNWOWSWAWBZACDBFGHIJKVNVQWCWDVGWFVPYRVRVTWTXGCX
    FHOZXHWTXGBXFHOZUUEMZUUEWTYGYIYJXFYHLZUUGXGRYLYNYPWTWLWMWRUUHXTYAYQAYHF
    GBEYMJKTSYHFGHBCXFYMIJVDVEUUFUUEVMVHWTWLWNWRWMUUCUUEXHRXTYOYQYAUUDACEBF
    GHIJKVNVQVOWEWTXAXAHOZXDXCWTYGXAYHLZUUIYLWTWLWMWNUUJXTYAYOAYHFGBCYMJKTS
    YHGHXAYMIWGWHXAXBXAHWIWJWK $.
  $}

  ${
    $d .<_ u $.  $d .\/ u $.  $d A u $.  $d K u $.  $d P u $.  $d Q u $.
    $d R u $.  $d S u $.  $d T u $.
    ps-2.h1 $e |- .<_ = ( le ` K ) $.
    ps-2.h2 $e |- .\/ = ( join ` K ) $.
    ps-2.h3 $e |- A = ( Atoms ` K ) $.
    $( Lattice analogue for the projective geometry axiom, "if a line
       intersects two sides of a triangle at different points then it also
       intersects the third side."  Projective space condition PS2 in
       [MaedaMaeda] p. 68 and part of Theorem 16.4 in [MaedaMaeda] p. 69.
       (Contributed by NM, 1-Dec-2011.) $)
    ps-2 $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A /\ T
  e. A ) ) /\ ( ( -. P .<_ ( Q .\/ R ) /\ S =/= T ) /\ ( S .<_ ( P .\/ Q ) /\ T
  .<_ ( Q .\/ R ) ) ) ) -> E. u e. A ( u .<_ ( P .\/ R ) /\ u .<_ ( S .\/ T ) )
  ) $=
    ( wcel wa co wbr wi syl3anc syl13anc chlt w3a wn wne cv wrex wceq simp1
    simpl21 simp21 simp23 hlatlej1 adantr simp3r oveq1 syl5ibrcom imp breq1
    breq2d anbi12d rspcev syl12anc a1d cp0 cfv cplt ccvr cops hlop 3ad2ant1
    cbs eqid op0cl syl atbase atcvr0 syl2anc cvrlt syl31anc cpo hlpos hllat
    clat latjcl pltletr mp2and pltne mpd necomd cal wb simp3l atncmp simp22
    hlatl hlexch1 3expia sylbird imp32 latjlej1 lattr expdimp adantrl mpbid
    adantrrr hlatj32 jca adantrrl ex cvrat4 syld impl adantrlr necom bitrdi
    simpl1 simpl3r simpr an32s anim2d reximdva ad2ant2rl adantrr pm2.61dane
    ) IUANZCANZDANZEANZUBZFANZGANZOZUBZCDEHPZJQUCZFGUDZOZFCDHPJQZGYNJQZOZOZ
    BUEZCEHPZJQZUUBFGHPZJQZOZBAUFZYMUUAUUHRFCYMFCUGZOZUUHUUAUUJYFCUUCJQZCUU
    EJQZUUHYFYGYHYEYLUUIUIYMUUKUUIYMYEYFYHUUKYEYIYLUHZYEYFYGYHYLUJZYEYFYGYH
    YLUKZACEHIJKLMULSZUMYMUUIUULYMUULUUICCGHPZJQZYMYEYFYKUURUUMUUNYEYIYJYKU
    NZACGHIJKLMULSUUIUUEUUQCJFCGHUOUSUPUQUUGUUKUULOBCAUUBCUGUUDUUKUUFUULUUB
    CUUCJURUUBCUUEJURUTVAVBVCYMFCUDZOZUUAUUHUVAUUAOUUDGFUUBHPJQZOZBAUFZUUHU
    VAYOYTUVDYPYMUUTYOYTOZUVDYMUUTUVEOZUUCIVDVEZUDZGUUCFHPZJQZOZUVDYMUVFUVK
    YMUUTYTUVKYOYMUUTYTOZOZUVHUVJYMUVHUVLYMUVGUUCYMUVGUUCIVFVEZQZUVGUUCUDZY
    MUVGCUVNQZUUKUVOYMYEUVGIVKVEZNZCUVRNZUVGCIVGVEZQZUVQUUMYMIVHNZUVSYEYIUW
    CYLIVIVJUVRIUVGUVRVLZUVGVLZVMVNZYMYFUVTUUNAUVRCIUWDMVOVNZYMYEYFUWBUUMUU
    NAUWAUACIUVGUWEUWAVLZMVPVQUAUVRUWAUVNIUVGCUWDUVNVLZUWHVRVSUUPYMIVTNZUVS
    UVTUUCUVRNZUVQUUKOUVORYEYIUWJYLIWAVJUWFUWGYMIWCNZUVTEUVRNZUWKYEYIUWLYLI
    WBVJZUWGYMYHUWMUUOAUVREIUWDMVOVNZUVRHICEUWDLWDSZUVRUVNIJUVGCUUCUWDKUWIW
    ETWFYMYEUVSUWKUVOUVPRUUMUWFUWPUAUVRUVRUVNIUVGUUCUWIWGSWHWIUMUVMGCFHPZEH
    PZJQZUVJUVMYNUWRJQZUWSYMUUTYRUWTYSYMUUTYROZODUWQJQZUWTYMUUTYRUXBYMUUTFC
    JQUCZYRUXBRZYMIWJNZYJYFUXCUUTWKYEYIUXEYLIWOVJZYEYIYJYKWLZUUNAFCIJKMWMSY
    MYEYJYGUVTUXCUXDRUUMUXGYEYFYGYHYLWNZUWGYEYJYGUVTUBUXCUXDAUVRFDHIJCUWDKL
    MWPWQTWRWSYMUXBUWTRZUXAYMUWLDUVRNZUWQUVRNZUWMUXIUWNYMYGUXJUXHAUVRDIUWDM
    VOVNZYMUWLUVTFUVRNZUXKUWNUWGYMYJUXMUXGAUVRFIUWDMVOVNZUVRHICFUWDLWDSZUWO
    UVRHIJDUWQEUWDKLWTTUMWHXEYMYTUWTUWSRZUUTYMYSUXPYRYMYSUWTUWSYMUWLGUVRNZY
    NUVRNZUWRUVRNZYSUWTOUWSRUWNYMYKUXQUUSAUVRGIUWDMVOVNYMUWLUXJUWMUXRUWNUXL
    UWOUVRHIDEUWDLWDSYMUWLUXKUWMUXSUWNUXOUWOUVRHIUWQEUWDLWDSUVRIJGYNUWRUWDK
    XATXBXCXCWHYMUWSUVJWKUVLYMUWRUVIGJYMYEYFYJYHUWRUVIUGUUMUUNUXGUUOACFEHIL
    MXFTUSUMXDXGXHXIYMYEUWKYKYJUVKUVDRUUMUWPUUSUXGAUVRGFHIJUUCUVGBUWDKLUWEM
    XJTXKXLXMUVAYQUVDUUHRZYTYMYPUXTUUTYOYMYPOZUVCUUGBAUYAUUBANZOUVBUUFUUDYM
    UYBYPUVBUUFRZYMUYBOZYPUYCUYDYPGFJQUCZUYCYMUYEYPWKUYBYMUYEGFUDZYPYMUXEYK
    YJUYEUYFWKUXFUUSUXGAGFIJKMWMSGFXNXOUMUYDYEYKUYBUXMUYEUYCRYEYIYLUYBXPYJY
    KYEYIUYBXQYMUYBXRYMUXMUYBUXNUMYEYKUYBUXMUBUYEUYCAUVRGUUBHIJFUWDKLMWPWQT
    WRUQXSXTYAYBYCWHXIYDUQ $.
  $}

  ${
    2atjlej.h1 $e |- .<_ = ( le ` K ) $.
    2atjlej.h2 $e |- .\/ = ( join ` K ) $.
    2atjlej.h3 $e |- A = ( Atoms ` K ) $.
    $( Two atoms are different if their join majorizes the join of two
       different atoms.  (Contributed by NM, 4-Jun-2013.) $)
    2atjlej $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ P =/= Q ) /\ ( R e. A /\
      S
  e. A /\ ( P .\/ Q ) .<_ ( R .\/ S ) ) ) -> R =/= S ) $=
    ( wcel wne w3a co wn wb mpbid lnnat syl3anc chlt wbr wceq simp33 simp21
    simp1 simp22 simp23 simp31 simp32 ps-1 syl132anc eqneltrrd mpbird ) GUA
    LZBALZCALZBCMZNZDALZEALZBCFOZDEFOZHUBZNZNZDEMZVCALPZVFVBVCAVFVDVBVCUCZU
    OUSUTVAVDUDVFUOUPUQURUTVAVDVIQUOUSVEUFZUOUPUQURVEUEZUOUPUQURVEUGZUOUPUQ
    URVEUHZUOUSUTVAVDUIZUOUSUTVAVDUJZABCDEFGHIJKUKULRVFURVBALPZVMVFUOUPUQUR
    VPQVJVKVLABCFGJKSTRUMVFUOUTVAVGVHQVJVNVOADEFGJKSTUN $.
  $}

  ${
    hlatexch3N.h1 $e |- .\/ = ( join ` K ) $.
    hlatexch3N.h2 $e |- A = ( Atoms ` K ) $.
    $( Rearrange join of atoms in an equality.  (Contributed by NM,
       29-Jul-2013.)  (New usage is discouraged.) $)
    hlatexch3N $p |- ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( Q =/= R
  /\ ( P .\/ Q ) = ( P .\/ R ) ) ) -> ( P .\/ Q ) = ( Q .\/ R ) ) $=
    ( wcel w3a co wceq wa cfv wbr eqid hlatlej2 syl3anc wb atbase chlt cple
    wne simp1 simp21 simp22 simp23 breqtrrd clat cbs hllat 3ad2ant1 hlatjcl
    simp3r latjle12 syl13anc mpbi2and simp3l ps-1 syl132anc mpbid eqcomd
    syl ) FUAIZBAIZCAIZDAIZJZCDUCZBCEKZBDEKZLZMZJZCDEKZVJVNVOVJFUBNZOZVOVJL
    ZVNCVJVPOZDVJVPOZVQVNVDVEVFVSVDVHVMUDZVDVEVFVGVMUEZVDVEVFVGVMUFZABCEFVP
    VPPZGHQRVNDVKVJVPVNVDVEVGDVKVPOWAWBVDVEVFVGVMUGZABDEFVPWDGHQRVDVHVIVLUN
    UHVNFUIIZCFUJNZIZDWGIZVJWGIZVSVTMVQSVDVHWFVMFUKULVNVFWHWCAWGCFWGPZHTVCV
    NVGWIWEAWGDFWKHTVCVNVDVEVFWJWAWBWCAWGEFBCWKGHUMRWGEFVPCDVJWKWDGUOUPUQVN
    VDVFVGVIVEVFVQVRSWAWCWEVDVHVIVLURWBWCACDBCEFVPWDGHUSUTVAVB $.
  $}

  ${
    hlatexch4.h1 $e |- .\/ = ( join ` K ) $.
    hlatexch4.h2 $e |- A = ( Atoms ` K ) $.
    $( Exchange 2 atoms.  (Contributed by NM, 13-May-2013.) $)
    hlatexch4 $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A )
  /\ ( P =/= R /\ Q =/= S /\ ( P .\/ Q ) = ( R .\/ S ) ) ) -> ( P .\/ R ) = ( Q
  .\/ S ) ) $=
    ( wcel w3a wa wne co wceq cfv wbr eqid hlatlej2 syl3anc simp11 breqtrrd
    chlt cple simp2l simp2r simp33 wi simp12 simp13 simp32 necomd hlatexch2
    syl131anc mpd hlatjcom breqtrd clat cbs hllatd atbase latjle12 syl13anc
    wb syl hlatjcl mpbi2and simp31 ps-1 syl132anc mpbid ) GUCJZBAJZCAJZKZDA
    JZEAJZLZBDMZCEMZBCFNZDEFNZOZKZKZBDFNZCEFNZGUDPZQZWFWGOZWEBWGWHQZDWGWHQZ
    WIWEBECFNZWGWHWEEWAWHQZBWMWHQZWEEWBWAWHWEVLVPVQEWBWHQVLVMVNVRWDUAZVOVPV
    QWDUEZVOVPVQWDUFZADEFGWHWHRZHISTVOVRVSVTWCUGZUBWEVLVQVMVNECMWNWOUHWPWRV
    LVMVNVRWDUIZVLVMVNVRWDUJZWECEVOVRVSVTWCUKZULAEBCFGWHWSHIUMUNUOWEVLVQVNW
    MWGOWPWRXBAFGECHIUPTUQWECWBWHQZWLWECWAWBWHWEVLVMVNCWAWHQWPXAXBABCFGWHWS
    HISTWTUQWEVLVNVPVQVTXDWLUHWPXBWQWRXCACDEFGWHWSHIUMUNUOWEGURJBGUSPZJZDXE
    JZWGXEJZWKWLLWIVDWEGWPUTWEVMXFXAAXEBGXERZIVAVEWEVPXGWQAXEDGXIIVAVEWEVLV
    NVQXHWPXBWRAXEFGCEXIHIVFTXEFGWHBDWGXIWSHVBVCVGWEVLVMVPVSVNVQWIWJVDWPXAW
    QVOVRVSVTWCVHXBWRABDCEFGWHWSHIVIVJVK $.
  $}

  ${
    $d ./\ u $.  $d .0. u $.  $d .<_ u $.  $d .\/ u $.  $d A u $.
    $d K u $.  $d P u $.  $d Q u $.  $d R u $.  $d S u $.  $d T u $.
    ps-2b.h1 $e |- .<_ = ( le ` K ) $.
    ps-2b.h2 $e |- .\/ = ( join ` K ) $.
    ps-2b.h3 $e |- ./\ = ( meet ` K ) $.
    ps-2b.h4 $e |- .0. = ( 0. ` K ) $.
    ps-2b.h5 $e |- A = ( Atoms ` K ) $.
    $( Variation of projective geometry axiom ~ ps-2 .  (Contributed by NM,
       3-Jul-2012.) $)
    ps-2b $p |- ( ( ( K e. HL /\ P e. A /\ Q e. A ) /\ ( R e. A /\ S e. A /\ T
      e.
  A ) /\ ( -. P .<_ ( Q .\/ R ) /\ S =/= T /\ ( S .<_ ( P .\/ Q ) /\ T .<_ ( Q
  .\/ R ) ) ) ) -> ( ( P .\/ R ) ./\ ( S .\/ T ) ) =/= .0. ) $=
    ( wcel w3a co wbr vu chlt wn wne wa cv wrex simp11 simp12 simp13 simp21
    3jca simp22 simp23 jca simp31 simp32 simp33 ps-2 syl32anc cal cbs hlatl
    cfv simp111 clat hllatd simp112 simp121 hlatjcl syl3anc simp122 simp123
    syl eqid latmcl simp2 simp3 wb atbase latlem12 syl13anc atlen0 syl31anc
    mpbid rexlimdv3a mpd ) HUBQZBAQZCAQZRZDAQZEAQZFAQZRZBCDGSZITUCZEFUDZEBC
    GSITFWPITUEZRZRZUAUFZBDGSZITXBEFGSZITUEZUAAUGZXCXDJSZKUDZXAWHWIWJWLRWMW
    NUEWQWRUEWSXFWHWIWJWOWTUHXAWIWJWLWHWIWJWOWTUIWHWIWJWOWTUJWKWLWMWNWTUKUL
    XAWMWNWKWLWMWNWTUMWKWLWMWNWTUNUOXAWQWRWKWOWQWRWSUPWKWOWQWRWSUQUOWKWOWQW
    RWSURAUABCDEFGHILMPUSUTXAXEXHUAAXAXBAQZXERZHVAQZXGHVBVDZQZXIXBXGITZXHXJ
    WHXKWHWIWJWOWTXIXEVEZHVCVNXJHVFQZXCXLQZXDXLQZXMXJHXOVGZXJWHWIWLXQXOWHWI
    WJWOWTXIXEVHWLWMWNWKWTXIXEVIAXLGHBDXLVOZMPVJVKZXJWHWMWNXRXOWLWMWNWKWTXI
    XEVLWLWMWNWKWTXIXEVMAXLGHEFXTMPVJVKZXLHJXCXDXTNVPVKXAXIXEVQZXJXEXNXAXIX
    EVRXJXPXBXLQZXQXRXEXNVSXSXJXIYDYCAXLXBHXTPVTVNYAYBXLHIJXBXCXDXTLNWAWBWE
    AXLXBHIXGKXTLOPWCWDWFWG $.
  $}

  ${
    3atlem1.h1 $e |- .<_ = ( le ` K ) $.
    3atlem1.h2 $e |- .\/ = ( join ` K ) $.
    3atlem1.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3at .  (Contributed by NM, 22-Jun-2012.) $)
    3atlem1 $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A
      /\
  T e. A /\ U e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ -. P .<_ ( T .\/ U ) /\ -.
  Q .<_ ( P .\/ U ) ) /\ ( ( P .\/ Q ) .\/ R ) .<_ ( ( S .\/ T ) .\/ U ) ) -> (
  ( P .\/ Q ) .\/ R ) = ( ( S .\/ T ) .\/ U ) ) $=
    ( wcel co wbr wceq syl13anc wb syl3anc chlt w3a simp131 simp132 simp133
    wn simp11 hlatjass wa simp121 simp122 simp123 simp3 eqbrtrrd cbs hllatd
    clat cfv eqid atbase syl hlatjcl latjcl latjle12 mpbird simpld hlexchb2
    breqtrd simp22 syl131anc hlatj12 3eqtr2d 3brtr3d simp23 latj13 3eqtr2rd
    mpbid simprd simp21 latjcom ) IUANZBANZCANZDANZUBZEANZFANZGANZUBZUBZDBC
    HOZJPUFZBFGHOZJPUFZCBGHOZJPUFZUBZWKDHOZEFHOZGHOZJPZUBZWTGWKHOZDWKHOZWRX
    BWTFWOHOZCWOHOZXCXBWTEWMHOZBWMHOZXEXBWAWFWGWHWTXGQWAWEWIWQXAUGZWFWGWHWA
    WEWQXAUCZWFWGWHWAWEWQXAUDZWFWGWHWAWEWQXAUEZAEFGHILMUHRZXBBXGJPZXHXGQZXB
    BWTXGJXBBWTJPZCDHOZWTJPZXBXPXRUIZBXQHOZWTJPZXBWRXTWTJXBWAWBWCWDWRXTQXIW
    BWCWDWAWIWQXAUJZWBWCWDWAWIWQXAUKZWBWCWDWAWIWQXAULZABCDHILMUHRWJWQXAUMZU
    NZXBIUQNZBIUOURZNZXQYHNZWTYHNZXSYASXBIXIUPZXBWBYIYBAYHBIYHUSZMUTVAZXBWA
    WCWDYJXIYCYDAYHHICDYMLMVBTXBYGWSYHNZGYHNZYKYLXBWAWFWGYOXIXJXKAYHHIEFYML
    MVBTXBWHYPXLAYHGIYMMUTVAZYHHIWSGYMLVCTZYHHIJBXQWTYMKLVDRVEVFXMVHXBWAWBW
    FWMYHNZWNXNXOSXIYBXJXBWAWGWHYSXIXKXLAYHHIFGYMLMVBTWJWLWNWPXAVIAYHBEHIJW
    MYMKLMVGVJVQXBWAWBWGWHXHXEQXIYBXKXLABFGHILMVKRVLZXBCXEJPZXFXEQZXBUUABDH
    OZXEJPZXBUUAUUDUIZCUUCHOZXEJPZXBXTWTUUFXEJYFXBWAWBWCWDXTUUFQXIYBYCYDABC
    DHILMVKRYTVMXBYGCYHNZUUCYHNZXEYHNZUUEUUGSYLXBWCUUHYCAYHCIYMMUTVAZXBWAWB
    WDUUIXIYBYDAYHHIBDYMLMVBTXBYGFYHNZWOYHNZUUJYLXBWGUULXKAYHFIYMMUTVAXBWAW
    BWHUUMXIYBXLAYHHIBGYMLMVBTZYHHIFWOYMLVCTYHHIJCUUCXEYMKLVDRVEVFXBWAWCWGU
    UMWPUUAUUBSXIYCXKUUNWJWLWNWPXAVNAYHCFHIJWOYMKLMVGVJVQXBYGUUHYIYPXFXCQYL
    UUKYNYQYHHICBGYMLVORVLZXBDXCJPZXDXCQZXBDWTXCJXBWKWTJPZDWTJPZXBUURUUSUIZ
    XAYEXBYGWKYHNZDYHNZYKUUTXASYLXBWAWBWCUVAXIYBYCAYHHIBCYMLMVBTZXBWDUVBYDA
    YHDIYMMUTVAZYRYHHIJWKDWTYMKLVDRVEVRUUOVHXBWAWDWHUVAWLUUPUUQSXIYDXLUVCWJ
    WLWNWPXAVSAYHDGHIJWKYMKLMVGVJVQXBYGUVBUVAXDWRQYLUVDUVCYHHIDWKYMLVTTVP
    $.
  $}

  ${
    3atlem2.h1 $e |- .<_ = ( le ` K ) $.
    3atlem2.h2 $e |- .\/ = ( join ` K ) $.
    3atlem2.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3at .  (Contributed by NM, 22-Jun-2012.) $)
    3atlem2 $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A
      /\
  T e. A /\ U e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ ( P =/= U /\ P .<_ ( T .\/
  U ) ) /\ -. Q .<_ ( P .\/ U ) ) /\ ( ( P .\/ Q ) .\/ R ) .<_ ( ( S .\/ T )
  .\/ U ) ) -> ( ( P .\/ Q ) .\/ R ) = ( ( S .\/ T ) .\/ U ) ) $=
    ( wcel w3a co wbr wceq syl3anc syl13anc chlt wn wne wa simp3 cbs cfv wb
    clat simp11 hllatd simp121 simp122 eqid hlatjcl simp123 simp131 simp132
    atbase simp133 latjcl latjle12 mpbird simprd simp22r simp22l hlatexchb2
    hlatjass syl131anc mpbid oveq2d eqtr4d hlatj12 hlatj32 3brtr3d breqtrrd
    syl simp23 hlexchb2 3eqtrd breqtrd simp21 hlexchb1 ) IUANZBANZCANZDANZO
    ZEANZFANZGANZOZOZDBCHPZJQUBZBGUCZBFGHPZJQZUDZCBGHPZJQUBZOZWNDHPZEFHPZGH
    PZJQZOZXCWNGHPZXEXGDXHJQZXCXHRZXGDXEXHJXGWNXEJQZDXEJQZXGXKXLUDZXFWMXBXF
    UEZXGIUINZWNIUFUGZNZDXPNZXEXPNZXMXFUHXGIWDWHWLXBXFUJZUKZXGWDWEWFXQXTWEW
    FWGWDWLXBXFULZWEWFWGWDWLXBXFUMZAXPHIBCXPUNZLMUOSZXGWGXRWEWFWGWDWLXBXFUP
    ZAXPDIYDMUSVQXGXOXDXPNZGXPNZXSYAXGWDWIWJYGXTWIWJWKWDWHXBXFUQZWIWJWKWDWH
    XBXFURZAXPHIEFYDLMUOSXGWKYHWIWJWKWDWHXBXFUTZAXPGIYDMUSVQXPHIXDGYDLVASXP
    HIJWNDXEYDKLVBTVCVDXGXEEWTHPZXHXGXEEWQHPZYLXGWDWIWJWKXEYMRXTYIYJYKAEFGH
    ILMVHTZXGWTWQEHXGWRWTWQRZWPWRWOXAWMXFVEXGWDWEWJWKWPWRYOUHXTYBYJYKWPWRWO
    XAWMXFVFABFGHIJKLMVGVIVJVKZVLXGXHBCGHPHPZCWTHPZYLXGWDWEWFWKXHYQRXTYBYCY
    KABCGHILMVHTXGWDWEWFWKYQYRRXTYBYCYKABCGHILMVMTXGCYLJQZYRYLRZXGCYMYLJXGB
    DHPZYMJQZCYMJQZXGUUBUUCUDZUUACHPZYMJQZXGXCXEUUEYMJXNXGWDWEWFWGXCUUERXTY
    BYCYFABCDHILMVNTYNVOXGXOUUAXPNZCXPNZYMXPNZUUDUUFUHYAXGWDWEWGUUGXTYBYFAX
    PHIBDYDLMUOSXGWFUUHYCAXPCIYDMUSVQXGXOEXPNZWQXPNZUUIYAXGWIUUJYIAXPEIYDMU
    SVQXGWDWJWKUUKXTYJYKAXPHIFGYDLMUOSXPHIEWQYDLVASXPHIJUUACYMYDKLVBTVCVDYP
    VPXGWDWFWIWTXPNZXAYSYTUHXTYCYIXGWDWEWKUULXTYBYKAXPHIBGYDLMUOSWMWOWSXAXF
    VRAXPCEHIJWTYDKLMVSVIVJVTVLZWAXGWDWGWKXQWOXIXJUHXTYFYKYEWMWOWSXAXFWBAXP
    DGHIJWNYDKLMWCVIVJUUMVL $.
  $}

  ${
    3atlem3.h1 $e |- .<_ = ( le ` K ) $.
    3atlem3.h2 $e |- .\/ = ( join ` K ) $.
    3atlem3.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3at .  (Contributed by NM, 23-Jun-2012.) $)
    3atlem3 $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A
      /\
  T e. A /\ U e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ P =/= U /\ -. Q .<_ ( P .\/
  U ) ) /\ ( ( P .\/ Q ) .\/ R ) .<_ ( ( S .\/ T ) .\/ U ) ) -> ( ( P .\/ Q )
  .\/ R ) = ( ( S .\/ T ) .\/ U ) ) $=
    ( wcel w3a co wbr wn wa simpl1 chlt wne wceq simpl21 simpl22 jca simpl3
    simpr simpl23 3atlem2 syl131anc 3atlem1 pm2.61dan ) IUANBANCANDANOEANFA
    NGANOOZDBCHPZJQRZBGUBZCBGHPJQRZOZUODHPZEFHPGHPZJQZOZBFGHPJQZUTVAUCZVCVD
    SZUNUPUQVDSURVBVEUNUSVBVDTUPUQURUNVBVDUDVFUQVDUPUQURUNVBVDUEVCVDUHUFUPU
    QURUNVBVDUIUNUSVBVDUGABCDEFGHIJKLMUJUKVCVDRZSUNUPVGURVBVEUNUSVBVGTUPUQU
    RUNVBVGUDVCVGUHUPUQURUNVBVGUIUNUSVBVGUGABCDEFGHIJKLMULUKUM $.
  $}

  ${
    3atlem4.h1 $e |- .<_ = ( le ` K ) $.
    3atlem4.h2 $e |- .\/ = ( join ` K ) $.
    3atlem4.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3at .  (Contributed by NM, 23-Jun-2012.) $)
    3atlem4 $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A
      /\
  T e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ P =/= Q ) /\ ( ( P .\/ Q ) .\/ R )
  .<_ ( ( S .\/ T ) .\/ R ) ) -> ( ( P .\/ Q ) .\/ R ) = ( ( S .\/ T ) .\/ R )
  ) $=
    ( wcel w3a wa co wbr wne atbase syl chlt wn wceq simp11 simp13l simp13r
    simp12 simp123 3jca simp2l clat cbs cfv hllatd eqid latnlej1l syl131anc
    simp121 simp122 necomd wi simp2r hlatexch1 mtod simp3 3atlem3 syl331anc
    ) HUAMZBAMZCAMZDAMZNZEAMZFAMZOZNZDBCGPZIQZUBZBCRZOZVQDGPZEFGPDGPZIQZNZV
    HVLVMVNVKNVSBDRCBDGPIQZUBWDWBWCUCVHVLVOWAWDUDZVHVLVOWAWDUGWEVMVNVKVMVNV
    HVLWAWDUEVMVNVHVLWAWDUFVIVJVKVHVOWAWDUHZUIVPVSVTWDUJZWEDBWEHUKMDHULUMZM
    ZBWJMZCWJMZVSDBRWEHWGUNWEVKWKWHAWJDHWJUOZLSTWEVIWLVIVJVKVHVOWAWDURZAWJB
    HWNLSTWEVJWMVIVJVKVHVOWAWDUSZAWJCHWNLSTWIWJGHIDBCWNJKUPUQUTWEWFVRWIWEVH
    VJVKVICBRWFVRVAWGWPWHWOWEBCVPVSVTWDVBUTACDBGHIJKLVCUQVDVPWAWDVEABCDEFDG
    HIJKLVFVG $.
  $}

  ${
    3atlem5.h1 $e |- .<_ = ( le ` K ) $.
    3atlem5.h2 $e |- .\/ = ( join ` K ) $.
    3atlem5.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3at .  (Contributed by NM, 23-Jun-2012.) $)
    3atlem5 $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A
      /\
  T e. A /\ U e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ P =/= Q /\ -. Q .<_ ( P .\/
  U ) ) /\ ( ( P .\/ Q ) .\/ R ) .<_ ( ( S .\/ T ) .\/ U ) ) -> ( ( P .\/ Q )
  .\/ R ) = ( ( S .\/ T ) .\/ U ) ) $=
    ( wcel w3a co wbr wn wceq syl chlt wne wa wi oveq2 eqcoms breq2d eqeq2d
    imbi12d simp1l simp1r1 simp1r3 3atlem3 syl131anc 3expia simp123 simp122
    simp2 simp3 simp11 simp121 3jca simp131 simp132 simp21 simp22 hlatexch2
    jca mtod clat cbs hllatd eqid atbase latnlej1r 3atlem4 syl321anc simpl1
    simpl21 simpl22 simpl23 latj31 syl13anc breq1d eqeq1d 3imtr4d pm2.61ne
    cfv 3impia ) IUANZBANZCANZDANZOZEANZFANZGANZOZOZDBCHPZJQZRZBCUBZCBGHPJQ
    RZOZWTDHPZEFHPZGHPZJQZXFXHSZWSXEUCZXIXJUDXFXGBHPZJQZXFXLSZUDBGBGSZXIXMX
    JXNXOXHXLXFJXHXLSGBGBXGHUEUFZUGXOXHXLXFXPUHUIXKBGUBZXIXJXKXQXIOWSXBXQXD
    XIXJWSXEXQXIUJXBXCXDWSXQXIUKXKXQXIURXBXCXDWSXQXIULXKXQXIUSABCDEFGHIJKLM
    UMUNUOXKDCHPZBHPZXLJQZXSXLSZXMXNWSXEXTYAWSXEXTOZWJWMWLWKOWOWPUCBXRJQZRD
    CUBZXTYAWJWNWRXEXTUTZYBWMWLWKWKWLWMWJWRXEXTUPZWKWLWMWJWRXEXTUQZWKWLWMWJ
    WRXEXTVAZVBYBWOWPWOWPWQWJWNXEXTVCWOWPWQWJWNXEXTVDVHYBYCXAWSXBXCXDXTVEZY
    BWJWKWMWLXCYCXAUDYEYHYFYGWSXBXCXDXTVFABDCHIJKLMVGUNVIYBIVJNZDIVKWHZNZBY
    KNZCYKNZXBYDYBIYEVLYBWMYLYFAYKDIYKVMZMVNZTYBWKYMYHAYKBIYOMVNZTYBWLYNYGA
    YKCIYOMVNZTYIYKHIJDBCYOKLVOUNWSXEXTUSADCBEFHIJKLMVPVQUOXKXFXSXLJXKYJYMY
    NYLXFXSSXKIWJWNWRXEVRVLXKWKYMWKWLWMWJWRXEVSYQTXKWLYNWKWLWMWJWRXEVTYRTXK
    WMYLWKWLWMWJWRXEWAYPTYKHIBCDYOLWBWCZWDXKXFXSXLYSWEWFWGWI $.
  $}

  ${
    3atlem6.h1 $e |- .<_ = ( le ` K ) $.
    3atlem6.h2 $e |- .\/ = ( join ` K ) $.
    3atlem6.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3at .  (Contributed by NM, 23-Jun-2012.) $)
    3atlem6 $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A
      /\
  T e. A /\ U e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ P =/= Q /\ Q .<_ ( P .\/ U
  ) ) /\ ( ( P .\/ Q ) .\/ R ) .<_ ( ( S .\/ T ) .\/ U ) ) -> ( ( P .\/ Q ) .\/
  R ) = ( ( S .\/ T ) .\/ U ) ) $=
    ( wcel w3a co wbr wn wne wceq chlt simp121 simp122 simp123 hlatj32 3jca
    simp11 syl13anc simp13 simp21 wi simp22 necomd hlatexch1 syl131anc mtod
    clat cbs cfv hllatd eqid atbase syl latnlej1l simp23 simp133 hlatexchb1
    wb mpbid breq2d mtbid simp3 eqbrtrrd 3atlem5 syl331anc eqtrd ) IUANZBAN
    ZCANZDANZOZEANZFANZGANZOZOZDBCHPZJQZRZBCSZCBGHPZJQZOZWGDHPZEFHPGHPZJQZO
    ZWNBDHPZCHPZWOWQVQVRVSVTWNWSTVQWAWEWMWPUGZVRVSVTVQWEWMWPUBZVRVSVTVQWEWM
    WPUCZVRVSVTVQWEWMWPUDZABCDHILMUEUHZWQVQVRVTVSOWECWRJQZRBDSZDWKJQZRWSWOJ
    QWSWOTWTWQVRVTVSXAXCXBUFVQWAWEWMWPUIWQXEWHWFWIWJWLWPUJZWQVQVSVTVRCBSZXE
    WHUKWTXBXCXAWQBCWFWIWJWLWPULUMZACDBHIJKLMUNUOUPWQIUQNZDIURUSZNZBXLNZCXL
    NZWIXFWQIWTUTWQVTXMXCAXLDIXLVAZMVBVCWQVRXNXAAXLBIXPMVBVCWQVSXOXBAXLCIXP
    MVBVCXHXKXMXNXOOWIODBXLHIJDBCXPKLVDUMUOWQWHXGXHWQWGWKDJWQWLWGWKTZWFWIWJ
    WLWPVEWQVQVSWDVRXIWLXQVHWTXBWBWCWDVQWAWMWPVFXAXJACGBHIJKLMVGUOVIVJVKWQW
    NWSWOJXDWFWMWPVLVMABDCEFGHIJKLMVNVOVP $.
  $}

  ${
    3atlem7.h1 $e |- .<_ = ( le ` K ) $.
    3atlem7.h2 $e |- .\/ = ( join ` K ) $.
    3atlem7.h3 $e |- A = ( Atoms ` K ) $.
    $( Lemma for ~ 3at .  (Contributed by NM, 23-Jun-2012.) $)
    3atlem7 $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A
      /\
  T e. A /\ U e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ P =/= Q ) /\ ( ( P .\/ Q )
  .\/ R ) .<_ ( ( S .\/ T ) .\/ U ) ) -> ( ( P .\/ Q ) .\/ R ) = ( ( S .\/ T )
  .\/ U ) ) $=
    ( wcel w3a co wbr wn wa simpl1 chlt wceq simpl2l simpl2r simpl3 3atlem6
    wne simpr syl131anc 3atlem5 pm2.61dan ) IUANBANCANDANOEANFANGANOOZDBCHP
    ZJQRZBCUGZSZUMDHPZEFHPGHPZJQZOZCBGHPJQZUQURUBZUTVASULUNUOVAUSVBULUPUSVA
    TUNUOULUSVAUCUNUOULUSVAUDUTVAUHULUPUSVAUEABCDEFGHIJKLMUFUIUTVARZSULUNUO
    VCUSVBULUPUSVCTUNUOULUSVCUCUNUOULUSVCUDUTVCUHULUPUSVCUEABCDEFGHIJKLMUJU
    IUK $.
  $}

  ${
    3at.h1 $e |- .<_ = ( le ` K ) $.
    3at.h2 $e |- .\/ = ( join ` K ) $.
    3at.h3 $e |- A = ( Atoms ` K ) $.
    $( Any three non-colinear atoms in a (lattice) plane determine the
       plane uniquely.  This is the 2-dimensional analogue of ~ ps-1 for
       lines and ~ 4at for volumes.  I could not find this proof in the
       literature on projective geometry (where it is either given as an
       axiom or stated as an unproved fact), but it is similar to Theorem
       15 of Veblen, "The Foundations of Geometry" (1911), p. 18, which
       uses different axioms.  This proof was written before I became aware
       of Veblen's, and it is possible that a shorter proof could be
       obtained by using Veblen's proof for hints.  (Contributed by NM,
       23-Jun-2012.) $)
    3at $p |- ( ( ( K e. HL /\ ( P e. A /\ Q e. A /\ R e. A ) /\ ( S e. A /\ T
      e.
  A /\ U e. A ) ) /\ ( -. R .<_ ( P .\/ Q ) /\ P =/= Q ) ) -> ( ( ( P .\/ Q )
  .\/ R ) .<_ ( ( S .\/ T ) .\/ U ) <-> ( ( P .\/ Q ) .\/ R ) = ( ( S .\/ T )
  .\/ U ) ) ) $=
    ( wcel w3a co wbr wa atbase syl chlt wn wne wceq 3atlem7 3expia wi clat
    hllat cbs simpl simpr1 simpr2 latjcl syl3anc simpr3 latref syldan breq2
    cfv eqid syl5ibcom sylan 3adant3 adantr impbid ) IUANZBANZCANZDANZOZEAN
    FANGANOZOZDBCHPZJQUBBCUCRZRVNDHPZEFHPGHPZJQZVPVQUDZVMVOVRVSABCDEFGHIJKL
    MUEUFVMVSVRUGZVOVGVKVTVLVGIUHNZVKVTIUIWAVKRZVPVPJQZVSVRWAVKVPIUJUTZNZWC
    WBWAVNWDNZDWDNZWEWAVKUKZWBWABWDNZCWDNZWFWHWBVHWIWAVHVIVJULAWDBIWDVAZMST
    WBVIWJWAVHVIVJUMAWDCIWKMSTWDHIBCWKLUNUOWBVJWGWAVHVIVJUPAWDDIWKMSTWDHIVN
    DWKLUNUOWDIJVPWKKUQURVPVQVPJUSVBVCVDVEVF $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Posets, directed sets, and lattices as relations
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Posets and lattices as relations
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend class notation with the class of all posets. $)
    cps $a class PosetRel $.
  $}

  ${
    $( Extend class notation with the class of all totally ordered sets. $)
    ctsr $a class TosetRel $.
  $}

  ${
    $( Define the class of all posets (partially ordered sets) with weak
       ordering (e.g., "less than or equal to" instead of "less than").  A
       poset is a relation which is transitive, reflexive, and
       antisymmetric.  (Contributed by NM, 11-May-2008.) $)
    df-ps $a |- PosetRel = { r | ( Rel r /\ ( r o. r ) C_ r /\ ( r i^i `' r ) =
      (
  _I |` U. U. r ) ) } $.
  $}

  ${
    $( Define the class of all totally ordered sets.  (Contributed by FL,
       1-Nov-2009.) $)
    df-tsr $a |- TosetRel = { r e. PosetRel | ( dom r X. dom r ) C_ ( r u. `' r
      )
  } $.
  $}

  ${
    $d R r $.
    $( The predicate "is a poset" i.e. a transitive, reflexive,
       antisymmetric relation.  (Contributed by NM, 11-May-2008.) $)
    isps $p |- ( R e. A -> ( R e. PosetRel <-> ( Rel R /\ ( R o. R ) C_ R /\ (
      R
  i^i `' R ) = ( _I |` U. U. R ) ) ) ) $=
    ( vr cv wrel ccom wss ccnv cin cid cuni cres wceq w3a releq coeq1 coeq2
    cps eqtrd id sseq12d cnveq ineq12d unieq unieqd reseq2d 3anbi123d df-ps
    eqeq12d elab2g ) CDZEZUKUKFZUKGZUKUKHZIZJUKKZKZLZMZNBEZBBFZBGZBBHZIZJBK
    ZKZLZMZNCBRAUKBMZULVAUNVCUTVIUKBOVJUMVBUKBVJUMBUKFVBUKBUKPUKBBQSVJTZUAV
    JUPVEUSVHVJUKBUOVDVKUKBUBUCVJURVGJVJUQVFUKBUDUEUFUIUGCUHUJ $.
  $}

  ${
    $( A poset is a relation.  (Contributed by NM, 12-May-2008.) $)
    psrel $p |- ( A e. PosetRel -> Rel A ) $=
    ( cps wcel wrel ccom wss ccnv cin cid cuni cres wceq w3a isps simp1d
    ibi ) ABCZADZAAEAFZAAGHIAJJKLZQRSTMBANPO $.
  $}

  ${
    $( A poset is antisymmetric and reflexive.  (Contributed by FL,
       3-Aug-2009.) $)
    psref2 $p |- ( R e. PosetRel -> ( R i^i `' R ) = ( _I |` U. U. R ) ) $=
    ( cps wcel wrel ccom wss ccnv cin cid cuni cres wceq w3a isps simp3d
    ibi ) ABCZADZAAEAFZAAGHIAJJKLZQRSTMBANPO $.
  $}

  ${
    $( A poset is transitive.  (Contributed by FL, 3-Aug-2009.) $)
    pstr2 $p |- ( R e. PosetRel -> ( R o. R ) C_ R ) $=
    ( cps wcel wrel ccom wss ccnv cin cid cuni cres wceq w3a isps simp2d
    ibi ) ABCZADZAAEAFZAAGHIAJJKLZQRSTMBANPO $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d C x $.  $d C y $.  $d C z $.  $d R x $.  $d R y $.  $d R z $.
    $d x y $.  $d x z $.  $d y z $.
    $( Lemma for ~ psref and others.  (Contributed by NM, 12-May-2008.)
       (Revised by Mario Carneiro, 30-Apr-2015.) $)
    pslem $p |- ( R e. PosetRel -> ( ( ( A R B /\ B R C ) -> A R C ) /\ ( A e.
      U.
  U. R -> A R A ) /\ ( ( A R B /\ B R A ) -> A = B ) ) ) $=
    ( vx.wal vy.tru vz wcel wbr wa wi cuni wceq cvv wal sylan adantr breq12
    cv wb cps wrel psrel brrelex12 brrelex2 anim12dan ccom pstr2 cotr sylib
    wss simpr 3adant3 3adant1 anbi12d 3adant2 imbi12d spc3gv 3expa syl3c ex
    w3a ccnv cin cid cres wral psref2 simplbi anidms rspccv adantrr simprbi
    asymref2 3syl syl ancoms eqeq12 spc2gv 3jca ) DUAHZABDIZBCDIZJZACDIZKZA
    DLLZHAADIZKZWBBADIZJZABMZKZWAWDWEWAWDJANHZBNHZJZCNHZJESZFSZDIZWSGSZDIZJ
    ZWRXADIZKZGOFOEOZWDWEWAWBWPWCWQWADUBZWBWPDUCZABDUDPZWAXGWCWQXHBCDUEPUFW
    AXFWDWADDUGDUKXFDUHEFGDUIUJQWAWDULWNWOWQXFWFKXEWFEABFGCNNNWRAMZWSBMZXAC
    MZVBZXCWDXDWEXMWTWBXBWCXJXKWTWBTXLWRAWSBDRZUMXKXLXBWCTXJWSBXACDRUNUOXJX
    LXDWETXKWRAXACDRUPUQURUSUTVAWADDVCVDVEWGVFMZWRWRDIZEWGVGZWIDVHZXOXQWTWS
    WRDIZJZWRWSMZKZFOEOZEFDVNZVIXPWHEAWGXJXPWHTWRAWRADRVJVKVOWAWKWLWAWKJWPY
    CWKWLWAWBWPWJXIVLWAYCWKWAXOYCXRXOXQYCYDVMVPQWAWKULYBWMEABFNNXJXKJZXTWKY
    AWLYEWTWBXSWJXNXKXJXSWJTWSBWRADRVQUOWRAWSBVRUQVSUTVAVT $.
  $}

  ${
    $d R x $.
    $( The domain and range of a poset equal its field.  (Contributed by
       NM, 13-May-2008.) $)
    psdmrn $p |- ( R e. PosetRel -> ( dom R = U. U. R /\ ran R = U. U. R ) ) $=
    ( vx.wal cps wcel cdm cuni crn wss cun ssun1 dmrnssfld sstri a1i cv wbr
    wceq wi syl6 ssrdv eqssd wa pslem simp2d vex breldm ssun2 brelrn jca )
    ACDZAEZAFFZPAGZUKPUIUJUKUJUKHUIUJUJULIZUKUJULJAKZLMUIBUKUJUIBNZUKDZUOUO
    AOZUOUJDUIUQUQUAZUQQUPUQQURUOUOPQUOUOUOAUBUCZUOUOABUDZUTUERSTUIULUKULUK
    HUIULUMUKULUJUFUNLMUIBUKULUIUPUQUOULDUSUOUOAUTUTUGRSTUH $.
  $}

  ${
    psref.h1 $e |- X = dom R $.
    $( A poset is reflexive.  (Contributed by NM, 13-May-2008.) $)
    psref $p |- ( ( R e. PosetRel /\ A e. X ) -> A R A ) $=
    ( cps wcel wbr cuni cdm crn psdmrn simpld eqtrid eleq2d wa pslem simp2d
    wceq wi sylbid imp ) BEFZACFZAABGZUBUCABHHZFZUDUBCUEAUBCBIZUEDUBUGUERBJ
    UERBKLMNUBUDUDOZUDSUFUDSUHAARSAAABPQTUA $.
  $}

  ${
    psrn.h1 $e |- X = dom R $.
    $( The range of a poset equals it domain.  (Contributed by NM,
       7-Jul-2008.) $)
    psrn $p |- ( R e. PosetRel -> X = ran R ) $=
    ( cps wcel cdm crn cuni wceq wa psdmrn eqtr3 syl eqtrid ) ADEZBAFZAGZCO
    PAHHZIQRIJPQIAKPQRLMN $.
  $}

  ${
    $( A poset is antisymmetric.  (Contributed by NM, 12-May-2008.) $)
    psasym $p |- ( ( R e. PosetRel /\ A R B /\ B R A ) -> A = B ) $=
    ( cps wcel wbr wceq wa wi cuni pslem simp3d 3impib ) CDEZABCFZBACFZABGZ
    NOPHZAACFZIACJJESIRQIABACKLM $.
  $}

  ${
    $( A poset is transitive.  (Contributed by NM, 12-May-2008.)  (Revised
       by Mario Carneiro, 30-Apr-2015.) $)
    pstr $p |- ( ( R e. PosetRel /\ A R B /\ B R C ) -> A R C ) $=
    ( cps wcel wbr wa wi cuni wceq pslem simp1d 3impib ) DEFZABDGZBCDGZACDG
    ZOPQHRIADJJFAADGIPBADGHABKIABCDLMN $.
  $}

  ${
    $( The converse of a poset is a poset.  In the general case
       ` ( ``' R e. PosetRel -> R e. PosetRel ) ` is not true.  See
       ~ cnvpsb for a special case where the property holds.  (Contributed
       by FL, 5-Jan-2009.)  (Proof shortened by Mario Carneiro,
       3-Sep-2015.) $)
    cnvps $p |- ( R e. PosetRel -> `' R e. PosetRel ) $=
    ( cps wcel ccnv wrel ccom wss cin cid cuni cres wceq relcnv cnvco pstr2
    a1i cnvss syl eqsstrrid cvv psrel dfrel2 ineq2d eqtrdi psref2 relcnvfld
    sylib incom reseq2d 3eqtrd w3a wb cnvexg isps mpbir3and ) ABCZADZBCZUQE
    ZUQUQFZUQGZUQUQDZHZIUQJJZKZLZUSUPAMPUPUTAAFZDZUQAANUPVGAGVHUQGAOVGAQRSU
    PVCAUQHZIAJJZKVEUPVCUQAHVIUPVBAUQUPAEZVBALAUAZAUBUGUCUQAUHUDAUEUPVJVDIU
    PVKVJVDLVLAUFRUIUJUPUQTCURUSVAVFUKULABUMTUQUNRUO $.
  $}

  ${
    $( The converse of a poset is a poset.  (Contributed by FL,
       5-Jan-2009.) $)
    cnvpsb $p |- ( Rel R -> ( R e. PosetRel <-> `' R e. PosetRel ) ) $=
    ( wrel cps wcel ccnv cnvps wceq dfrel2 eleq1 biimpd sylbi syl5 impbid2
    wi ) ABZACDZAEZCDZAFRQEZCDZOPQFOSAGZTPNAHUATPSACIJKLM $.
  $}

  ${
    $d A x $.  $d A y $.  $d R x $.  $d R y $.  $d x y $.
    $( Any subset of a partially ordered set is partially ordered.
       (Contributed by FL, 24-Jan-2010.) $)
    psss $p |- ( R e. PosetRel -> ( R i^i ( A X. A ) ) e. PosetRel ) $=
    ( vx.wal vy.tru cps wcel cin wrel ccom wss cuni wceq mpsyl syl wbr wral
    cv wa wal uniin cxp ccnv cid cres inss1 psrel relss pstr2 trinxp unissi
    wi elin unixpid eleq2i simprr cdm crn psdmrn simpld eleq2d biimpar eqid
    sstri psref syldan adantrr brinxp2 syl21anbrc biimtrid expimpd ralrimiv
    expr ssralv psasym 3expib syl2ani alrimivv asymref2 sylanbrc cvv w3a wb
    ssbri inex1g isps mpbir3and ) BEFZBAAUAZGZEFZWIHZWIWIIWIJZWIWIUBGUCWIKZ
    KZUDLZWIBJWGBHWKBWHUEZBUFWIBUGMWGBBIBJWLBUHABUINWGCQZWQWIOZCWNPZWQDQZWI
    OZWTWQWIOZRWQWTLZUKZDSCSWOWNBKZKZWHKZKZGZJWGWRCXIPWSWNXEXGGZKXIWMXJBWHT
    UJXEXGTVCWGWRCXIWQXIFWQXFFZWQXHFZRWGWRWQXFXHULWGXKXLWRXLWQAFZWGXKRWRXHA
    WQAUMUNWGXKXMWRWGXKXMRRXMXMWQWQBOZWRWGXKXMUOZXOWGXKXNXMWGXKWQBUPZFZXNWG
    XQXKWGXPXFWQWGXPXFLBUQXFLBURUSUTVAWQBXPXPVBVDVEVFAAWQWQBVGVHVLVIVJVIVKW
    RCWNXIVMMWGXDCDXAWGWQWTBOZWTWQBOZXCXBWIBWQWTWPWCWIBWTWQWPWCWGXRXSXCWQWT
    BVNVOVPVQCDWIVRVSWGWIVTFWJWKWLWOWAWBBWHEWDVTWIWENWF $.
  $}

  ${
    $d A x $.  $d R x $.  $d X x $.
    psssdm2.h1 $e |- X = dom R $.
    $( Field of a subposet.  (Contributed by Mario Carneiro,
       9-Sep-2015.) $)
    psssdm2 $p |- ( R e. PosetRel -> dom ( R i^i ( A X. A ) ) = ( X i^i A ) )
      $=
    ( vx.wal cps wcel cxp cin cdm wss dmin eqcomi dmxpid ineq12i sseqtri cv
    a1i wa wbr simpr elin2d elinel1 psref sylan2 brinxp2 syl21anbrc vex syl
    breldm eqelssd ) BFGZEBAAHZIZJZCAIZUOUPKULUOBJZUMJZIUPBUMLUQCURACUQDMAN
    OPRULEQZUPGZSZUSUSUNTZUSUOGVAUSAGZVCUSUSBTZVBVACAUSULUTUAUBZVEUTULUSCGV
    DUSCAUCUSBCDUDUEAAUSUSBUFUGUSUSUNEUHZVFUJUIUK $.
  $}

  ${
    psssdm.h1 $e |- X = dom R $.
    $( Field of a subposet.  (Contributed by FL, 19-Sep-2011.)  (Revised by
       Mario Carneiro, 9-Sep-2015.) $)
    psssdm $p |- ( ( R e. PosetRel /\ A C_ X ) -> dom ( R i^i ( A X. A ) ) = A
      )
  $=
    ( cps wcel wss cxp cin cdm psssdm2 wceq sseqin2 biimpi sylan9eq ) BEFAC
    GZBAAHIJCAIZAABCDKPQALACMNO $.
  $}

  ${
    $d R r $.  $d X r $.
    istsr.h1 $e |- X = dom R $.
    $( The predicate is a toset.  (Contributed by FL, 1-Nov-2009.)
       (Revised by Mario Carneiro, 22-Nov-2013.) $)
    istsr $p |- ( R e. TosetRel <-> ( R e. PosetRel /\ ( X X. X ) C_ ( R u. `'
      R
  ) ) ) $=
    ( vr cv cdm cxp ccnv cun wss cps ctsr wceq dmeq eqtr4di sqxpeqd uneq12d
    id cnveq sseq12d df-tsr elrab2 ) DEZFZUDGZUCUCHZIZJBBGZAAHZIZJDAKLUCAMZ
    UEUHUGUJUKUDBUKUDAFBUCANCOPUKUCAUFUIUKRUCASQTDUAUB $.
  $}

  ${
    $d R x $.  $d R y $.  $d X x $.  $d X y $.  $d x y $.
    istsr2.h1 $e |- X = dom R $.
    $( The predicate is a toset.  (Contributed by FL, 1-Nov-2009.)
       (Revised by Mario Carneiro, 22-Nov-2013.) $)
    istsr2 $p |- ( R e. TosetRel <-> ( R e. PosetRel /\ A. x e. X A. y e. X ( x
      R
  y \/ y R x ) ) ) $=
    ( ctsr wcel cps cxp ccnv cun wss wa cv wbr wo wral istsr qfto anbi2i
    bitri ) CFGCHGZDDICCJKLZMUBANZBNZCOUEUDCOPBDQADQZMCDERUCUFUBADDBCSTUA
    $.
  $}

  ${
    $d A x $.  $d A y $.  $d B y $.  $d R x $.  $d R y $.  $d X x $.
    $d X y $.  $d x y $.
    tsrlin.h1 $e |- X = dom R $.
    $( A toset is a linear order.  (Contributed by Mario Carneiro,
       9-Sep-2015.) $)
    tsrlin $p |- ( ( R e. TosetRel /\ A e. X /\ B e. X ) -> ( A R B \/ B R A )
      )
  $=
    ( vx.wal vy.tru ctsr wcel wbr wo cv wral wa cps istsr2 wceq breq1 breq2
    orbi12d simprbi rspc2v syl5com 3impib ) CHIZADIZBDIZABCJZBACJZKZUEFLZGL
    ZCJZULUKCJZKZGDMFDMZUFUGNUJUECOIUPFGCDEPUAUOUJAULCJZULACJZKFABGDDUKAQUM
    UQUNURUKAULCRUKAULCSTULBQUQUHURUIULBACSULBACRTUBUCUD $.
  $}

  ${
    tsrlemax.h1 $e |- X = dom R $.
    $( Two ways of saying a number is less than or equal to the maximum of
       two others.  (Contributed by Mario Carneiro, 9-Sep-2015.) $)
    tsrlemax $p |- ( ( R e. TosetRel /\ ( A e. X /\ B e. X /\ C e. X ) ) -> ( A
      R
  if ( B R C , C , B ) <-> ( A R B \/ A R C ) ) ) $=
    ( wbr wo wb wcel wa wceq breq2 bibi1d wi pstr 3expib syl adantr expdimp
    cif ctsr w3a olc cps cdm cxp ccnv cun wss eqid simplbi impancom impbid2
    istsr idd jaod wn orc tsrlin 3adant3r1 orcanai syldan ifbothda ) BCDGZA
    CDGZABDGZVFHZIVGVHIAVECBUAZDGZVHIDUBJZAEJZBEJZCEJZUCZKZCBCVILVFVJVHCVIA
    DMNBVILVGVJVHBVIADMNVPVEKZVFVHVFVGUDVQVGVFVFVPVGVEVFVPVGVEVFVKVGVEKVFOZ
    VOVKDUEJZVRVKVSDUFZVTUGDDUHUIUJDVTVTUKUOULZVSVGVEVFABCDPQRSTUMVQVFUPUQU
    NVPVEURZKZVGVHVGVFUSWCVGVGVFWCVGUPVPWBCBDGZVFVGOVPVEWDVKVMVNVEWDHVLBCDE
    FUTVAVBVPVFWDVGVPVFWDVGVKVFWDKVGOZVOVKVSWEWAVSVFWDVGACBDPQRSTUMVCUQUNVD
    $.
  $}

  ${
    $( A toset is a poset.  (Contributed by Mario Carneiro, 9-Sep-2015.) $)
    tsrps $p |- ( R e. TosetRel -> R e. PosetRel ) $=
    ( ctsr wcel cps cdm cxp ccnv cun wss eqid istsr simplbi ) ABCADCAEZMFAA
    GHIAMMJKL $.
  $}

  ${
    $( The converse of a toset is a toset.  (Contributed by Mario Carneiro,
       3-Sep-2015.) $)
    cnvtsr $p |- ( R e. TosetRel -> `' R e. TosetRel ) $=
    ( ctsr wcel ccnv cps crn cxp cun wss tsrps cnvps syl eqid istsr simprbi
    cdm wceq psrn sqxpeqd wrel psrel dfrel2 uneq2d eqtr2di 3sstr3d sylanbrc
    sylib uncom df-rn ) ABCZADZECZAFZUMGZUKUKDZHZIUKBCUJAECZULAJZAKLUJAPZUS
    GZAUKHZUNUPUJUQUTVAIAUSUSMZNOUJUSUMUJUQUSUMQURAUSVBRLSUJUPUKAHVAUJUOAUK
    UJATZUOAQUJUQVCURAUALAUBUGUCUKAUHUDUEUKUMAUINUF $.
  $}

  ${
    $d A x $.  $d A y $.  $d R x $.  $d R y $.  $d x y $.
    $( Any subset of a totally ordered set is totally ordered.
       (Contributed by FL, 24-Jan-2010.)  (Proof shortened by Mario
       Carneiro, 21-Nov-2013.) $)
    tsrss $p |- ( R e. TosetRel -> ( R i^i ( A X. A ) ) e. TosetRel ) $=
    ( vx.wal vy.tru cps wcel cv wbr wo cdm wral wa ctsr wi dmss ssralv mp2b
    wss wb sseli cxp cin inss1 ralimi syl inss2 ax-mp dmxpid sseqtri brinxp
    psss ancoms orbi12d syl2an ralbidva ralbiia anim12i eqid istsr2 3imtr4i
    sylib ) BEFZCGZDGZBHZVDVCBHZIZDBJZKZCVHKZLBAAUAZUBZEFZVCVDVLHZVDVCVLHZI
    ZDVLJZKZCVQKZLBMFVLMFVBVMVJVSABUKVJVGDVQKZCVQKZVSVJVICVQKZWAVLBRZVQVHRZ
    VJWBNBVKUCZVLBOZVICVQVHPQVIVTCVQWCWDVIVTNWEWFVGDVQVHPQUDUEVTVRCVQVCVQFZ
    VGVPDVQWGVCAFZVDAFZVGVPSVDVQFVQAVCVQVKJZAVLVKRVQWJRBVKUFVLVKOUGAUHUIZTV
    QAVDWKTWHWILVEVNVFVOVCVDAABUJWIWHVFVOSVDVCAABUJULUMUNUOUPVAUQCDBVHVHURU
    SCDVLVQVQURUSUT $.
  $}

  ${
$(
  @{
    @d r w x y z R @.  @d r w x y z X @.  @d r w x y z A @.
    spwval2.1 @e |- X = U. U. R @.
    @( Value of supremum under a weak ordering.  Read ` R supw A ` as "the
       ` R ` -supremum of ` A ` ".  ` U. U. R ` is the field of a relation
       ` R ` by ~ relfld .  Unlike ~ df-sup for strong orderings, the supremum
       exists iff ` R supw A ` belongs to the field.  (Contributed by NM,
       13-May-2008.)  (Revised by Mario Carneiro, 20-Nov-2013.) @)
    spwval2 @p |- ( ( R e. PosetRel /\ A e. V ) -> ( R supw A ) =
                    ( iota_ x e. X ( A. y e. A y R x /\
                      A. y e. X ( A. z e. A z R y -> x R y ) ) ) ) @=
      ( vr vw wcel cv wbr wral wi wa crio wceq cuni breq cps cspw co elex unieq
      unieqd eqtr4di ralbidv imbi12d raleqbidv anbi12d riotaeqbidv raleq imbi1d
      cvv riotabidv df-spw riotaex ovmpo sylan2 ) DFKEUAKDUOKEDUBUCBLZALZEMZBD
      NZCLZVAEMZCDNZVBVAEMZOZBGNZPZAGQZRDFUDIJEDUAUOVAVBILZMZBJLZNZVEVAVMMZCVON
      ZVBVAVMMZOZBVMSZSZNZPZAWBQVLUBVCBVONZVFCVONZVHOZBGNZPZAGQVMERZWDWIAWBGWJW
      BESZSGWJWAWKVMEUEUFHUGZWJVPWEWCWHWJVNVCBVOVAVBVMETUHWJVTWGBWBGWLWJVRWFVSV
      HWJVQVFCVOVEVAVMETUHVBVAVMETUIUJUKULVODRZWIVKAGWMWEVDWHVJVCBVODUMWMWGVIBG
      WMWFVGVHVFCVODUMUNUHUKUPJABCIUQVKAGURUSUT @.
  @}

  @{
    @d r w x y z R @.  @d r w x y X @.  @d w x y z A @.
    spwval.1 @e |- X = dom R @.
    @( Value of supremum under a weak ordering.  Read ` R supw A ` as "the
       ` R ` -supremum of ` A ` ".  ` U. U. R ` is the field of a relation
       ` R ` by ~ relfld .  Unlike ~ df-sup for strong orderings, the supremum
       exists iff ` R supw A ` belongs to the field.  (Contributed by NM,
       13-May-2008.)  (Revised by Mario Carneiro, 20-Nov-2013.) @)
    spwval @p |- ( ( R e. PosetRel /\ A e. V ) -> ( R supw A ) =
                    ( iota_ x e. X ( A. y e. A y R x /\
                      A. y e. X ( A. z e. A z R y -> x R y ) ) ) ) @=
      ( cps wcel wa cspw co cv wbr wral wi cuni crio wceq spwval2 psdmrn simpld
      eqid cdm crn eqtrid raleqdv anbi2d riotaeqbidv adantr eqtr4d ) EIJZDFJZKE
      DLMBNZANZEOBDPZCNUOEOCDPUPUOEOQZBERRZPZKZAUSSZUQURBGPZKZAGSZABCDEFUSUSUDU
      AUMVEVBTUNUMVDVAAGUSUMGEUEZUSHUMVFUSTEUFUSTEUBUCUGZUMVCUTUQUMURBGUSVGUHUI
      UJUKUL @.
  @}

  @{
    @d w x y z A @.  @d y z B @.  @d y z C @.  @d w x y z R @.  @d w x y X @.
    @d y U @.  @d y W @.
    spwmo.1 @e |- ( ph
         <-> ( A. y e. A y R x /\ A. y e. X ( A. z e. A z R y -> x R y ) ) ) @.
    @( A poset has at most one supremum.  (Contributed by NM, 13-May-2008.)
       (Revised by NM, 16-Jun-2017.) @)
    spwmo @p |- ( R e. PosetRel -> E* x e. X ph ) @=
      ( vw wcel cv wa wmo wbr wral wi weq breq1 breq2 ralbidv cps cbvralv rspcv
      wrmo wal impd im2anan9r psasym 3expib syl9 com13 exp43 com4r sylbi imp43
      imbi12d com3r imp com12 alrimivv anbi2i mobii eleq1 bitrdi imbi2d anbi12d
      an4s mo4 bitri sylibr df-rmo ) FUAJZBKZGJZALZBMZABGUDVLVNCKZVMFNZCEOZDKZV
      QFNZDEOZVMVQFNZPZCGOZLZLZIKZGJZVTWHFNZDEOZWBWHVQFNZPZCGOZLZLZLZBIQZPZIUEB
      UEZVPVLWSBIWQVLWRVNWIWFWOVLWRPZVNWILZWFWOLZXAXCVLXBWRVSWEWKWNVLXBWRPPZVSV
      TVMFNZDEOZWEWKWNXDPPPVRXECDEVQVTVMFRUBWEWKWNXFXDWEWKWNXFXDXBVLWEWKLZWNXFL
      ZLZWRXBXIVMWHFNZWHVMFNZLVLWRWIXGXJVNXHXKWIWEWKXJWDWKXJPCWHGCIQZWBWKWCXJXL
      WAWJDEVQWHVTFSTVQWHVMFSUPUCUFVNWNXFXKWMXFXKPCVMGCBQZWBXFWLXKXMWAXEDEVQVMV
      TFSTVQVMWHFSUPUCUFUGVLXJXKWRVMWHFUHUIUJUKULUMUNUOUQURVGUSUTVPWGBMWTVOWGBA
      WFVNHVAVBWGWPBIWRVNWIWFWOVMWHGVCWRVSWKWEWNWRVSVQWHFNZCEOWKWRVRXNCEVMWHVQF
      STXNWJCDEVQVTWHFRUBVDWRWDWMCGWRWCWLWBVMWHVQFRVETVFVFVHVIVJABGVKVJ @.

    @( A supremum is unique.  (Contributed by NM, 15-May-2008.) @)
    spweu @p |- ( ( R e. PosetRel /\ E. x e. X ph ) -> E! x e. X ph ) @=
      ( wrex cps wcel wreu wa wrmo spwmo anim2i reu5 sylibr ancoms ) ABGIZFJKZA
      BGLZTUAMTABGNZMUBUAUCTABCDEFGHOPABGQRS @.

    @( Property of supremum defining condition for an unordered pair.
       (Contributed by NM, 24-Jun-2008.) @)
    spwpr2 @p |- ( ( ( R e. T /\ A = { B , C } ) /\ ( B e. U /\ C e. W ) )
       -> ( ph <->
     ( ( B R x /\ C R x ) /\ A. y e. X ( ( B R y /\ C R y ) -> x R y ) ) ) ) @=
      ( cv wbr wral wi wa wcel breq1 cpr wceq wb ralprg sylan9bb imbi1d ralbidv
      raleq anbi12d adantll bitrid ) ACNZBNZHOZCEPZDNZULHOZDEPZUMULHOZQZCLPZRZH
      ISZEFGUAZUBZRFJSGKSRZRFUMHOZGUMHOZRZFULHOZGULHOZRZUSQZCLPZRZMVEVFVBVOUCVC
      VEVFRZUOVIVAVNVEUOUNCVDPVFVIUNCEVDUHUNVGVHCFGJKULFUMHTULGUMHTUDUEVPUTVMCL
      VPURVLUSVEURUQDVDPVFVLUQDEVDUHUQVJVKDFGJKUPFULHTUPGULHTUDUEUFUGUIUJUK @.
  @}

  @{
    @d x y z A @.  @d x y z R @.  @d x y X @.
    spwex.1 @e |- X = dom R @.
    spwex.2 @e |- ( ph <->
         ( A. y e. A y R x /\ A. y e. X ( A. z e. A z R y -> x R y ) ) ) @.
    @( A supremum exists iff ` R supw A ` belongs to the domain of ` R ` .
       (Contributed by NM, 15-May-2008.)  (Revised by Mario Carneiro,
       20-Nov-2013.) @)
    spwex @p |- ( ( R e. PosetRel /\ A e. V )
               -> ( E. x e. X ph <-> ( R supw A ) e. X ) ) @=
      ( cps wcel wa wreu cv wbr wral wb cvv adantr wi crio wrex cspw reubii cdm
      co dmexg eqeltrid riotaclbgBAD syl bitrid spweu reurex impbid1 spwval
      eleq1d
      ex 3bitr4d ) FKLZEGLZMZABHNZCOZBOZFPCEQDOVDFPDEQVEVDFPUACHQMZBHUBZHLZABHU
      CZFEUDUGZHLUTVCVHRVAVCVFBHNZUTVHAVFBHJUEUTHSLVKVHRUTHFUFSIFKUHUIVFBHSUJUK
      ULTUTVIVCRVAUTVIVCUTVIVCABCDEFHJUMURABHUNUOTVBVJVGHBCDEFGHIUPUQUS @.

    @( Closure of a supremum.  (Contributed by NM, 15-May-2008.)  (Revised by
       Mario Carneiro, 20-Nov-2013.) @)
    spwcl @p |- ( ( R e. PosetRel /\ A e. V /\ E. x e. X ph )
           -> ( R supw A ) e. X ) @=
      ( cps wcel wrex cspw co spwex biimp3a ) FKLEGLABHMFENOHLABCDEFGHIJPQ @.
  @}

  @{
    @d x y z A @.  @d x y z B @.  @d x y z C @.  @d x y z R @.  @d x y z X @.
    spwpr4.1 @e |- X = dom R @.
    @( Supremum of an unordered pair.  (Contributed by NM, 7-Jul-2008.)
       (Revised by Mario Carneiro, 20-Nov-2013.) @)
    spwpr4 @p |- ( ( R e. PosetRel /\ ( A R C /\ B R C ) /\
   A. x e. X ( ( A R x /\ B R x ) -> C R x ) ) -> ( R supw { A , B } ) = C ) @=
      ( vy vz wcel wa wbr cv wi wral wceq 3adant3 cvv wb syl2anc cps cspw simpl
      cpr co crn wrel psrel relelrn sylan psrn adantr eleqtrrd adantrr jca crio
     w3a simp1l prex spwval sylancl simpll brrelex1 ex anim12d syl adantlr eqid
      biid spwpr2 mpanl2 riotabidv 3simpc wreu simp1r wrex breq2 anbi12d imbi2d
      imp breq1 ralbidv rspcev 3impb 3adant1l rexbidv mpbird spweu mpbid riota2
      reubidv 3eqtrd syld3an1 ) EUAJZDFJZKZBDELZCDELZKZWNBAMZELCWTELKZDWTELZNZA
      FOZEBCUDZUBUEZDPWNWSWPXDWNWSKWNWOWNWSUCWNWQWOWRWNWQKDEUFZFWNEUGZWQDXGJEUH
      ZBDEUIUJWNFXGPWQEFGUKULUMUNUOQWPWSXDUQZXFWTHMZELAXEOIMWTELIXEOXKWTELZNAFO
      KZHFUPZBXKELZCXKELZKZXAXLNZAFOZKZHFUPZDXJWNXERJXFXNPWNWOWSXDURZBCUSHAIXEE
      RFGUTVAWPWSXNYAPXDWPWSKZXMXTHFYCWNBRJZCRJZKZXMXTSZWNWOWSVBWNWSYFWOWNWSYFW
      NXHWSYFNXIXHWQYDWRYEXHWQYDBDEVCVDXHWRYECDEVCVDVEVFVTVGWNXEXEPYFYGXEVHXMHA
      IXEBCEUARRFXMVIZVJVKTZVLQXJWSXDKZYADPZWPWSXDVMXJWOXTHFVNZYJYKSWNWOWSXDVOX
      JXMHFVNZYLXJWNXMHFVPZYMYBXJYNXTHFVPZWOWSXDYOWNWOWSXDYOXTYJHDFXKDPZXQWSXSX
      DYPXOWQXPWRXKDBEVQXKDCEVQVRYPXRXCAFYPXLXBXAXKDWTEWAVSWBVRZWCWDWEWPWSYNYOS
      XDYCXMXTHFYIWFQWGXMHAIXEEFYHWHTWPWSYMYLSXDYCXMXTHFYIWKQWIXTYJHFDYQWJTWIWL
      WM @.
  @}

  @{
    @d x A @.  @d x B @.  @d x R @.
    @( Supremum of an unordered pair of comparable elements.  (Contributed by
       NM, 7-Jul-2008.) @)
    spwpr4c @p |- ( ( R e. PosetRel /\ A R B ) -> ( R supw { A , B } ) = B ) @=
      ( vx cps wcel wbr wa cv wi cdm wral cpr cspw co wceq simpl simpr crn wrel
      psrel relelrn sylan eqid adantr eleqtrrd psref syldan rgenw a1i syl121anc
      psrn spwpr4 ) CEFZABCGZHZUNUOBBCGZADIZCGZBURCGZHUTJZDCKZLZCABMNOBPUNUOQUN
      UORUNUOBVBFUQUPBCSZVBUNCTUOBVDFCUAABCUBUCUNVBVDPUOCVBVBUDZULUEUFBCVBVEUGU
      HVCUPVADVBUSUTRUIUJDABBCVBVEUMUK @.
  @}

  @{
    @d x y A @.  @d y B @.  @d r x y R @.  @d r x y X @.
    isla.1 @e |- X = dom R @.
    @( The predicate "is a lattice" i.e. a poset in which any two elements have
       upper and lower bounds.  (Contributed by NM, 12-Jun-2008.) @)
    isla @p |- ( R e. LatRel <-> ( R e. PosetRel /\ A. x e. X A. y e. X
      ( ( R supw { x , y } ) e. X /\ ( R infw { x , y } ) e. X ) ) ) @=
      ( vr cv cpr cspw co cdm wcel cinf wa wral cps cla oveq1 eleq12d raleqbidv
      wceq dmeq eqtr4di anbi12d df-lar elrab2 ) FGZAGBGHZIJZUGKZLZUGUHMJZUJLZNZ
      BUJOZAUJOCUHIJZDLZCUHMJZDLZNZBDOZADOFCPQUGCUAZUOVAAUJDVBUJCKDUGCUBEUCZVBU
      NUTBUJDVCVBUKUQUMUSVBUIUPUJDUGCUHIRVCSVBULURUJDUGCUHMRVCSUDTTABFUEUF @.

    @( Closure of the supremum (join) of two lattice elements.  (Contributed by
       NM, 12-Jun-2008.) @)
    laspwcl @p |- ( ( R e. LatRel /\ A e. X /\ B e. X )
                -> ( R supw { A , B } ) e. X ) @=
      ( vx vy cla wcel cpr cspw co cv wral wa cps ralimi wceq oveq2d eleq1d
      cinf isla simpl adantl sylbi preq1 preq2 rspc2v mpan9 3impb ) CHIZADIZBDI
      ZCABJZKLZDIZUKCFMZGMZJZKLZDIZGDNZFDNZULUMOUPUKCPIZVACUSUALDIZOZGDNZFDNZOV
      CFGCDEUBVHVCVDVGVBFDVFVAGDVAVEUCQQUDUEVAUPCAURJZKLZDIFGABDDUQARZUTVJDVKUS
      VICKUQAURUFSTURBRZVJUODVLVIUNCKURBAUGSTUHUIUJ @.

    @( Closure of the infimum (meet) of two lattice elements.  (Contributed by
       NM, 20-Jun-2008.) @)
    lanfwcl @p |- ( ( R e. LatRel /\ A e. X /\ B e. X )
                -> ( R infw { A , B } ) e. X ) @=
      ( vx vy cla wcel cpr cinf co cv wral wa cps ralimi wceq oveq2d eleq1d
      cspw isla simpr adantl sylbi preq1 preq2 rspc2v mpan9 3impb ) CHIZADIZBDI
      ZCABJZKLZDIZUKCFMZGMZJZKLZDIZGDNZFDNZULUMOUPUKCPIZCUSUALDIZVAOZGDNZFDNZOV
      CFGCDEUBVHVCVDVGVBFDVFVAGDVEVAUCQQUDUEVAUPCAURJZKLZDIFGABDDUQARZUTVJDVKUS
      VICKUQAURUFSTURBRZVJUODVLVIUNCKURBAUGSTUHUIUJ @.
  @}

  @{
    @d x y R @.
    @( A lattice is a poset.  (Contributed by NM, 12-Jun-2008.) @)
    laps @p |- ( R e. LatRel -> R e. PosetRel ) @=
      ( vx vy cla wcel cps cv cpr cspw co cdm cinf wa wral eqid isla simplbi )
      ADEAFEABGCGHZIJAKZEARLJSEMCSNBSNBCASSOPQ @.
  @}
$)
    $( The domain of ` <_ ` is ` RR* ` .  (Contributed by FL, 2-Aug-2009.)
       (Revised by Mario Carneiro, 4-May-2015.) $)
    ledm $p |- RR* = dom <_ $=
    ( vx.wal cxr cle cdm cv wbr xrleid lerel releldmi syl ssriv cxp lerelxr
    wcel wss dmss ax-mp dmxpss sstri eqssi ) BCDZABUAAEZBNUBUBCFUBUANUBGUBU
    BCHIJKUABBLZDZBCUCOUAUDOMCUCPQBBRST $.
  $}

  ${
    $( The range of ` <_ ` is ` RR* ` .  (Contributed by FL, 2-Aug-2009.)
       (Revised by Mario Carneiro, 3-Sep-2015.) $)
    lern $p |- RR* = ran <_ $=
    ( vx.wal cxr cle crn cv wbr xrleid lerel relelrni syl ssriv cxp lerelxr
    wcel rnssi rnxpss sstri eqssi ) BCDZABSAEZBNTTCFTSNTGTTCHIJKSBBLZDBCUAM
    OBBPQR $.
  $}

  ${
    $( The field of the 'less or equal to' relationship on the extended
       real.  (Contributed by FL, 2-Aug-2009.)  (Revised by Mario Carneiro,
       4-May-2015.) $)
    lefld $p |- RR* = U. U. <_ $=
    ( cle cuni cdm crn cun cxr wrel wceq lerel relfld ax-mp ledm lern unidm
    uneq12i 3eqtr2ri ) ABBZACZADZEZFFEFAGQTHIAJKFRFSLMOFNP $.
  $}

  ${
    $d x y $.  $d x z $.  $d y z $.
    $( The "less than or equal to" relationship on the extended reals is a
       toset.  (Contributed by FL, 2-Aug-2009.)  (Revised by Mario
       Carneiro, 3-Sep-2015.) $)
    letsr $p |- <_ e. TosetRel $=
    ( vx.wal vy.tru vz cle wcel cxr wss cuni wceq cv wbr wa wal w3a lerelxr
    brel simpld simprd adantl wb ctsr cps cxp ccnv cun wrel ccom cres lerel
    cin wi adantr 3jca xrletr mpcom ax-gen gen2 cotr mpbir asymref xrletri3
    cid simpr sylan2 mpbird xrleid jca breq2 breq1 anbi12d syl5ibcom impbid
    alrimiv lefld eqcomi eleq2s mprgbir xrex xpex ssexi isps ax-mp mpbir3an
    ex cvv wo wral xrletri rgen2 qfto ledm istsr mpbir2an ) DUAEDUBEZFFUCZD
    DUDZUEGZWNDUFZDDUGDGZDWPUJVBDHHZUHIZUIWSAJZBJZDKZXCCJZDKZLZXBXEDKZUKZCM
    ZBMAMXJABXICXBFEZXCFEZXEFEZNXGXHXGXKXLXMXGXKXLXDXKXLLXFXBXCFFDOPULZQXGX
    KXLXNRXFXMXDXFXLXMXCXEFFDOPRSUMXBXCXEUNUOUPUQABCDURUSXAXDXCXBDKZLZXBXCI
    ZTZBMZAWTABDUTXSXBFWTXKXRBXKXPXQXKXPXQXKXPLXQXPXKXPVCXPXKXLXQXPTXOXLXDX
    OXLXKXCXBFFDOPQSXBXCVAVDVEWDXKXBXBDKZXTLXQXPXKXTXTXBVFZYAVGXQXTXDXTXOXB
    XCXBDVHXBXCXBDVIVJVKVLVMFWTVNVOVPVQDWEEWNWRWSXANTDWOFFVRVRVSOVTWEDWAWBW
    CWQXDXOWFZBFWGAFWGYBAFFBXBXCWHWIAFFBDWJUSDFWKWLWM $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Directed sets, nets
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend class notation with the class of directed sets. $)
    cdir $a class DirRel $.
  $}

  ${
    $( Extend class notation with the tail function for directed sets. $)
    ctail $a class tail $.
  $}

  ${
    $( Define the class of directed sets (the order relation itself is
       sometimes called a direction, and a directed set is a set equipped
       with a direction).  (Contributed by Jeff Hankins, 25-Nov-2009.) $)
    df-dir $a |- DirRel = { r | ( ( Rel r /\ ( _I |` U. U. r ) C_ r ) /\ ( ( r
      o.
  r ) C_ r /\ ( U. U. r X. U. U. r ) C_ ( `' r o. r ) ) ) } $.
  $}

  ${
    $d r x $.
    $( Define the tail function for directed sets.  (Contributed by Jeff
       Hankins, 25-Nov-2009.) $)
    df-tail $a |- tail = ( r e. DirRel |-> ( x e. U. U. r |-> ( r " { x } ) ) )
  $.
  $}

  ${
    $d A r $.  $d R r $.
    isdir.h1 $e |- A = U. U. R $.
    $( A condition for a relation to be a direction.  (Contributed by Jeff
       Hankins, 25-Nov-2009.)  (Revised by Mario Carneiro, 22-Nov-2013.) $)
    isdir $p |- ( R e. V -> ( R e. DirRel <-> ( ( Rel R /\ ( _I |` A ) C_ R )
      /\
  ( ( R o. R ) C_ R /\ ( A X. A ) C_ ( `' R o. R ) ) ) ) ) $=
    ( vr cv wrel cid cuni cres wss wa ccom cxp ccnv sseq12d anbi12d coeq12d
    cdir wceq releq unieq unieqd eqtr4di reseq2d id sqxpeqd df-dir elab2g
    cnveq ) EFZGZHUKIZIZJZUKKZLZUKUKMZUKKZUNUNNZUKOZUKMZKZLZLBGZHAJZBKZLZBB
    MZBKZAANZBOZBMZKZLZLEBSCUKBTZUQVHVDVOVPULVEUPVGUKBUAVPUOVFUKBVPUNAHVPUN
    BIZIAVPUMVQUKBUBUCDUDZUEVPUFZPQVPUSVJVCVNVPURVIUKBVPUKBUKBVSVSRVSPVPUTV
    KVBVMVPUNAVRUGVPVAVLUKBUKBUJVSRPQQEUHUI $.
  $}

  ${
    $( A direction is a relation.  (Contributed by Jeff Hankins,
       25-Nov-2009.)  (Revised by Mario Carneiro, 22-Nov-2013.) $)
    reldir $p |- ( R e. DirRel -> Rel R ) $=
    ( cdir wcel wrel cid cuni cres wss ccom cxp ccnv eqid isdir ibi simplld
    wa ) ABCZADZEAFFZGAHZAAIAHSSJAKAIHPZQRTPUAPSABSLMNO $.
  $}

  ${
    $( A direction's domain is equal to its field.  (Contributed by Jeff
       Hankins, 25-Nov-2009.)  (Revised by Mario Carneiro, 22-Nov-2013.) $)
    dirdm $p |- ( R e. DirRel -> dom R = U. U. R ) $=
    ( cdir wcel cdm cuni wss crn cun ssun1 dmrnssfld sstri cres dmresi wrel
    a1i cid ccom cxp ccnv wa eqid isdir ibi simplrd dmss eqsstrrid eqssd
    syl ) ABCZADZAEEZUJUKFUIUJUJAGZHUKUJULIAJKOUIUKPUKLZDZUJUKMUIUMAFZUNUJF
    UIANZUOAAQAFUKUKRASAQFTZUIUPUOTUQTUKABUKUAUBUCUDUMAUEUHUFUG $.
  $}

  ${
    dirref.h1 $e |- X = dom R $.
    $( A direction is reflexive.  (Contributed by Jeff Hankins,
       25-Nov-2009.)  (Revised by Mario Carneiro, 22-Nov-2013.) $)
    dirref $p |- ( ( R e. DirRel /\ A e. X ) -> A R A ) $=
    ( cdir wcel cid cres wbr cuni cdm dirdm eqtrid reseq2d wrel wss ccom wa
    cxp eqid ccnv isdir ibi simplrd eqsstrd ssbrd wceq resieq anidms mpbiri
    wb impel ) BEFZAAGCHZIZAABIACFZUMUNBAAUMUNGBJJZHZBUMCUQGUMCBKUQDBLMNUMB
    OZURBPZBBQBPUQUQSBUABQPRZUMUSUTRVARUQBEUQTUBUCUDUEUFUPUOAAUGZATUPUOVBUK
    CAAUHUIUJUL $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d C x $.  $d C y $.  $d C z $.  $d R x $.  $d R y $.  $d R z $.
    $d x y $.  $d x z $.  $d y z $.
    $( A direction is transitive.  (Contributed by Jeff Hankins,
       25-Nov-2009.)  (Revised by Mario Carneiro, 22-Nov-2013.) $)
    dirtr $p |- ( ( ( R e. DirRel /\ C e. V ) /\ ( A R B /\ B R C ) ) -> A R C
      )
  $=
    ( vx.wal vy.tru vz cdir wcel wbr wa cvv wi cv wal wss wceq wb breq12 ex
    wrel reldir brrelex1 anim12d syl w3a ccom cid cuni cres ccnv eqid isdir
    cxp ibi simprld cotr sylib 3adant3 3adant1 anbi12d 3adant2 imbi12d syl5
    spc3gv 3expia com4t mpdd imp31 an32s ) DIJZABDKZBCDKZLZCEJZACDKZVLVOVPV
    QVLVOAMJZBMJZLZVPVQNVLDUBZVOVTNDUCWAVMVRVNVSWAVMVRABDUDUAWAVNVSBCDUDUAU
    EUFVTVPVLVOVQVRVSVPVLVOVQNZNVLFOZGOZDKZWDHOZDKZLZWCWFDKZNZHPGPFPZVRVSVP
    UGWBVLDDUHDQZWKVLWAUIDUJUJZUKDQLZWLWMWMUODULDUHQZVLWNWLWOLLWMDIWMUMUNUP
    UQFGHDURUSWJWBFABGHCMMEWCARZWDBRZWFCRZUGZWHVOWIVQWSWEVMWGVNWPWQWEVMSWRW
    CAWDBDTUTWQWRWGVNSWPWDBWFCDTVAVBWPWRWIVQSWQWCAWFCDTVCVDVFVEVGVHVIVJVK
    $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d R x $.  $d R y $.  $d R z $.  $d X x $.  $d X y $.  $d X z $.
    $d x y $.  $d x z $.  $d y z $.
    dirge.h1 $e |- X = dom R $.
    $( For any two elements of a directed set, there exists a third element
       greater than or equal to both.  Note that this does not say that the
       two elements have a _least_ upper bound.  (Contributed by Jeff
       Hankins, 25-Nov-2009.)  (Revised by Mario Carneiro, 22-Nov-2013.) $)
    dirge $p |- ( ( R e. DirRel /\ A e. X /\ B e. X ) -> E. x e. X ( A R x /\ B
      R
  x ) ) $=
    ( vy.tru vz cdir wcel cv wbr wa wex cuni eleq2d wral ccom wss wceq wrex
    cdm dirdm eqtrid anbi12d cxp ccnv wrel cid cres isdir ibi simprrd codir
    eqid sylib breq1 anbi1d exbidv anbi2d rspc2v syl5com sylbid crn relelrn
    reldir sylan ex cun ssun2 dmrnssfld sstri sseqtrrid sseld adantrd ancrd
    syld eximdv df-rex imbitrrdi 3impib ) DIJZBEJZCEJZBAKZDLZCWEDLZMZAEUAZW
    BWCWDMZWHANZWIWBWJBDOOZJZCWLJZMZWKWBWCWMWDWNWBEWLBWBEDUBZWLFDUCUDZPWBEW
    LCWQPUEWBGKZWEDLZHKZWEDLZMZANZHWLQGWLQZWOWKWBWLWLUFDUGDRSZXDWBDUHZUIWLU
    JDSMZDDRDSZXEWBXGXHXEMMWLDIWLUOUKULUMGWLWLHADUNUPXCWKWFXAMZANGBCHWLWLWR
    BTZXBXIAXJWSWFXAWRBWEDUQURUSWTCTZXIWHAXKXAWGWFWTCWEDUQUTUSVAVBVCWBWKWEE
    JZWHMZANWIWBWHXMAWBWHXLWBWFXLWGWBWFWEDVDZJZXLWBWFXOWBXFWFXODVFBWEDVEVGV
    HWBXNEWEWBWLXNEXNWPXNVIWLXNWPVJDVKVLWQVMVNVQVOVPVRWHAEVSVTVQWA $.
  $}

  ${
    $( A totally ordered set is a directed set.  (Contributed by Jeff
       Hankins, 25-Nov-2009.)  (Revised by Mario Carneiro, 22-Nov-2013.) $)
    tsrdir $p |- ( A e. TosetRel -> A e. DirRel ) $=
    ( ctsr wcel cdir wrel cid cuni cres wss ccom cxp ccnv cps syl wceq eqid
    wa jca eqsstrrid eqsstrrd tsrps psrel cin inss1 eqsstrrdi pstr2 cdm crn
    psref2 psdmrn simpld sqxpeqd istsr simprbi relcoi2 cnvresid cnvss coss1
    cun relcnv relcoi1 ax-mp relcnvfld reseq2d coss2 unssd sstrd mpbir2and
    isdir ) ABCZADCAEZFAGGZHZAIZQAAJAIZVLVLKZALZAJZIZQVJVKVNVJAMCZVKAUAZAUB
    NZVJVTVNWAVTVMAVQUCAAUIAVQUDUENZRVJVOVSVJVTVOWAAUFNVJVPAUGZWDKZVRVJWDVL
    VJWDVLOZAUHVLOZVJVTWFWGQWAAUJNUKULVJWEAVQUSZVRVJVTWEWHIAWDWDPUMUNVJAVQV
    RVJAVMAJZVRVJVKWIAOWBAUONVJVMVQIWIVRIVJVMVMLZVQVLUPVJVNWJVQIWCVMAUQNSVM
    VQAURNTVJVQVQFVQGGZHZJZVRVQEWMVQOAUTVQVAVBVJWLAIWMVRIVJWLVMAVJVLWKFVJVK
    VLWKOWBAVCNVDWCTWLAVQVENSVFVGTRVLABVLPVIVH $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Chains
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    $( Extend class notation with the class of (finite) chains. $)
    cchn $a class ( .< Chain A ) $.
  $}

  ${
    $d .< c $.  $d .< n $.  $d A c $.  $d A n $.  $d c n $.
    $( Define the class of (finite) chains.  A chain is defined to be a
       sequence of objects, where each object is less than the next one in
       the sequence.  The term "chain" is usually used in order theory.  In
       the context of algebra, chains are often called "towers", for
       example for fields, or "series", for example for subgroup or
       subnormal series.  (Contributed by Thierry Arnoux, 19-Jun-2025.) $)
    df-chn $a |- ( .< Chain A ) = { c e. Word A | A. n e. ( dom c \ { 0 } ) ( c
      `
  ( n - 1 ) ) .< ( c ` n ) } $.
  $}

  ${
    $d .< c $.  $d .< n $.  $d A c $.  $d A n $.  $d C c $.  $d C n $.
    $d c n $.
    $( Property of being a chain.  (Contributed by Thierry Arnoux,
       19-Jun-2025.) $)
    ischn $p |- ( C e. ( .< Chain A ) <-> ( C e. Word A /\ A. n e. ( dom C \ {
      0
  } ) ( C ` ( n - 1 ) ) .< ( C ` n ) ) ) $=
    ( vc cv c1 cmin co cfv wbr cdm cc0 csn cdif wral cword cchn wceq fveq1
    dmeq difeq1d breq12d raleqbidv df-chn elrab2 ) DFZGHIZEFZJZUGUIJZCKZDUI
    LZMNZOZPUHBJZUGBJZCKZDBLZUNOZPEBAQACRUIBSZULURDUOUTVAUMUSUNUIBUAUBVAUJU
    PUKUQCUHUIBTUGUIBTUCUDACDEUEUF $.
  $}

  ${
    $d .< n $.  $d A n $.  $d C n $.
    chnwrd.h1 $e |- ( ph -> C e. ( .< Chain A ) ) $.
    $( A chain is an ordered sequence, i.e. a word.  (Contributed by
       Thierry Arnoux, 19-Jun-2025.) $)
    chnwrd $p |- ( ph -> C e. Word A ) $=
    ( vn cchn wcel cword cv c1 cmin co cfv wbr cdm cc0 csn cdif wral ischn
    simplbi syl ) ACBDGHZCBIHZEUDUEFJZKLMCNUFCNDOFCPQRSTBCDFUAUBUC $.
  $}

  ${
    $d .< n $.  $d A n $.  $d C n $.  $d N n $.
    chnltm1.h1 $e |- ( ph -> C e. ( .< Chain A ) ) $.
    chnltm1.h2 $e |- ( ph -> N e. ( dom C \ { 0 } ) ) $.
    $( Basic property of a chain.  (Contributed by Thierry Arnoux,
       19-Jun-2025.) $)
    chnltm1 $p |- ( ph -> ( C ` ( N - 1 ) ) .< ( C ` N ) ) $=
    ( vn cv c1 cmin co cfv wbr cdm cc0 csn cdif wceq wcel fvoveq1 wral cchn
    fveq2 breq12d cword wa ischn sylib simprd rspcdva ) AHIZJKLCMZULCMZDNZE
    JKLCMZECMZDNHCOPQRZEULESUMUPUNUQDULEJCKUAULECUDUEACBUFTZUOHURUBZACBDUCT
    USUTUGFBCDHUHUIUJGUK $.
  $}

  ${
    $d .< n $.  $d A n $.  $d C n $.  $d L n $.  $d n ph $.
    pfxchn.h1 $e |- ( ph -> C e. ( .< Chain A ) ) $.
    pfxchn.h2 $e |- ( ph -> L e. ( 0 ... ( # ` C ) ) ) $.
    $( A prefix of a chain is still a chain.  (Contributed by Thierry
       Arnoux, 19-Jun-2025.) $)
    pfxchn $p |- ( ph -> ( C prefix L ) e. ( .< Chain A ) ) $=
    ( vn co wcel c1 cmin cfv cdm cc0 syl adantr chash cfzo wceq cpfx cv wbr
    cword csn cdif wral cchn chnwrd pfxcl wa cfz cuz wss elfzuz3 3syl simpr
    fzoss2 eldifad pfxlen syl2anc eqcomd wrdfd fdmd eleqtrd sseldd eleqtrrd
    eqidd wne eldifsni eldifsnd chnltm1 elfzelzd fzossrbm1 fzom1ne1 syl3anc
    cz pfxfv 3brtr4d ralrimiva ischn sylanbrc ) ACEUAIZBUDZJZHUBZKLIZWCMZWF
    WCMZDUCZHWCNZOUEZUFZUGWCBDUHZJACWDJZWEABCDFUIZBCEUJPZAWJHWMAWFWMJZUKZWG
    CMZWFCMZWHWIDWSBCDWFACWNJWRFQWSWFCNZOWSWFOCRMZSIZXBWSOESIZXDWFWSEOXCULI
    JZXCEUMMJXEXDUNAXFWRGQZEOXCUOEOXCURUPWSWFWKXEWSWFWKWLAWRUQZUSWSXEBWCWSB
    EWCWSWCRMZEWSWOXFXIETAWOWRWPQZXGBCEUTVAVBAWEWRWQQVCVDVEZVFWSXDBCWSBXCCW
    SXCVHXJVCVDVGWSWRWFOVIZXHWFWKOVJPZVKVLWSWOXFWGXEJWHWTTXJXGWSOEKLISIZXEW
    GWSEVQJXNXEUNWSEOXCXGVMEVNPWSWFXEJZXLWGXNJXKXMWFOEVOVAVFWGEBCVRVPWSWOXF
    XOWIXATXJXGXKWFEBCVRVPVSVTBWCDHWAWB $.
  $}

  ${
    $d .< n $.  $d .< z $.  $d A n $.  $d A z $.  $d n ph $.  $d n x $.
    $d n z $.  $d ph z $.  $d x z $.
    nfchnd.h1 $e |- ( ph -> F/_ x .< ) $.
    nfchnd.h2 $e |- ( ph -> F/_ x A ) $.
    $( Bound-variable hypothesis builder for chain collection constructor.
       (Contributed by Ender Ting, 20-Jan-2026.) $)
    nfchnd $p |- ( ph -> F/_ x ( .< Chain A ) ) $=
    ( vn vz cv wral wcel wa cn0 nfcvd wss nfcv nfraldw nfxfrd nfand nfcxfrd
    cchn c1 cmin cfv wbr cdm cc0 csn cdif cword crab df-chn cab df-rab wnfc
    co nfv wnf cfzo wf wrex df-word wfn df-f wfun wceq df-fn wrel ccnv ccom
    crn cid df-fun cvv cxp df-rel dfss3f a1i nfcrd nfvd nfrexdw nfabdw nfcr
    syl nfbrd ) ABCDUAGIZUBUCUPHIZUDZWFWGUDZDUEZGWGUFZUGUHUIZJZHCUJZUKZCDGH
    ULABWOWGWNKZWMLZHUMWMHWNUNAWQBHAHUQZAWPWMBABWNUOWPBURABWNUGWFUSUPZCWGUT
    ZGMVAZHUMHCGVBAXABHWRAWTBMGAGUQZABMNWTWGWSVCZWGVKZCOZLABWSCWGVDAXCXEBXC
    WGVEZWKWSVFZLABWGWSVGAXFXGBXFWGVHZWGWGVIVJVLOZLABWGVMAXHXIBXHWGVNVNVOZO
    ZABWGVPXKWFXJKZGWGJABGWGXJGWGPGXJPVQAXLBWGGXBBWGUOABWGPVRABXJGABXJNVSQR
    RAXIBVTSRAXGBVTSRXEWFCKZGXDJABGXDCGXDPGCPVQAXMBXDGXBABXDNABCGFVSQRSRWAW
    BTBWNHWCWDAWJBWLGXBABWLNABWHWIDABWHNEABWINWEQSWBTT $.
  $}

  ${
    $d .< c $.  $d .< x $.  $d A c $.  $d A x $.  $d R c $.  $d R x $.
    $d c x $.
    $( Equality theorem for chains.  (Contributed by Ender Ting,
       17-Jan-2026.) $)
    chneq1 $p |- ( .< = R -> ( .< Chain A ) = ( R Chain A ) ) $=
    ( vx.wal vc wceq cv cmin cfv wbr cdm cc0 csn cdif wral crab cchn df-chn
    c1 co cword breq ralbidv rabbidv 3eqtr4g ) CBFZDGZSHTEGZIZUGUHIZCJZDUHK
    LMNZOZEAUAZPUIUJBJZDULOZEUNPACQABQUFUMUPEUNUFUKUODULUIUJCBUBUCUDACDERAB
    DERUE $.
  $}

  ${
    $d .< c $.  $d .< x $.  $d A c $.  $d A x $.  $d B c $.  $d B x $.
    $d c x $.
    $( Equality theorem for chains.  (Contributed by Ender Ting,
       17-Jan-2026.) $)
    chneq2 $p |- ( A = B -> ( .< Chain A ) = ( .< Chain B ) ) $=
    ( vx.wal vc wceq cv c1 cmin co cfv wbr cdm cc0 csn cdif cword crab cchn
    df-chn wral wrdeq rabeq syl 3eqtr4g ) ABFZDGZHIJEGZKUGUHKCLDUHMNOPUAZEA
    QZRZUIEBQZRZACSBCSUFUJULFUKUMFABUBUIEUJULUCUDACDETBCDETUE $.
  $}

  ${
    $( Equality theorem for chains.  (Contributed by Ender Ting,
       17-Jan-2026.) $)
    chneq12 $p |- ( ( .< = R /\ A = B ) -> ( .< Chain A ) = ( R Chain B ) ) $=
    ( wceq cchn chneq1 chneq2 sylan9eq ) DCEABEADFACFBCFACDGABCHI $.
  $}

  ${
    $d .< c $.  $d .< x $.  $d A c $.  $d A x $.  $d R c $.  $d R x $.
    $d c x $.
    $( Chains under a relation are also chains under any superset relation.
       (Contributed by Ender Ting, 20-Jan-2026.) $)
    chnrss $p |- ( .< C_ R -> ( .< Chain A ) C_ ( R Chain A ) ) $=
    ( vx.wal vc wss cchn cv cword wcel c1 cmin co cfv wbr cdm wral wa ischn
    cc0 csn cdif ssbr ralimdv anim2d 3imtr4g ssrdv ) CBFZDACGZABGZUHDHZAIJZ
    EHZKLMUKNZUMUKNZCOZEUKPTUAUBZQZRULUNUOBOZEUQQZRUKUIJUKUJJUHURUTULUHUPUS
    EUQCBUNUOUCUDUEAUKCESAUKBESUFUG $.
  $}

  ${
    $d .< c $.  $d .< x $.  $d A c $.  $d A x $.  $d B c $.  $d B x $.
    $d c x $.
    $( Chains with an alphabet are also chains with any superset alphabet.
       (Contributed by Ender Ting, 20-Jan-2026.) $)
    chndss $p |- ( A C_ B -> ( .< Chain A ) C_ ( .< Chain B ) ) $=
    ( vx.wal vc wss cchn cv cword wcel c1 cmin co cfv wbr cdm cc0 csn ischn
    wa cdif wral sswrd sseld anim1d 3imtr4g ssrdv ) ABFZDACGZBCGZUHDHZAIZJZ
    EHZKLMUKNUNUKNCOEUKPQRUAUBZTUKBIZJZUOTUKUIJUKUJJUHUMUQUOUHULUPUKABUCUDU
    EAUKCESBUKCESUFUG $.
  $}

  ${
    $( Subset theorem for chains.  (Contributed by Ender Ting,
       20-Jan-2026.) $)
    chnrdss $p |- ( ( .< C_ R /\ A C_ B ) -> ( .< Chain A ) C_ ( R Chain B ) )
      $=
    ( wss cchn chnrss chndss sstr syl2an ) DCEADFZACFZELBCFZEKMEABEACDGABCH
    KLMIJ $.
  $}

  ${
    $d .< x $.  $d A x $.
    $( Chains with a set given for range form a set.  (Contributed by Ender
       Ting, 21-Nov-2024.)  (Revised by Ender Ting, 17-Jan-2026.) $)
    chnexg $p |- ( A e. V -> ( .< Chain A ) e. _V ) $=
    ( vx.wal wcel cchn cword wss cvv wa wrdexg cv id chnwrd ssriv jctil syl
    ssexg ) ACEZABFZAGZHZUAIEZJTIESUCUBACKDTUADLZTEZAUDBUEMNOPTUAIRQ $.
  $}

  ${
    $d .< x $.  $d A x $.
    $( Empty set is an increasing chain for every range and every relation.
       (Contributed by Ender Ting, 19-Nov-2024.)  (Revised by Ender Ting,
       17-Jan-2026.) $)
    nulchn $p |- (/) e. ( .< Chain A ) $=
    ( vx.wal c0 cchn wcel cword cv c1 cmin co cfv wbr cdm cc0 csn cdif wral
    wa wrd0 wceq dm0 difeq1i 0dif eqtri rzal ax-mp pm3.2i ischn mpbir ) DAB
    EFDAGFZCHZIJKDLULDLBMZCDNZOPZQZRZSUKUQATUPDUAUQUPDUOQDUNDUOUBUCUOUDUEUM
    CUPUFUGUHADBCUIUJ $.
  $}

  ${
    $d .< n $.  $d A n $.  $d X n $.  $d n ph $.
    s1chn.h1 $e |- ( ph -> X e. A ) $.
    $( A singleton word is always a chain.  (Contributed by Thierry Arnoux,
       19-Oct-2025.) $)
    s1chn $p |- ( ph -> <" X "> e. ( .< Chain A ) ) $=
    ( vn cs1 cword wcel cv c1 cmin co cfv wbr cdm cc0 cdif wral c0 csn cchn
    s1cld ral0 s1dm difeq1i difid eqtri raleqi mpbir ischn sylanblrc ) ADGZ
    BHIFJZKLMUMNUNUMNCOZFUMPZQUAZRZSZUMBCUBIADBEUCUSUOFTSUOFUDUOFURTURUQUQR
    TUPUQUQDUEUFUQUGUHUIUJBUMCFUKUL $.
  $}

  ${
    $d .< c $.  $d .< d $.  $d .< i $.  $d .< j $.  $d .< x $.  $d A c $.
    $d A d $.  $d A i $.  $d A j $.  $d A x $.  $d C c $.  $d C i $.
    $d c d $.  $d c et $.  $d c i $.  $d c ph $.  $d c ta $.  $d c th $.
    $d c x $.  $d d i $.  $d d j $.  $d d ph $.  $d d ps $.  $d d x $.
    $d i j $.  $d i ph $.  $d i th $.  $d i x $.  $d j ph $.  $d j th $.
    $d j x $.  $d ph x $.  $d ps x $.
    chnind.h1 $e |- ( c = (/) -> ( ps <-> ch ) ) $.
    chnind.h2 $e |- ( c = d -> ( ps <-> th ) ) $.
    chnind.h3 $e |- ( c = ( d ++ <" x "> ) -> ( ps <-> ta ) ) $.
    chnind.h4 $e |- ( c = C -> ( ps <-> et ) ) $.
    chnind.h5 $e |- ( ph -> C e. ( .< Chain A ) ) $.
    chnind.h6 $e |- ( ph -> ch ) $.
    chnind.h7 $e |- ( ( ( ( ( ph /\ d e. ( .< Chain A ) ) /\ x e. A ) /\ ( d =
  (/) \/ ( lastS ` d ) .< x ) ) /\ th ) -> ta ) $.
    $( Induction over a chain.  See ~ nnind for an explanation about the
       hypotheses.  (Contributed by Thierry Arnoux, 19-Jun-2025.) $)
    chnind $p |- ( ph -> et ) $=
    ( cfv vi vj cword wcel cv c1 cmin wbr cdm cc0 csn cdif wral chnwrd cchn
    co id wa ischn sylib simprd wi c0 cs1 cconcat wceq dmeq difeq1d breq12d
    fveq1 raleqbidv anbi2d imbi12d weq adantr clsw wo simpllr simpll simplr
    simp-4l s1cld ccatdmss ssdifd sselda wb fvoveq1 fveq2 adantl rspcdv imp
    chash cfzo ad2antrr cz wss cn0 lencl syl nn0zd fzossrbm1 fzossz eldifad
    eqidd wrdfd fdmd eleqtrd sselid wne eldifsni fzo1fzo0n0 sylanbrc biimpa
    elfzom1b syl21anc ccatval1 syl3anc 3brtr3d an32s adantllr ralrimiva jca
    sseldd simp-4r wn ad5antr caddc fzonn0p1 3syl ccatws1len ad4antr eqcomd
    lsw ccatws1cl ad3antrrr eleqtrrd neqned hasheq0 ex expl biimpar syl2anc
    necon3bid eldifsnd elnnne0 fzo0end ccats1val2 eqbrtrd an42ds orrd simpr
    cn syl1111anc cbvralvw sylibr a2and wrdind syl12anc ) AIHUCZUDZAUAUEZUF
    UGUPZITZUVAITZJUHZUAIUIZUJUKZULZUMZFAHIJQUNAUQAUUTUVIAIHJUOZUDUUTUVIURQ
    HIJUAUSUTVAUUTAUVIURZFAUVBKUEZTZUVAUVLTZJUHZUAUVLUIZUVGULZUMZURZBVBAUVB
    VCTZUVAVCTZJUHZUAVCUIZUVGULZUMZURZCVBAUVBLUEZTZUVAUWGTZJUHZUAUWGUIZUVGU
    LZUMZURZDVBAUVBUWGGUEZVDZVEUPZTZUVAUWQTZJUHZUAUWQUIZUVGULZUMZURZEVBUVKF
    VBKIHLGUVLVCVFZUVSUWFBCUXEUVRUWEAUXEUVOUWBUAUVQUWDUXEUVPUWCUVGUVLVCVGVH
    UXEUVMUVTUVNUWAJUVBUVLVCVJUVAUVLVCVJVIVKVLMVMKLVNZUVSUWNBDUXFUVRUWMAUXF
    UVOUWJUAUVQUWLUXFUVPUWKUVGUVLUWGVGVHUXFUVMUWHUVNUWIJUVBUVLUWGVJUVAUVLUW
    GVJVIVKVLNVMUVLUWQVFZUVSUXDBEUXGUVRUXCAUXGUVOUWTUAUVQUXBUXGUVPUXAUVGUVL
    UWQVGVHUXGUVMUWRUVNUWSJUVBUVLUWQVJUVAUVLUWQVJVIVKVLOVMUVLIVFZUVSUVKBFUX
    HUVRUVIAUXHUVOUVEUAUVQUVHUXHUVPUVFUVGUVLIVGVHUXHUVMUVCUVNUVDJUVBUVLIVJU
    VAUVLIVJVIVKVLPVMACUWERVOUWGUUSUDZUWOHUDZURZAUWMEDUXCUXKAUXCDEVBUXKAURZ
    UXCURZDEUXMDURZAUWGUVJUDZURUXJUWGVCVFZUWGVPTZUWOJUHZVQDEUXNAUXOUXKAUXCD
    VRUXNUXIUBUEZUFUGUPZUWGTZUXSUWGTZJUHZUBUWLUMZUXOUXIUXJAUXCDWAUXLDUXCUYD
    UXLDURUXCURUYCUBUWLUXLUXCUXSUWLUDZUYCDUXLUYEUXCUYCUXLUYEURZUXCURZUXTUWQ
    TZUXSUWQTZUYAUYBJUYFUXCUYHUYIJUHZUYFUWTUYJUAUXSUXBUXLUWLUXBUXSUXLUWKUXA
    UVGUXLUWGUWPHUXIUXJAVSZUXLUWOHUXIUXJAVTZWBZWCWDWEUAUBVNZUWTUYJWFUYFUYNU
    WRUYHUWSUYIJUVAUXSUFUWQUGWGUVAUXSUWQWHVIWIWJWKUYGUXIUWPUUSUDZUXTUJUWGWL
    TZWMUPZUDUYHUYAVFUXIUXJAUYEUXCWAZUXLUYOUYEUXCUYMWNZUYGUJUYPUFUGUPZWMUPZ
    UYQUXTUYGUYPWOUDZVUAUYQWPUYGUYPUYGUXIUYPWQUDZUYRHUWGWRZWSWTZUYPXAWSUYGU
    XSWOUDZVUBUXSUFUYPWMUPUDZUXTVUAUDZUYGUYQWOUXSUJUYPXBUYGUXSUWKUYQUYGUXSU
    WKUVGUXLUYEUXCVTZXCUYGUYQHUWGUYGHUYPUWGUYGUYPXDUYRXEXFXGZXHVUEUYGUXSUYQ
    UDZUXSUJXIZVUGVUJUYGUYEVULVUIUXSUWKUJXJWSUXSUYPXKXLVUFVUBURVUGVUHUXSUYP
    XNXMXOYCHHUWGUWPUXTXPXQUYGUXIUYOVUKUYIUYBVFUYRUYSVUJHHUWGUWPUXSXPXQXRXS
    ZXTYAXSHUWGJUBUSXLYBUXIUXJAUXCDYDUXNUXPUXRUXNUXPYEZUXRUXLVUNDUXCUXRUXLV
    UNURDURZUXCURZUXQUYTUWGTZUWOJUXIUXQVUQVFUXJAVUNDUXCUWGUUSYMYFVUPUYTUWQT
    ZUYPUWQTZVUQUWOJVUOUXCVURVUSJUHZVUOUWTVUTUAUYPUXBVUOUYPUXAUJVUOUYPUJUYP
    UFYGUPZWMUPZUXAVUOUXIVUCUYPVVBUDUXIUXJAVUNDWAZVUDUYPYHYIVUOVVBHUWQVUOHV
    VAUWQVUOUWQWLTZVVAUXIVVDVVAVFUXJAVUNDHUWGUWOYJYKYLUXKUWQUUSUDAVUNDHUWGU
    WOYNYOXEXFYPVUOUXIUWGVCXIZUYPUJXIZVVCVUOUWGVCUXLVUNDVTYQUXIVVFVVEUXIUYP
    UJUWGVCUWGUUSYRUUCUUAUUBZUUDUVAUYPVFZUWTVUTWFVUOVVHUWRVURUWSVUSJUVAUYPU
    FUWQUGWGUVAUYPUWQWHVIWIWJWKVUPUXIUYOUYTUYQUDZVURVUQVFUXLUXIVUNDUXCUYKYO
    ZUXLUYOVUNDUXCUYMYOVUPUYPUULUDZVVIVUPVUCVVFVVKVUPUXIVUCVVJVUDWSVUOVVFUX
    CVVGVOUYPUUEXLUYPUUFWSHHUWGUWPUYTXPXQVUPUXIUXJUYPUYPVFVUSUWOVFVVJUXLUXJ
    VUNDUXCUYLYOVUPUYPXDUWOUYPHUWGUUGXQXRUUHUUIYSUUJUXMDUUKSUUMYSYTUXKAUXCU
    WMUXMUYDUWMUXMUYCUBUWLVUMYAUWJUYCUAUWLUBUYNUWHUYAUWIUYBJUVAUXSUFUWGUGWG
    UVAUXSUWGWHVIUUNUUOYTUUPUUQWKUUR $.
  $}

  ${
    $d .< c $.  $d .< d $.  $d .< i $.  $d .< j $.  $d .< x $.  $d A c $.
    $d A d $.  $d A i $.  $d A j $.  $d A x $.  $d C c $.  $d C d $.
    $d C i $.  $d C j $.  $d C x $.  $d I i $.  $d c d $.  $d c i $.
    $d c j $.  $d c ph $.  $d c x $.  $d d i $.  $d d j $.  $d d ph $.
    $d d x $.  $d i j $.  $d i ph $.  $d i x $.  $d j ph $.  $d j x $.
    $d ph x $.
    chnub.h1 $e |- ( ph -> .< Po A ) $.
    chnub.h2 $e |- ( ph -> C e. ( .< Chain A ) ) $.
    chnub.h3 $e |- ( ph -> I e. ( 0 ..^ ( ( # ` C ) - 1 ) ) ) $.
    $( In a chain, the last element is an upper bound.  (Contributed by
       Thierry Arnoux, 19-Jun-2025.) $)
    chnub $p |- ( ph -> ( C ` I ) .< ( lastS ` C ) ) $=
    ( vi cfv wbr cc0 c1 cmin co cfzo wceq fveq2 c0 wcel vc vd vj clsw chash
    vx.wal cv breq1d wral cs1 cconcat oveq1d oveq2d fveq1 breq12d raleqbidv
    cbvralvw bitrid ral0 cle hash0 oveq1i cneg df-neg neg1rr neg1lt0 ltleii
    0re eqbrtrri eqbrtri cz wb 0z eqeltri 1z zsubcl mp2an fzon raleqi mpbir
    mpbi a1i cchn wa caddc cword simp-6r chnwrd ccatws1len syl simpr fveq2d
    wo eqtrdi 0p1e1 3eqtrd 1m1e0 fzo0 simplr pm2.21ddne wne wpo w3a ad7antr
    ne0d adantr simp-5r ccatws1cl syl2anc cuz wss lencl nn0zd 1zzd peano2zd
    cn0 zsubcld zred hasheq0 necon3bid biimpar elnnne0 sylanbrc nnred ltm1d
    cn ltp1d lttrd ltled eluz2 syl3anbrc eleqtrrd wrdsymbcl lswcl lswccats1
    fzoss2 sselda eleqtrd simp-4r rspcdva 3jca nncnd 1cnd pncand ccats1val1
    eqeltrd eqtrd eqbrtrd neneqd orcnd breqtrrd potr syl22anc s1cld fzo0end
    imp ccatval1 syl3anc lsw 3eqtr4d 3brtr4d csn fveq2i eqtr4i fzosplitsnm1
    cun nnuz eleqtrrdi sylancr elunsn mpjaodan pm2.61dane ralrimiva chnind
    ibi ) AIUGZCJZCUDJZDKZECJZUVRDKILCUEJZMNOZPOZEUVPEQUVQUVTUVRDUVPECRUHAU
    VPUAUGZJZUWDUDJZDKZILUWDUEJZMNOZPOZUIZUVPSJZSUDJZDKZILSUEJZMNOZPOZUIZUV
    PUBUGZJZUWSUDJZDKZILUWSUEJZMNOZPOZUIZUCUGZUWSUFUGZUJZUKOZJZUXJUDJZDKZUC
    LUXJUEJZMNOZPOZUIZUVSIUWCUIUFBCDUAUBUWDSQZUWGUWNIUWJUWQUXRUWIUWPLPUXRUW
    HUWOMNUWDSUERULUMUXRUWEUWLUWFUWMDUVPUWDSUNUWDSUDRUOUPUWDUWSQZUWGUXBIUWJ
    UXEUXSUWIUXDLPUXSUWHUXCMNUWDUWSUERULUMUXSUWEUWTUWFUXADUVPUWDUWSUNUWDUWS
    UDRUOUPUWKUXGUWDJZUWFDKZUCUWJUIUWDUXJQZUXQUWGUYAIUWJUCUVPUXGQZUWEUXTUWF
    DUVPUXGUWDRUHUQUYBUYAUXMUCUWJUXPUYBUWIUXOLPUYBUWHUXNMNUWDUXJUERULUMUYBU
    XTUXKUWFUXLDUXGUWDUXJUNUWDUXJUDRUOUPURUWDCQZUWGUVSIUWJUWCUYDUWIUWBLPUYD
    UWHUWAMNUWDCUERULUMUYDUWEUVQUWFUVRDUVPUWDCUNUWDCUDRUOUPGUWRAUWRUWNISUIU
    WNIUSUWNIUWQSUWPLUTKZUWQSQZUWPLMNOZLUTUWOLMNVAVBMVCZUYGLUTMVDUYHLVEVHVF
    VGVIVJLVKTZUWPVKTZUYEUYFVLVMUWOVKTMVKTUYJUWOLVKVAVMVNVOUWOMVPVQLUWPVRVQ
    WAVSVTWBAUWSBDWCTZWDZUXHBTZWDZUWSSQZUXAUXHDKZWMZWDZUXFWDZUXMUCUXPUYSUXG
    UXPTZWDZUXMUWSSVUAUYOWDZUXMUXPSVUBUXPLLPOSVUBUXOLLPVUBUXOMMNOLVUBUXNMMN
    VUBUXNUXCMWEOZLMWEOZMVUBUWSBWFZTZUXNVUCQZVUBBUWSDAUYKUYMUYQUXFUYTUYOWGW
    HBUWSUXHWIZWJVUBUXCLMWEVUBUXCUWOLVUBUWSSUEVUAUYOWKWLVAWNULVUDMQVUBWOWBW
    PULWQWNUMLWRWNVUBUXPUXGUYSUYTUYOWSXEWTVUAUWSSXAZWDZUXGUXETZUXMUXGUXDQZV
    UJVUKWDZBDXBZUXKBTZUXABTZUXLBTZXCZUXKUXADKZUXAUXLDKZUXMAVUNUYKUYMUYQUXF
    UYTVUIVUKFXDVUMVUOVUPVUQVUMUXJVUETZUXGLUXNPOZTVUOVUMVUFUYMVVAVUJVUFVUKV
    UJBUWSDAUYKUYMUYQUXFUYTVUIWGWHZXFZVUJUYMVUKUYLUYMUYQUXFUYTVUIXGZXFZBUWS
    UXHXHXIVUMUXGLVUCPOZVVBVUJUXEVVGUXGVUJVUCUXDXJJTZUXEVVGXKVUJUXDVKTVUCVK
    TUXDVUCUTKVVHVUJUXCMVUJUXCVUJVUFUXCXPTZVVCBUWSXLWJZXMZVUJXNXQZVUJUXCVVK
    XOZVUJUXDVUCVUJUXDVVLXRZVUJVUCVVMXRZVUJUXDUXCVUCVVNVUJUXCVUJVVIUXCLXAZU
    XCYFTZVVJVUJVUFVUIVVPVVCVUAVUIWKZVUFVVPVUIVUFUXCLUWSSUWSVUEXSXTYAXIUXCY
    BYCZYDZVVOVUJUXCVVTYEVUJUXCVVTYGYHYIUXDVUCYJYKUXDLVUCYPWJYQVUMUXNVUCLPV
    UMVUFVUGVVDVUHWJUMYLUXGBUXJYMXIVUMVUFVUIVUPVVDVUAVUIVUKWSBUWSYNXIVUMUXL
    UXHBVUJUXLUXHQZVUKVUJVUFUYMVWAVVCVVEUXHBUWSYOXIZXFZVVFUUFUUAVUMUXKUXGUW
    SJZUXADVUMVUFUXGLUXCPOZTZUXKVWDQVVDVUJVWFVUKVUJUXGUXPVWEUYSUYTVUIWSVUJU
    XOUXCLPVUJUXOVUCMNOZUXCVUJVUFUXOVWGQVVCVUFUXNVUCMNVUHULWJVUJUXCMVUJUXCV
    VSUUBVUJUUCUUDUUGUMYRZXFUXHUXGBUWSUUEXIVUMUXBVWDUXADKIUXEUXGUYCUWTVWDUX
    ADUVPUXGUWSRUHUYRUXFUYTVUIVUKYSVUJVUKWKYTUUHVUMUXAUXHUXLDVUJUYPVUKVUJUY
    OUYPUYNUYQUXFUYTVUIYSVUJUWSSVVRUUIUUJZXFVWCUUKVUNVURWDVUSVUTWDUXMBUXKUX
    AUXLDUULUUPUUMVUJVULWDZUXAUXHUXKUXLDVUJUYPVULVWIXFVWJUXDUXJJZUXDUWSJZUX
    KUXAVWJVUFUXIVUETUXDVWETZVWKVWLQVUJVUFVULVVCXFZVWJUXHBUYLUYMUYQUXFUYTVU
    IVULWGUUNVWJVVQVWMVUJVVQVULVVSXFUXCUUOWJBBUWSUXIUXDUUQUURVWJUXGUXDUXJVU
    JVULWKWLVWJVUFUXAVWLQVWNUWSVUEUUSWJUUTVUJVWAVULVWBXFUVAVUJUXGUXEUXDUVBU
    VFZTZVUKVULWMZVUJUXGVWEVWOVWHVUJUYIUXCVUDXJJZTVWEVWOQVMVUJUXCYFVWRVVSVW
    RMXJJYFVUDMXJWOUVCUVGUVDUVHLUXCUVEUVIYRVWPVWQUXGUXEUXDVWOUVJUVOWJUVKUVL
    UVMUVNHYT $.
  $}

  ${
    chnlt.h1 $e |- ( ph -> .< Po A ) $.
    chnlt.h2 $e |- ( ph -> C e. ( .< Chain A ) ) $.
    chnlt.h3 $e |- ( ph -> J e. ( 0 ..^ ( # ` C ) ) ) $.
    chnlt.h4 $e |- ( ph -> I e. ( 0 ..^ J ) ) $.
    $( Compare any two elements in a chain.  (Contributed by Thierry
       Arnoux, 19-Jun-2025.) $)
    chnlt $p |- ( ph -> ( C ` I ) .< ( C ` J ) ) $=
    ( c1 co cfv cc0 cfzo wcel syl wceq syl2anc cn0 caddc cpfx chash fzofzp1
    clsw cfz pfxchn cmin cz fzossz sselid zcnd cword chnwrd pfxlen mvrraddd
    1cnd oveq2d eleqtrrd chnub wss fzo0ssnn0 fzossfzop1 pfxfv syl3anc lencl
    sseldd fz0add1fz1 pfxfvlsw pncand fveq2d eqtrd 3brtr3d ) AECFKUALZUBLZM
    ZVOUEMZECMZFCMZDABVODEGABCDVNHAFNCUCMZOLZPZVNNVTUFLPZINVTFUDQZUGAENFOLZ
    NVOUCMZKUHLZOLJAWGFNOAWFFKAFAWAUIFNVTUJIUKULZAUQZACBUMPZWCWFVNRABCDHUNZ
    WDBCVNUOSUPURUSUTAWJWCENVNOLZPVPVRRWKWDAWEWLEAFTPWEWLVAAWATFVTVBIUKFVCQ
    JVGEVNBCVDVEAVQVNKUHLZCMZVSAWJVNKVTUFLPZVQWNRWKAVTTPZWBWOAWJWPWKBCVFQIV
    TFVHSVNBCVISAWMFCAFKWHWIVJVKVLVM $.
  $}

  ${
    $d .< i $.  $d .< j $.  $d .< n $.  $d .< x $.  $d .< y $.  $d A i $.
    $d A j $.  $d A n $.  $d A x $.  $d A y $.  $d C i $.  $d C j $.
    $d C n $.  $d C x $.  $d C y $.  $d i j $.  $d i n $.  $d i x $.
    $d i y $.  $d j n $.  $d j x $.  $d j y $.  $d x y $.
    $( A chain induces a total order.  (Contributed by Thierry Arnoux,
       19-Jun-2025.) $)
    chnso $p |- ( ( .< Po A /\ C e. ( .< Chain A ) ) -> .< Or ran C ) $=
    ( vn vi vj wcel wa cc0 cfv cfzo co cv wbr wceq cz simp-4r simplr adantr
    simpr vx.wal vy.tru wpo cchn crn wss chash eqidd cword c1 cmin cdm cdif
    csn wral ischn bilani simpld wrdfd frnd poss sylc w3o clt fzossz sselid
    simpl zred lttri4d simp-8l simp-8r simpllr cuz elfzouz elfzo2 syl3anbrc
    ad5antlr 3brtr3d ex fveq2d 3eqtr3d ad3antlr 3orim123d mpd wfn wrex ffnd
    chnlt ad4antr fvelrnb biimpa syl2anc rexlimddv2 ad2antrr anasss issod ) AC
    UCZBACUDGZHZUABUEZUBCWSWTAUFWQWTCUCWSIBUGJZKLZABWSAXABWSXAUHWSBAUIGZDMZ
    UJUKLBJXDBJCNDBULIUNUMUOZWRXCXEHWQABCDUPUQURUSZUTWQWRVGWTACVAVBWSUAMZWT
    GZUBMZWTGZXGXICNZXGXIOZXIXGCNZVCZWSXHHZXJHZEMZBJZXGOZXNEXBXPXQXBGZHZXSH
    ZFMZBJZXIOZXNFXBYBYCXBGZHZYEHZXQYCVDNZXQYCOZYCXQVDNZVCXNYHXQYCYHXQYHXBP
    XQIXAVEZXPXTXSYFYEQZVFZVHYHYCYHXBPYCYLYBYFYERVFZVHVIYHYIXKYJXLYKXMYHYIX
    KYHYIHZXRYDXGXICYPABCXQYCWQWRXHXJXTXSYFYEYIVJWQWRXHXJXTXSYFYEYIVKYBYFYE
    YIVLYPXQIVMJZGZYCPGZYIXQIYCKLGXTYRXPXSYFYEYIXQIXAVNVQYHYSYIYOSYHYITXQIY
    CVOVPWHYAXSYFYEYIQYGYEYIRVRVSYHYJXLYHYJHZXRYDXGXIYTXQYCBYHYJTVTYAXSYFYE
    YJQYGYEYJRWAVSYHYKXMYHYKHZYDXRXIXGCUUAABCYCXQWQWRXHXJXTXSYFYEYKVJWQWRXH
    XJXTXSYFYEYKVKYHXTYKYMSUUAYCYQGZXQPGZYKYCIXQKLGYFUUBYBYEYKYCIXAVNWBYHUU
    CYKYNSYHYKTYCIXQVOVPWHYGYEYKRYAXSYFYEYKQVRVSWCWDYBBXBWEZXJYEFXBWFZWSUUD
    XHXJXTXSWSXBABXFWGZWIXOXJXTXSVLUUDXJUUEFXBXIBWJWKWLWMXPUUDXHXSEXBWFZWSU
    UDXHXJUUFWNWSXHXJRUUDXHUUGEXBXGBWJWKWLWMWOWP $.
  $}

  ${
    $d .< n $.  $d A n $.  $d T n $.  $d X n $.  $d n ph $.
    chnccats1.h1 $e |- ( ph -> X e. A ) $.
    chnccats1.h2 $e |- ( ph -> T e. ( .< Chain A ) ) $.
    chnccats1.h3 $e |- ( ph -> ( T = (/) \/ ( lastS ` T ) .< X ) ) $.
    $( Extend a chain with a single element.  (Contributed by Thierry
       Arnoux, 19-Oct-2025.) $)
    chnccats1 $p |- ( ph -> ( T ++ <" X "> ) e. ( .< Chain A ) ) $=
    ( vn co wcel c1 cfv cc0 cdif wa wceq adantr syl c0 cs1 cconcat cword cv
    cmin wbr cdm csn wral cchn chnwrd s1cld ccatcl syl2anc chash cfzo eqidd
    wrdfd fdmd difeq1d eleq2d biimpar ischn sylib simprd r19.21bi simpr cn0
    syldan lencl elfzodif0 ccats1val1 eldifad 3brtr4d clsw noel fveq2 hash0
    adantlr eqtrdi adantl sneqd difid mtbiri pm2.21dd elsnd oveq1d ad2antrr
    fveq2d cn eqeltrrd eldifbd eldifd eleqtrrdi fzo0end eqeltrd lsw 3eqtr4d
    dfn2 ccats1val2 syl3anc eqtrd wo mpjaodan caddc ccatws1len eqcomd nn0uz
    cun cuz eleqtrdi fzosplitsn difundir biimpa elun ralrimiva sylanbrc ) A
    DEUAZUBJZBUCZKZIUDZLUEJZXSMZYBXSMZCUFZIXSUGZNUHZOZUIXSBCUJZKADXTKZXRXTK
    YAABDCGUKZAEBFULBDXRUMUNZAYFIYIAYBYIKZPZYBNDUOMZUPJZYHOZKZYFYBYPUHZYHOZ
    KZAYSYFYNAYSPZYCDMZYBDMZYDYECAYSYBDUGZYHOZKZUUDUUECUFZAUUHYSAUUGYRYBAUU
    FYQYHAYQBDABYPDAYPUQYLURUSUTVAVBAUUIIUUGAYKUUIIUUGUIZADYJKYKUUJPGBDCIVC
    VDVEVFVIUUCYKYCYQKZYDUUDQZAYKYSYLRZUUCYBYPAYSVGZUUCYKYPVHKZUUMBDVJZSVKE
    YCBDVLZUNUUCYKYBYQKYEUUEQUUMUUCYBYQYHUUNVMEYBBDVLUNVNVSAUUBYFYNAUUBPZDT
    QZYFDVOMZECUFZUURUUSPZUUBYFUURUUBUUSAUUBVGZRUVBUUBYBTKYBVPUVBUUATYBUVBU
    UAYHYHOTUVBYTYHYHUVBYPNUUSYPNQUURUUSYPTUOMNDTUOVQVRVTWAWBUTYHWCVTVAWDWE
    UURUVAPZUUTEYDYECUURUVAVGUVDUUDYPLUEJZDMZYDUUTUVDYCUVEDUURYCUVEQUVAUURY
    BYPLUEUURYBYPUURYBYTYHUVCVMWFZWGZRWIUVDYKUUKUULAYKUUBUVAYLWHZUURUUKUVAU
    URYCUVEYQUVHUURYPWJKUVEYQKUURYPVHYHOWJUURYPVHYHUURYKUUOAYKUUBYLRUUPSUUR
    YPYTYHUURYBYPUUAUVGUVCWKWLWMWSWNYPWOSWPRUUQUNUVDYKUUTUVFQUVIDXTWQSWRUVD
    YEYPXSMZEUVDYBYPXSUURYBYPQUVAUVGRWIUVDYKEBKZYPYPQUVJEQUVIAUVKUUBUVAFWHU
    VDYPUQEYPBDWTXAXBVNAUUSUVAXCUUBHRXDVSYOYBYRUUAXIZKZYSUUBXCAYNUVMAYIUVLY
    BAYIYQYTXIZYHOUVLAYGUVNYHAYGNYPLXEJZUPJZUVNAUVPBXSABUVOXSAXSUOMZUVOAYKU
    VQUVOQYLBDEXFSXGYMURUSAYPNXJMZKUVPUVNQAYPVHUVRAYKUUOYLUUPSXHXKNYPXLSXBU
    TYQYTYHXMVTVAXNYBYRUUAXOVDXDXPBXSCIVCXQ $.
  $}

  ${
    $d .< n $.  $d A n $.  $d T n $.  $d U n $.  $d n ph $.
    chnccat.h1 $e |- ( ph -> T e. ( .< Chain A ) ) $.
    chnccat.h2 $e |- ( ph -> U e. ( .< Chain A ) ) $.
    chnccat.h3 $e |- ( ph -> ( T = (/) \/ U = (/) \/ ( lastS ` T ) .< ( U ` 0 )
      )
  ) $.
    $( Concatenate two chains.  (Contributed by Ender Ting,
       20-Jan-2026.) $)
    chnccat $p |- ( ph -> ( T ++ U ) e. ( .< Chain A ) ) $=
    ( co wcel c1 cfv cc0 cdif wa wceq adantr adantl syl c0 vn cconcat cword
    cmin wbr cdm csn wral cchn chnwrd ccatcl syl2anc chash cfzo caddc eqidd
    cv cpr wrdfd difeq1d eleq2d biimpar wss snsspr1 sscon ax-mp sseli ischn
    fdmd sylib simprd r19.21bi sylan2 syldan cn0 elfzodif0 ccatval1 syl3anc
    lencl simpr eldifad 3brtr4d adantlr clsw fveq2 hash0 eqtrdi sneqd difpr
    noel difid difeq1i 3eqtri mtbiri pm2.21dd eldifi elsnd ad2antlr cvv vex
    0dif wn eldifn oveq2d cc 3syl eqtrd preq2d oveq1d eldifd fveq2d wne jca
    cn ex sylanbrc sylibr w3a eqcomd 3ad2ant1 w3o mpjao3dan cz zcn 1cnd cle
    nn0z necomd zred wb mpbid cr ccatval2 wo eldif simplrr jctird imbitrrdi
    clt idd a1i nn0cn addridd neleqtrd nelpr2 pm2.21ddne eqeltrrd eleqtrrdi
    eldifbd dfn2 fzo0end eqeltrd eqtr4d prid2g addrid eleqtrrd snssd ssdif0
    lsw nel02 mt2d neqned elnnne0 lbfzo0 addlid ccatval3 elfzoelz fzosubel3
    sub32d simpl eldifsni subne0d chnltm1 eqbrtrd elfzole1 biimpri necon3bi
    nelsn velsn simp1r simp1l simp2 simp3 leneltd simp1 ancomd zltp1le 1red
    peano2re lesub1d pncand bitrd peano2rem zaddcld ltm1d elfzolt2 peano2zm
    breq1d lttrd elfzo mpbir2and ccatlen fzonel difsn eqtr4di bitrdi exmidd
    mtoi orcd jctild orim12d mpd anim1ci adantrr fzospliti mpjaodan sylbida
    olcd 3orass ralrimiva ) ADEUBIZBUCZJZUAUQZKUDIZUYALZUYDUYALZCUEZUAUYAUF
    ZMUGZNZUHUYABCUIZJADUYBJZEUYBJZUYCABDCFUJZABECGUJZBDEUKULZAUYHUAUYKAUYD
    UYKJZOZUYDMDUMLZUNIZMUYTEUMLZUOIZURZNZJZUYHUYDUYTUGZVUDNZJZUYDUYTVUCUNI
    ZVUGNZVUDNJZAVUFUYHUYRAVUFOZUYEDLZUYDDLZUYFUYGCAVUFUYDDUFZVUDNZJZVUNVUO
    CUEZAVURVUFAVUQVUEUYDAVUPVUAVUDAVUABDABUYTDAUYTUPUYOUSVIUTVAVBVURAUYDVU
    PUYJNZJVUSVUQVUTUYDUYJVUDVCZVUQVUTVCMVUCVDZUYJVUDVUPVEVFVGAVUSUAVUTAUYM
    VUSUAVUTUHZADUYLJUYMVVCOFBDCUAVHVJVKVLVMVNVUMUYMUYNUYEVUAJZUYFVUNPZAUYM
    VUFUYOQZAUYNVUFUYPQZVUMUYDUYTVUFUYDVUAUYJNZJAVUEVVHUYDVVAVUEVVHVCVVBUYJ
    VUDVUAVEVFVGRAUYTVOJZVUFAUYMVVIUYOBDVSZSQVPBBDEUYEVQZVRVUMUYMUYNUYDVUAJ
    ZUYGVUOPVVFVVGVUMUYDVUAVUDAVUFVTWABBDEUYDVQVRWBWCAVUIUYHUYRAVUIOZDTPZUY
    HETPZDWDLZMELZCUEZVVMVVNOZVUIUYHVVMVUIVVNAVUIVTZQVVSVUIUYDTJUYDWJVVSVUH
    TUYDVVSVUHUYJVUDNZTVVSVUGUYJVUDVVSUYTMVVNUYTMPVVMVVNUYTTUMLZMDTUMWEWFWG
    RWHUTVWAUYJUYJNZVUCUGZNTVWDNTUYJMVUCWIVWCTVWDUYJWKWLVWDXAWMWGVAWNWOVVMV
    VOOZUYHUYDUYTVUIUYDUYTPZAVVOVUIUYDUYTUYDVUGVUDWPWQZWRVWEUYDMUYTWSUYDWSJ
    VWEUAWTUUAVWEVUDMUYTURZUYDVUIUYDVUDJXBZAVVOUYDVUGVUDXCWRVWEVUCUYTMVWEVU
    CUYTMUOIZUYTVWEVUBMUYTUOVVOVUBMPZVVMVVOVUBVWBMETUMWEWFWGRXDVWEUYTVVMUYT
    XEJZVVOAVWLVUIAUYMVVIVWLUYOVVJUYTUUBZXFZQQUUCXGXHUUDUUEUUFVVMVVROZVVPVV
    QUYFUYGCVVMVVRVTVWOUYFVUNVVPVWOUYMUYNVVDVVEVVMUYMVVRAUYMVUIUYOQZQZVVMUY
    NVVRAUYNVUIUYPQQZVVMVVDVVRVVMUYEUYTKUDIZVUAVVMUYDUYTKUDVVMUYDUYTVVMUYDV
    UGVUDVVTWAWQZXIVVMUYTXNJVWSVUAJVVMUYTVOUYJNXNVVMUYTVOUYJVVMUYMVVIVWPVVJ
    SVUIUYTUYJJXBAVUIUYTVUGUYJVUIUYDUYTVUGUYJNZVWGVUHVXAUYDVVAVUHVXAVCVVBUY
    JVUDVUGVEVFVGUUGUUIRXJUUJUUHUYTUUKSUULQVVKVRVVMVUNVVPPVVRVVMVUNVWSDLZVV
    PVVMUYEVWSDVUIUYEVWSPAVUIUYDUYTKUDVWGXIRXKVVMUYMVVPVXBPVWPDUYBUUSSUUMQX
    GVWOUYGUYTUYALZVVQVWOUYDUYTUYAVVMVWFVVRVWTQXKVWOUYMUYNMMVUBUNIZJZVXCVVQ
    PVWQVWRVWOVUBXNJZVXEVVMVXFVVRVVMVUBVOJZVUBMXLVXFAVXGVUIAUYNVXGUYPBEVSZS
    QVVMVUBMVVMVWKVUIVVTVVMVWKVUIXBZVVMVWKOZVWLVWKOZVUHTPZVXIVXJVWLVWKVXJUY
    MVVIVWLVVMUYMVWKVWPQVVJVWMXFVVMVWKVTXMVXKVUGVUDVCVXLVXKUYTVUDVXKUYTVWHV
    UDVWLUYTVWHJVWKMUYTXEUUNQVXKVUCUYTMVXKVUCVWJUYTVXKVUBMUYTUOVWLVWKVTXDVW
    LVWJUYTPVWKUYTUUOQXGXHUUPUUQVUGVUDUURVJVUHUYDUUTXFXOUVAUVBVUBUVCXPQVUBU
    VDXQUYMUYNVXEXRVXCMUYTUOIZUYALZVVQUYMUYNVXCVXNPZVXEUYMVVIVWLVXOVVJVWMVW
    LUYTVXMUYAVWLVXMUYTUYTUVEXSXKXFXTBDEMUVFXGVRXGWBAVVNVVOVVRYAVUIHQYBWCAV
    ULUYHUYRAVULOZUYEUYTUDIZELZUYDUYTUDIZELZUYFUYGCVXPVXRVXSKUDIZELVXTCVXPV
    XQVYAEVXPUYDKUYTVXPVULUYDYCJZUYDXEJZAVULVTZVULUYDVUJJZVYBVULUYDVUJVUGUY
    DVUKVUDWPZWAZUYDUYTVUCUVGZSUYDYDZXFVXPYEAVWLVULVWNQUVIXKVXPBECVXSAEUYLJ
    VULGQAVULVXSVXDUYJNZJZVXSEUFZUYJNZJZVXPVXSVXDUYJVXPVYEVUBYCJZVXSVXDJVUL
    VYEAVYGRZAVYOVULAUYNVXGVYOUYPVXHVUBYGXFZQUYDUYTVUBUVHULVXPAUYDVUKJZOZVX
    SMXLVXSUYJJXBVXPAVYRAVULUVJVXPUYDVUKVUDVYDWAXMVYSUYDUYTVYRVYCAVYRVYEVYB
    VYCUYDVUJVUGWPZVYHVYIXFRAVWLVYRVWNQVYRUYDUYTXLAUYDVUJUYTUVKRUVLVXSMUVRX
    FXJAVYNVYKAVYMVYJVXSAVYLVXDUYJAVXDBEABVUBEAVUBUPUYPUSVIUTVAVBVNUVMUVNVX
    PUYMUYNUYEVUJJZUYFVXRPAUYMVULUYOQZAUYNVULUYPQZVULAVYRWUAVYFVYSWUAUYTUYE
    YFUEZUYEVUCYSUEZVYSVYBUYTYCJZOZUYTUYDYFUEZUYTUYDXLZWUDVYSVYBWUFVYRVYBAV
    YRVYEVYBVYTVYHSRZAWUFVYRAUYMVVIWUFUYOVVJUYTYGXFZQZXMVYRWUHAVYRVYEWUHVYT
    UYDUYTVUCUVOSRVYRWUIAVYRUYDVUGJZXBZWUIUYDVUJVUGXCWUNUYDUYTWUMUYDUYTWUMV
    WFUAUYTUVSUVPUVQYHSRWUGWUHWUIXRZUYTKUOIZUYDYFUEZWUDWUOUYTUYDYSUEZWUQWUO
    UYTUYDWUOUYTVYBWUFWUHWUIUVTYIZWUOUYDVYBWUFWUHWUIUWAYIZWUGWUHWUIUWBWUOUY
    TUYDWUGWUHWUIUWCYHUWDWUOWUFVYBOWURWUQYJWUOVYBWUFWUGWUHWUIUWEUWFUYTUYDUW
    GSYKWUOWUQWUPKUDIZUYEYFUEWUDWUOWUPUYDKWUOUYTYLJWUPYLJWUSUYTUWISWUTWUOUW
    HUWJWUOWVAUYTUYEYFWUGWUHWVAUYTPZWUIWUFWVBVYBWUFUYTKUYTYDWUFYEUWKRXTUWRU
    WLYKVRVYSUYEUYDVUCVYSUYDYLJUYEYLJVYSUYDWUJYIZUYDUWMSWVCVYSVUCAVUCYCJZVY
    RAUYTVUBWUKVYQUWNQZYIVYSUYDWVCUWOVYRUYDVUCYSUEZAVYRVYEWVFVYTUYDUYTVUCUW
    PSRUWSVYSUYEYCJZWUFWVDWUAWUDWUEOYJVYSVYBWVGWUJUYDUWQSWULWVEUYEUYTVUCUWT
    VRUXAVMBDEUYEYMVRVXPUYMUYNVYEUYGVXTPWUBWUCVYPBDEUYDYMVRWBWCUYSVUFVUIVUL
    YNZYNZVUFVUIVULYAAUYRUYDMVUCUNIZJZVWIOZWVIAUYRUYDWVJVUDNZJWVLAUYKWVMUYD
    AUYKWVJUYJNZWVMAUYIWVJUYJAWVJBUYAABVUCUYAAUYAUMLZVUCAUYMUYNWVOVUCPUYOUY
    PBBDEUXBULXSUYQUSVIUTAWVNWVNVWDNZWVMAVUCWVNJZXBZWVNWVPPAWVQVUCWVJJZMVUC
    UXCAWVQWVSAWVQOVUCWVJUYJAWVQVTWAXOUXHWVRWVPWVNVUCWVNUXDXSSWVJMVUCWIUXEX
    GVAUYDWVJVUDYOUXFAWVLOZVVLWVIVYEWVTVVLOZVUFWVHWWAUYDVUAVUDWVTVVLVTAWVKV
    WIVVLYPXJUXIWVTVYEOZWVHVUFWWBWUMWUNYNWVHWWBWUMUXGWWBWUMVUIWUNVULWWBWUMW
    UMVWIOVUIWWBWUMWUMVWIWWBWUMYTAWVKVWIVYEYPZYQUYDVUGVUDYOYRWWBWUNVYRVWIOV
    ULWWBWUNVYRVWIWWBWUNVYEWUNOVYRWWBWUNWUNVYEWWBWUNYTWVTVYEVTUXJUYDVUJVUGY
    OYRWWCYQUYDVUKVUDYOYRUXKUXLUXRWVTWVKWUFOZVVLVYEYNAWVKWWDVWIAWUFWVKWUKUX
    MUXNUYDMVUCUYTUXOSUXPUXQVUFVUIVULUXSXQYBUXTBUYACUAVHXP $.
  $}

  ${
    $d .< n $.  $d A n $.  $d B n $.
    $( Reverse of a chain is chain under the converse relation and same
       domain.  (Contributed by Ender Ting, 20-Jan-2026.) $)
    chnrev $p |- ( B e. ( .< Chain A ) -> ( reverse ` B ) e. ( `' .< Chain A )
      )
  $=
    ( vn cchn wcel cfv c1 cmin co wbr cc0 syl cfzo cfz wceq syl2anc 3brtr4d
    cn0 cle creverse cword cv ccnv cdm csn cdif id chnwrd revcl chash simpl
    wral wa wss fzossfz a1i wrddm revlen eqcomd oveq2d ssdifd sselda adantr
    3sstr4d lencl fz0dif1 eleqtrd ubmelfzo eleqtrrd nn0cnd cz eldifi anim2i
    cc 3syl eleq2d biimpa elfzoelz zcn wnel wne adantl eqidd neleq12d mpbid
    wrdlndm elnelne2 necomd subne0d eldifsnd chnltm1 sub32d fveq2d nnncan2d
    1cnd fvex brcnv sylibr caddc elfzonn0 eldifsni elnnne0 sylanbrc nnm1nn0
    elfzo0le npcand nn0p1elfzo syl3anc revfv eqtrd imbitrid ralrimiva ischn
    cn imp ) BACEFZBUAGZAUBZFZDUCZHIJZXRGZYAXRGZCUDZKZDXRUEZLUFZUGZUMXRAYEE
    FXQBXSFZXTXQABCXQUHUIZABUJZMZXQYFDYIXQYAYIFZUNZBUKGZHIJZYBIJZBGZYQYAIJZ
    BGZYCYDYEYOUUAYSCKYSUUAYEKYOYPYAIJZHIJZBGUUBBGUUAYSCYOABCUUBXQYNULYOUUB
    BUEZLYOUUBLYPNJZUUDYOYAHYPOJZFUUBUUEFYOYALYPOJZYHUGZUUFXQYIUUHYAXQYGUUG
    YHXQLXRUKGZNJZLUUIOJZYGUUGUUJUUKUOXQLUUIUPUQXQXTYGUUJPZYMAXRURZMXQYPUUI
    LOXQUUIYPXQYJUUIYPPZYKABUSZMZUTVAVEVBVCYOYPSFZUUHUUFPYOYJUUQXQYJYNYKVDZ
    ABVFMZYPVGMVHYAYPVIMYOYJUUDUUEPUURABURMVJYOYPYAYOYPUUSVKZYOXQYAYGFZUNZY
    AVLFZYAVOFYNUVAXQYAYGYHVMZVNUVBYAUUJFZUVCXQUVAUVEXQYGUUJYAXQYJXTUULYKYL
    UUMVPZVQVRYALUUIVSMYAVTVPZYOYAYPYOUVAYPYGWAZYAYPWBYNUVAXQUVDWCZYOUUIYGW
    AZUVHYOXTUVJYOYJXTUURYLMZAXRWGMYOUUIYPYGYGYOYJUUNUURUUOMZYOYGWDWEWFYAYP
    YGWHQWIWJWKWLYOYTUUCBYOYPHYAUUTYOWPZUVGWMWNYOYRUUBBYOYPYAHUUTUVGUVMWOWN
    RYSUUACYRBWQYTBWQWRWSYOYJYBUUEFZYCYSPUURYOYBSFZUUQYBHWTJZYPTKUVNYOYAXOF
    ZUVOYOYASFZYALWBZUVQYOUVEUVRYOYAYGUUJUVIYOXTUULUVKUUMMVHZYAUUIXAMYNUVSX
    QYAYGLXBWCYAXCXDYAXEMUUSYOYAUUIUVPYPTYOUVEYAUUITKUVTYAUUIXFMYOYAHUVGUVM
    XGYOUUIYPUVLUTRYBYPXHXIABYBXJQYOYJYAUUEFZYDUUAPUURXQYNUWAYNUVAXQUWAUVDX
    QYGUUEYAXQYGUUJUUEUVFXQUUIYPLNUUPVAXKVQXLXPABYAXJQRXMAXRYEDXNXD $.
  $}

  ${
    $d .< a $.  $d A a $.  $d T a $.
    $( There is a finite number of chains with fixed length over finite
       alphabet.  Trivially holds for invalid lengths as there're no
       matching sequences.  (Contributed by Ender Ting, 5-Jan-2025.)
       (Revised by Ender Ting, 17-Jan-2026.) $)
    chnflenfi $p |- ( A e. Fin -> { a e. ( .< Chain A ) | ( # ` a ) = T } e.
      Fin
  ) $=
    ( cfn wcel cv chash cfv wceq cword crab cchn wss wrdnfi chnwrd ad2antrl
    wtru id rabss3d mptru ssfi sylancl ) AEFDGZHICJZDAKZLZEFUEDABMZLZUGNZUI
    EFDCAOUJRUEDUHUFUDUHFZUDUFFRUEUKAUDBUKSPQTUAUGUIUBUC $.
  $}

  ${
    $( A chain is a zero-based finite sequence with a recoverable upper
       limit.  (Contributed by Ender Ting, 20-Jan-2026.) $)
    chnf $p |- ( B e. ( .< Chain A ) -> B : ( 0 ..^ ( # ` B ) ) --> A ) $=
    ( cchn wcel cword cc0 chash cfv cfzo co wf id chnwrd wrdf syl ) BACDEZB
    AFEGBHIJKABLQABCQMNABOP $.
  $}

  ${
    $d B i $.  $d B j $.  $d i j $.  $d i ph $.  $d j ph $.
    chnpof1.h1 $e |- ( ph -> .< Po A ) $.
    chnpof1.h2 $e |- ( ph -> B e. ( .< Chain A ) ) $.
    $( A chain under relation which orders the alphabet is a one-to-one
       function from its domain to alphabet.  (Contributed by Ender Ting,
       20-Jan-2026.) $)
    chnpof1 $p |- ( ph -> B : ( 0 ..^ ( # ` B ) ) -1-1-> A ) $=
    ( vi vj cc0 cfv cfzo co wa wcel syl wbr wn adantr simpr jca chash wf cv
    wceq weq wral wf1 cchn chnf clt wpo wne ffvelcdm syl2anc adantrr adantl
    wi cn0 cz w3a simplrl elfzonn0 elfzoelz 3jca elfzo0z sylibr chnlt po2ne
    syl3anc neneqd con2d imp simplrr necomd w3o zred anim12i lttri4 3orcoma
    ex cr sylib ecase23d ralrimivva dff13 ) AICUAJZKLZBCUBZGUCZCJZHUCZCJZUD
    ZGHUEZUQZHWGUFGWGUFZMWGBCUGAWHWPACBDUHNZWHFBCDUIZOZAWOGWGWGHAWIWGNZWKWG
    NZMZMZWMWNXCWMMZWNWIWKUJPZWKWIUJPZXCWMXEQXCXEWMXCXEWMQZXCXEMZWJWLXHBDUK
    ZWJBNZWLBNZMZWJWLDPWJWLULZXCXIXEAXIXBERZRZXCXLXEXCXJXKAWTXJXAAWTMZWHWTX
    JXPWQWHAWQWTFRWROAWTSWGBWICUMUNUOZXCWHXAXKAWHXBWSRXBXAAWTXASUPZWGBWKCUM
    UNZTRXHBCDWIWKXOXCWQXEAWQXBFRZRXCXAXEXRRZXHWIURNZWKUSNZXEUTWIIWKKLNXHYB
    YCXEXHWTYBAWTXAXEVAWIWFVBOXHXAYCYAWKIWFVCZOXCXESVDWIWKVEVFVGWJWLDBVHVIV
    JVTVKVLXCWMXFQXCXFWMXCXFXGXCXFMZWJWLYEXIXKXJMZWLWJDPZXMXCXIXFXNRZXCYFXF
    XCXKXJXSXQTRYEBCDWKWIYHXCWQXFXTRAWTXAXFVAZYEWKURNZWIUSNZXFUTWKIWIKLNYEY
    JYKXFYEXAYJAWTXAXFVMWKWFVBOYEWTYKYIWIIWFVCZOXCXFSVDWKWIVEVFVGXIYFYGUTWL
    WJWLWJDBVHVNVIVJVTVKVLXDXEWNXFVOZWNXEXFVOXDWIWANZWKWANZMZYMXCYPWMXBYPAW
    TYNXAYOWTWIYLVPXAWKYDVPVQUPRWIWKVROXEWNXFVSWBWCVTWDTGWGBHCWEVF $.
  $}

  ${
    chnpoadomd.h1 $e |- ( ph -> .< Po A ) $.
    chnpoadomd.h2 $e |- ( ph -> B e. ( .< Chain A ) ) $.
    chnpoadomd.h3 $e |- ( ph -> A e. V ) $.
    $( A chain under relation which orders the alphabet cannot have more
       elements than the alphabet itself.  (Contributed by Ender Ting,
       20-Jan-2026.) $)
    chnpoadomd $p |- ( ph -> ( 0 ..^ ( # ` B ) ) ~<_ A ) $=
    ( cc0 chash cfv cfzo co wf1 cdom wbr chnpof1 wcel wi f1domg syl mpd ) A
    ICJKLMZBCNZUCBOPZABCDFGQABERUDUESHUCBECTUAUB $.
  $}

  ${
    chnpolleha.h1 $e |- ( ph -> .< Po A ) $.
    chnpolleha.h2 $e |- ( ph -> B e. ( .< Chain A ) ) $.
    chnpolleha.h3 $e |- ( ph -> A e. V ) $.
    $( A chain under relation which orders the alphabet has at most
       alphabet's size elements in it.  (Contributed by Ender Ting,
       20-Jan-2026.) $)
    chnpolleha $p |- ( ph -> ( # ` B ) <_ ( # ` A ) ) $=
    ( chash cfv cc0 cfzo co cle cn0 wcel wceq cword chnwrd syl lencl eqcomd
    hashfzo0 cchn wf1 wbr chnpof1 hashf1dmcdm syl3anc eqbrtrd ) ACIJZKUKLMZ
    IJZBIJZNAUKOPZUKUMQACBRPUOABCDGSBCUATUOUMUKUKUCUBTACBDUDZPBEPULBCUEUMUN
    NUFGHABCDFGUGULBCUPEUHUIUJ $.
  $}

  ${
    chnpolfz.h1 $e |- ( ph -> .< Po A ) $.
    chnpolfz.h2 $e |- ( ph -> B e. ( .< Chain A ) ) $.
    chnpolfz.h3 $e |- ( ph -> A e. Fin ) $.
    $( Provided that chain's relation is a partial order, the chain length
       is restricted to a specific integer range.  (Contributed by Ender
       Ting, 20-Jan-2026.) $)
    chnpolfz $p |- ( ph -> ( # ` B ) e. ( 0 ... ( # ` A ) ) ) $=
    ( chash cfv cc0 0zd cfn wcel cn0 hashcl syl nn0zd cword chnwrd lencl
    cchn cle wbr hashge0 chnpolleha elfzd ) ACHIZJBHIZAKAUHABLMUHNMGBOPQAUG
    ACBRMUGNMABCDFSBCTPQACBDUAZMJUGUBUCFCUIUDPABCDLEFGUEUF $.
  $}

  ${
    $d .< n $.  $d .< x $.  $d A n $.  $d A x $.  $d n x $.
    $( There is a finite number of chains over finite domain, as long as
       the relation orders it.  (Contributed by Ender Ting,
       20-Jan-2026.) $)
    chnfi $p |- ( ( A e. Fin /\ .< Po A ) -> ( .< Chain A ) e. Fin ) $=
    ( vn vx.wal cfn wcel wpo wa cchn cc0 chash cfv cfz co cv wceq crab ciun
    wrex iunrab simplr simpr simpll risset eqcom rexbii bitri sylib eqtr2id
    chnpolfz rabeqcda wral fzfid chnflenfi adantr ralrimivw syl2anc eqeltrd
    iunfi ) AEFZABGZHZABIZCJAKLZMNZDOZKLZCOZPZDVCQZRZEVBVKVICVESZDVCQVCVICV
    EVCDTVBVLDVCVBVFVCFZHZVGVEFZVLVNAVFBUTVAVMUAVBVMUBUTVAVMUCUJVOVHVGPZCVE
    SVLCVGVEUDVPVICVEVHVGUEUFUGUHUKUIVBVEEFVJEFZCVEULVKEFVBJVDUMVBVQCVEUTVQ
    VAABVHDUNUOUPCVEVJUSUQUR $.
  $}

  ${
    $d .< x $.  $d .< y $.  $d A x $.  $d A y $.  $d x y $.
    $( There is an infinite number of chains for any infinite alphabet and
       any relation.  For instance, all the singletons of alphabet
       characters match.  (Contributed by Ender Ting, 20-Jan-2026.) $)
    chninf $p |- ( A e/ Fin -> ( .< Chain A ) e/ Fin ) $=
    ( vy.tru vx.wal cfn wnel cchn wi wtru wcel cv cs1 cmpt wf1 wral wceq wa
    weq id s1chn rgen s111 biimpd rgen2 eqid s1eq f1mpt mpbir f1fi nelcon3d
    pm3.2i mpan2 a1i mptru ) AEFABGZEFHIUOEAEUOEJZAEJZHIUPAUOCACKZLZMZNZUQV
    AUSUOJZCAOZUSDKZLZPZCDRZHZDAOCAOZQVCVIVBCAURAJZABURVJSTUAVHCAADVJVDAJQV
    FVGAURVDUBUCUDUKCAUODUSVEUTUTUEURVDUFUGUHAUOUTUIULUMUJUN $.
  $}

  ${
    $( Given a partial order, the set of chains is finite iff the alphabet
       is finite.  (Contributed by Ender Ting, 20-Jan-2026.) $)
    chnfibg $p |- ( .< Po A -> ( A e. Fin <-> ( .< Chain A ) e. Fin ) ) $=
    ( wpo cfn wcel cchn chnfi expcom wn chninf df-nel 3imtr3i con4i impbid1
    wnel ) ABCZADEZABFZDEZQPSABGHQSADORDOQISIABJADKRDKLMN $.
  $}

  ${
    $( Example: a doubleton of twos is a valid chain under the identity
       relation and domain of integers.  (Contributed by Ender Ting,
       17-Jan-2026.) $)
    ex-chn1 $p |- <" 2 2 "> e. ( _I Chain ZZ ) $=
    ( vx.wal c2 cz cid wcel c1 cmin co cfv wbr cc0 csn cdif 2z wceq 2ex cvv
    fveq2 ax-mp eqtr2di cs2 cchn cword cdm wral s2cl mp2an cpr s2dm difeq1i
    cv eleq2i biimpi difprsnss sseli elsnd eqid ideq mpbir a1i oveq1 eqtrdi
    1m1e0 s2fv0 syl s2fv1 3brtr3d 3syl rgen ischn mpbir2an ) BBUAZCDUBEVLCU
    CEZAUKZFGHZVLIZVNVLIZDJZAVLUDZKLZMZUEBCEZWBVMNNBBCUFUGVRAWAVNWAEZVNKFUH
    ZVTMZEZVNFOZVRWCWFWAWEVNVSWDVTBBUIUJULUMWFVNFWEFLVNKFUNUOUPWGBBVPVQDBBD
    JZWGWHBBOBUQBBPURUSUTWGVOKOZBVPOWGVOFFGHKVNFFGVAVCVBWIVPKVLIZBVOKVLRBQE
    ZWJBOPBBQVDSTVEWGVQFVLIZBVNFVLRWKWLBOPBBQVFSTVGVHVICVLDAVJVK $.
  $}

  ${
    $( Example: sequence <" ZZ NN QQ "> is a valid chain under the
       equinumerosity relation in universal domain.  (Contributed by Ender
       Ting, 17-Jan-2026.) $)
    ex-chn2 $p |- <" ZZ NN QQ "> e. ( ~~ Chain _V ) $=
    ( vx.wal cz cn cq cvv cen wcel c1 cmin co cfv wbr cc0 cdif wceq ctp zex
    c2 eqtrdi ax-mp cs3 cchn cword cdm csn wral s3cli cpr wfn nnex qex s3fn
    cv wo mp3an fndmi difeq1i tprot wne ax1ne0 diftpsn3 mp2an 3eqtri eleq2i
    2ne0 biimpi elpri znnen a1i oveq1 1m1e0 s3fv0 fveq2 s3fv1 3brtr4d qnnen
    fveq2d ensymi 2m1e1 s3fv2 jaoi 3syl rgen ischn mpbir2an ) BCDUAZEFUBGWF
    EUCGAUMZHIJZWFKZWGWFKZFLZAWFUDZMUEZNZUFBCDUGWKAWNWGWNGZWGHRUHZGZWGHOZWG
    ROZUNWKWOWQWNWPWGWNMHRPZWMNHRMPZWMNZWPWLWTWMWTWFBEGZCEGZDEGZWFWTUIQUJUK
    BCDEULUOUPUQWTXAWMMHRURUQHMUSRMUSXBWPOUTVEHRMVAVBVCVDVFWGHRVGWRWKWSWRBC
    WIWJFBCFLWRVHVIWRWIMWFKZBWRWHMWFWRWHHHIJMWGHHIVJVKSVQXCXFBOQBCDEVLTSWRW
    JHWFKZCWGHWFVMXDXGCOUJBCDEVNTZSVOWSCDWIWJFCDFLWSDCVPVRVIWSWIXGCWSWHHWFW
    SWHRHIJHWGRHIVJVSSVQXHSWSWJRWFKZDWGRWFVMXEXIDOUKBCDEVTTSVOWAWBWCEWFFAWD
    WE $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  The Erdos-Szekeres theorem
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d A y $.  $d F y $.  $d O y $.  $d X y $.
    erdszelem1.h1 $e |- S = { y e. ~P ( 1 ... A ) | ( ( F |` y ) Isom < , O ( y
      ,
  ( F " y ) ) /\ A e. y ) } $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem1 $p |- ( X e. S <-> ( X C_ ( 1 ... A ) /\ ( F |` X ) Isom < , O (
      X
  , ( F " X ) ) /\ A e. X ) ) $=
    ( c1 cfz co cpw wcel cima clt cres wiso wa wceq wb syl wss elpw2 anbi1i
    w3a ovex reseq2 isoeq1 isoeq4 imaeq2 isoeq5 3bitrd eleq2 anbi12d elrab2
    cv 3anass 3bitr4i ) FHAIJZKZLZFDFMZNEDFOZPZAFLZQZQFURUAZVEQFCLVFVCVDUDU
    TVFVEFURHAIUEUBUCBUOZDVGMZNEDVGOZPZAVGLZQVEBFUSCVGFRZVJVCVKVDVLVJVGVHNE
    VBPZFVHNEVBPZVCVLVIVBRVJVMSVGFDUFVGVHNEVBVIUGTVGVHFNEVBUHVLVHVARVNVCSVG
    FDUIFVHVANEVBUJTUKVGFAULUMGUNVFVCVDUPUQ $.
  $}

  ${
    $d A x $.  $d A y $.  $d F y $.  $d O y $.  $d S x $.  $d x y $.
    erdszelem2.h1 $e |- S = { y e. ~P ( 1 ... A ) | ( ( F |` y ) Isom < , O ( y
      ,
  ( F " y ) ) /\ A e. y ) } $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem2 $p |- ( ( # " S ) e. Fin /\ ( # " S ) C_ NN ) $=
    ( vx.wal chash cima cfn wcel cn wss cres c1 cv clt wiso mp2an cvv co wa
    wfo cfz cpw fzfi pwfi mpbi crab ssrab2 eqsstri ssfi wfun cdm cn0 csn wf
    cpnf cun hashf ffun ax-mp ssv fdmi sseqtrri fores fofi cfv wb funimass4
    wral w3a erdszelem1 wne ne0i 3ad2ant3 simp1 sylancr hashnncl syl mpbird
    c0 sylbi mprgbir pm3.2i ) HCIZJKZWFLMZCJKZCWFHCNZUCZWGOAUDUAZUEZJKZCWMM
    WIWLJKZWNOAUFZWLUGUHCBPZDWQIQEDWQNRAWQKUBZBWMUIWMFWRBWMUJUKWMCULSHUMZCH
    UNZMZWKTUOURUPUSZHUQWSUTTXBHVAVBZCTWTCVCTXBHUTVDVEZCHVFSCWFWJVGSWHGPZHV
    HLKZGCWSXAWHXFGCVKVIXCXDGCLHVJSXECKXEWLMZXEDXEIQEDXENRZAXEKZVLZXFABCDEX
    EFVMXJXFXEWBVNZXIXGXKXHXEAVOVPXJXEJKZXFXKVIXJWOXGXLWPXGXHXIVQWLXEULVRXE
    VSVTWAWCWDWE $.
  $}

  ${
    $d A x $.  $d A y $.  $d F x $.  $d F y $.  $d N x $.  $d N y $.
    $d O x $.  $d O y $.  $d ph x $.  $d ph y $.  $d x y $.
    erdszelem3.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem3.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem3.h3 $e |- K = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem3 $p |- ( A e. ( 1 ... N ) -> ( K ` A ) = sup ( ( # " { y e. ~P (
      1
  ... A ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ A e. y ) } ) , RR , <
  ) ) $=
    ( chash cv cima clt wcel c1 cfz co cr cres wiso wa crab csup wceq oveq2
    cpw pweqd eleq1 anbi2d rabeqbidv imaeq2d supeq1d ltso supex fvmpt ) BCL
    DMZEURNOHEURUAUBZBMZURPZUCZDQUTRSZUHZUDZNZTOUELUSCURPZUCZDQCRSZUHZUDZNZ
    TOUEQGRSFUTCUFZTVFVLOVMVEVKLVMVBVHDVDVJVMVCVIUTCQRUGUIVMVAVGUSUTCURUJUK
    ULUMUNKTVLOUOUPUQ $.
  $}

  ${
    $d A x $.  $d A y $.  $d F x $.  $d F y $.  $d N x $.  $d N y $.
    $d O x $.  $d O y $.  $d ph x $.  $d ph y $.  $d x y $.
    erdszelem4.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem4.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem4.h3 $e |- K = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    erdszelem4.h4 $e |- O Or RR $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem4 $p |- ( ( ph /\ A e. ( 1 ... N ) ) -> { A } e. { y e. ~P ( 1 ...
      A
  ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ A e. y ) } ) $=
    ( c1 wcel wa wss clt adantl wbr cr cfz co csn cima cres wiso cv crab cn
    cpw elfznn elfz1end sylib snssd cfv wi wb elsni breqan12d cuz fzssuz cz
    wral uzssz zssre sstri simpr adantr sselid pm2.21d sylbid ralrimivva wf
    ltnrd wf1 f1f syl wor ltso soss mp2 soisores mpanl12 syl2anc snidg eqid
    mpbird erdszelem1 syl3anbrc ) ACMGUAUBZNZOZCUCZMCUAUBZPWMEWMUDQHEWMUEUF
    ZCWMNZWMDUGZEWQUDQHEWQUEUFCWQNODWNUJUHZNWLCWNWLCUINZCWNNWKWSACGUKRCULUM
    UNWLWOBUGZWQQSZWTEUOWQEUOHSZUPZDWMVCBWMVCZWLXCBWMWMDWLWTWMNZWQWMNZOZOZX
    ACCQSZXBXGXAXIUQWLXEXFWTCWQCQWTCURWQCURUSRXHXIXBXHCXHWJTCWJMUTUOZTMGVAX
    JVBTMVDVEVFVFZWLWKXGAWKVGZVHVIVNVJVKVLWLWJTEVMZWMWJPZWOXDUQZAXMWKAWJTEV
    OXMJWJTEVPVQVHWLCWJXLUNWJQVRZTHVRXMXNOXOWJTPTQVRXPXKVSWJTQVTWALBWMWJDTQ
    HEWBWCWDWGWKWPACWJWERCDWREHWMWRWFWHWI $.
  $}

  ${
    $d A x $.  $d A y $.  $d F x $.  $d F y $.  $d N x $.  $d N y $.
    $d O x $.  $d O y $.  $d ph x $.  $d ph y $.  $d x y $.
    erdszelem5.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem5.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem5.h3 $e |- K = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    erdszelem5.h4 $e |- O Or RR $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem5 $p |- ( ( ph /\ A e. ( 1 ... N ) ) -> ( K ` A ) e. ( # " { y e.
      ~P
  ( 1 ... A ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ A e. y ) } ) ) $=
    ( c1 cfz co wcel chash clt cr c0 wa cfv cv cima cres wiso cpw crab csup
    wceq erdszelem3 adantl wne cdm cin csn cvv snex cn0 cpnf cun hashf fdmi
    eleqtrri erdszelem4 inelcm sylancr imadisj necon3bii sylibr cfn cn eqid
    wss erdszelem2 simpli simpri nnssre sstri wor ltso fisupcl mpan mp3an13
    w3a syl eqeltrd ) ACMGNOPZUAZCFUBZQDUCZEWKUDRHEWKUEUFCWKPUADMCNOUGUHZUD
    ZSRUIZWMWHWJWNUJAABCDEFGHIJKUKULWIWMTUMZWNWMPZWIQUNZWLUOZTUMZWOWICUPZWQ
    PWTWLPWSWTUQWQCURUQUSUTUPVAQVBVCVDABCDEFGHIJKLVEWTWQWLVFVGWMTWRTQWLVHVI
    VJWMVKPZWOWMSVNZWPXAWMVLVNZCDWLEHWLVMVOZVPWMVLSXAXCXDVQVRVSSRVTXAWOXBWE
    WPWASWMRWBWCWDWFWG $.
  $}

  ${
    $d F x $.  $d F y $.  $d F z $.  $d K z $.  $d N x $.  $d N y $.
    $d N z $.  $d O x $.  $d O y $.  $d O z $.  $d ph x $.  $d ph y $.
    $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    erdszelem6.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem6.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem6.h3 $e |- K = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    erdszelem6.h4 $e |- O Or RR $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem6 $p |- ( ph -> K : ( 1 ... N ) --> NN ) $=
    ( c1 cfz co cv cima clt wcel wa cn vz chash cres wiso cpw crab csup cvv
    cr ltso supex a1i cmpt wceq cfv cfn erdszelem2 simpri erdszelem5 sselid
    wss eqid fmpt2d ) ABLFMNZUBCOZDVEPQGDVEUCUDZBOZVERSCLVGMNUEUFPZUIQUGZUA
    TEUHVIUHRAVGVDRSUIVHQUJUKULEBVDVIUMUNAJULAUAOZVDRSUBVFVJVERSCLVJMNUEUFZ
    PZTVJEUOVLUPRVLTVAVJCVKDGVKVBUQURABVJCDEFGHIJKUSUTVC $.
  $}

  ${
    $d A s $.  $d A x $.  $d A y $.  $d F s $.  $d F x $.  $d F y $.
    $d K s $.  $d N s $.  $d N x $.  $d N y $.  $d O s $.  $d O x $.
    $d O y $.  $d R s $.  $d R x $.  $d R y $.  $d ph s $.  $d ph x $.
    $d ph y $.  $d s x $.  $d s y $.  $d x y $.
    erdszelem7.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem7.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem7.h3 $e |- K = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    erdszelem7.h4 $e |- O Or RR $.
    erdszelem7.h5 $e |- ( ph -> A e. ( 1 ... N ) ) $.
    erdszelem7.h6 $e |- ( ph -> R e. NN ) $.
    erdszelem7.h7 $e |- ( ph -> -. ( K ` A ) e. ( 1 ... ( R - 1 ) ) ) $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem7 $p |- ( ph -> E. s e. ~P ( 1 ... N ) ( R <_ ( # ` s ) /\ ( F |`
      s
  ) Isom < , O ( s , ( F " s ) ) ) ) $=
    ( chash wcel c1 cv cfv wceq cima clt cres wiso wa cfz cpw crab wrex cle
    co wbr wfun cvv cn0 cpnf csn cun wf hashf ffun ax-mp erdszelem5 fvelima
    mpdan sylancr wss w3a wi eqid erdszelem1 simprl1 cuz elfzuz3 fzss2 3syl
    adantr sstrd velpw sylibr wn cmin cz erdszelem6 ffvelcdmd nnuz eleqtrdi
    wb cn nnz peano2zm elfz5 syl2anc nnltlem1 bitr4d mtbid nnred erdszelem2
    cr cfn simpri nnssre sstri sselid lenltd mpbird simprr breqtrrd simprl2
    jca32 expr sylan2b expimpd reximdv2 mpd ) AEUAZRUBZCHUBZUCZEDUAZGYCUDUE
    JGYCUFUGCYCSUHDTCUIUNZUJUKZULZFXTUMUOZXSGXSUDUEJGXSUFUGZUHZETIUIUNZUJZU
    LARUPZYARYEUDZSZYFUQURUSUTVAZRVBYLVCUQYORVDVEACYJSZYNOABCDGHIJKLMNVFVHZ
    EYAYERVGVIAYBYIEYEYKAXSYESZYBXSYKSZYIUHZYRAXSYDVJZYHCXSSZVKZYBYTVLCDYEG
    JXSYEVMZVNAUUCYBYTAUUCYBUHZUHZYSYGYHUUFXSYJVJYSUUFXSYDYJUUAYHUUBYBAVOAY
    DYJVJZUUEAYPICVPUBSUUGOCTIVQCTIVRVSVTWAEYJWBWCUUFFYAXTUMAFYAUMUOZUUEAUU
    HYAFUEUOZWDAYATFTWEUNZUIUNSZUUIQAUUKYAUUJUMUOZUUIAYATVPUBZSUUJWFSZUUKUU
    LWKAYAWLUUMAYJWLCHABDGHIJKLMNWGOWHZWIWJAFWLSZFWFSUUNPFWMFWNVSYATUUJWOWP
    AYAWLSUUPUUIUULWKUUOPYAFWQWPWRWSAFYAAFPWTAYMXBYAYMWLXBYMXCSYMWLVJCDYEGJ
    UUDXAXDXEXFYQXGXHXIVTAUUCYBXJXKUUAYHUUBYBAXLXMXNXOXPXQXR $.
  $}

  ${
    $d A f $.  $d A w $.  $d A x $.  $d A y $.  $d A z $.  $d B f $.
    $d B w $.  $d B x $.  $d B y $.  $d B z $.  $d F f $.  $d F w $.
    $d F x $.  $d F y $.  $d F z $.  $d K f $.  $d K z $.  $d N w $.
    $d N x $.  $d N y $.  $d N z $.  $d O f $.  $d O w $.  $d O x $.
    $d O y $.  $d O z $.  $d f ph $.  $d f w $.  $d f x $.  $d f y $.
    $d f z $.  $d ph w $.  $d ph x $.  $d ph y $.  $d ph z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    erdszelem8.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem8.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem8.h3 $e |- K = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , O ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    erdszelem8.h4 $e |- O Or RR $.
    erdszelem8.h5 $e |- ( ph -> A e. ( 1 ... N ) ) $.
    erdszelem8.h6 $e |- ( ph -> B e. ( 1 ... N ) ) $.
    erdszelem8.h7 $e |- ( ph -> A < B ) $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem8 $p |- ( ph -> ( ( K ` A ) = ( K ` B ) -> -. ( F ` A ) O ( F ` B
      )
  ) ) $=
    ( wbr wcel c1 cr cbvex4vw.vf vw vz cfv cv chash wceq cima clt cres wiso
    wa cfz co cpw crab wrex wne wi wfun cvv cn0 cpnf csn cun wf hashf ax-mp
    ffun erdszelem5 mpdan fvelima sylancr wss w3a eqid erdszelem1 cfn fzfid
    simplr1 ssfi syl2anc hashcl syl nn0red caddc csup c0 wral cn erdszelem2
    cle simpri nnssre sstri a1i cuz cz elfzelzd nnred ltled eluz2 syl3anbrc
    elfznn fzss2 ad2antrr sstrd elfz1end sylib snssd simplr2 wb wf1 elfzuz3
    unssd f1f wor fzssuz soisores mpanl12 mpbid wn sselda elfzle2 ad3antrrr
    3syl lenltd adantr fvres adantl mp2and elsni imbi2d syl5ibrcom ralrimiv
    ffvelcdmd ralunb sylanbrc ralrimiva mpbird uzssz ltso soss mp2 r19.21bi
    zssre sselid simplr3 simpr isorel breqan12d bitrd syl12anc mtbid simplr
    sotr2 mpan syl3anc a1d fveq2d breq2d elfzelz zred syldan pm2.21d breq1d
    imbi1d ralbidv ssun2 snssg mpbiri cdm vex snex unex fdmi eleqtrri mp2an
    funfvima ne0d simpli fimaxre2 sylancl ltnled ssneldd hashunsng eqeltrrd
    nsyl suprub syl31anc erdszelem3 breqtrrd erdszelem6 nnnn0d nn0ltp1le ex
    ltned neeq1 syl5ibcom sylan2b rexlimdva mpd necon2bd ) ACFUDZDFUDZIQZCG
    UDZDGUDZAUAUEZUFUDZUXGUGZUAEUEZFUXLUHUIIFUXLUJUKZCUXLRULESCUMUNZUOUPZUQ
    ZUXFUXGUXHURZUSZAUFUTZUXGUFUXOUHRZUXPVAVBVCVDVEZUFVFUXSVGVAUYAUFVIVHZAC
    SHUMUNZRZUXTNABCEFGHIJKLMVJVKUAUXGUXOUFVLVMAUXKUXRUAUXOUXIUXORAUXIUXNVN
    ZUXIFUXIUHZUIIFUXIUJZUKZCUXIRZVOZUXKUXRUSCEUXOFIUXIUXOVPVQAUYJULZUXFUXJ
    UXHURZUSUXKUXRUYKUXFUYLUYKUXFULZUXJUXHUYMUXJUYMUXIVRRZUXJVBRZUYMUXNVRRU
    YEUYNUYMSCVSUYEUYHUYIAUXFVTZUXNUXIWAWBZUXIWCWDZWEUYMUXJUXHUIQZUXJSWFUNZ
    UXHWLQZUYMUYTUFUXMDUXLRULESDUMUNZUOUPZUHZTUIWGZUXHWLUYMVUDTVNZVUDWHURUB
    UEZUCUEZWLQUBVUDWIUCTUQZUYTVUDRUYTVUEWLQVUFUYMVUDWJTVUDVRRZVUDWJVNZDEVU
    CFIVUCVPZWKZWMWNWOWPZUYMVUDUXIDVDZVEZUFUDZUYMVUPVUCRZVUQVUDRZUYMVUPVUBV
    NVUPFVUPUHUIIFVUPUJUKZDVUPRZVURUYMUXIVUOVUBUYMUXIUXNVUBUYPAUXNVUBVNZUYJ
    UXFADCWQUDZRZVVBACWRRDWRRCDWLQVVDACSHNWSADSHOWSACDACAUYDCWJRZNCHXDZWDWT
    ZADADUYCRZDWJRZODHXDWDZWTZPXACDXBXCCSDXEWDXFXGUYMDVUBADVUBRZUYJUXFAVVIV
    VLVVJDXHXIXFZXJXOZUYMVUTVUHVUGUIQZVUHFUDZVUGFUDZIQZUSZUBVUPWIZUCVUPWIZU
    YMVVTUCUXIWIVVTUCVUOWIVWAUYMVVTUCUXIUYMVUHUXIRZULZVVSUBUXIWIZVVSUBVUOWI
    VVTUYMVWDUCUXIUYMUYHVWDUCUXIWIZUYEUYHUYIAUXFXKZUYMUYCTFVFZUXIUYCVNZUYHV
    WEXLZAVWGUYJUXFAUYCTFXMVWGKUYCTFXPWDXFZUYMUXIUXNUYCUYPAUXNUYCVNZUYJUXFA
    UYDHVVCRVWKNCSHXNCSHXEYFXFXGZUYCUIXQZTIXQZVWGVWHULVWIUYCTVNTUIXQVWMUYCS
    WQUDZTSHXRVWOWRTSUUAUUFWOWOZUUBUYCTUIUUCUUDZMUCUXIUYCUBTUIIFXSXTWBYAUUE
    VWCVVSUBVUOVWCVVSVUGVUORZVVOVVPUXEIQZUSVWCVWSVVOVWCUXDVVPIQZYBZUXFVWSVW
    CCVUHUIQZVWTVWCVUHCWLQZVXBYBVWCVUHUXNRVXCUYMUXIUXNVUHUYPYCVUHSCYDWDVWCV
    UHCVWCUYCTVUHVWPUYMUXIUYCVUHVWLYCZUUGVWCCVWCUYDVVEAUYDUYJUXFVWBNYEZVVFW
    DWTYGYAVWCUYHUYIVWBVXBVWTXLUYMUYHVWBVWFYHUYMUYIVWBUYEUYHUYIAUXFUUHYHUYM
    VWBUUIUYHUYIVWBULZULVXBCUYGUDZVUHUYGUDZIQZVWTUXIUYFCVUHUIIUYGUUJVXFVXIV
    WTXLUYHUYIVWBVXGUXDVXHVVPICUXIFYIVUHUXIFYIUUKYJUULUUMUUNUYKUXFVWBUUOVWC
    VVPTRZUXDTRZUXETRZVXAUXFULVWSUSZVWCUYCTVUHFUYMVWGVWBVWJYHZVXDYPVWCUYCTC
    FVXNVXEYPVWCUYCTDFVXNUYMVVHVWBAVVHUYJUXFOXFZYHYPVWNVXJVXKVXLVOVXMMTVVPU
    XDUXEIUUPUUQUURYKUUSVWRVVRVWSVVOVWRVVQUXEVVPIVWRVUGDFVUGDYLUUTUVAYMYNYO
    VVSUBUXIVUOYQYRYSUYMVVTUCVUOUYMVVTVUHVUORZDVUGUIQZVVRUSZUBVUPWIUYMVXRUB
    VUPUYMVUGVUPRZULVXQVVRUYMVXSVUGVUBRZVXQYBZUYMVUPVUBVUGVVNYCUYMVXTULZVUG
    DWLQZVYAVXTVYCUYMVUGSDYDYJVYBVUGDVXTVUGTRUYMVXTVUGVUGSDUVBUVCYJADTRUYJU
    XFVXTVVKYEYGYAUVDUVEYSVXPVVSVXRUBVUPVXPVVOVXQVVRVXPVUHDVUGUIVUHDYLUVFUV
    GUVHYNYOVVTUCUXIVUOYQYRUYMVWGVUPUYCVNZVUTVWAXLZVWJUYMUXIVUOUYCVWLUYMDUY
    CVXOXJXOVWMVWNVWGVYDULVYEVWQMUCVUPUYCUBTUIIFXSXTWBYTUYMVVAVUOVUPVNZVUOU
    XIUVIUYMVVLVVAVYFXLVVMDVUPVUBUVJWDUVKDEVUCFIVUPVULVQXCUXSVUPUFUVLZRVURV
    USUSUYBVUPVAVYGUXIVUOUAUVMDUVNUVOVAUYAUFVGUVPUVQVUCVUPUFUVSUVRWDZUVTUYM
    VUFVUJVUIVUNVUJVUKVUMUWAUCVUDUBUWBUWCUYMVUQUYTVUDUYMUYNDUXIRYBZVUQUYTUG
    ZUYQUYMUXIUXNDUYPADUXNRZYBUYJUXFADCWLQZVYKACDUIQVYLYBPACDVVGVVKUWDYADSC
    YDUWHXFUWEUYMVVHUYNVYIULVYJUSVXOUXIDUYCUWFWDYKVYHUWGUCVUDUYTUBUWIUWJAUX
    HVUEUGZUYJUXFAVVHVYMOABDEFGHIJKLUWKWDXFUWLUYMUYOUXHVBRUYSVUAXLUYRUYMUXH
    AUXHWJRUYJUXFAUYCWJDGABEFGHIJKLMUWMOYPXFUWNUXJUXHUWOWBYTUWQUWPUXKUYLUXQ
    UXFUXJUXGUXHUWRYMUWSUWTUXAUXBUXC $.
  $}

  ${
    $d F n $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d I n $.
    $d I x $.  $d I y $.  $d J n $.  $d J x $.  $d J y $.  $d N a $.
    $d N b $.  $d N n $.  $d N w $.  $d N x $.  $d N y $.  $d N z $.
    $d T a $.  $d T b $.  $d T w $.  $d T z $.  $d a b $.  $d a n $.
    $d a ph $.  $d a w $.  $d a x $.  $d a y $.  $d a z $.  $d b n $.
    $d b ph $.  $d b w $.  $d b x $.  $d b y $.  $d b z $.  $d n ph $.
    $d n w $.  $d n x $.  $d n y $.  $d n z $.  $d ph w $.  $d ph x $.
    $d ph y $.  $d ph z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.
    $d x z $.  $d y z $.
    erdszelem9.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem9.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem9.h3 $e |- I = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , < ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    erdszelem9.h4 $e |- J = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , `' < ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < )
  ) $.
    erdszelem9.h5 $e |- T = ( n e. ( 1 ... N ) |-> <. ( I ` n ) , ( J ` n ) >.
      )
  $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem9 $p |- ( ph -> T : ( 1 ... N ) -1-1-> ( NN X. NN ) ) $=
    ( cn cfv wceq wcel wa cr vz vw va vb c1 cfz co cxp wf cv wi wf1 cop clt
    wral ltso erdszelem6 ffvelcdmda ccnv gtso opelxpi fmptd fveq2 eqeqan12d
    syl2anc eqeq12 imbi12d eqcom bitrdi wss elfzelz ssriv a1i biidd cle wbr
    zred w3a simpr1 opeq12d opex syl simpr2 eqeq12d fvex opth wne wn sselid
    fvmpt simpr3 leltned wo adantr f1fveq syl12anc bitr4di necon3bid bitr4d
    wb biimpa f1f ad2antrr ffvelcdmd lttri2d mpbid simpr erdszelem8 anim12d
    ioran brcnv notbii anbi2i bitr4i imbitrrdi ex sylbird necon4ad biimtrid
    mt2d sylbid imbitrdi wlogle ralrimivva dff13 sylanbrc ) AUEIUFUGZOOUHZD
    UIUAUJZDPZUBUJZDPZQZYIYKQZUKZUBYGUOUAYGUOYGYHDULAEYGEUJZGPZYPHPZUMZYHDA
    YPYGRSYQORYRORYSYHRAYGOYPGABCFGIUNJKLUPUQURAYGOYPHABCFHIUNUSZJKMUTUQURY
    QYROOVAVENVBAYOUAYGYGUBAUCUJZDPZUDUJZDPZQZUUAUUCQZUKYOYOUAUBUCUDYGUUAYI
    QZUUCYKQZSUUEYMUUFYNUUGUUHUUBYJUUDYLUUAYIDVCUUCYKDVCVDUUAYIUUCYKVFVGUUA
    YKQZUUCYIQZSZUUEYMUUFYNUUKUUEYLYJQYMUUIUUJUUBYLUUDYJUUAYKDVCUUCYIDVCVDY
    LYJVHVIUUKUUFYKYIQZYNUUAYKUUCYIVFYKYIVHZVIVGYGTVJAUAYGTYIYGRZYIYIUEIVKV
    QZVLZVMAUUNYKYGRZSSYOVNAUUNUUQYIYKVOVPZVRZSZYMUULYNUUTYMYIGPZYIHPZUMZYK
    GPZYKHPZUMZQZUULUUTYJUVCYLUVFUUTUUNYJUVCQAUUNUUQUURVSZEYIYSUVCYGDYPYIQY
    QUVAYRUVBYPYIGVCYPYIHVCVTNUVAUVBWAWJWBUUTUUQYLUVFQAUUNUUQUURWCZEYKYSUVF
    YGDYPYKQYQUVDYRUVEYPYKGVCYPYKHVCVTNUVDUVEWAWJWBWDUVGUVAUVDQZUVBUVEQZSZU
    UTUULUVAUVBUVDUVEYIGWEYIHWEWFUUTUVLYKYIUUTYKYIWGZYIYKUNVPZUVLWHZUUTYIYK
    UUTUUNYITRUVHUUOWBUUTYGTYKUUPUVIWIAUUNUUQUURWKWLZUUTUVNUVOUUTUVNSZUVLYI
    FPZYKFPZUNVPZUVSUVRUNVPZWMZUVQUVRUVSWGZUWBUUTUVNUWCUUTUVNUVMUWCUVPUUTUV
    RUVSYKYIUUTUVRUVSQZYNUULUUTYGTFULZUUNUUQUWDYNWTAUWEUUSKWNUVHUVIYGTYIYKF
    WOWPUUMWQWRWSXAUVQUVRUVSUVQYGTYIFAYGTFUIZUUSUVNAUWEUWFKYGTFXBWBXCZUUTUU
    NUVNUVHWNZXDUVQYGTYKFUWGUUTUUQUVNUVIWNZXDXEXFUVQUVLUVTWHZUVRUVSYTVPZWHZ
    SZUWBWHZUVQUVJUWJUVKUWLUVQBYIYKCFGIUNAIORUUSUVNJXCZAUWEUUSUVNKXCZLUPUWH
    UWIUUTUVNXGZXHUVQBYIYKCFHIYTUWOUWPMUTUWHUWIUWQXHXIUWNUWJUWAWHZSUWMUVTUW
    AXJUWLUWRUWJUWKUWAUVRUVSUNYIFWEYKFWEXKXLXMXNXOXTXPXQXRXSYAUUMYBYCYDUAYG
    YHUBDYEYF $.
  $}

  ${
    $d F m $.  $d F n $.  $d F s $.  $d F x $.  $d F y $.  $d I n $.
    $d I s $.  $d I x $.  $d I y $.  $d J n $.  $d J s $.  $d J x $.
    $d J y $.  $d N m $.  $d N n $.  $d N s $.  $d N x $.  $d N y $.
    $d R m $.  $d R s $.  $d R x $.  $d R y $.  $d S m $.  $d S s $.
    $d S x $.  $d S y $.  $d T m $.  $d T s $.  $d m n $.  $d m ph $.
    $d m s $.  $d m x $.  $d m y $.  $d n ph $.  $d n s $.  $d n x $.
    $d n y $.  $d ph s $.  $d ph x $.  $d ph y $.  $d s x $.  $d s y $.
    $d x y $.
    erdszelem10.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem10.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem10.h3 $e |- I = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , < ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    erdszelem10.h4 $e |- J = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , `' < ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < )
  ) $.
    erdszelem10.h5 $e |- T = ( n e. ( 1 ... N ) |-> <. ( I ` n ) , ( J ` n ) >.
      )
  $.
    erdszelem10.h6 $e |- ( ph -> R e. NN ) $.
    erdszelem10.h7 $e |- ( ph -> S e. NN ) $.
    erdszelem10.h8 $e |- ( ph -> ( ( R - 1 ) x. ( S - 1 ) ) < N ) $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem10 $p |- ( ph -> E. m e. ( 1 ... N ) ( -. ( I ` m ) e. ( 1 ... ( R
      -
  1 ) ) \/ -. ( J ` m ) e. ( 1 ... ( S - 1 ) ) ) ) $=
    ( v.vs cv cfv c1 cmin co cfz cxp wcel wn wrex crn wss csdm wbr cdom cfn
    wo wi fzfi xpfi mp2an ssdomg ax-mp domnsym syl cen clt cmul wceq hashxp
    chash cn nnm1nn0 hashfz1 3syl oveq12d eqtrid nnnn0d 3brtr4d wb hashsdom
    cn0 fzfid sylancr mpbid wf1 wf1o erdszelem9 f1f1orn ovex f1oen sdomentr
    syl2anc nsyl3 wa wex nss df-rex bitr4i sylib wfn eleq1 notbid rexrn cop
    f1fn fveq2 opeq12d fvmpt adantl eleq1d opelxp bitrdi ianor rexbidva
    opex ) AGUBZFUCZUDDUDUEUFZUGUFZUDEUDUEUFZUGUFZUHZUIZUJZGUDLUGUFZUKZXRJU
    CZYAUIZUJXRKUCZYCUIZUJURZGYGUKAUAUBZYDUIZUJZUAFULZUKZYHAYQYDUMZUJZYRYSY
    DYQUNUOZAYSYQYDUPUOZUUAUJYDUQUIZYSUUBUSYAUQUIZYCUQUIZUUCUDXTUTZUDYBUTZY
    AYCVAVBZYQYDUQVCVDYQYDVEVFAYDYGUNUOZYGYQVGUOZUUAAYDVLUCZYGVLUCZVHUOZUUI
    AXTYBVIUFZLUUKUULVHTAUUKYAVLUCZYCVLUCZVIUFZUUNUUDUUEUUKUUQVJUUFUUGYAYCV
    KVBAUUOXTUUPYBVIADVMUIXTWCUIUUOXTVJRDVNXTVOVPAEVMUIYBWCUIUUPYBVJSEVNYBV
    OVPVQVRALWCUIUULLVJALMVSLVOVFVTAUUCYGUQUIUUMUUIWAUUHAUDLWDYDYGWBWEWFAYG
    VMVMUHZFWGZYGYQFWHUUJABCFHIJKLMNOPQWIZYGUURFWJYGYQFUDLUGWKWLVPYDYGYQWMW
    NWOYTYNYQUIYPWPUAWQYRUAYQYDWRYPUAYQWSWTXAAUUSFYGXBYRYHWAUUTYGUURFXGYPYF
    UAYGGFYNXSVJYOYEYNXSYDXCXDXEVPWFAYFYMGYGAXRYGUIZWPZYFYJYLWPZUJYMUVBYEUV
    CUVBYEYIYKXFZYDUIUVCUVBXSUVDYDUVAXSUVDVJAHXRHUBZJUCZUVEKUCZXFUVDYGFUVEX
    RVJUVFYIUVGYKUVEXRJXHUVEXRKXHXIQYIYKXQXJXKXLYIYKYAYCXMXNXDYJYLXOXNXPWF
    $.
  $}

  ${
    $d F m $.  $d F n $.  $d F s $.  $d F x $.  $d F y $.  $d I n $.
    $d I s $.  $d I x $.  $d I y $.  $d J n $.  $d J s $.  $d J x $.
    $d J y $.  $d N m $.  $d N n $.  $d N s $.  $d N x $.  $d N y $.
    $d R m $.  $d R s $.  $d R x $.  $d R y $.  $d S m $.  $d S s $.
    $d S x $.  $d S y $.  $d T m $.  $d T s $.  $d m n $.  $d m ph $.
    $d m s $.  $d m x $.  $d m y $.  $d n ph $.  $d n s $.  $d n x $.
    $d n y $.  $d ph s $.  $d ph x $.  $d ph y $.  $d s x $.  $d s y $.
    $d x y $.
    erdszelem11.h1 $e |- ( ph -> N e. NN ) $.
    erdszelem11.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdszelem11.h3 $e |- I = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , < ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < ) )
  $.
    erdszelem11.h4 $e |- J = ( x e. ( 1 ... N ) |-> sup ( ( # " { y e. ~P ( 1
      ...
  x ) | ( ( F |` y ) Isom < , `' < ( y , ( F " y ) ) /\ x e. y ) } ) , RR , < )
  ) $.
    erdszelem11.h5 $e |- T = ( n e. ( 1 ... N ) |-> <. ( I ` n ) , ( J ` n ) >.
      )
  $.
    erdszelem11.h6 $e |- ( ph -> R e. NN ) $.
    erdszelem11.h7 $e |- ( ph -> S e. NN ) $.
    erdszelem11.h8 $e |- ( ph -> ( ( R - 1 ) x. ( S - 1 ) ) < N ) $.
    $( Lemma for ~ erdsze .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdszelem11 $p |- ( ph -> E. s e. ~P ( 1 ... N ) ( ( R <_ ( # ` s ) /\ ( F
      |`
  s ) Isom < , < ( s , ( F " s ) ) ) \/ ( S <_ ( # ` s ) /\ ( F |` s ) Isom < ,
  `' < ( s , ( F " s ) ) ) ) ) $=
    ( vm cv chash cfv cle wbr cima clt cres wiso wa c1 cfz co cpw wrex ccnv
    wo cmin wcel wn erdszelem10 cn adantr wf1 ltso simprl simprr erdszelem7
    cr expr gtso orim12d rexlimdva mpd r19.43 sylibr ) AEDUBZUCUDZUEUFVRIVR
    UGZUHUHIVRUIZUJUKZDULLUMUNZUOZUPZFVSUEUFVRVTUHUHUQZWAUJUKZDWDUPZURZWBWG
    URDWDUPAUAUBZJUDULEULUSUNUMUNUTVAZWJKUDULFULUSUNUMUNUTVAZURZUAWCUPWIABC
    EFGUAHIJKLMNOPQRSTVBAWMWIUAWCAWJWCUTZUKWKWEWLWHAWNWKWEAWNWKUKZUKBWJCDEI
    JLUHALVCUTZWOMVDAWCVJIVEZWONVDOVFAWNWKVGAEVCUTWORVDAWNWKVHVIVKAWNWLWHAW
    NWLUKZUKBWJCDFIKLWFAWPWRMVDAWQWRNVDPVLAWNWLVGAFVCUTWRSVDAWNWLVHVIVKVMVN
    VOWBWGDWDVPVQ $.
  $}

  ${
    $d F n $.  $d F s $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.
    $d N n $.  $d N s $.  $d N w $.  $d N x $.  $d N y $.  $d N z $.
    $d R s $.  $d R x $.  $d R y $.  $d S s $.  $d S x $.  $d S y $.
    $d n ph $.  $d n s $.  $d n w $.  $d n x $.  $d n y $.  $d n z $.
    $d ph s $.  $d ph w $.  $d ph x $.  $d ph y $.  $d ph z $.  $d s w $.
    $d s x $.  $d s y $.  $d s z $.  $d w x $.  $d w y $.  $d w z $.
    $d x y $.  $d x z $.  $d y z $.
    erdsze.h1 $e |- ( ph -> N e. NN ) $.
    erdsze.h2 $e |- ( ph -> F : ( 1 ... N ) -1-1-> RR ) $.
    erdsze.h3 $e |- ( ph -> R e. NN ) $.
    erdsze.h4 $e |- ( ph -> S e. NN ) $.
    erdsze.h5 $e |- ( ph -> ( ( R - 1 ) x. ( S - 1 ) ) < N ) $.
    $( The Erd&#337;s-Szekeres theorem.  For any injective sequence ` F `
       on the reals of length at least ` ( R - 1 ) x. ( S - 1 ) + 1 ` ,
       there is either a subsequence of length at least ` R ` on which
       ` F ` is increasing (i.e. a ` < , < ` order isomorphism) or a
       subsequence of length at least ` S ` on which ` F ` is decreasing
       (i.e. a ` < , ``' < ` order isomorphism, recalling that ` ``' < ` is
       the "greater than" relation).  This is part of Metamath 100 proof
       #73.  (Contributed by Mario Carneiro, 22-Jan-2015.) $)
    erdsze $p |- ( ph -> E. s e. ~P ( 1 ... N ) ( ( R <_ ( # ` s ) /\ ( F |` s
      )
  Isom < , < ( s , ( F " s ) ) ) \/ ( S <_ ( # ` s ) /\ ( F |` s ) Isom < , `'
  < ( s , ( F " s ) ) ) ) ) $=
    ( vx.wal vy.tru vz vw chash cima clt wiso wa vn c1 cfz co cres wel crab
    cv cpw cr csup cmpt cfv ccnv cop weq wb reseq2 isoeq1 syl isoeq4 imaeq2
    wceq isoeq5 3bitrd elequ2 anbi12d cbvrabv oveq2 elequ1 anbi2d rabeqbidv
    pweqd eqtrid imaeq2d supeq1d cbvmptv eqid erdszelem11 ) ALMBCDUAUBFUCUD
    ZUAUHZNVTPOUHZEWBQZRREWBUEZSZNOUFZTZOUBNUHZUCUDZUIZUGZQZUJRUKZULZUMWANV
    TPWBWCRRUNZWDSZWFTZOWJUGZQZUJRUKZULZUMUOULZUAEWNXAFGHNVTWMLPMUHZEXCQZRR
    EXCUEZSZLMUFZTZMUBLUHZUCUDZUIZUGZQZUJRUKNLUPZUJWLXMRXNWKXLPXNWKXFNMUFZT
    ZMWJUGXLWGXPOWJMOMUPZWEXFWFXOXQWEWBWCRRXESZXCWCRRXESZXFXQWDXEVCZWEXRUQW
    BXCEURZWBWCRRXEWDUSUTWBWCXCRRXEVAXQWCXDVCZXSXFUQWBXCEVBZXCWCXDRRXEVDUTV
    EOMNVFZVGVHXNXPXHMWJXKXNWIXJWHXIUBUCVIVMZXNXOXGXFNLMVJZVKVLVNVOVPVQNVTW
    TLPXCXDRWOXESZXGTZMXKUGZQZUJRUKXNUJWSYJRXNWRYIPXNWRYGXOTZMWJUGYIWQYKOWJ
    MXQWPYGWFXOXQWPWBWCRWOXESZXCWCRWOXESZYGXQXTWPYLUQYAWBWCRWOXEWDUSUTWBWCX
    CRWOXEVAXQYBYMYGUQYCXCWCXDRWOXEVDUTVEYDVGVHXNYKYHMWJXKYEXNXOXGYGYFVKVLV
    NVOVPVQXBVRIJKVS $.
  $}

  ${
    $d A f $.  $d A s $.  $d F f $.  $d F s $.  $d N f $.  $d N s $.
    $d R f $.  $d R s $.  $d S f $.  $d S s $.  $d f ph $.  $d f s $.
    $d ph s $.
    erdsze2lem1.h1 $e |- ( ph -> R e. NN ) $.
    erdsze2lem1.h2 $e |- ( ph -> S e. NN ) $.
    erdsze2lem1.h3 $e |- ( ph -> F : A -1-1-> RR ) $.
    erdsze2lem1.h4 $e |- ( ph -> A C_ RR ) $.
    erdsze2lem1.h5 $e |- N = ( ( R - 1 ) x. ( S - 1 ) ) $.
    erdsze2lem1.h6 $e |- ( ph -> N < ( # ` A ) ) $.
    $( Lemma for ~ erdsze2 .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdsze2lem1 $p |- ( ph -> E. f ( f : ( 1 ... ( N + 1 ) ) -1-1-> A /\ f Isom
      <
  , < ( ( 1 ... ( N + 1 ) ) , ran f ) ) ) $=
    ( c1 co clt wcel syl wb cr v.vs caddc cfz cv cen wbr wss wa wf1 crn wex
    wiso cdom cfn chash cfv cle wceq cn0 cmin cn nnm1nn0 nn0mulcld eqeltrid
    cmul peano2nn0 hashfz1 3syl adantr hashcl nn0ltp1le mpbid eqbrtrd fzfid
    syl2an simpr hashdom syl2anc wn isinffi cvv ssexg sylancl brdomg mpbird
    reex pm2.61dan domeng wor simprr sstrd ltso mpisyl simprl fz1iso isof1o
    soss enfi wf1o adantl hashen eqtr3d oveq2d f1oeq2d f1of1 f1ss wfo f1ofo
    simplrr forn isoeq5 4syl isoeq4 jca ex eximdv mpd exlimddv ) ANGNUBOZUC
    OZUAUDZUEUFZYABUGZUHZXTBCUDZUIZXTYEUJZPPYEULZUHZCUKZUAAXTBUMUFZYDUAUKZA
    BUNQZYKAYMUHZXTUOUPZBUOUPZUQUFZYKYNYOXSYPUQAYOXSURZYMAGUSQZXSUSQYRAGDNU
    TOZENUTOZVEOUSLAYTUUAADVAQYTUSQHDVBRAEVAQUUAUSQIEVBRVCVDZGVFXSVGVHZVIYN
    GYPPUFZXSYPUQUFZAUUDYMMVIAYSYPUSQUUDUUESYMUUBBVJGYPVKVOVLVMYNXTUNQZYMYQ
    YKSYNNXSVNAYMVPXTBUNVQVRVLAYMVSZUHZYKYFCUKZUUHUUGUUFUUIAUUGVPUUHNXSVNBX
    TCVTVRUUHBWAQZYKUUISAUUJUUGABTUGZTWAQUUJKWFBTWAWBWCZVIXTBCWAWDRWEWGAUUJ
    YKYLSUULUAXTBWAWHRVLAYDUHZNYAUOUPZUCOZYAPPYEULZCUKZYJUUMYAPWIZYAUNQZUUQ
    UUMYATUGTPWIUURUUMYABTAYBYCWJAUUKYDKVIWKWLYATPWQWMUUMUUFUUSUUMNXSVNZUUM
    YBUUFUUSSAYBYCWNZXTYAWRRVLZYACPWOVRUUMUUPYICUUMUUPYIUUMUUPUHZYFYHUVCXTY
    AYEUIZYCYFUVCXTYAYEWSZUVDUVCUUOYAYEWSZUVEUUPUVFUUMUUOYAPPYEWPWTZUVCUUOX
    TYAYEUVCUUNXSNUCUUMUUNXSURUUPUUMYOUUNXSUUMYOUUNURZYBUVAUUMUUFUUSUVHYBSU
    UTUVBXTYAXAVRWEAYRYDUUCVIXBVIXCZXDVLXTYAYEXERAYBYCUUPXIXTYABYEXFVRUVCUU
    OYGPPYEULZYHUVCUVJUUPUUMUUPVPUVCUVFUUOYAYEXGYGYAURUVJUUPSUVGUUOYAYEXHUU
    OYAYEXJUUOYGYAPPYEXKXLWEUVCUUOXTURUVJYHSUVIUUOYGXTPPYEXMRVLXNXOXPXQXR
    $.
  $}

  ${
    $d A s $.  $d A t $.  $d F s $.  $d F t $.  $d G s $.  $d G t $.
    $d G x $.  $d G y $.  $d N s $.  $d N t $.  $d N x $.  $d N y $.
    $d R s $.  $d R t $.  $d S s $.  $d S t $.  $d ph s $.  $d ph t $.
    $d ph x $.  $d ph y $.  $d s t $.  $d s x $.  $d s y $.  $d t x $.
    $d t y $.  $d x y $.
    erdsze2lem2.h1 $e |- ( ph -> R e. NN ) $.
    erdsze2lem2.h2 $e |- ( ph -> S e. NN ) $.
    erdsze2lem2.h3 $e |- ( ph -> F : A -1-1-> RR ) $.
    erdsze2lem2.h4 $e |- ( ph -> A C_ RR ) $.
    erdsze2lem2.h5 $e |- N = ( ( R - 1 ) x. ( S - 1 ) ) $.
    erdsze2lem2.h6 $e |- ( ph -> N < ( # ` A ) ) $.
    erdsze2lem2.h7 $e |- ( ph -> G : ( 1 ... ( N + 1 ) ) -1-1-> A ) $.
    erdsze2lem2.h8 $e |- ( ph -> G Isom < , < ( ( 1 ... ( N + 1 ) ) , ran G ) )
  $.
    $( Lemma for ~ erdsze2 .  (Contributed by Mario Carneiro,
       22-Jan-2015.) $)
    erdsze2lem2 $p |- ( ph -> E. s e. ~P A ( ( R <_ ( # ` s ) /\ ( F |` s )
      Isom
  < , < ( s , ( F " s ) ) ) \/ ( S <_ ( # ` s ) /\ ( F |` s ) Isom < , `' < ( s
  , ( F " s ) ) ) ) ) $=
    ( clt wiso wcel syl vt vx.wal vy.tru cv chash cfv cle ccom cima cres wa
    wbr ccnv wo c1 caddc co cfz cpw wrex cn0 cn cmin cmul nnm1nn0 nn0mulcld
    eqeltrid nn0p1nn cr wf1 syl2anc nn0red ltp1d eqbrtrrid erdsze wss velpw
    f1co wi crn imassrn wf f1f frnd sstrid cvv wb reex ssexg sylancl elpw2g
    mpbird adantr wceq cen vex f1imaen sylan fzfid simpr ssfi hashen breq2d
    enfii biimprd wral ad2antrr simprl sseldd simprr isorel syl12anc biimpd
    cfn ralrimivva wor elfznn nnred ssriv a1i ltso mpisyl soisores syl22anc
    soss isocnv isotr resco coeq1i coass isoeq1 isoeq5 ax-mp bitrdi anim12d
    ex sylibd isoeq4 3bitrd anbi12d eqtri cid wf1o f1ores f1ococnv2 coires1
    coeq2d eqtrdi eqtrid imaco orim12d reseq2 imaeq2 orbi12d rspcev sylan2b
    fveq2 syl6an rexlimdva mpd ) ADUAUDZUEUFZUGULZUVAFGUHZUVAUIZQQUVDUVAUJZ
    RZUKZEUVBUGULZUVAUVEQQUMZUVFRZUKZUNZUAUOHUOUPUQZURUQZUSZUTDCUDZUEUFZUGU
    LZUVQFUVQUIZQQFUVQUJZRZUKZEUVRUGULZUVQUVTQUVJUWARZUKZUNZCBUSZUTZAUADEUV
    DUVNAHVASUVNVBSAHDUOVCUQZEUOVCUQZVDUQZVAMAUWJUWKADVBSUWJVASIDVETAEVBSUW
    KVASJEVETVFVGZHVHTABVIFVJUVOBGVJZUVOVIUVDVJKOUVOBVIFGVRVKIJAUWLHUVNQMAH
    AHUWMVLVMVNVOAUVMUWIUAUVPUVAUVPSAUVAUVOVPZUVMUWIVSUAUVOVQAUWOUKZGUVAUIZ
    UWHSZUVMDUWQUEUFZUGULZUWQFUWQUIZQQFUWQUJZRZUKZEUWSUGULZUWQUXAQUVJUXBRZU
    KZUNZUWIAUWRUWOAUWRUWQBVPZAUWQGVTZBGUVAWAAUVOBGAUWNUVOBGWBZOUVOBGWCTZWD
    WEABWFSZUWRUXIWGABVIVPZVIWFSUXMLWHBVIWFWIWJUWQBWFWKTWLWMUWPUVHUXDUVLUXG
    UWPUVCUWTUVGUXCUWPUWTUVCUWPUWSUVBDUGUWPUWSUVBWNZUWQUVAWOULZAUWNUWOUXPOU
    VOBUVAGUAWPWQWRZUWPUWQXNSZUVAXNSZUXOUXPWGUWPUXSUXPUXRUWPUVOXNSUWOUXSUWP
    UOUVNWSAUWOWTZUVOUVAXAVKZUXQUWQUVAXDVKUYAUWQUVAXBVKWLZXCXEUWPUVGUWQUVEQ
    QUVFGUVAUJZUMZUHZRZUXCUWPUWQUVAQQUYDRZUVGUYFVSUWPUVAUWQQQUYCRZUYGUWPUYH
    UBUDZUCUDZQULZUYIGUFUYJGUFQULZVSZUCUVAXFUBUVAXFZUWPUYMUBUVAUVAUCUWPUYIU
    VASZUYJUVASZUKZUKZUYKUYLUYRUVOUXJQQGRZUYIUVOSUYJUVOSUYKUYLWGAUYSUWOUYQP
    XGUYRUVAUVOUYIUWPUWOUYQUXTWMZUWPUYOUYPXHXIUYRUVAUVOUYJUYTUWPUYOUYPXJXIU
    VOUXJUYIUYJQQGXKXLXMXOUWPUVOQXPZBQXPZUXKUWOUYHUYNWGUWPUVOVIVPZVIQXPZVUA
    VUCUWPUAUVOVIUVAUVOSUVAUVAUVNXQXRXSXTYAUVOVIQYEYBUWPUXNVUDVUBAUXNUWOLWM
    YABVIQYEYBAUXKUWOUXLWMUXTUBUVAUVOUCBQQGYCYDWLUVAUWQQQUYCYFTZUYGUVGUYFUW
    QUVAUVEQQQUVFUYDYGYPTUWPUYFUWQUVEQQUXBRZUXCUWPUYEUXBWNZUYFVUFWGUWPUYEFU
    YCUYDUHZUHZUXBUYEFUYCUHZUYDUHVUIUVFVUJUYDFGUVAYHYIFUYCUYDYJUUAUWPVUIFUU
    BUWQUJZUHUXBUWPVUHVUKFUWPUVAUWQUYCUUCZVUHVUKWNAUWNUWOVULOUVOBUVAGUUDWRU
    VAUWQUYCUUETUUGFUWQUUFUUHUUIZUWQUVEQQUXBUYEYKTUVEUXAWNZVUFUXCWGFGUVAUUJ
    ZUWQUVEUXAQQUXBYLYMYNYQYOUWPUVIUXEUVKUXFUWPUXEUVIUWPUWSUVBEUGUYBXCXEUWP
    UVKUWQUVEQUVJUYERZUXFUWPUYGUVKVUPVSVUEUYGUVKVUPUWQUVAUVEQQUVJUVFUYDYGYP
    TUWPVUPUWQUVEQUVJUXBRZUXFUWPVUGVUPVUQWGVUMUWQUVEQUVJUXBUYEYKTVUNVUQUXFW
    GVUOUWQUVEUXAQUVJUXBYLYMYNYQYOUUKUWGUXHCUWQUWHUVQUWQWNZUWCUXDUWFUXGVURU
    VSUWTUWBUXCVURUVRUWSDUGUVQUWQUEUUQZXCVURUWBUVQUVTQQUXBRZUWQUVTQQUXBRZUX
    CVURUWAUXBWNZUWBVUTWGUVQUWQFUULZUVQUVTQQUXBUWAYKTUVQUVTUWQQQUXBYRVURUVT
    UXAWNZVVAUXCWGUVQUWQFUUMZUWQUVTUXAQQUXBYLTYSYTVURUWDUXEUWEUXFVURUVRUWSE
    UGVUSXCVURUWEUVQUVTQUVJUXBRZUWQUVTQUVJUXBRZUXFVURVVBUWEVVFWGVVCUVQUVTQU
    VJUXBUWAYKTUVQUVTUWQQUVJUXBYRVURVVDVVGUXFWGVVEUWQUVTUXAQUVJUXBYLTYSYTUU
    NUUOUURUUPUUSUUT $.
  $}

  ${
    $d A f $.  $d A s $.  $d F f $.  $d F s $.  $d R f $.  $d R s $.
    $d S f $.  $d S s $.  $d f ph $.  $d f s $.  $d ph s $.
    erdsze2.h1 $e |- ( ph -> R e. NN ) $.
    erdsze2.h2 $e |- ( ph -> S e. NN ) $.
    erdsze2.h3 $e |- ( ph -> F : A -1-1-> RR ) $.
    erdsze2.h4 $e |- ( ph -> A C_ RR ) $.
    erdsze2.h5 $e |- ( ph -> ( ( R - 1 ) x. ( S - 1 ) ) < ( # ` A ) ) $.
    $( Generalize the statement of the Erd&#337;s-Szekeres theorem ~ erdsze
       to "sequences" indexed by an arbitrary subset of ` RR ` , which can
       be infinite.  This is part of Metamath 100 proof #73.  (Contributed
       by Mario Carneiro, 22-Jan-2015.) $)
    erdsze2 $p |- ( ph -> E. s e. ~P A ( ( R <_ ( # ` s ) /\ ( F |` s ) Isom <
      ,
  < ( s , ( F " s ) ) ) \/ ( S <_ ( # ` s ) /\ ( F |` s ) Isom < , `' < ( s , (
  F " s ) ) ) ) ) $=
    ( cbvex4vw.vf c1 cmin co clt wiso wa wbr adantr cmul caddc cfz cv chash
    wf1 crn cfv cle cima cres ccnv wo cpw wrex eqid erdsze2lem1 cn wcel wss
    cr simprl simprr erdsze2lem2 exlimddv ) AMDMNOEMNOUAOZMUBOUCOZBLUDZUFZV
    GVHUGPPVHQZRZDCUDZUEUHZUISVLFVLUJZPPFVLUKZQREVMUISVLVNPPULVOQRUMCBUNUOL
    ABLDEFVFGHIJVFUPZKUQAVKRBCDEFVHVFADURUSVKGTAEURUSVKHTABVAFUFVKITABVAUTV
    KJTVPAVFBUEUHPSVKKTAVIVJVBAVIVJVCVDVE $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Ordered words and subsequences
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d B t $.  $d R t $.  $d T t $.  $d k ph $.  $d k t $.  $d ph t $.
    ormklocald.h1 $e |- ( ph -> R Or S ) $.
    ormklocald.h2 $e |- ( ph -> A. k e. ( 0 ..^ ( T + 1 ) ) ( B ` k ) e. S ) $.
    ormklocald.h3 $e |- ( ph -> A. k e. ( 0 ..^ T ) A. t e. ( 1 ..^ ( T + 1 ) )
      (
  k < t -> ( B ` k ) R ( B ` t ) ) ) $.
    $( If elements of a certain sequence are ordered with respect to a
       certain relation, then its consecutive elements satisfy that
       relation (so-called "local monotonicity").  (Contributed by Ender
       Ting, 30-Apr-2025.) $)
    ormklocald $p |- ( ph -> A. k e. ( 0 ..^ T ) ( B ` k ) R ( B ` ( k + 1 ) )
      )
  $=
    ( cfv c1 caddc co wbr cc0 cfzo wcel clt wi cv wa wex wceq ovex elfzoelz
    isseti zred ltp1d breq2 syl5ibrcom adantl cz 1z fzoaddel mpan2 eleqtrdi
    0p1e1 oveq1i eleq1 wral r19.21bi ex syld fveq2 breq2d mpbidi eximdv mpi
    mpdd ax5e syl ralrimiva ) AGUAZBKZVNLMNZBKZDOZGPFQNZAVNVSRZUBZVRCUCZVRW
    ACUAZVPUDZCUCWBCVPVNLMUEUGWAWDVRCWDVOWCBKZDOZVRWAWAWDVNWCSOZWFVTWDWGTAV
    TWGWDVNVPSOVTVNVTVNVNPFUFUHUIWCVPVNSUJUKULWAWDWCLFLMNZQNZRZWGWFTZVTWDWJ
    TAVTWJWDVPWIRVTVPPLMNZWHQNZWIVTLUMRVPWMRUNVNPFLUOUPWLLWHQURUSUQWCVPWIUT
    UKULWAWJWKWAWKCWIAWKCWIVAGVSJVBVBVCVDVJWDWEVQVODWCVPBVEVFVGVHVIVRCVKVLV
    M $.
  $}

  ${
    $d B a $.  $d B b $.  $d B k $.  $d R a $.  $d R b $.  $d R k $.
    $d S k $.  $d T a $.  $d T b $.  $d T k $.  $d T t $.  $d a b $.
    $d a k $.  $d a ph $.  $d a t $.  $d b k $.  $d b ph $.  $d k ph $.
    $d k t $.  $d ph t $.
    ormkglobd.h1 $e |- ( ph -> R Or S ) $.
    ormkglobd.h2 $e |- ( ph -> A. k e. ( 0 ..^ ( T + 1 ) ) ( B ` k ) e. S ) $.
    ormkglobd.h3 $e |- ( ph -> A. k e. ( 0 ..^ T ) ( B ` k ) R ( B ` ( k + 1 )
      )
  ) $.
    $( If all adjacent elements of a certain sequence are ordered according
       to a relation which is a total order on S, then any element is so
       related to anything to right of it (so-called "global
       monotonicity").  Deduction form.  (Contributed by Ender Ting,
       30-Apr-2025.) $)
    ormkglobd $p |- ( ph -> A. k e. ( 0 ..^ T ) A. t e. ( 1 ..^ ( T + 1 ) ) ( k
      <
  t -> ( B ` k ) R ( B ` t ) ) ) $=
    ( vb wbr wi cc0 co c1 wcel wa cle adantl va cv clt cfv caddc cz w3a 2a1
    cfzo imp jcad elfzoelz a1d adantr zltp1led biimpd cr zred elfzoel2 1red
    3jca elfzop1le2 leadd1 biimprd sylc 3jcad ex wceq fveq2 breq2d r19.21bi
    weq wor simp1l syl elfzofz fzval3 eleqtrd sylan2 3ad2ant1 simp21 simp1r
    cfz cn0 0red readdcld elfzole1 a1i addge0d simp22 letrd elnn0z sylanbrc
    0le1 peano2zd simp23 ltp1d lttrd elfzo0z syl3anbrc eleq1w anbi2d eleq1d
    imbitrid sylbird ax6ev exlimiiv syl2anc nn0addcld ltadd1dd eleq1 vtocle
    1nn0 ovex simp3 fvoveq1 breq12d imbitrrid sylbid ax6evr sotrd ralrimivv
    fzindd syl8 ) AGUBZCUBZUCLZYEBUDZYFBUDZDLZMGNFUIOZPFPUEOZUIOZCAYEYKQZYF
    YMQZRZYGAYNRZYFUFQZYEPUEOZYFSLZYFFSLZUGZRZYJAYPYGUUCMAYPRZYGYQUUBUUDYGA
    YNAYPYGAMAYPYGUHUJYPYGYNMZAYNYOUUEYNYOYGUHUJTUKYPYGUUBMAYPYGYRYTUUAYPYR
    YGYOYRYNYFPYLULTZUMYPYGYTYPYEYFYNYEUFQZYOYENFULZUNUUFUOUPYPUUAYGYPYFUQQ
    ZFUQQZPUQQZUGZYFPUEOYLSLZUUAYPUUIUUJUUKYPYFUUFURYPFYNFUFQZYOYENFUSZUNUR
    YPUTVAYOUUMYNYFPYLVBTUULUUAUUMYFFPVCVDVEUMVFTUKVGYQYHUAUBZBUDZDLYHYSBUD
    ZDLZYHKUBZBUDZDLZYHUUTPUEOZBUDZDLYJUAYFKYSFUUPYSVHUUQUURYHDUUPYSBVIVJUA
    KVLUUQUVAYHDUUPUUTBVIVJUUPUVCVHUUQUVDYHDUUPUVCBVIVJUACVLUUQYIYHDUUPYFBV
    IVJAUUSGYKJVKZYQUUTUFQZYSUUTSLZUUTFUCLZUGZUVBUGZEDYHUVAUVDUVJAEDVMAYNUV
    IUVBVNZHVOYQUVIYHEQZUVBYNAYENYLUIOZQZUVLYNYENFWCOZUVMYENFVPYNUUNUVOUVMV
    HUUONFVQVOVRAUVLGUVMIVKZVSVTUVJAUUTUVMQZUVAEQZUVKUVJUUTWDQZYLUFQZUUTYLU
    CLUVQUVJUVFNUUTSLUVSYQUVFUVGUVHUVBWAZUVJNYSUUTUVJWEUVJYEPUVJYEUVJYNUUGA
    YNUVIUVBWBZUUHVOURZUVJUTZWFUVJUUTUWAURZUVJYEPUWCUWDUVJYNNYESLUWBYENFWGV
    ONPSLUVJWNWHWIYQUVFUVGUVHUVBWJWKUUTWLWMZUVJFUVJYNUUNUWBUUOVOZWOZUVJUUTF
    YLUWEUVJFUWGURZUVJFPUWIUWDWFYQUVFUVGUVHUVBWPZUVJFUWIWQWRUUTYLWSWTGKVLZA
    UVQRZUVRMGUWKUWLAUVNRZUVRUWKUVNUVQAGUVMKXAXBUWMUVLUWKUVRUVPUWKYHUVAEYEU
    UTBVIXCXDXEGKXFXGXHUVJAUVCUVMQZUVDEQZUVKUVJUVCWDQUVTUVCYLUCLUWNUVJUUTPU
    WFPWDQUVJXMWHXIUWHUVJUUTFPUWEUWIUWDUWJXJUVCYLWSWTAUWNRZUWOMGUVCUUTPUEXN
    YEUVCVHZUWPUWMUWOUWQUVNUWNAYEUVCUVMXKXBUWMUVLUWQUWOUVPUWQYHUVDEYEUVCBVI
    XCXDXEXLXHYQUVIUVBXOUVJAUUTYKQZUVAUVDDLZUVKUVJUVSUUNUVHUWRUWFUWGUWJUUTF
    WSWTKGVLZAUWRRZUWSMGUWTUXAYQUWSUWTUWRYNAKYKGXAXBYQUWSUWTUUSUVEUWTUVAYHU
    VDUURDUUTYEBVIUUTYEPBUEXPXQXRXSGKXTXGXHYAYQYEYNUUGAUUHTWOYNUUNAUUOTYNYS
    FSLAYENFVBTYCYDYB $.
  $}

  ${
    $( A word in two alphabets is also a word under their intersection.
       (Contributed by Ender Ting, 24-Jul-2026.) $)
    wrddin $p |- ( ( A e. Word B /\ A e. Word C ) -> A e. Word ( B i^i C ) ) $=
    ( cword wcel wa cc0 chash cfv cfzo co cin wf wrdf anim12i sylibr iswrdb
    fin ) ABDEZACDEZFZGAHIJKZBCLZAMZAUCDEUAUBBAMZUBCAMZFUDSUETUFBANCANOUBBC
    ARPUCAQP $.
  $}

  ${
    $( A word whose alphabet is intersection of two classes is also a word
       in each of those alphabets.  (Contributed by Ender Ting,
       24-Jul-2026.) $)
    wrddrin $p |- ( A e. Word ( B i^i C ) -> ( A e. Word B /\ A e. Word C ) )
      $=
    ( cin cword wcel wss inss1 sswrd ax-mp sseli inss2 jca ) ABCDZEZFABEZFA
    CEZFOPANBGOPGBCHNBIJKOQANCGOQGBCLNCIJKM $.
  $}

  ${
    $d B n $.  $d C n $.
    $( Distribution of word class constructor over class intersection.
       (Contributed by Ender Ting, 24-Jul-2026.) $)
    wrddin2 $p |- Word ( B i^i C ) = ( Word B i^i Word C ) $=
    ( vn cin cword cv wcel wa wrddrin wrddin impbii elin bitr4i eqriv ) CAB
    DEZAEZBEZDZCFZOGZSPGSQGHZSRGTUASABISABJKSPQLMN $.
  $}

  ${
    $( Words in either of two alphabets are words in their union.
       (Contributed by Ender Ting, 24-Jul-2026.) $)
    wrddun $p |- ( ( A e. Word B \/ A e. Word C ) -> A e. Word ( B u. C ) ) $=
    ( cword wcel cun wss ssun1 sswrd ax-mp sseli ssun2 jaoi ) ABDZEABCFZDZE
    ACDZENPABOGNPGBCHBOIJKQPACOGQPGCBLCOIJKM $.
  $}

  ${
    $d B n $.  $d C n $.
    $( Superadditivity of word constructor.  Class of words over union
       alphabet includes all words over either alphabet in the union; if
       ` B ` and ` C ` are non-empty and different, then this subclass
       relation is strict because of the words which have symbols both from
       ` B ` and from ` C ` .  (Contributed by Ender Ting, 24-Jul-2026.) $)
    wrddun2 $p |- ( Word B u. Word C ) C_ Word ( B u. C ) $=
    ( vn cword cun cv wcel wo elun wrddun sylbi ssriv ) CADZBDZEZABEDZCFZOG
    QMGQNGHQPGQMNIQABJKL $.
  $}

  ${
    chnerlem3.h1 $e |- ( ph -> .~ Er A ) $.
    chnerlem3.h2 $e |- ( ph -> C e. ( .~ Chain A ) ) $.
    chnerlem3.h3 $e |- ( ph -> J e. ( 0 ..^ ( # ` C ) ) ) $.
    chnerlem3.h4 $e |- ( ph -> I e. ( 0 ..^ ( # ` C ) ) ) $.
    $( Lemma for ~ chner - trichotomy of integers within the word's domain.
       (Contributed by Ender Ting, 29-Jan-2026.) $)
    chnerlem3 $p |- ( ph -> ( I e. ( 0 ..^ J ) \/ J e. ( 0 ..^ I ) \/ I = J ) )
  $=
    ( clt wbr w3o cc0 cfzo co wcel cr syl adantr wceq chash cfv cz elfzoelz
    zred lttri4 syl2anc 3orcomb sylib wa cn0 w3a elfzonn0 simpr 3jca sylibr
    elfzo0z ex idd 3orim123d mpd ) AEFKLZFEKLZEFUAZMZENFOPQZFNEOPQZVEMAVCVE
    VDMZVFAERQFRQVIAEAENCUBUCZOPZQZEUDQZJENVJUESZUFAFAFVKQZFUDQZIFNVJUESZUF
    EFUGUHVCVEVDUIUJAVCVGVDVHVEVEAVCVGAVCUKZEULQZVPVCUMVGVRVSVPVCAVSVCAVLVS
    JEVJUNSTAVPVCVQTAVCUOUPEFURUQUSAVDVHAVDUKZFULQZVMVDUMVHVTWAVMVDAWAVDAVO
    WAIFVJUNSTAVMVDVNTAVDUOUPFEURUQUSAVEUTVAVB $.
  $}

  ${
    $d .< n $.  $d A n $.  $d B n $.  $d R n $.
    $( Satisfying two chain relations makes a chain under their
       intersection.  (Contributed by Ender Ting, 24-Jul-2026.) $)
    chnrin $p |- ( ( A e. ( R Chain B ) /\ A e. ( .< Chain B ) ) -> A e. ( ( R
  i^i .< ) Chain B ) ) $=
    ( vn cchn wcel wa cword cv c1 cmin cfv wbr wral adantr simprbi r19.21bi
    ischn sylanbrc co cin cdm cc0 csn cdif simplbi adantl brin ralrimiva )
    ABCFGZABDFGZHZABIGZEJZKLUAAMZUOAMZCDUBZNZEAUCUDUEUFZOABURFGUKUNULUKUNUP
    UQCNZEUTOZBACESZUGPUMUSEUTUMUOUTGHVAUPUQDNZUSUMVAEUTUKVBULUKUNVBVCQPRUM
    VDEUTULVDEUTOZUKULUNVEBADESQUHRUPUQCDUITUJBAUREST $.
  $}

  ${
    $d .< x $.  $d A x $.  $d I x $.  $d W x $.  $d ph x $.
    chnsubseqword.h1 $e |- ( ph -> W e. ( .< Chain A ) ) $.
    chnsubseqword.h2 $e |- ( ph -> I e. ( < Chain ( 0 ..^ ( # ` W ) ) ) ) $.
    $( A subsequence of a chain is a word.  (Contributed by Ender Ting,
       22-Jan-2026.) $)
    chnsubseqword $p |- ( ph -> ( W o. I ) e. Word A ) $=
    ( vx.wal cc0 cfzo co wf cn0 cword wcel chash cfv adantr chnwrd syl ccom
    cv wrex wceq cchn wrdf clt fcod simpr oveq2d feq2d mpbird lencl rspcime
    wa iswrd sylibr ) AIHUBZJKZBEDUAZLZHMUCUTBNZOAVAHDPQZMAURVCUDZUOZVAIVCJ
    KZBUTLVEVFIEPQJKZBEDVEEVBOVGBELVEBECAEBCUEOVDFRSBEUFTVEDVGNOZVFVGDLAVHV
    DAVGDUGGSZRVGDUFTUHVEUSVFBUTVEURVCIJAVDUIUJUKULAVHVCMOVIVGDUMTUNBUTHUPU
    Q $.
  $}

  ${
    chnsubseqwl.h1 $e |- ( ph -> W e. ( .< Chain A ) ) $.
    chnsubseqwl.h2 $e |- ( ph -> I e. ( < Chain ( 0 ..^ ( # ` W ) ) ) ) $.
    $( A subsequence of a chain has the same length as its indexing
       sequence.  (Contributed by Ender Ting, 22-Jan-2026.) $)
    chnsubseqwl $p |- ( ph -> ( # ` ( W o. I ) ) = ( # ` I ) ) $=
    ( cc0 chash cfv cfzo co wceq cdm wcel syl wrddm wbr wb c0 crn wss cword
    ccom wf clt chnwrd wrdf frnd sseqtrrd dmcosseq chnsubseqword 3eqtr3d wa
    cz 0z cn0 lencl nn0zd simpr fzoopth mp3an2ani eqid biantrur bitr4di cle
    oveq2d fzo0 eqtr3di eqeq1d eqcom bitrdi adantr syl2anc nn0le0eq0 biimpa
    0zd fzon sylan adantlr id eqbrtrdi adantl impbida a1i 3bitrd 3bitr2d wo
    0le0 nn0ge0d 0red nn0red leloed mpbid mpjaodan ) AHEDUDZIJZKLZHDIJZKLZM
    ZWQWSMZAWPNZDNZWRWTADUAZENZUBXCXDMAXEHEIJKLZXFAWTXGDADXGUCOZWTXGDUEAXGD
    UFGUGZXGDUHPUIAEBUCZOXFXGMABECFUGBEQPUJEDUKPAWPXJOZXCWRMABCDEFGULZBWPQP
    AXHXDWTMXIXGDQPUMAHWQUFRZXAXBSHWQMZAXMUNXAHHMZXBUNZXBHUOOZAWQUOOXMXMXAX
    PSUPAWQAXKWQUQOXLBWPURPZUSAXMUTHWSHWQVAVBXOXBHVCVDVEAXNUNZXAWTTMZWSHVFR
    ZXBXSXATWTMXTXSWRTWTXSHHKLWRTXSHWQHKAXNUTZVGHVHVIVJTWTVKVLXSXQWSUOOZYAX
    TSXSVQAYCXNAWSAXHWSUQOZXIXGDURPZUSVMHWSVRVNXSYAWSHMZHWSMZXBXSYAYFAYAYFX
    NAYDYAYFYEYDYAYFWSVOVPVSVTYFYAXSYFWSHHVFYFWAWIWBWCWDYFYGSXSWSHVKWEXSHWQ
    WSYBVJWFWGAHWQVFRXMXNWHAWQXRWJAHWQAWKAWQXRWLWMWNWOWN $.
  $}

  ${
    $d A n $.  $d B n $.  $d C n $.  $d R n $.
    $( A chain in two alphabets at once is also a chain in their
       intersection.  (Contributed by Ender Ting, 24-Jul-2026.) $)
    chndin $p |- ( ( A e. ( R Chain B ) /\ A e. ( R Chain C ) ) -> A e. ( R
      Chain
  ( B i^i C ) ) ) $=
    ( vn cchn wcel wa cin cword cv c1 cmin co cfv wbr cdm id chnwrd ischn
    cc0 csn cdif wral wrddin syl2an simprbi adantr sylanbrc ) ABDFGZACDFGZH
    ABCIZJGZEKZLMNAOUNAODPEAQUAUBUCUDZAULDFGUJABJGZACJGUMUKUJBADUJRSUKCADUK
    RSABCUEUFUJUOUKUJUPUOBADETUGUHULADETUI $.
  $}

  ${
    $( A chain of elements satisfying two relations at once is a chain
       under either of them.  (Contributed by Ender Ting, 24-Jul-2026.) $)
    chnrrin $p |- ( A e. ( ( R i^i .< ) Chain B ) -> ( A e. ( R Chain B ) /\ A
      e.
  ( .< Chain B ) ) ) $=
    ( cin cchn wcel wss inss1 chnrss ax-mp sseli inss2 jca ) ABCDEZFZGABCFZ
    GABDFZGPQAOCHPQHCDIBCOJKLPRAODHPRHCDMBDOJKLN $.
  $}

  ${
    $d .< n $.  $d B n $.  $d R n $.
    $( Distribution of chain class constructor over relation intersection.
       (Contributed by Ender Ting, 24-Jul-2026.) $)
    chnrin2 $p |- ( ( R i^i .< ) Chain B ) = ( ( R Chain B ) i^i ( .< Chain B )
      )
  $=
    ( vn cin cchn cv wcel wa chnrrin chnrin impbii elin bitr4i eqriv ) DABC
    EFZABFZACFZEZDGZPHZTQHTRHIZTSHUAUBTABCJTABCKLTQRMNO $.
  $}

  ${
    $( Satisfying either of two chain relations is sufficient to make a
       chain under their union.  (Contributed by Ender Ting,
       24-Jul-2026.) $)
    chnrun $p |- ( ( A e. ( R Chain B ) \/ A e. ( .< Chain B ) ) -> A e. ( ( R
      u.
  .< ) Chain B ) ) $=
    ( cchn wcel cun wss ssun1 chnrss ax-mp sseli ssun2 jaoi ) ABCEZFABCDGZE
    ZFABDEZFOQACPHOQHCDIBPCJKLRQADPHRQHDCMBPDJKLN $.
  $}

  ${
    $d .< n $.  $d B n $.  $d R n $.
    $( Superadditivity of chain constructor over relation parameter.
       (Contributed by Ender Ting, 24-Jul-2026.) $)
    chnrun2 $p |- ( ( R Chain B ) u. ( .< Chain B ) ) C_ ( ( R u. .< ) Chain B
      )
  $=
    ( vn cchn cun cv wcel wo elun chnrun sylbi ssriv ) DABEZACEZFZABCFEZDGZ
    PHRNHROHIRQHRNOJRABCKLM $.
  $}

  ${
    $( A chain whose alphabet is intersection of two classes is also a
       chain in each of those alphabets.  (Contributed by Ender Ting,
       24-Jul-2026.) $)
    chndrin $p |- ( A e. ( R Chain ( B i^i C ) ) -> ( A e. ( R Chain B ) /\ A
      e.
  ( R Chain C ) ) ) $=
    ( cin cchn wcel wss inss1 chndss ax-mp sseli inss2 jca ) ABCEZDFZGABDFZ
    GACDFZGPQAOBHPQHBCIOBDJKLPRAOCHPRHBCMOCDJKLN $.
  $}

  ${
    $d B n $.  $d C n $.  $d R n $.
    $( Distribution of chain class constructor over alphabet intersection.
       (Contributed by Ender Ting, 24-Jul-2026.) $)
    chndin2 $p |- ( R Chain ( B i^i C ) ) = ( ( R Chain B ) i^i ( R Chain C ) )
  $=
    ( vn cin cchn cv wcel wa chndrin chndin impbii elin bitr4i eqriv ) DABE
    CFZACFZBCFZEZDGZPHZTQHTRHIZTSHUAUBTABCJTABCKLTQRMNO $.
  $}

  ${
    $( Chains in either of two alphabets are chains in their union.
       (Contributed by Ender Ting, 24-Jul-2026.) $)
    chndun $p |- ( ( A e. ( R Chain B ) \/ A e. ( R Chain C ) ) -> A e. ( R
      Chain
  ( B u. C ) ) ) $=
    ( cchn wcel cun wss ssun1 chndss ax-mp sseli ssun2 jaoi ) ABDEZFABCGZDE
    ZFACDEZFOQABPHOQHBCIBPDJKLRQACPHRQHCBMCPDJKLN $.
  $}

  ${
    $d B n $.  $d C n $.  $d R n $.
    $( Superaddivity of chain constructor over alphabet parameter.
       (Contributed by Ender Ting, 24-Jul-2026.) $)
    chndun2 $p |- ( ( R Chain B ) u. ( R Chain C ) ) C_ ( R Chain ( B u. C ) )
      $=
    ( vn cchn cun cv wcel wo elun chndun sylbi ssriv ) DACEZBCEZFZABFCEZDGZ
    PHRNHROHIRQHRNOJRABCKLM $.
  $}

  ${
    $d .~ c $.  $d .~ d $.  $d .~ i $.  $d .~ j $.  $d .~ x $.  $d A c $.
    $d A d $.  $d A i $.  $d A j $.  $d A x $.  $d C c $.  $d C d $.
    $d C i $.  $d C j $.  $d C x $.  $d J c $.  $d J d $.  $d J i $.
    $d J j $.  $d J x $.  $d c d $.  $d c i $.  $d c j $.  $d c ph $.
    $d c x $.  $d d i $.  $d d j $.  $d d ph $.  $d d x $.  $d i j $.
    $d i ph $.  $d i x $.  $d j ph $.  $d j x $.  $d ph x $.
    chnerlem1.h1 $e |- ( ph -> .~ Er A ) $.
    chnerlem1.h2 $e |- ( ph -> C e. ( .~ Chain A ) ) $.
    chnerlem1.h3 $e |- ( ph -> J e. ( 0 ..^ ( # ` C ) ) ) $.
    $( In a chain constructed on an equivalence relation, the last element
       is equivalent to any.  This theorem is a translation of ~ chnub to
       equivalence relations.  (Contributed by Ender Ting, 29-Jan-2026.) $)
    chnerlem1 $p |- ( ph -> ( C ` J ) .~ ( lastS ` C ) ) $=
    ( vi cfv wbr cc0 chash cfzo co wceq fveq2 c0 wcel wa vc vd vj vx.wal cv
    clsw breq1d wral cconcat oveq2d fveq1 breq12d raleqbidv cbvralvw bitrid
    cs1 weq wne wn hash0 0nnn eqneltri fzo0n0 mtbir nne mpbi rzal mp1i cchn
    cn wer ad6antr simp-5r erref cword simp-6r chnwrd csn simplr ccatws1len
    wo c1 caddc syl eqtr2di eqcomd adantl oveq1d 0p1e1 eqtrdi eqtrd eleqtrd
    fzo01 eleqtrdi elsnd ccats1val2 syl3anc lswccats1 syl2anc 3brtr4d simpr
    simp-4r neneq orcnd ersym eqbrtrd wb ccats1val1 ralbidva mpbid ad2antrr
    adantr cuz cn0 simp-7r lencl biimpi 3syl fzosplitsni df-ne bilani olcnd
    elnn0uz rspcdva pm2.61dane ertrd breqtrrd ralrimiva chnind ) AIUEZCJZCU
    FJZDKZECJZYLDKILCMJZNOZEYJEPYKYNYLDYJECQUGAYJUAUEZJZYQUFJZDKZILYQMJZNOZ
    UHZYJRJZRUFJZDKZILRMJZNOZUHZYJUBUEZJZUUJUFJZDKZILUUJMJZNOZUHZUCUEZUUJUD
    UEZUPUIOZJZUUSUFJZDKZUCLUUSMJZNOZUHZYMIYPUHUDBCDUAUBYQRPZYTUUFIUUBUUHUV
    FUUAUUGLNYQRMQUJUVFYRUUDYSUUEDYJYQRUKYQRUFQULUMUAUBUQZYTUUMIUUBUUOUVGUU
    AUUNLNYQUUJMQUJUVGYRUUKYSUULDYJYQUUJUKYQUUJUFQULUMUUCUUQYQJZYSDKZUCUUBU
    HYQUUSPZUVEYTUVIIUUBUCIUCUQZYRUVHYSDYJUUQYQQUGUNUVJUVIUVBUCUUBUVDUVJUUA
    UVCLNYQUUSMQUJUVJUVHUUTYSUVADUUQYQUUSUKYQUUSUFQULUMUOYQCPZYTYMIUUBYPUVL
    UUAYOLNYQCMQUJUVLYRYKYSYLDYJYQCUKYQCUFQULUMGUUHRPZUUIAUUHRURZUSUVMUVNUU
    GVJSUUGLVJUTVAVBUUGVCVDUUHRVEVFUUFIUUHVGVHAUUJBDVISZTZUURBSZTZUUJRPZUUL
    UURDKZWAZTZUUPTZUVBUCUVDUWCUUQUVDSZTZUVBUUJRUWEUVSTZUURUURUUTUVADUWFUUR
    DBABDVKZUVOUVQUWAUUPUWDUVSFVLUVPUVQUWAUUPUWDUVSVMZVNUWFUUJBVOSZUVQUUQUU
    NPZUUTUURPZUWFBUUJDAUVOUVQUWAUUPUWDUVSVPVQZUWHUWFUUQLUUNUWFUUQLUWFUUQLW
    BNOZLVRUWFUUQUVDUWMUWCUWDUVSVSUWFUVCWBLNUWFUVCUUNWBWCOZWBUWFUWIUVCUWNPZ
    UWLBUUJUURVTZWDUWFUWNLWBWCOWBUWFUUNLWBWCUVSUUNLPUWEUVSLUUNUVSUUNUUGLUUJ
    RMQUTWEZWFWGWHWIWJWKUJWLWMWNWOUVSLUUNPUWEUWQWGWKUURUUQBUUJWPZWQUWFUWIUV
    QUVAUURPZUWLUWHUURBUUJWRZWSWTUWEUUJRURZTZUUTUURUVADUXBUUTUULUURDBAUWGUV
    OUVQUWAUUPUWDUXAFVLZUXBUUTUULDKZUUQUUNUXBUWJTZUUTUURUULDUXEUWIUVQUWJUWK
    UXBUWIUWJUXBBUUJDAUVOUVQUWAUUPUWDUXAVPVQZXLUVPUVQUWAUUPUWDUXAUWJVPUXBUW
    JXAUWRWQUXBUURUULDKUWJUXBUULUURDBUXCUXBUVSUVTUVRUWAUUPUWDUXAXBUXAUVSUSU
    WEUUJRXCWGXDZXEXLXFUXBUUQUUNURZTZYJUUSJZUULDKZUXDIUUOUUQUVKUXJUUTUULDYJ
    UUQUUSQUGUXIUUPUXKIUUOUHZUWBUUPUWDUXAUXHXBUVPUUPUXLXGUVQUWAUUPUWDUXAUXH
    UVPUUMUXKIUUOUVPYJUUOSZTZUUKUXJUULDUXNUXJUUKUXNUWIUXMUXJUUKPUXNBUUJDAUV
    OUXMVSVQUVPUXMXAUURYJBUUJXHWSWFUGXIVLXJUXIUUQUUOSZUWJUXIUUQLUWNNOZSZUXO
    UWJWAZUWEUXQUXAUXHUWEUUQUVDUXPUWCUWDXAUWEUVCUWNLNUWEUWIUWOUWEBUUJDAUVOU
    VQUWAUUPUWDVMVQUWPWDUJWLXKUXIUUNLXMJSZUXQUXRXGUXIUWIUUNXNSZUXSUXIBUUJDA
    UVOUVQUWAUUPUWDUXAUXHXOVQBUUJXPUXTUXSUUNYCXQXRLUUNUUQXSWDXJUXHUWJUSUXBU
    UQUUNXTYAYBYDYEUXGYFUXBUWIUVQUWSUXFUVPUVQUWAUUPUWDUXAVMUWTWSYGYEYHYIHYD
    $.
  $}

  ${
    chnerlem2.h1 $e |- ( ph -> .~ Er A ) $.
    chnerlem2.h2 $e |- ( ph -> C e. ( .~ Chain A ) ) $.
    chnerlem2.h3 $e |- ( ph -> J e. ( 0 ..^ ( # ` C ) ) ) $.
    $( Lemma for ~ chner where the I-th element comes before the J-th.
       (Contributed by Ender Ting, 29-Jan-2026.) $)
    chnerlem2 $p |- ( ( ph /\ I e. ( 0 ..^ J ) ) -> ( C ` I ) .~ ( C ` J ) ) $=
    ( cc0 cfzo co wcel wa c1 cfv adantr syl wceq syl2anc cpfx clsw wer cchn
    caddc chash cfz fzofzp1 pfxchn animorrl cuz cn0 elfzonn0 elnn0uz biimpi
    wo wb 3syl fzosplitsni mpbird simpr cword chnwrd pfxlen oveq2d eleqtrrd
    syldan chnerlem1 pfxfv syl3anc cmin lencl fz0add1fz1 pfxfvlsw cz adantl
    elfzoel2 zcnd 1cnd pncand fveq2d eqtrd 3brtr3d ) AEJFKLMZNZECFOUELZUALZ
    PZWGUBPZECPZFCPZDWEBWGDEABDUCWDGQWEBCDWFACBDUDMWDHQWEFJCUFPZKLMZWFJWLUG
    LMZAWMWDIQJWLFUHZRZUIAWDEJWFKLZMZEJWGUFPZKLZMWEWRWDEFSZUPZAWDXAUJWEFJUK
    PMZWRXBUQAXCWDAWMFULMZXCIFWLUMXDXCFUNUOURQJFEUSRUTZAWRNZEWQWTAWRVAXFWSW
    FJKXFCBVBMZWNWSWFSAXGWRABCDHVCZQAWNWRAWMWNIWORQBCWFVDTVEVFVGVHWEXGWNWRW
    HWJSAXGWDXHQZWPXEEWFBCVIVJWEWIWFOVKLZCPZWKWEXGWFOWLUGLMZWIXKSXIAXLWDAWL
    ULMZWMXLAXGXMXHBCVLRIWLFVMTQWFBCVNTWEXJFCWEFOWEFWDFVOMAEJFVQVPVRWEVSVTW
    AWBWC $.
  $}

  ${
    chner.h1 $e |- ( ph -> .~ Er A ) $.
    chner.h2 $e |- ( ph -> C e. ( .~ Chain A ) ) $.
    chner.h3 $e |- ( ph -> J e. ( 0 ..^ ( # ` C ) ) ) $.
    chner.h4 $e |- ( ph -> I e. ( 0 ..^ ( # ` C ) ) ) $.
    $( Any two elements are equivalent in a chain constructed on an
       equivalence relation.  (Contributed by Ender Ting, 29-Jan-2026.) $)
    chner $p |- ( ph -> ( C ` I ) .~ ( C ` J ) ) $=
    ( cc0 cfzo co wcel cfv wbr wceq chnerlem2 wa adantr ersym adantl chnwrd
    fveq2 cword chash wrdsymbcl syl2anc erref eqbrtrd chnerlem3 mpjao3dan
    wer ) AEKFLMNECOZFCOZDPFKELMNZEFQZABCDEFGHIRAUPSUOUNDBABDUMZUPGTABCDFEG
    HJRUAAUQSZUNUOUODUQUNUOQAEFCUDUBUSUODBAURUQGTAUOBNZUQACBUENFKCUFOLMNUTA
    BCDHUCIFBCUGUHTUIUJABCDEFGHIJUKUL $.
  $}

  ${
    $d .< x $.  $d A x $.  $d I x $.  $d W x $.  $d ph x $.
    chnsubseq.h1 $e |- ( ph -> W e. ( .< Chain A ) ) $.
    chnsubseq.h2 $e |- ( ph -> I e. ( < Chain ( 0 ..^ ( # ` W ) ) ) ) $.
    chnsubseq.h3 $e |- ( ph -> .< Po A ) $.
    $( An order-preserving subsequence of an ordered chain is itself a
       chain.  (Contributed by Ender Ting, 22-Jan-2026.) $)
    chnsubseq $p |- ( ph -> ( W o. I ) e. ( .< Chain A ) ) $=
    ( vx.wal wcel co cfv wbr cc0 adantr chash cfzo clt syl cz ccom cword cv
    c1 cmin cdm csn cdif wral cchn chnsubseqword wa wpo wf chnwrd wrdf wceq
    eldifi wrddm chnsubseqwl oveq2d eqtrd eleq2d biimpa sylan2 ffvelcdmd cn
    cn0 cle wne elfzonn0 simpr eldifsnbd elnnne0 sylanbrc nnm1ge0 cr nn0red
    peano2rem lencl ltm1d adantl eleqtrd elfzolt2 breqtrd lttrd wb elfzoelz
    peano2zm 3syl 0zd nn0zd elfzo syl3anc mpbir2and 3eqtr4d difeq1d chnltm1
    elfzo0z syl3anbrc chnlt fvco3d 3brtr4d ralrimiva ischn ) AEDUAZBUBJZIUC
    ZUDUEKZXFLZXHXFLZCMZIXFUFZNUGZUHZUIXFBCUJZJABCDEFGUKZAXLIXOAXHXOJZULZXI
    DLZELXHDLZELXJXKCXSBECXTYAABCUMXRHOAEXPJXRFOXSNDPLZQKZNEPLZQKZXHDXSDYEU
    BJZYCYEDUNAYFXRAYEDRGUOZOYEDUPSZXRAXHXMJZXHYCJZXHXMXNURZAYIYJAXMYCXHAXM
    NXFPLZQKZYCAXGXMYMUQZXQBXFUSSZAYLYBNQABCDEFGUTZVAZVBVCVDVEZVFZXSXTVHJZY
    ATJZXTYARMXTNYAQKJXSXTYEJYTXSYCYEXIDYHXSXIYCJZNXIVIMZXIYBRMZXSXHVGJZUUC
    XSXHVHJZXHNVJUUEXSYJUUFYRXHYBVKSZXSXHXMNAXRVLVMXHVNVOXHVPSXSXIXHYBXSXHV
    QJXIVQJXSXHUUGVRZXHVSSUUHXSYBAYBVHJZXRAYFUUIYGYEDVTSZOVRXSXHUUHWAXSXHYL
    YBRXSXHYMJXHYLRMXSXHXMYMXRYIAYKWBAYNXRYOOWCXHNYLWDSAYLYBUQXRYPOWEWFXSXI
    TJZNTJYBTJZUUBUUCUUDULWGXSYJXHTJUUKYRXHNYBWHXHWIWJXSWKAUULXRAYBUUJWLOXI
    NYBWMWNWOZVFXTYDVKSXSYAYEJUUAYSYANYDWHSXSYEDRXHADYERUJJXRGOAXRXHDUFZXNU
    HZJAXOUUOXHAXMUUNXNAYMYCXMUUNYQYOAYFUUNYCUQYGYEDUSSWPWQVCVDWRXTYAWSWTXA
    XSYCYEXIEDYHUUMXBXSYCYEXHEDYHYRXBXCXDBXFCIXEVO $.
  $}

  ${
    chnsuslle.h1 $e |- ( ph -> W e. ( .< Chain A ) ) $.
    chnsuslle.h2 $e |- ( ph -> I e. ( < Chain ( 0 ..^ ( # ` W ) ) ) ) $.
    chnsuslle.h3 $e |- ( ph -> .< Po A ) $.
    $( Length of a subsequence is bounded by the length of original chain.
       (Contributed by Ender Ting, 30-Jan-2026.) $)
    chnsuslle $p |- ( ph -> ( # ` ( W o. I ) ) <_ ( # ` W ) ) $=
    ( chash cfv cc0 cfzo co ccom cle clt cr wpo syl wcel cvv ltso sopo mp1i
    wor wss wi fzossz zssre sstri a1i poss mpd ovexd chnpolleha chnsubseqwl
    cz cn0 wceq cword chnwrd lencl hashfzo0 eqcomd 3brtr4d ) ADIJKEIJZLMZIJ
    ZEDNIJVFOAVGDPUAAQPRZVGPRZQPUEVIAUBQPUCUDAVGQUFZVIVJUGVKAVGUQQKVFUHUIUJ
    UKVGQPULSUMGAKVFLUNUOABCDEFGUPAVHVFAVFURTZVHVFUSAEBUTTVLABECFVABEVBSVFV
    CSVDVE $.
  $}

