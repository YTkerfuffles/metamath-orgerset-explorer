$(
###############################################################################
  TG (TARSKI-GROTHENDIECK) SET THEORY
###############################################################################
$)


$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Inaccessibles
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Weakly and strongly inaccessible cardinals
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
$( Weakly inaccessible $)
$( Strongly inaccessible $)
    $( The class of weak inaccessibles. $)
    cwina $a class InaccW $.
  $}

  ${
    $( The class of strong inaccessibles. $)
    cina $a class Inacc $.
  $}

  ${
    $d x y $.  $d x z $.  $d y z $.
    $( An ordinal is weakly inaccessible iff it is a regular limit
       cardinal.  Note that our definition allows ` _om ` as a weakly
       inaccessible cardinal.  (Contributed by Mario Carneiro,
       22-Jun-2013.) $)
    df-wina $a |- InaccW = { x | ( x =/= (/) /\ ( cf ` x ) = x /\ A. y e. x E.
      z
  e. x y ~< z ) } $.
  $}

  ${
    $d x y $.
    $( An ordinal is strongly inaccessible iff it is a regular strong limit
       cardinal, which is to say that it dominates the powersets of every
       smaller ordinal.  (Contributed by Mario Carneiro, 22-Jun-2013.) $)
    df-ina $a |- Inacc = { x | ( x =/= (/) /\ ( cf ` x ) = x /\ A. y e. x ~P y
      ~<
  x ) } $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d x y $.  $d x z $.  $d y z $.
    $( Conditions of weak inaccessibility.  (Contributed by Mario Carneiro,
       22-Jun-2013.) $)
    elwina $p |- ( A e. InaccW <-> ( A =/= (/) /\ ( cf ` A ) = A /\ A. x e. A
      E.
  y e. A x ~< y ) ) $=
    ( vz cwina wcel cvv c0 wne ccf cfv wceq cv csdm wbr wrex wral elex fvex
    w3a eleq1 mpbii 3ad2ant2 neeq1 wb fveq2 eqeq12 mpancom rexeq raleqbi1dv
    3anbi123d df-wina elab2g pm5.21nii ) BEFBGFZBHIZBJKZBLZAMCMNOZCBPZABQZT
    ZBERURUPUOVAURUQGFUOBJSUQBGUAUBUCDMZHIZVCJKZVCLZUSCVCPZAVCQZTVBDBEGVCBL
    ZVDUPVFURVHVAVCBHUDVEUQLVIVFURUEVCBJUFVEUQVCBUGUHVGUTAVCBUSCVCBUIUJUKDA
    CULUMUN $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( Conditions of strong inaccessibility.  (Contributed by Mario
       Carneiro, 22-Jun-2013.) $)
    elina $p |- ( A e. Inacc <-> ( A =/= (/) /\ ( cf ` A ) = A /\ A. x e. A ~P
      x
  ~< A ) ) $=
    ( vy.tru cina wcel cvv wne ccf cfv wceq cpw csdm wbr wral w3a elex fvex
    c0 cv eleq1 mpbii 3ad2ant2 neeq1 wb eqeq12 mpancom raleqbi1dv 3anbi123d
    fveq2 breq2 df-ina elab2g pm5.21nii ) BDEBFEZBRGZBHIZBJZASKZBLMZABNZOZB
    DPUQUOUNUTUQUPFEUNBHQUPBFTUAUBCSZRGZVBHIZVBJZURVBLMZAVBNZOVACBDFVBBJZVC
    UOVEUQVGUTVBBRUCVDUPJVHVEUQUDVBBHUIVDUPVBBUEUFVFUSAVBBVBBURLUJUGUHCAUKU
    LUM $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( A weakly inaccessible cardinal is an ordinal.  (Contributed by Mario
       Carneiro, 29-May-2014.) $)
    winaon $p |- ( A e. InaccW -> A e. On ) $=
    ( vx.wal vy.tru cwina wcel wne ccf cfv wceq csdm wbr wrex wral w3a con0
    c0 cv elwina cfon eleq1 mpbii 3ad2ant2 sylbi ) ADEAPFZAGHZAIZBQCQJKCALB
    AMZNAOEZBACRUFUDUHUGUFUEOEUHASUEAOTUAUBUC $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( Lemma for ~ inawina .  (Contributed by Mario Carneiro,
       8-Jun-2014.) $)
    inawinalem $p |- ( A e. On -> ( A. x e. A ~P x ~< A -> A. x e. A E. y e. A
      x
  ~< y ) ) $=
    ( con0 wcel cv cpw csdm wbr wrex wa cen cdom sdomdom cdm ondomen isnum2
    ccrd sylib mpd sylan2 ensdomtr ad2ant2l wi sdomel ad2ant2r canth2 ensym
    vex sdomentr sylancr ad2antlr jca expcom reximdv2 ex ralimdv ) BDEZAFZG
    ZBHIZUSCFZHIZCBJZABURVAVDURVAKZVBUTLIZCDJZVDVAURUTBMIZVGUTBNURVHKUTROEV
    GBUTPCUTQSUAVEVFVCCDBVBDEZVFKZVEVBBEZVCKVJVEKZVKVCVLVBBHIZVKVFVAVMVIURV
    BUTBUBUCVIURVMVKUDVFVAVBBUEUFTVFVCVIVEVFUSUTHIUTVBLIVCUSAUIUGVBUTUHUSUT
    VBUJUKULUMUNUOTUPUQ $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( Every strongly inaccessible cardinal is weakly inaccessible.
       (Contributed by Mario Carneiro, 29-May-2014.) $)
    inawina $p |- ( A e. Inacc -> A e. InaccW ) $=
    ( vx.wal vy.tru c0 wne ccf cfv wceq cv cpw csdm wbr wral wrex cina wcel
    w3a cwina con0 idd cfon eleq1 mpbii 3ad2ant2 inawinalem 3anim123d mpcom
    elina elwina 3imtr4i ) ADEZAFGZAHZBIZJAKLBAMZQZUKUMUNCIKLCANBAMZQZAOPAR
    PASPZUPURUMUKUSUOUMULSPUSAUAULASUBUCUDUSUKUKUMUMUOUQUSUKTUSUMTBACUEUFUG
    BAUHBACUIUJ $.
  $}

  ${
    $( ` _om ` is a strongly inaccessible cardinal.  (Many definitions of
       "inaccessible" explicitly disallow ` _om ` as an inaccessible
       cardinal, but this choice allows to reuse our results for
       inaccessibles for ` _om ` .)  (Contributed by Mario Carneiro,
       29-May-2014.) $)
    omina $p |- _om e. Inacc $=
    ( vx.wal com cina wcel c0 wne ccf cfv wceq cv cpw csdm wbr peano1 ne0ii
    wral cfom cfn nnfi sylib pwfi isfinite rgen elina mpbir3an ) BCDBEFBGHB
    IAJZKZBLMZABPEBNOQUHABUFBDZUGRDZUHUIUFRDUJUFSUFUATUGUBTUCABUDUE $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( A weakly inaccessible cardinal is a cardinal.  (Contributed by Mario
       Carneiro, 29-May-2014.) $)
    winacard $p |- ( A e. InaccW -> ( card ` A ) = A ) $=
    ( vx.wal vy.tru cwina wcel wne ccf cfv wceq csdm wbr wrex wral w3a ccrd
    c0 cv elwina cardcf fveq2 id 3eqtr3a 3ad2ant2 sylbi ) ADEAPFZAGHZAIZBQC
    QJKCALBAMZNAOHZAIZBACRUGUEUJUHUGUFOHUFUIAASUFAOTUGUAUBUCUD $.
  $}

  ${
    $d A w $.  $d A x $.  $d A y $.  $d A z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( A weakly inaccessible cardinal is infinite.  (Contributed by Mario
       Carneiro, 29-May-2014.) $)
    winainflem $p |- ( ( A =/= (/) /\ A e. On /\ A. x e. A E. y e. A x ~< y )
      ->
  _om C_ A ) $=
    ( vz vw c0 con0 wcel cv csdm wbr wrex w3a com wss wn wceq wa eleq2 syl
    wne wral csuc wo nn0suc simp1 necon2bi wi vex sucid mpbiri adantl breq1
    rexbidv breq2 cbvrexvw bitrdi rspcv cdom biimpa 3ad2antl2 wb nnon onsuc
    eleq1 biimparc sylan 3adant3 onelon simpl1 onsssuc syl2anc mpbird mpsyl
    cvv ssdomg domnsym nrexdv 3expia pm2.65d intn3an3d rexlimiva jaoi con2i
    word ordom eloni 3ad2ant2 ordtri1 sylancr ) BFUAZBGHZAIZCIZJKZCBLZABUBZ
    MZNBOZBNHZPZWTWRWTBFQZBDIZUCZQZDNLZUDWRPZDBUEXBXGXFWRBFWKWLWQUFUGXEXGDN
    XCNHZXERZWQWKWLXIWQXCEIZJKZEBLZXIXCBHZWQXLUHXEXMXHXEXMXCXDHXCDUIZUJBXDX
    CSUKULWPXLAXCBWMXCQZWPXCWNJKZCBLXLXOWOXPCBWMXCWNJUMUNXPXKCBEWNXJXCJUOUP
    UQURTXHXEWQXLPXHXEWQMZXKEBXQXJBHZRZXJXCUSKZXKPXCVOHXSXJXCOZXTXNXSYAXJXD
    HZXEXHXRYBWQXEXRYBBXDXJSUTVAXSXJGHZXCGHZYAYBVBXQWLXRYCXHXEWLWQXHXDGHZXE
    WLXHYDYEXCVCZXCVDTXEWLYEBXDGVEVFVGVHBXJVIVGXSXHYDXHXEWQXRVJYFTXJXCVKVLV
    MXJXCVOVPVNXJXCVQTVRVSVTWAWBWCTWDWRNWEBWEZWSXAVBWFWLWKYGWQBWGWHNBWIWJVM
    $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( A weakly inaccessible cardinal is infinite.  (Contributed by Mario
       Carneiro, 29-May-2014.) $)
    winainf $p |- ( A e. InaccW -> _om C_ A ) $=
    ( vx.wal vy.tru cwina wcel c0 wne ccf cfv wceq cv csdm wbr wrex w3a com
    wral wss elwina con0 cfon eleq1 mpbii winainflem syl3an2 sylbi ) ADEAFG
    ZAHIZAJZBKCKLMCANBAQZOPARZBACSUIUGATEZUJUKUIUHTEULAUAUHATUBUCBACUDUEUF
    $.
  $}

  ${
    $( A weakly inaccessible cardinal is a limit ordinal.  (Contributed by
       Mario Carneiro, 29-May-2014.) $)
    winalim $p |- ( A e. InaccW -> Lim A ) $=
    ( cwina wcel com wss wlim winainf ccrd cfv wceq wb winacard sseq2 limeq
    cardlim bibi12d mpbii syl mpbid ) ABCZDAEZAFZAGTAHIZAJZUAUBKZALUDDUCEZU
    CFZKUEAOUDUFUAUGUBUCADMUCANPQRS $.
  $}

  ${
    $d A w $.  $d A x $.  $d A y $.  $d A z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( A nontrivial weakly inaccessible cardinal is a limit aleph.
       (Contributed by Mario Carneiro, 29-May-2014.) $)
    winalim2 $p |- ( ( A e. InaccW /\ A =/= _om ) -> E. x ( ( aleph ` x ) = A
      /\
  Lim x ) ) $=
    ( vy.tru vw vz wcel com wne wa cv cale cfv wceq con0 wrex wex c0 wn wbr
    csdm cwina wlim ccrd winacard wss winainf cardalephex syl adantr df-rex
    mpbid simprr eqcomd csuc cvv w3o simprl onzsl sylib simplr fveq2 aleph0
    wb eqtrdi eqtr sylan2 ex necon3ad sylc pm2.21d breq1 rexbidv ccf elwina
    wral simp3bi ad3antrrr onsuc sucid alephord2i ad2antrl simplrr ad2antll
    vex mpisyl eqtrd eleqtrrd rspcdva expr iscard simprbi rsp breq2d sylibd
    wi 3syl alephnbtwn2 pm3.21 mtoi syl6 imp nrexdv pm2.65d simpr a1i 3jaod
    mpd jca eximdv biimtrid ) BUAFZBGHZIZBAJZKLZMZANOZXOBMZXNUBZIZAPZXKXQXL
    XKBUCLBMZXQBUDZXKGBUEYBXQVCBUFABUGUHUKUIXQXNNFZXPIZAPXMYAXPANUJXMYEXTAX
    MYEXTXMYEIZXRXSYFBXOXMYDXPULZUMYFXNQMZXNCJZUNZMZCNOZXNUOFZXSIZUPZXSYFYD
    YOXMYDXPUQCXNURUSYFYHXSYLYNYFYHXSYFXPXLYHRYGXKXLYEUTXPYHBGXPYHBGMZYHXPX
    OGMYPYHXOQKLGXNQKVAVBVDBXOGVEVFVGVHVIVJYFYLXSYFYKCNYFYINFZIYKYIKLZDJZTS
    ZDBOZYFYQYKUUAYFYQYKIZIZEJZYSTSZDBOZUUAEBYRUUDYRMUUEYTDBUUDYRYSTVKVLXKU
    UFEBVOZXLYEUUBXKBQHBVMLBMUUGEBDVNVPVQUUCYRYJKLZBYQYRUUHFZYFYKYQYJNFYIYJ
    FUUIYIVRYICWDVSYIYJVTWEWAUUCBXOUUHXMYDXPUUBWBYKXOUUHMYFYQXNYJKVAWCWFZWG
    WHWIYFYQYKUUARUUCYTDBUUCYSBFZYTRZUUCUUKYSUUHTSZUULUUCUUKYSBTSZUUMXKUUKU
    UNWOZXLYEUUBXKYBUUNDBVOZUUOYCYBBNFUUPDBWJWKUUNDBWLWPVQUUCBUUHYSTUUJWMWN
    UUMYTYTUUMIYIYSWQUUMYTWRWSWTXAXBWIXCXBVJYNXSWOYFYMXSXDXEXFXGXHVGXIXJXG
    $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d y z $.
    $( A nontrivial weakly inaccessible cardinal is a fixed point of the
       aleph function.  (Contributed by Mario Carneiro, 29-May-2014.) $)
    winafp $p |- ( ( A e. InaccW /\ A =/= _om ) -> ( aleph ` A ) = A ) $=
    ( vx.wal vy.tru vz cwina wcel com wne wa cv cale cfv wceq wlim winalim2
    cvv ad2antll ccf fveq2d eqtr3d wss con0 vex limelon mpan alephle simprl
    syl sseqtrd alephsing csdm wbr wrex wral elwina ad2antrr cfle eqsstrrdi
    c0 simp2bi eqssd exlimddv ) AEFZAGHZIZBJZKLZAMZVFNZIZAKLZAMBBAOVEVJIZVG
    VKAVLVFAKVLVFAVLVFVGAVIVFVGUAZVEVHVIVFUBFZVMVFPFVIVNBUCVFPUDUEVFUFUHQVE
    VHVIUGZUIVLAVFRLZVFVLARLZVPAVLVGRLZVQVPVLVGARVOSVIVRVPMVEVHVFUJQTVCVQAM
    ZVDVJVCAUSHVSCJDJUKULDAUMCAUNCADUOUTUPTVFUQURVASVOTVB $.
  $}

  ${
    winafpi.h1 $e |- A e. InaccW $.
    winafpi.h2 $e |- A =/= _om $.
    $( This theorem, which states that a nontrivial inaccessible cardinal
       is its own aleph number, is stated here in inference form, where the
       assumptions are in the hypotheses rather than an antecedent.  Often,
       we use ~ dedth to turn this type of statement into the closed form
       statement ~ winafp , but in this case, since it is consistent with
       ZFC that there are no nontrivial inaccessible cardinals, it is not
       possible to prove ~ winafp using this theorem and ~ dedth , in ZFC.
       (You can prove this if you use ~ ax-groth , though.)  (Contributed
       by Mario Carneiro, 28-May-2014.) $)
    winafpi $p |- ( aleph ` A ) = A $=
    ( cwina wcel com wne cale cfv wceq winafp mp2an ) ADEAFGAHIAJBCAKL $.
  $}

  ${
    $d x y $.  $d x z $.  $d y z $.
    $( Assuming the GCH, weakly and strongly inaccessible cardinals
       coincide.  Theorem 11.20 of [TakeutiZaring] p. 106.  (Contributed by
       Mario Carneiro, 5-Jun-2015.) $)
    gchina $p |- ( GCH = _V -> InaccW = Inacc ) $=
    ( vx.wal vy.tru vz cgch cvv wceq cwina cina cv wcel wa cfv csdm wbr w3a
    wral wi com cdom syl simpr c0 wne ccf wrex cpw idd cfn isfinite winainf
    pwfi wss ssdomg mpd sdomdomtr expcom biimtrid ad3antlr a1dd vex simplll
    wn wb eleqtrrid simprr gchinf syl2anc gchpwdom syl3anc ccrd con0 iscard
    winacard simprbi ad2antlr r19.21bi adantrr sylbid expr pm2.61d ralimdva
    domsdomtr rexlimdva 3anim123d elwina elina 3imtr4g ex inawina impbid1
    eqrdv ) DEFZAGHWLAIZGJZWMHJZWLWNWOWLWNKZWNWOWLWNUAWPWMUBUCZWMUDLWMFZBIZ
    CIZMNZCWMUEZBWMPZOWQWRWSUFZWMMNZBWMPZOWNWOWPWQWQWRWRXCXFWPWQUGWPWRUGWPX
    BXEBWMWPWSWMJZKZXAXECWMXHWTWMJZKZWSUHJZXAXEQZXJXKXEXAWNXKXEQWLXGXIXKXDU
    HJZWNXEWSUKXMXDRMNZWNXEXDUIWNRWMSNZXNXEQWNRWMULXOWMUJRWMGUMUNXNXOXEXDRW
    MUOUPTUQUQURUSXHXIXKVBZXLXHXIXPKZKZXAXDWTSNZXEXRRWSSNZWSDJZWTDJXAXSVCXR
    YAXPXTXRWSEDBUTWLWNXGXQVAZVDZXHXIXPVEWSVFVGYCXRWTEDCUTYBVDWSWTVHVIXHXIX
    SXEQZXPXJWTWMMNZYDXHYECWMWNYECWMPZWLXGWNWMVJLWMFZYFWMVMYGWMVKJYFCWMVLVN
    TVOVPXSYEXEXDWTWMWBUPTVQVRVSVTWCWAWDBWMCWEBWMWFWGUNWHWMWIWJWK $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Weak universes
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
$( The class of weak universes. $)
$( The function of "weak universe closure". $)
    $( Extend class definition to include the class of all weak
       universes. $)
    cwun $a class WUni $.
  $}

  ${
    $( Extend class definition to include the map whose value is the
       smallest weak universe of which the given set is a subset. $)
    cwunm $a class wUniCl $.
  $}

  ${
    $d u x $.  $d u y $.  $d x y $.
    $( The class of all weak universes.  A weak universe is a nonempty
       transitive class closed under union, pairing, and powerset.  The
       advantage of weak universes over Grothendieck universes is that one
       can prove that every set is contained in a weak universe in ZF (see
       ~ uniwun ) whereas the analogue for Grothendieck universes requires
       ~ ax-groth (see ~ grothtsk ).  (Contributed by Mario Carneiro,
       2-Jan-2017.) $)
    df-wun $a |- WUni = { u | ( Tr u /\ u =/= (/) /\ A. x e. u ( U. x e. u /\
      ~P
  x e. u /\ A. y e. u { x , y } e. u ) ) } $.
  $}

  ${
    $d u x $.
    $( A function that maps a set ` x ` to the smallest weak universe that
       contains the elements of the set.  (Contributed by Mario Carneiro,
       2-Jan-2017.) $)
    df-wunc $a |- wUniCl = ( x e. _V |-> |^| { u e. WUni | x C_ u } ) $.
  $}

  ${
    $d U u $.  $d U x $.  $d U y $.  $d u x $.  $d u y $.  $d x y $.
    $( Properties of a weak universe.  (Contributed by Mario Carneiro,
       2-Jan-2017.) $)
    iswun $p |- ( U e. V -> ( U e. WUni <-> ( Tr U /\ U =/= (/) /\ A. x e. U (
      U.
  x e. U /\ ~P x e. U /\ A. y e. U { x , y } e. U ) ) ) ) $=
    ( vu cv wtr c0 wne cuni wcel cpw cpr wral w3a cwun wceq eleq2 3anbi123d
    raleqbi1dv treq neeq1 df-wun elab2g ) EFZGZUEHIZAFZJZUEKZUHLZUEKZUHBFMZ
    UEKZBUENZOZAUENZOCGZCHIZUICKZUKCKZUMCKZBCNZOZACNZOECPDUECQZUFURUGUSUQVE
    UECUAUECHUBUPVDAUECVFUJUTULVAUOVCUECUIRUECUKRUNVBBUECUECUMRTSTSABEUCUD
    $.
  $}

  ${
    $d U x $.  $d U y $.  $d x y $.
    $( A weak universe is transitive.  (Contributed by Mario Carneiro,
       2-Jan-2017.) $)
    wuntr $p |- ( U e. WUni -> Tr U ) $=
    ( vx.wal vy.tru cwun wcel wtr c0 wne cv cuni cpw cpr wral w3a iswun ibi
    simp1d ) ADEZAFZAGHZBIZJAEUAKAEUACILAECAMNBAMZRSTUBNBCADOPQ $.
  $}

  ${
    $d A x $.  $d A y $.  $d U x $.  $d U y $.  $d x y $.
    wununi.h1 $e |- ( ph -> U e. WUni ) $.
    wununi.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under union.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wununi $p |- ( ph -> U. A e. U ) $=
    ( vx.wal vy.tru cv cuni wcel wceq unieq eleq1d cwun cpw cpr wral w3a c0
    wtr wne iswun ibi simp3d simp1 ralimi 3syl rspcdva ) AFHZIZCJZBIZCJFCBU
    IBKUJULCUIBLMACNJZUKUIOCJZUIGHPCJGCQZRZFCQZUKFCQDUMCTZCSUAZUQUMURUSUQRF
    GCNUBUCUDUPUKFCUKUNUOUEUFUGEUH $.
  $}

  ${
    $d A x $.  $d A y $.  $d U x $.  $d U y $.  $d x y $.
    wunpw.h1 $e |- ( ph -> U e. WUni ) $.
    wunpw.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under powerset.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wunpw $p |- ( ph -> ~P A e. U ) $=
    ( vx.wal vy.tru cv cpw wcel wceq pweq eleq1d cwun cuni cpr wral w3a wtr
    c0 wne iswun ibi simp3d simp2 ralimi 3syl rspcdva ) AFHZIZCJZBIZCJFCBUI
    BKUJULCUIBLMACNJZUIOCJZUKUIGHPCJGCQZRZFCQZUKFCQDUMCSZCTUAZUQUMURUSUQRFG
    CNUBUCUDUPUKFCUNUKUOUEUFUGEUH $.
  $}

  ${
    wunelss.h1 $e |- ( ph -> U e. WUni ) $.
    wunelss.h2 $e |- ( ph -> A e. U ) $.
    $( The elements of a weak universe are also subsets of it.
       (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    wunelss $p |- ( ph -> A C_ U ) $=
    ( wtr wcel wss cwun wuntr syl trss sylc ) ACFZBCGBCHACIGNDCJKECBLM $.
  $}

  ${
    $d A x $.  $d A y $.  $d B y $.  $d U x $.  $d U y $.  $d x y $.
    wunpr.h1 $e |- ( ph -> U e. WUni ) $.
    wunpr.h2 $e |- ( ph -> A e. U ) $.
    wunpr.h3 $e |- ( ph -> B e. U ) $.
    $( A weak universe is closed under pairing.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wunpr $p |- ( ph -> { A , B } e. U ) $=
    ( vx.wal vy.tru wcel cv cpr wral cwun cuni cpw w3a wtr wceq eleq1d 3syl
    c0 wne iswun ibi simp3d simp3 ralimi preq1 preq2 rspc2va syl21anc ) ABD
    JCDJHKZIKZLZDJZIDMZHDMZBCLZDJZFGADNJZUMODJZUMPDJZUQQZHDMZUREVADRZDUBUCZ
    VEVAVFVGVEQHIDNUDUEUFVDUQHDVBVCUQUGUHUAUPUTBUNLZDJHBCIDDUMBSUOVHDUMBUNU
    ITUNCSVHUSDUNCBUJTUKUL $.
  $}

  ${
    wunun.h1 $e |- ( ph -> U e. WUni ) $.
    wunun.h2 $e |- ( ph -> A e. U ) $.
    wunun.h3 $e |- ( ph -> B e. U ) $.
    $( A weak universe is closed under binary union.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wunun $p |- ( ph -> ( A u. B ) e. U ) $=
    ( cpr cuni cun wcel wceq uniprg syl2anc wunpr wununi eqeltrrd ) ABCHZIZ
    BCJZDABDKCDKSTLFGBCDDMNARDEABCDEFGOPQ $.
  $}

  ${
    wuntp.h1 $e |- ( ph -> U e. WUni ) $.
    wuntp.h2 $e |- ( ph -> A e. U ) $.
    wuntp.h3 $e |- ( ph -> B e. U ) $.
    wuntp.h4 $e |- ( ph -> C e. U ) $.
    $( A weak universe is closed under unordered triple.  (Contributed by
       Mario Carneiro, 2-Jan-2017.) $)
    wuntp $p |- ( ph -> { A , B , C } e. U ) $=
    ( ctp csn cpr cun tpass dfsn2 wunpr eqeltrid wunun ) ABCDJBKZCDLZMEBCDN
    ASTEFASBBLEBOABBEFGGPQACDEFHIPRQ $.
  $}

  ${
    wunss.h1 $e |- ( ph -> U e. WUni ) $.
    wunss.h2 $e |- ( ph -> A e. U ) $.
    wunss.h3 $e |- ( ph -> B C_ A ) $.
    $( A weak universe is closed under subsets.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wunss $p |- ( ph -> B e. U ) $=
    ( cpw wunpw wunelss sselpwd sseldd ) ABHZDCAMDEABDEFIJACBDFGKL $.
  $}

  ${
    wunin.h1 $e |- ( ph -> U e. WUni ) $.
    wunin.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under binary intersections.  (Contributed
       by Mario Carneiro, 2-Jan-2017.) $)
    wunin $p |- ( ph -> ( A i^i B ) e. U ) $=
    ( cin wss inss1 a1i wunss ) ABBCGZDEFLBHABCIJK $.
  $}

  ${
    wundif.h1 $e |- ( ph -> U e. WUni ) $.
    wundif.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under class difference.  (Contributed by
       Mario Carneiro, 2-Jan-2017.) $)
    wundif $p |- ( ph -> ( A \ B ) e. U ) $=
    ( cdif difssd wunss ) ABBCGDEFABCHI $.
  $}

  ${
    wunint.h1 $e |- ( ph -> U e. WUni ) $.
    wunint.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under nonempty intersections.
       (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    wunint $p |- ( ( ph /\ A =/= (/) ) -> |^| A e. U ) $=
    ( c0 wne wa cuni cint cwun wcel adantr wununi wss intssuni adantl wunss
    ) ABFGZHBIZBJZCACKLSDMATCLSABCDENMSUATOABPQR $.
  $}

  ${
    wunsn.h1 $e |- ( ph -> U e. WUni ) $.
    wunsn.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under singletons.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wunsn $p |- ( ph -> { A } e. U ) $=
    ( csn cpr dfsn2 wunpr eqeltrid ) ABFBBGCBHABBCDEEIJ $.
  $}

  ${
    wunsuc.h1 $e |- ( ph -> U e. WUni ) $.
    wunsuc.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under successors.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wunsuc $p |- ( ph -> suc A e. U ) $=
    ( csuc csn cun df-suc wunsn wunun eqeltrid ) ABFBBGZHCBIABMCDEABCDEJKL
    $.
  $}

  ${
    $d U x $.  $d U y $.  $d ph x $.  $d ph y $.  $d x y $.
    wun0.h1 $e |- ( ph -> U e. WUni ) $.
    $( A weak universe contains the empty set.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wun0 $p |- ( ph -> (/) e. U ) $=
    ( vx.wal vy.tru cv wcel c0 wne wex cwun wtr cuni cpw cpr wral w3a iswun
    ibi simp2d syl n0 sylib wa adantr simpr wss 0ss a1i wunss exlimddv ) AD
    FZBGZHBGDABHIZUMDJABKGZUNCUOBLZUNULMBGULNBGULEFOBGEBPQDBPZUOUPUNUQQDEBK
    RSTUADBUBUCAUMUDZULHBAUOUMCUEAUMUFHULUGURULUHUIUJUK $.
  $}

  ${
    $d U x $.  $d U y $.  $d ph x $.  $d ph y $.  $d x y $.
    wunr1om.h1 $e |- ( ph -> U e. WUni ) $.
    $( A weak universe is infinite, because it contains all the finite
       levels of the cumulative hierarchy.  (Contributed by Mario Carneiro,
       2-Jan-2017.) $)
    wunr1om $p |- ( ph -> ( R1 " _om ) C_ U ) $=
    ( vy.tru vx.wal cr1 com cima cv cfv wceq wrex wcel wi csuc fveq2 eleq1d
    c0 r10 wun0 eqeltrid wa cpw cwun adantr simpr wunpw con0 nnon r1suc syl
    imbitrrid expd finds2 eleq1 imbi2d syl5ibcom rexlimiv wfun fvelima mpan
    r1fun syl11 ssrdv ) ADFGHZBEIZFJZDIZKZEGLZAVHBMZVHVEMZVIAVKNZEGVFGMAVGB
    MZNVIVMVNRFJZBMVHFJZBMZVHOZFJZBMZAEDVFRKVGVOBVFRFPQVFVHKVGVPBVFVHFPQVFV
    RKVGVSBVFVRFPQAVORBSABCTUAVHGMZAVQVTAVQUBZVTWAVPUCZBMWBVPBABUDMVQCUEAVQ
    UFUGWAVSWCBWAVHUHMVSWCKVHUIVHUJUKQULUMUNVIVNVKAVGVHBUOUPUQURFUSVLVJVBEV
    HGFUTVAVCVD $.
  $}

  ${
    $d U x $.  $d ph x $.
    wunom.h1 $e |- ( ph -> U e. WUni ) $.
    $( A weak universe contains all the finite ordinals, and hence is
       infinite.  (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    wunom $p |- ( ph -> _om C_ U ) $=
    ( vx.wal com cv wcel cr1 cfv cwun adantr cima wss wral wunr1om wfun cdm
    wa wb r1fun r1dmlim limomss ax-mp funimass4 mp2an sylib r19.21bi sselid
    wlim simpr onssr1 syl wunss ex ssrdv ) ADEBADFZEGZUPBGAUQRZUPHIZUPBABJG
    UQCKAUSBGZDEAHELBMZUTDENZABCOHPEHQZMZVAVBSTVCUIVDUAVCUBUCZDEBHUDUEUFUGU
    RUPVCGUPUSMUREVCUPVEAUQUJUHUPUKULUMUNUO $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d U x $.  $d U y $.  $d U z $.
    $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    wunfi.h1 $e |- ( ph -> U e. WUni ) $.
    wunfi.h2 $e |- ( ph -> A C_ U ) $.
    wunfi.h3 $e |- ( ph -> A e. Fin ) $.
    $( A weak universe contains all finite sets with elements drawn from
       the universe.  (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    wunfi $p |- ( ph -> A e. U ) $=
    ( vx.wal vy.tru vz wss wcel cfn wi cv wceq sseq1 eleq1 imbi12d imbi2d
    c0 csn cun wun0 a1d ssun1 sstr mpan imim1i wa cwun adantr simprr simprl
    unssbd vex snss sylibr wunsn wunun exp32 a2d syl5 a2i a1i findcard2 mpd
    mpcom ) ABCJZBCKZEBLKAVHVIMZFAGNZCJZVKCKZMZMATCJZTCKZMZMAHNZCJZVRCKZMZM
    ZAVRINZUAZUBZCJZWECKZMZMZAVJMGBHIVKTOZVNVQAWJVLVOVMVPVKTCPVKTCQRSVKVROZ
    VNWAAWKVLVSVMVTVKVRCPVKVRCQRSVKWEOZVNWHAWLVLWFVMWGVKWECPVKWECQRSVKBOZVN
    VJAWMVLVHVMVIVKBCPVKBCQRSAVPVOACDUCUDWBWIMVRLKAWAWHWAWFVTMAWHWFVSVTVRWE
    JWFVSVRWDUEVRWECUFUGUHAWFVTWGAWFVTWGAWFVTUIZUIZVRWDCACUJKWNDUKZAWFVTULW
    OWCCWPWOWDCJWCCKWOVRWDCAWFVTUMUNWCCIUOUPUQURUSUTVAVBVCVDVEVGVF $.
  $}

  ${
    wunop.h1 $e |- ( ph -> U e. WUni ) $.
    wunop.h2 $e |- ( ph -> A e. U ) $.
    wunop.h3 $e |- ( ph -> B e. U ) $.
    $( A weak universe is closed under ordered pairs.  (Contributed by
       Mario Carneiro, 2-Jan-2017.) $)
    wunop $p |- ( ph -> <. A , B >. e. U ) $=
    ( cop csn cpr wcel wceq dfopg syl2anc wunsn wunpr eqeltrd ) ABCHZBIZBCJ
    ZJZDABDKCDKRUALFGBCDDMNASTDEABDEFOABCDEFGPPQ $.
  $}

  ${
    wunot.h1 $e |- ( ph -> U e. WUni ) $.
    wunot.h2 $e |- ( ph -> A e. U ) $.
    wunot.h3 $e |- ( ph -> B e. U ) $.
    wunot.h4 $e |- ( ph -> C e. U ) $.
    $( A weak universe is closed under ordered triples.  (Contributed by
       Mario Carneiro, 2-Jan-2017.) $)
    wunot $p |- ( ph -> <. A , B , C >. e. U ) $=
    ( cotp cop df-ot wunop eqeltrid ) ABCDJBCKZDKEBCDLAODEFABCEFGHMIMN $.
  $}

  ${
    wunxp.h1 $e |- ( ph -> U e. WUni ) $.
    wunxp.h2 $e |- ( ph -> A e. U ) $.
    wunxp.h3 $e |- ( ph -> B e. U ) $.
    $( A weak universe is closed under cartesian products.  (Contributed by
       Mario Carneiro, 2-Jan-2017.) $)
    wunxp $p |- ( ph -> ( A X. B ) e. U ) $=
    ( cun cpw cxp wunun wunpw wss xpsspw a1i wunss ) ABCHZIZIZBCJZDEARDEAQD
    EABCDEFGKLLTSMABCNOP $.
  $}

  ${
    wunpm.h1 $e |- ( ph -> U e. WUni ) $.
    wunpm.h2 $e |- ( ph -> A e. U ) $.
    wunpm.h3 $e |- ( ph -> B e. U ) $.
    $( A weak universe is closed under partial mappings.  (Contributed by
       Mario Carneiro, 2-Jan-2017.) $)
    wunpm $p |- ( ph -> ( A ^pm B ) e. U ) $=
    ( cxp cpw cpm co wunxp wunpw wss pmsspw a1i wunss ) ACBHZIZBCJKZDEARDEA
    CBDEGFLMTSNABCOPQ $.
  $}

  ${
    wunmap.h1 $e |- ( ph -> U e. WUni ) $.
    wunmap.h2 $e |- ( ph -> A e. U ) $.
    wunmap.h3 $e |- ( ph -> B e. U ) $.
    $( A weak universe is closed under mappings.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wunmap $p |- ( ph -> ( A ^m B ) e. U ) $=
    ( cpm co cmap wunpm wss mapsspm a1i wunss ) ABCHIZBCJIZDEABCDEFGKQPLABC
    MNO $.
  $}

  ${
    wunf.h1 $e |- ( ph -> U e. WUni ) $.
    wunf.h2 $e |- ( ph -> A e. U ) $.
    wunf.h3 $e |- ( ph -> B e. U ) $.
    wunf.h4 $e |- ( ph -> F : A --> B ) $.
    $( A weak universe is closed under functions with known domain and
       codomain.  (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    wunf $p |- ( ph -> F e. U ) $=
    ( cmap co wunmap wunelss wcel wf elmapd mpbird sseldd ) ACBJKZDEASDFACB
    DFHGLMAESNBCEOIACBEDDHGPQR $.
  $}

  ${
    wundm.h1 $e |- ( ph -> U e. WUni ) $.
    wundm.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under the domain operator.  (Contributed
       by Mario Carneiro, 2-Jan-2017.) $)
    wundm $p |- ( ph -> dom A e. U ) $=
    ( cuni cdm wununi wss crn cun ssun1 dmrnssfld sstri a1i wunss ) ABFZFZB
    GZCDAQCDABCDEHHSRIASSBJZKRSTLBMNOP $.
  $}

  ${
    wunrn.h1 $e |- ( ph -> U e. WUni ) $.
    wunrn.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under the range operator.  (Contributed by
       Mario Carneiro, 2-Jan-2017.) $)
    wunrn $p |- ( ph -> ran A e. U ) $=
    ( cuni crn wununi wss cdm cun ssun2 dmrnssfld sstri a1i wunss ) ABFZFZB
    GZCDAQCDABCDEHHSRIASBJZSKRSTLBMNOP $.
  $}

  ${
    wuncnv.h1 $e |- ( ph -> U e. WUni ) $.
    wuncnv.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under the converse operator.  (Contributed
       by Mario Carneiro, 2-Jan-2017.) $)
    wuncnv $p |- ( ph -> `' A e. U ) $=
    ( crn cdm cxp ccnv wunrn wundm wunxp wss cnvssrndm a1i wunss ) ABFZBGZH
    ZBIZCDAQRCDABCDEJABCDEKLTSMABNOP $.
  $}

  ${
    wunres.h1 $e |- ( ph -> U e. WUni ) $.
    wunres.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under restrictions.  (Contributed by Mario
       Carneiro, 12-Jan-2017.) $)
    wunres $p |- ( ph -> ( A |` B ) e. U ) $=
    ( cres wss resss a1i wunss ) ABBCGZDEFLBHABCIJK $.
  $}

  ${
    wunfv.h1 $e |- ( ph -> U e. WUni ) $.
    wunfv.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under the function value operator.
       (Contributed by Mario Carneiro, 3-Jan-2017.) $)
    wunfv $p |- ( ph -> ( A ` B ) e. U ) $=
    ( crn cuni cfv wunrn wununi wss fvssunirn a1i wunss ) ABGZHZCBIZDEAPDEA
    BDEFJKRQLABCMNO $.
  $}

  ${
    wunco.h1 $e |- ( ph -> U e. WUni ) $.
    wunco.h2 $e |- ( ph -> A e. U ) $.
    wunco.h3 $e |- ( ph -> B e. U ) $.
    $( A weak universe is closed under composition.  (Contributed by Mario
       Carneiro, 12-Jan-2017.) $)
    wunco $p |- ( ph -> ( A o. B ) e. U ) $=
    ( ccom cdm crn cxp wundm wss dmcoss a1i wunss wunrn rncoss wunxp wrel
    relco relssdmrn mp1i ) ABCHZIZUDJZKZUDDEAUEUFDEACIZUEDEACDEGLUEUHMABCNO
    PABJZUFDEABDEFQUFUIMABCROPSUDTUDUGMABCUAUDUBUCP $.
  $}

  ${
    wuntpos.h1 $e |- ( ph -> U e. WUni ) $.
    wuntpos.h2 $e |- ( ph -> A e. U ) $.
    $( A weak universe is closed under transposition.  (Contributed by
       Mario Carneiro, 12-Jan-2017.) $)
    wuntpos $p |- ( ph -> tpos A e. U ) $=
    ( cdm ccnv c0 csn cun crn cxp ctpos wundm wuncnv wun0 wunsn wunun wunrn
    wunxp wss tposssxp a1i wunss ) ABFZGZHIZJZBKZLZBMZCDAUHUICDAUFUGCDAUECD
    ABCDENOAHCDACDPQRABCDESTUKUJUAABUBUCUD $.
  $}

  ${
    $d A u $.  $d A x $.  $d A y $.  $d u x $.  $d u y $.  $d x y $.
    $( The intersection of a collection of weak universes is a weak
       universe.  (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    intwun $p |- ( ( A C_ WUni /\ A =/= (/) ) -> |^| A e. WUni ) $=
    ( vx.wal vy.tru vu cwun wss c0 wne wa wcel wtr cv wral sselda ralrimiva
    w3a syl elint2 sylibr adantlr cint cuni cpw simpl wuntr trint wun0 ne0d
    cpr 0ex intss1 adantl an32s wununi vuniex wunpw vpwex wunpr prex cvv wb
    3jca intex bilani iswun mpbir3and ) AEFZAGHZIZAUAZEJZVJKZVJGHZBLZUBZVJJ
    ZVNUCZVJJZVNCLZUIZVJJZCVJMZPZBVJMZVIDLZKZDAMVLVIWFDAVIWEAJZIZWEEJZWFVIA
    EWEVGVHUDNZWEUEQODAUFQVIVJGVIGWEJZDAMGVJJVIWKDAWHWEWJUGODGAUJRSUHVIWCBV
    JVIVNVJJZIZVPVRWBWMVOWEJZDAMVPWMWNDAWMWGIZVNWEVIWGWIWLWJTZVIWGWLVNWEJZW
    HVJWEVNWGVJWEFZVIWEAUKZULNUMZUNODVOABUORSWMVQWEJZDAMVRWMXADAWOVNWEWPWTU
    PODVQABUQRSWMWACVJWMVSVJJZIZVTWEJZDAMWAXCXDDAXCWGIVNVSWEWMWGWIXBWPTWMWG
    WQXBWTTWMWGXBVSWEJWOVJWEVSWGWRWMWSULNUMURODVTAVNVSUSRSOVBOVIVJUTJZVKVLV
    MWDPVAVHXEVGAVCVDBCVJUTVEQVF $.
  $}

  ${
    $d A x $.  $d A y $.  $d V x $.  $d V y $.  $d x y $.
    $( Each limit stage in the cumulative hierarchy is a weak universe.
       (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    r1limwun $p |- ( ( A e. V /\ Lim A ) -> ( R1 ` A ) e. WUni ) $=
    ( vx.wal vy.tru wcel wa cr1 cfv c0 cuni wral w3a a1i con0 adantl adantr
    cv crnk wb syl2anc wlim wtr wne cpw cpr cwun r1tr cdm wss limelon fndmi
    r1fnon eleqtrrdi onssr1 0ellim sseldd ne0d rankuni word rankon orduniss
    eloni mp2b rankr1ai wi onuni ax-mp ontr2 sylancr mp2and eqeltrid r1elwf
    syl cima uniwf sylib rankr1ag mpbird r1pwcl biimpa cun ad2antlr rankprb
    csuc wceq limord ad3antlr ordunel syl3anc limsuc eqeltrd prwf ralrimiva
    mpbid 3jca cvv fvex iswun syl3anbrc ) ABEZAUAZFZAGHZUBZXCIUCZCQZJZXCEZX
    FUDXCEZXFDQZUEZXCEZDXCKZLZCXCKZXCUFEZXDXBAUGMXBXCIXBAXCIXBAGUHZEZAXCUIX
    BANXQABUJZNGULUKUMZAUNVMXAIAEWTAUOOUPUQXBXNCXCXBXFXCEZFZXHXIXMYBXHXGRHZ
    AEZYBYCXFRHZJZAXFURYBYFYEUIZYEAEZYFAEZYGYBYENEZYEUSYGXFUTZYEVBYEVAVCMYA
    YHXBXFAVDOZYBYFNEZANEZYGYHFYIVEYJYMYKYEVFVGXBYNYAXSPYFYEAVHVIVJVKYBXGGN
    VNJZEZXRXHYDSYBXFYOEZYPYAYQXBXFAVLZOXFVOVPXBXRYAXTPZXGAVQTVRXBYAXIXAYAX
    ISWTXFAVSOVTYBXLDXCYBXJXCEZFZXLXKRHZAEZUUAUUBYEXJRHZWAZWDZAUUAYQXJYOEZU
    UBUUFWEYAYQXBYTYRWBZYTUUGYBXJAVLOZXFXJWCTUUAUUEAEZUUFAEZUUAAUSZYHUUDAEZ
    UUJXAUULWTYAYTAWFWGYBYHYTYLPYTUUMYBXJAVDOAYEUUDWHWIXAUUJUUKSWTYAYTAUUEW
    JWGWNWKUUAXKYOEZXRXLUUCSUUAYQUUGUUNUUHUUIXFXJWLTYBXRYTYSPXKAVQTVRWMWOWM
    XCWPEXPXDXEXOLSAGWQCDXCWPWRVGWS $.
  $}

  ${
    $d A x $.  $d V x $.
    $( The stages of the cumulative hierarchy of sets that are weak
       universes are exactly the stages at the limit ordinals.
       (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    r1wunlim $p |- ( A e. V -> ( ( R1 ` A ) e. WUni <-> Lim A ) ) $=
    ( vx.wal wcel cr1 cfv cwun wlim wa c0 wceq csuc con0 wn syl sucidg sylc
    r1ord ad2antrl sylanbrc word cv wrex cdm simpr wun0 elfvdm r1fnon fndmi
    eleqtrdi eloni n0i fveq2 r10 eqtrdi nsyl cima cuni onsuc r1elwf wfelirr
    3syl cpw simprr fveq2d r1suc eqtrd simplr adantr eleqtrrd wunpw eqeltrd
    wo rexlimdvaa mtod ioran dflim3 r1limwun impbida ) ABDZAEFZGDZAHZVTWBIZ
    AUAZAJKZACUBZLZKZCMUCZVMNZWCWDAMDZWEWDAEUDZMWDJWADZAWMDWDWAVTWBUEUFZJAE
    UGOMEUHUIUJZAUKOWDWFNWJNWKWDWAJKZWFWDWNWQNWOWAJULOWFWAJEFJAJEUMUNUOUPWD
    WJWAWADZWDWAALZEFDZWAEMUQURDWRNWDWSMDZAWSDZWTWDWLXAWPAUSOWDWLXBWPAMPOAW
    SRQWAWSUTWAVAVBWDWIWRCMWDWGMDZWIIZIZWAWGEFZVCZWAXEWAWHEFZXGXEAWHEWDXCWI
    VDZVEXCXHXGKWDWIWGVFSVGXEXFWAVTWBXDVHXEWLWGADXFWADWDWLXDWPVIXEWGWHAXCWG
    WHDWDWIWGMPSXIVJWGARQVKVLVNVOWFWJVPTCAVQTABVRVS $.
  $}

  ${
    $d A a $.  $d A b $.  $d A m $.  $d A n $.  $d A w $.  $d F b $.
    $d F i $.  $d F k $.  $d F m $.  $d F n $.  $d F u $.  $d F v $.
    $d F w $.  $d U a $.  $d U b $.  $d U m $.  $d U n $.  $d V a $.
    $d V b $.  $d V m $.  $d V n $.  $d a b $.  $d a m $.  $d a n $.
    $d a u $.  $d a v $.  $d a w $.  $d a x $.  $d a y $.  $d a z $.
    $d b i $.  $d b k $.  $d b m $.  $d b n $.  $d b u $.  $d b v $.
    $d b w $.  $d i k $.  $d i m $.  $d i n $.  $d i u $.  $d i v $.
    $d i w $.  $d k m $.  $d k n $.  $d k u $.  $d k v $.  $d k w $.
    $d m n $.  $d m u $.  $d m v $.  $d m w $.  $d n u $.  $d n v $.
    $d n w $.  $d u v $.  $d u w $.  $d u x $.  $d u y $.  $d u z $.
    $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    wunex2.h1 $e |- F = ( rec ( ( z e. _V |-> ( ( z u. U. z ) u. U_ x e. z ( {
      ~P
  x , U. x } u. ran ( y e. z |-> { x , y } ) ) ) ) , ( A u. 1o ) ) |` _om ) $.
    wunex2.h2 $e |- U = U. ran F $.
    $( Construct a weak universe from a given set.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wunex2 $p |- ( A e. V -> ( U e. WUni /\ A C_ U ) ) $=
    ( va vm vu vv wcel wss cv com cvv cun wa vb vw vn vk vi cwun wtr c0 wne
    cuni cpw cpr wral w3a cfv wrex crn eleq2i wfn cmpt ciun c1o crdg frfnom
    cres fneq1i mpbir fnunirn ax-mp bitri csuc elssuni ad2antll ssun2 ssun1
    wb sstri sstrdi wceq simprl fvex uniex unex prex mptex rnex iunex unieq
    weq id uneq12d pweq preq12d preq2 cbvmptv preq1 mpteq2dv eqtrid cbviunv
    mpteq1 uneq2d iuneq12d frsucmpt2 sseqtrrd fvssunirn sseqtrri rexlimdvaa
    rneqd sylancl biimtrid ralrimiv dftr3 sylibr con0 1on unexg fveq1i fr0g
    mpan2 syl eqsstrrdi unssbd 1n0 ssn0 sseqtrrid sstrd unssad vpwex vuniex
    ssiun2s prss simprd fveq2 sseq2d vtoclga findsg sseldd imbi12d eqeltri
    wi simpld word ordom simplrl ordunel mp3an2i ssidd suceq fveq2d sseq12d
    sstr2 syl5com syl2anc simplrr bicomd eleq1w anbi2d sseq1 anbi12d sseq1d
    ad2antrr biantrud expl sylc simprr eqid elrnmpt1s 3jca wfun rdgfun omex
    chvarvv resfunexg mp2an iswun syl3anbrc jca ) BGNZEUFNZBEOUVREUGZEUHUIZ
    JPZUJZENZUWBUKZENZUWBUAPZULZENZUAEUMZUNZJEUMZUVSUVRUWBEOZJEUMUVTUVRUWMJ
    EUWBENZUWBKPZFUOZNZKQUPZUVRUWMUWNUWBFUQZUJZNZUWREUWTUWBIURFQUSZUXAUWRVP
    UXBDRDPZUXCUJZSZAUXCAPZUKZUXFUJZULZCUXCUXFCPZULZUTZUQZSZVAZSZUTZBVBSZVC
    ZQVEZQUSUXRUXQVDQFUXTHVFVGZKUWBFQVHVIVJZUVRUWQUWMKQUVRUWOQNZUWQTTZUWBUW
    OVKZFUOZEUYDUWBUWPUWPUJZSZLUWPLPZUKZUYIUJZULZMUWPUYIMPZULZUTZUQZSZVAZSZ
    UYFUYDUWBUYGUYSUWQUWBUYGOUVRUYCUWBUWPVLVMUYGUYHUYSUYGUWPVNUYHUYRVOZVQVR
    UYDUYCUYSRNZUYFUYSVSZUVRUYCUWQVTUYHUYRUWPUYGUWOFWAZUWPVUCWBWCLUWPUYQVUC
    UYLUYPUYJUYKWDZUYOMUWPUYNVUCWEWFWCWGWCZDUXRUWOUBUXPUYSUBPZVUFUJZSZLVUFU
    YLMVUFUYNUTZUQZSZVAZSZFRHUBDWIZVUHUXEVULUXOVUNVUFUXCVUGUXDVUNWJZVUFUXCW
    HWKVUNVULAVUFUXICVUFUXKUTZUQZSZVAUXOLVUFVUKAVURLAWIZUYLUXIVUJVUQVUSUYJU
    XGUYKUXHUYIUXFWLUYIUXFWHWMVUSVUIVUPVUSVUICVUFUYIUXJULZUTVUPMVUFUYNCVUTU
    YMUXJUYIWNWOVUSCVUFVUTUXKUYIUXFUXJWPWQWRXHWKWSVUNAVUFUXCVURUXNVUOVUNVUQ
    UXMUXIVUNVUPUXLCVUFUXCUXKWTXHXAXBWRWKZVUFUWPVSZVUHUYHVULUYRVVBVUFUWPVUG
    UYGVVBWJZVUFUWPWHWKVVBLVUFUWPVUKUYQVVCVVBVUJUYPUYLVVBVUIUYOMVUFUWPUYNWT
    XHXAXBWKXCZXIZXDUYFUWTEFUYEXEIXFZVRXGXJXKJEXLXMUVRVBEOVBUHUIUWAUVRBVBEU
    VRUXRUHFUOZEUVRUXRRNZVVGUXRVSUVRVBXNNVVHXOBVBGXNXPXSVVHVVGUHUXTUOUXRUHF
    UXTHXQUXRRUXQXRWRXTVVGUWTEFUHXEIXFYAZYBYCVBEYDXIUVRUWKJEUWNUWRUVRUWKUYB
    UVRUWQUWKKQUYDUWDUWFUWJUYDUWFUWDUYDUWEUWCULZEOUWFUWDTUYDVVJMUWPUWBUYMUL
    ZUTZUQZEUYDVVJVVMSZUYREUWQVVNUYROUVRUYCLUWPUYQUWBVVNLJWIZUYLVVJUYPVVMVV
    OUYJUWEUYKUWCUYIUWBWLUYIUWBWHWMZVVOUYOVVLVVOMUWPUYNVVKUYIUWBUYMWPZWQXHW
    KYJVMUYDUYRUYFEUYDUYSUYRUYFUYRUYHVNVVEYEVVFVRYFYGUWEUWCEJYHJYIYKXMZYLUY
    DUWFUWDVVRUUAUYDUWIUAEUWGENZUWGUCPZFUOZNZUCQUPZUYDUWIVVSUWGUWTNZVWCEUWT
    UWGIURUXBVWDVWCVPUYAUCUWGFQVHVIVJUYDVWBUWIUCQUYDVVTQNZVWBTZTZMUWOVVTSZF
    UOZVVKUTZUQZEUWHVWGVVJVWKEVWGVVJVWKSZLVWIUYLMVWIUYNUTZUQZSZVAZEVWGUWBVW
    INVWLVWPOVWGUWPVWIUWBVWGVWHQNZUYCUWPVWIOZQUUBVWGUYCVWEVWQUUCUVRUYCUWQVW
    FUUDZUYDVWEVWBVTZQUWOVVTUUEUUFZVWSVWQUYCTUWOVWHOVWRUWOVVTVOUWPUDPZFUOZO
    ZUWPUWPOZUWPUEPZFUOZOZUWPVXFVKZFUOZOZVWRUDVWHUWOUEUDKWIVXCUWPUWPVXBUWOF
    YMYNZUDUEWIVXCVXGUWPVXBVXFFYMYNZVXBVXIVSVXCVXJUWPVXBVXIFYMYNZVXBVWHVSVX
    CVWIUWPVXBVWHFYMYNUYCUWPUUGZVXFQNZUYCTZUWOVXFOZTZVXGVXJOZVXHVXKVXPVXTUY
    CVXRUWPUYFOVXTKVXFQKUEWIZUWPVXGUYFVXJUWOVXFFYMVYAUYEVXIFUWOVXFUUHUUIUUJ
    UYCUYSUWPUYFUWPUYHUYSUWPUYGVOUYTVQUYCVUAVUBVUEVVDXSYEYOUVAUWPVXGVXJUUKU
    ULZYPXSUUMUVRUYCUWQVWFUUNYQLVWIVWOUWBVWLVVOUYLVVJVWNVWKVVPVVOVWMVWJVVOM
    VWIUYNVVKVVQWQXHWKYJXTVWGVWPVWHVKZFUOZEVWGVWIVWIUJZSZVWPSZVWPVYDVWPVYFV
    NVWGVWQVYGRNVYDVYGVSVXAVYFVWPVWIVYEVWHFWAZVWIVYHWBWCLVWIVWOVYHUYLVWNVUD
    VWMMVWIUYNVYHWEWFWCWGWCDUXRVWHUBUXPVYGVUMFRHVVAVUFVWIVSZVUHVYFVULVWPVYI
    VUFVWIVUGVYEVYIWJZVUFVWIWHWKVYILVUFVWIVUKVWOVYJVYIVUJVWNUYLVYIVUIVWMMVU
    FVWIUYNWTXHXAXBWKXCXIYEVYDUWTEFVYCXEIXFVRYFYBVWGUWGVWINUWHRNUWHVWKNVWGV
    WAVWIUWGVWGVWQVWEVWAVWIOZVXAVWTVWEVVTVXFOZTZVWAVXGOZYTVWEVYKYTUEVWHQVXF
    VWHVSZVYMVWEVYNVYKVYOVWEVYMVYOVYLVWEVYOVWHVVTVXFVVTUWOVNVYOWJYEUVBUUOVY
    OVXGVWIVWAVXFVWHFYMYNYRVXPVWEVYLVYNVXSVXHYTVXPVWETZVYLTZVYNYTKUCKUCWIZV
    XSVYQVXHVYNVYRVXQVYPVXRVYLVYRUYCVWEVXPKQUCUUPUUQUWOVVTVXFUURUUSVYRUWPVW
    AVXGUWOVVTFYMUUTYRVXDVXEVXHVXKVXHUDVXFUWOUEVXLVXMVXNVXMVXOVYBYPUVLUVCYO
    UVDUYDVWEVWBUVEYQUWBUWGWDMVWIVVKUWHUWGVWJRVWJUVFUYMUWGUWBWNUVGXIYQXGXJX
    KUVHXGXJXKERNUVSUVTUWAUWLUNVPEUWTRIUWSFFUXTRHUXSUVIQRNUXTRNUXRUXQUVJUVK
    UXSQRUVMUVNYSWFWBYSJUAERUVOVIUVPUVRBVBEVVIYGUVQ $.
  $}

  ${
    $d A u $.  $d u x $.  $d u y $.  $d u z $.  $d x y $.  $d x z $.
    $d y z $.
    $( Construct a weak universe from a given set.  See also ~ wunex2 .
       (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    wunex $p |- ( A e. V -> E. u e. WUni A C_ u ) $=
    ( vz vx.wal vy.tru wcel cvv cuni cun cpw cpr cmpt crn ciun c1o cwun wss
    cv eqid crdg com cres wa wrex wunex2 sseq2 rspcev syl ) ACGDHDSZUJIJEUJ
    ESZKUKILFUJUKFSLMNJOJMAPJUAUBUCZNIZQGAUMRZUDABSZRZBQUEEAFDUMULCULTUMTUF
    UPUNBUMQUOUMAUGUHUI $.
  $}

  ${
    $d u x $.
    $( Every set is contained in a weak universe.  This is the analogue of
       ~ grothtsk for weak universes, but it is provable in ZF without the
       Tarski-Grothendieck axiom, contrary to ~ grothtsk .  (Contributed by
       Mario Carneiro, 2-Jan-2017.) $)
    uniwun $p |- U. WUni = _V $=
    ( vx.wal vu cwun cuni cvv wceq wcel eqv csn wss wrex vsnex wunex eluni2
    cv ax-mp vex snss rexbii bitri mpbir mpgbir ) CDZEFAOZUCGZAAUCHUEUDIZBO
    ZJZBCKZUFEGUIALUFBEMPUEUDUGGZBCKUIBUDCNUJUHBCUDUGAQRSTUAUB $.
  $}

  ${
    wunex3.h1 $e |- U = ( R1 ` ( ( rank ` A ) +o _om ) ) $.
    $( Construct a weak universe from a given set.  This version of ~ wunex
       has a simpler proof, but requires the axiom of regularity.
       (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    wunex3 $p |- ( A e. V -> ( U e. WUni /\ A C_ U ) ) $=
    ( wcel wss cwun crnk cfv cr1 r1rankid com coa co con0 rankon oacl mp2an
    omelon wlim c0 peano1 wb oaord1 r1ord2 mp2 sseqtrri sstrdi limom pm3.2i
    mpbi wa oalimcl r1limwun eqeltri jctil ) ACEZABFBGEUQAAHIZJIZBACKUSURLM
    NZJIZBUTOEZURUTEZUSVAFUROEZLOEZVBAPZSURLQRZUALEZVCUBVDVEVHVCUCVFSURLUDR
    UKURUTUEUFDUGUHBVAGDVBUTTZVAGEVGVDVELTZULVIVFVEVJSUIUJURLOUMRUTOUNRUOUP
    $.
  $}

  ${
    $d A u $.  $d A x $.  $d V u $.  $d V x $.  $d u x $.
    $( Value of the weak universe closure operator.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wuncval $p |- ( A e. V -> ( wUniCl ` A ) = |^| { u e. WUni | A C_ u } ) $=
    ( vx.wal wcel cv wss cwun crab cint cvv cwunm df-wunc wceq sseq1 inteqd
    rabbidv elex c0 wne wrex wunex rabn0 sylibr intex sylib fvmptd3 ) ACEZD
    ADFZBFZGZBHIZJAUJGZBHIZJZKLKDBMUIANZULUNUPUKUMBHUIAUJOQPACRUHUNSTZUOKEU
    HUMBHUAUQABCUBUMBHUCUDUNUEUFUG $.
  $}

  ${
    $d A u $.  $d V u $.
    $( The weak universe closure of a set contains the set.  (Contributed
       by Mario Carneiro, 2-Jan-2017.) $)
    wuncid $p |- ( A e. V -> A C_ ( wUniCl ` A ) ) $=
    ( vu wcel cv wss cwun crab cint cwunm cfv ssintub wuncval sseqtrrid ) A
    BDACEFCGHIAAJKCAGLACBMN $.
  $}

  ${
    $d A u $.  $d V u $.
    $( The weak universe closure of a set is a weak universe.  (Contributed
       by Mario Carneiro, 2-Jan-2017.) $)
    wunccl $p |- ( A e. V -> ( wUniCl ` A ) e. WUni ) $=
    ( vu wcel cwunm cfv cv wss cwun crab cint wuncval wne ssrab2 wrex wunex
    c0 rabn0 sylibr intwun sylancr eqeltrd ) ABDZAEFACGHZCIJZKZIACBLUCUEIHU
    EQMZUFIDUDCINUCUDCIOUGACBPUDCIRSUETUAUB $.
  $}

  ${
    $d A u $.  $d U u $.
    $( The weak universe closure is a subset of any other weak universe
       containing the set.  (Contributed by Mario Carneiro, 2-Jan-2017.) $)
    wuncss $p |- ( ( U e. WUni /\ A C_ U ) -> ( wUniCl ` A ) C_ U ) $=
    ( vu cwun wcel wss wa cwunm cfv crab cint cvv wceq ssexg ancoms wuncval
    cv syl sseq2 intminss eqsstrd ) BDEZABFZGZAHIZACQZFZCDJKZBUDALEZUEUHMUC
    UBUIABDNOACLPRUGUCCBDUFBASTUA $.
  $}

  ${
    $( The weak universe closure is idempotent.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    wuncidm $p |- ( A e. V -> ( wUniCl ` ( wUniCl ` A ) ) = ( wUniCl ` A ) ) $=
    ( wcel cwunm cfv cwun wss wunccl ssid wuncss sylancl wuncid syl eqssd )
    ABCZADEZDEZPOPFCZPPGQPGABHZPIPPJKORPQGSPFLMN $.
  $}

  ${
    $d A m $.  $d A n $.  $d A u $.  $d A v $.  $d A w $.  $d A x $.
    $d A y $.  $d F m $.  $d F n $.  $d F u $.  $d F v $.  $d F w $.
    $d U u $.  $d V m $.  $d V n $.  $d V u $.  $d V v $.  $d V x $.
    $d V y $.  $d m n $.  $d m u $.  $d m v $.  $d m w $.  $d m x $.
    $d m y $.  $d n u $.  $d n v $.  $d n w $.  $d n x $.  $d n y $.
    $d u v $.  $d u w $.  $d u x $.  $d u y $.  $d u z $.  $d v w $.
    $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.  $d w z $.
    $d x y $.  $d x z $.  $d y z $.
    wuncval2.h1 $e |- F = ( rec ( ( z e. _V |-> ( ( z u. U. z ) u. U_ x e. z (
      {
  ~P x , U. x } u. ran ( y e. z |-> { x , y } ) ) ) ) , ( A u. 1o ) ) |` _om )
  $.
    wuncval2.h2 $e |- U = U. ran F $.
    $( Our earlier expression for a containing weak universe is in fact the
       weak universe closure.  (Contributed by Mario Carneiro,
       2-Jan-2017.) $)
    wuncval2 $p |- ( A e. V -> ( wUniCl ` A ) = U ) $=
    ( vm vu vv wcel cfv wss com cv cuni cun c0 vn vw cwunm wa wunex2 wuncss
    cwun syl ciun crn wfn wceq cvv cpw cpr cmpt c1o crdg cres frfnom fneq1i
    mpbir fniunfv ax-mp eqtr4i wral csuc fveq2 sseq1d weq con0 unexg fveq1i
    1on mpan2 fr0g eqtrid wuncid csn df1o2 wunccl wun0 snssd eqsstrid unssd
    eqsstrd wi simplr fvex uniex unex prex mptex rnex iunex id uneq12d pweq
    unieq preq12d preq1 mpteq2dv rneqd cbviunv preq2 mpteq1 uneq2d iuneq12d
    cbvmptv frsucmpt2 sylancl simpr ad3antrrr sselda ralrimiva unissb wunpw
    wunelss sylibr wununi prssd adantr wunpr fmpttd frnd iunss expcom com12
    ex finds2 ralrimiv eqssd ) BGMZBUCNZEYMEUGMBEOUDYNEOABCDEFGHIUEBEUFUHYM
    EJPJQZFNZUIZYNEFUJRZYQIFPUKZYQYRULYSDUMDQZYTRZSZAYTAQZUNZUUCRZUOZCYTUUC
    CQZUOZUPZUJZSZUIZSZUPZBUQSZURPUSZPUKUUOUUNUTPFUUPHVAVBJPFVCVDVEYMYPYNOZ
    JPVFYQYNOYMUUQJPYOPMYMUUQUUQTFNZYNOUAQZFNZYNOZUUSVGZFNZYNOZYMJUAYOTULYP
    UURYNYOTFVHVIJUAVJYPUUTYNYOUUSFVHVIYOUVBULYPUVCYNYOUVBFVHVIYMUURUUOYNYM
    UUOUMMZUURUUOULYMUQVKMUVEVNBUQGVKVLVOUVEUURTUUPNUUOTFUUPHVMUUOUMUUNVPVQ
    UHYMBUQYNBGVRYMUQTVSYNVTYMTYNYMYNBGWAZWBWCWDWEWFYMUUSPMZUVAUVDWGYMUVGUD
    ZUVAUVDUVHUVAUDZUVCUUTUUTRZSZKUUTKQZUNZUVLRZUOZLUUTUVLLQZUOZUPZUJZSZUIZ
    SZYNUVIUVGUWBUMMUVCUWBULYMUVGUVAWHUVKUWAUUTUVJUUSFWIZUUTUWCWJWKKUUTUVTU
    WCUVOUVSUVMUVNWLUVRLUUTUVQUWCWMWNWKWOWKDUUOUUSUBUUMUWBUBQZUWDRZSZKUWDUV
    OLUWDUVQUPZUJZSZUIZSFUMHUBDVJZUWFUUBUWJUULUWKUWDYTUWEUUAUWKWPZUWDYTWSWQ
    UWKUWJAUWDUUFLUWDUUCUVPUOZUPZUJZSZUIUULKUWDUWIAUWPKAVJZUVOUUFUWHUWOUWQU
    VMUUDUVNUUEUVLUUCWRUVLUUCWSWTUWQUWGUWNUWQLUWDUVQUWMUVLUUCUVPXAXBXCWQXDU
    WKAUWDYTUWPUUKUWLUWKUWOUUJUUFUWKUWNUUIUWKUWNCUWDUUHUPUUILUWDUWMCUUHUVPU
    UGUUCXEXICUWDYTUUHXFVQXCXGXHVQWQUWDUUTULZUWFUVKUWJUWAUWRUWDUUTUWEUVJUWR
    WPZUWDUUTWSWQUWRKUWDUUTUWIUVTUWSUWRUWHUVSUVOUWRUWGUVRLUWDUUTUVQXFXCXGXH
    WQXJXKUVIUVKUWAYNUVIUUTUVJYNUVHUVAXLZUVIUVLYNOZKUUTVFUVJYNOUVIUXAKUUTUV
    IUVLUUTMZUDZUVLYNYMYNUGMZUVGUVAUXBUVFXMZUVIUUTYNUVLUWTXNZXRXOKUUTYNXPXS
    WEUVIUVTYNOZKUUTVFUWAYNOUVIUXGKUUTUXCUVOUVSYNUXCUVMUVNYNUXCUVLYNUXEUXFX
    QUXCUVLYNUXEUXFXTYAUXCUUTYNUVRUXCLUUTUVQYNUXCUVPUUTMZUDUVLUVPYNUXCUXDUX
    HUXEYBUXCUVLYNMUXHUXFYBUXCUUTYNUVPUVHUVAUXBWHXNYCYDYEWEXOKUUTUVTYNYFXSW
    EWFYIYGYJYHYKJPYPYNYFXSWDYL $.
  $}

  ${
    $d A x $.  $d U x $.  $d U y $.  $d x y $.
    $( The powerclass of an infinite set is an infinite set, and
       vice-versa.  Here ` U ` is a weak universe.  (Contributed by RP,
       21-Mar-2020.) $)
    pwinfi2 $p |- ( U e. WUni -> ( A e. ( U \ Fin ) <-> ~P A e. ( U \ Fin ) ) )
  $=
    ( vx.wal vy.tru cwun wcel wtr c0 wne cv cuni cpw cpr wral w3a wa cfn wb
    cdif iswun ibi 3simpa ralimi 3ad2ant3 pwinfig 3syl ) BEFZBGZBHIZCJZKBFZ
    UJLBFZUJDJMBFDBNZOZCBNZOZUKULPZCBNZABQSZFALUSFRUGUPCDBETUAUOUHURUIUNUQC
    BUKULUMUBUCUDCABUEUF $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Satisfaction in weak universes
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d A x $.  $d B x $.  $d M x $.  $d Z x $.
    ex-sategoelel.h1 $e |- E = ( M SatE ( A e.g B ) ) $.
    ex-sategoelel.h2 $e |- S = ( x e. _om |-> if ( x = A , Z , if ( x = B , ~P
      Z
  , (/) ) ) ) $.
    $( Example of a valuation of a simplified satisfaction predicate for a
       Godel-set of membership.  (Contributed by AV, 5-Nov-2023.) $)
    ex-sategoelel $p |- ( ( ( M e. WUni /\ Z e. M ) /\ ( A e. _om /\ B e. _om
      /\
  A =/= B ) ) -> S e. E ) $=
    ( cwun wcel wa com wceq c0 cif ifcld adantr cvv adantl wne w3a cmap cfv
    co wf cv cpw simpr simpl wunpw wun0 fmptd omex elmapd mpbird pwidg cmpt
    a1i iftrue simpr1 fvmptd eqeq1 ifbid ifbieq2d necom ifnefalse sylan9eqr
    sylbi 3ad2ant3 simpr2 pwexg 0ex eqid iftruei eqtrdi 3eltr4d sategoelfvb
    wb 3simpa syl2an mpbir2and ) FJKZGFKZLZBMKZCMKZBCUAZUBZLZDEKZDFMUCUEKZB
    DUDZCDUDZKZWJWLMFDUFWJAMAUGZBNZGWPCNZGUHZOPZPZFDWJXAFKZWPMKWEXBWIWEWQGW
    TFWCWDUIZWEWRWSOFWEGFWCWDUJZXCUKWEFXDULQQRRIUMWJFMDJSWEWCWIXDRMSKWJUNUS
    UOUPWJGWSWMWNWEGWSKZWIWDXEWCGFUQTRWJABXAGMDFDAMXAURNWJIUSZWQXAGNWJWQGWT
    UTTWEWFWGWHVAWEWDWIXCRVBWJWNCCNZWSOPZWSWJACXAXHMDSXFWRWJXACBNZGXHPZXHWR
    WQXIWTXHGWPCBVCWRWRXGWSOWPCCVCVDVEWIXJXHNZWEWHWFXKWGWHCBUAXKBCVFCBGXHVG
    VIVJTVHWEWFWGWHVKWEXHSKWIWEXGWSOSWDWSSKWCGFVLTOSKWEVMUSQRVBXGWSOCVNVOVP
    VQWEWCWFWGLWKWLWOLVSWIXDWFWGWHVTBCDEFJHVRWAWB $.
  $}

  ${
    $d A x $.  $d B x $.  $d M x $.  $d Z x $.
    ex-sategoel.h1 $e |- E = ( M SatE ( A e.g B ) ) $.
    ex-sategoel.h2 $e |- S = ( x e. _om |-> if ( x = A , Z , if ( x = B , ~P Z
      ,
  (/) ) ) ) $.
    $( Instance of ~ sategoelfv for the example of a valuation of a
       simplified satisfaction predicate for a Godel-set of membership.
       (Contributed by AV, 5-Nov-2023.) $)
    ex-sategoel $p |- ( ( ( M e. WUni /\ Z e. M ) /\ ( A e. _om /\ B e. _om /\
      A
  =/= B ) ) -> ( S ` A ) e. ( S ` B ) ) $=
    ( cwun wcel wa com wne w3a cfv simpll 3simpa adantl ex-sategoelel
    sategoelfv syl3anc ) FJKZGFKZLZBMKZCMKZBCNZOZLUCUFUGLZDEKBDPCDPKUCUDUIQ
    UIUJUEUFUGUHRSABCDEFGHITBCDEFJHUAUB $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Tarski classes
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
$( The class of Tarski classes. $)
    $( Extend class definition to include the class of all Tarski
       classes. $)
    ctsk $a class Tarski $.
  $}

  ${
    $d w y $.  $d w z $.  $d y z $.
    $( The class of all Tarski classes.  Tarski classes is a phrase coined
       by Grzegorz Bancerek in his article _Tarski's Classes and Ranks_,
       Journal of Formalized Mathematics, Vol 1, No 3, May-August 1990.  A
       Tarski class is a set whose existence is ensured by Tarski's Axiom A
       (see ~ ax-groth and the equivalent axioms).  Axiom A was first
       presented in Tarski's article _Ueber unerreichbare Kardinalzahlen_.
       Tarski introduced Axiom A to allow reasoning with inaccessible
       cardinals in ZFC. Later, Grothendieck introduced the concept of
       (Grothendieck) universes and showed they were exactly transitive
       Tarski classes.  (Contributed by FL, 30-Dec-2010.) $)
    df-tsk $a |- Tarski = { y | ( A. z e. y ( ~P z C_ y /\ E. w e. y ~P z C_ w
      )
  /\ A. z e. ~P y ( z ~~ y \/ z e. y ) ) } $.
  $}

  ${
    $d T w $.  $d T y $.  $d T z $.  $d w y $.  $d w z $.  $d y z $.
    $( Properties of a Tarski class.  (Contributed by FL, 30-Dec-2010.) $)
    eltskg $p |- ( T e. V -> ( T e. Tarski <-> ( A. z e. T ( ~P z C_ T /\ E. w
      e.
  T ~P z C_ w ) /\ A. z e. ~P T ( z ~~ T \/ z e. T ) ) ) ) $=
    ( vy.tru cv cpw wss wrex wa wral cen wcel ctsk wceq sseq2 rexeq anbi12d
    wbr wo raleqbi1dv pweq breq2 eleq2 orbi12d raleqbidv df-tsk elab2g ) AF
    ZGZEFZHZUJBFHZBUKIZJZAUKKZUIUKLSZUIUKMZTZAUKGZKZJUJCHZUMBCIZJZACKZUICLS
    ZUICMZTZACGZKZJECNDUKCOZUPVEVAVJUOVDAUKCVKULVBUNVCUKCUJPUMBUKCQRUAVKUSV
    HAUTVIUKCUBVKUQVFURVGUKCUILUCUKCUIUDUEUFREABUGUH $.
  $}

  ${
    $d T w $.  $d T z $.  $d w z $.
    $( Properties of a Tarski class.  (Contributed by FL, 30-Dec-2010.)
       (Revised by Mario Carneiro, 20-Sep-2014.) $)
    eltsk2g $p |- ( T e. V -> ( T e. Tarski <-> ( A. z e. T ( ~P z C_ T /\ ~P z
  e. T ) /\ A. z e. ~P T ( z ~~ T \/ z e. T ) ) ) ) $=
    ( vw wcel ctsk cv cpw wss wrex wa cen wbr wo eltskg nfra1 wi weq r19.26
    wral pweq sseq1d rspccva adantlr vpwex elpw ssel biimtrrid syl ralimdaa
    rexlimdva imdistani ssid sseq2 rspcev mpan2 anim2i ralimi impbii anbi1i
    3imtr4i bitrdi ) BCEBFEAGZHZBIZVDDGZIZDBJZKZABTZVCBLMVCBEZNABHTZKVEVDBE
    ZKZABTZVLKADBCOVJVOVLVJVOVEABTZVHABTZKVPVMABTZKVJVOVPVQVRVPVHVMABVEABPV
    PVKKZVGVMDBVSVFBEZKVFHZBIZVGVMQVPVTWBVKVEWBAVFBADRVDWABVCVFUAUBUCUDVGVD
    WAEWBVMVDVFAUEUFWABVDUGUHUIUKUJULVEVHABSVEVMABSVAVNVIABVMVHVEVMVDVDIZVH
    VDUMVGWCDVDBVFVDVDUNUOUPUQURUSUTVB $.
  $}

  ${
    $d A x $.  $d T x $.  $d T y $.  $d x y $.
    $( First axiom of a Tarski class.  The subsets of an element of a
       Tarski class belong to the class.  (Contributed by FL, 30-Dec-2010.)
       (Proof shortened by Mario Carneiro, 20-Sep-2014.) $)
    tskpwss $p |- ( ( T e. Tarski /\ A e. T ) -> ~P A C_ T ) $=
    ( vx.wal vy.tru ctsk wcel cv cpw wss wral wrex wa cen wbr wo eltskg ibi
    simpld simpl ralimi syl wceq pweq sseq1d rspccva sylan ) BEFZCGZHZBIZCB
    JZABFAHZBIZUGUJUIDGIDBKZLZCBJZUKUGUPUHBMNUHBFOCBHJZUGUPUQLCDBEPQRUOUJCB
    UJUNSTUAUJUMCABUHAUBUIULBUHAUCUDUEUF $.
  $}

  ${
    $d A x $.  $d T x $.
    $( Second axiom of a Tarski class.  The powerset of an element of a
       Tarski class belongs to the class.  (Contributed by FL,
       30-Dec-2010.)  (Proof shortened by Mario Carneiro, 20-Sep-2014.) $)
    tskpw $p |- ( ( T e. Tarski /\ A e. T ) -> ~P A e. T ) $=
    ( vx.wal ctsk wcel cv cpw wral wss wa cen wbr eltsk2g ibi simpld ralimi
    wo simpr syl wceq pweq eleq1d rspccva sylan ) BDEZCFZGZBEZCBHZABEAGZBEZ
    UEUGBIZUHJZCBHZUIUEUNUFBKLUFBEQCBGHZUEUNUOJCBDMNOUMUHCBULUHRPSUHUKCABUF
    ATUGUJBUFAUAUBUCUD $.
  $}

  ${
    $d A x $.  $d T x $.  $d T y $.  $d x y $.
    $( Third axiom of a Tarski class.  A subset of a Tarski class is either
       equipotent to the class or an element of the class.  (Contributed by
       FL, 30-Dec-2010.)  (Revised by Mario Carneiro, 20-Sep-2014.) $)
    tsken $p |- ( ( T e. Tarski /\ A C_ T ) -> ( A ~~ T \/ A e. T ) ) $=
    ( vx.wal vy.tru ctsk wcel cv cen wbr wo cpw wral wss wrex wa eltskg ibi
    simprd elpw2g biimpar wceq breq1 eleq1 orbi12d rspccva syl2an2r ) BEFZC
    GZBHIZUHBFZJZCBKZLZABMZAULFZABHIZABFZJZUGUHKZBMUSDGMDBNOCBLZUMUGUTUMOCD
    BEPQRUGUOUNABESTUKURCAULUHAUAUIUPUJUQUHABHUBUHABUCUDUEUF $.
  $}

  ${
    $( The empty set is a (transitive) Tarski class.  (Contributed by FL,
       30-Dec-2010.) $)
    0tsk $p |- (/) e. Tarski $=
    ( vx.wal c0 ctsk wcel cv cpw wss wa wral cen wbr wo ral0 csn wceq elsni
    0ex enref breq1 cvv mpbiri orcd syl pw0 eleq2s rgen wb eltsk2g mpbir2an
    ax-mp ) BCDZAEZFZBGUMBDHZABIZULBJKZULBDZLZABFZIZUNAMURAUSURULBNZUSULVAD
    ULBOZURULBPVBUPUQVBUPBBJKBQRULBBJSUAUBUCUDUEUFBTDUKUOUTHUGQABTUHUJUI $.
  $}

  ${
    $( An element of a Tarski class is strictly dominated by the class.
       JFM CLASSES2 th. 1.  (Contributed by FL, 22-Feb-2011.)  (Revised by
       Mario Carneiro, 18-Jun-2013.) $)
    tsksdom $p |- ( ( T e. Tarski /\ A e. T ) -> A ~< T ) $=
    ( wcel cpw csdm wbr ctsk cdom canth2g wa simpl tskpwss ssdomg sdomdomtr
    wss sylc syl2an2 ) ABCZAADZEFBGCZSBHFZABEFABITRJTSBOUATRKABLSBGMPASBNQ
    $.
  $}

  ${
    $( A part of a Tarski class strictly dominated by the class is an
       element of the class.  JFM CLASSES2 th. 2.  (Contributed by FL,
       22-Feb-2011.)  (Proof shortened by Mario Carneiro, 20-Sep-2014.) $)
    tskssel $p |- ( ( T e. Tarski /\ A C_ T /\ A ~< T ) -> A e. T ) $=
    ( ctsk wcel wss csdm wbr w3a cen wn sdomnen 3ad2ant3 wo 3adant3 ord mpd
    tsken ) BCDZABEZABFGZHZABIGZJZABDZTRUCSABKLUAUBUDRSUBUDMTABQNOP $.
  $}

  ${
    $( The subsets of an element of a Tarski class belong to the class.
       (Contributed by FL, 30-Dec-2010.)  (Revised by Mario Carneiro,
       18-Jun-2013.) $)
    tskss $p |- ( ( T e. Tarski /\ A e. T /\ B C_ A ) -> B e. T ) $=
    ( ctsk wcel wss wa cpw wb elpw2g adantl tskpwss sseld sylbird 3impia )
    CDEZACEZBAFZBCEZPQGZRBAHZEZSQUBRIPBACJKTUACBACLMNO $.
  $}

  ${
    $( The intersection of two elements of a Tarski class belongs to the
       class.  (Contributed by FL, 30-Dec-2010.)  (Proof shortened by Mario
       Carneiro, 20-Sep-2014.) $)
    tskin $p |- ( ( T e. Tarski /\ A e. T ) -> ( A i^i B ) e. T ) $=
    ( ctsk wcel cin wss inss1 tskss mp3an3 ) CDEACEABFZAGKCEABHAKCIJ $.
  $}

  ${
    $( A singleton of an element of a Tarski class belongs to the class.
       JFM CLASSES2 th. 2 (partly).  (Contributed by FL, 22-Feb-2011.)
       (Revised by Mario Carneiro, 18-Jun-2013.) $)
    tsksn $p |- ( ( T e. Tarski /\ A e. T ) -> { A } e. T ) $=
    ( ctsk wcel cpw csn tskpw wss snsspw tskss mp3an3 syldan ) BCDZABDAEZBD
    ZAFZBDZABGMOPNHQAINPBJKL $.
  $}

  ${
    $( A transitive element of a Tarski class is a part of the class.  JFM
       CLASSES2 th. 8.  (Contributed by FL, 22-Feb-2011.)  (Revised by
       Mario Carneiro, 20-Sep-2014.) $)
    tsktrss $p |- ( ( T e. Tarski /\ Tr A /\ A e. T ) -> A C_ T ) $=
    ( ctsk wcel wtr w3a cpw wss simp2 dftr4 sylib tskpwss 3adant2 sstrd ) B
    CDZAEZABDZFZAAGZBRPASHOPQIAJKOQSBHPABLMN $.
  $}

  ${
    $( If an element of a Tarski class is an ordinal number, its successor
       is an element of the class.  JFM CLASSES2 th. 6 (partly).
       (Contributed by FL, 22-Feb-2011.)  (Proof shortened by Mario
       Carneiro, 20-Sep-2014.) $)
    tsksuc $p |- ( ( T e. Tarski /\ A e. On /\ A e. T ) -> suc A e. T ) $=
    ( ctsk wcel con0 w3a cpw csuc wss simp1 3adant2 cuni word wceq 3ad2ant2
    tskpw eloni ordunisuc eqimss 3syl sspwuni sylibr tskss syl3anc ) BCDZAE
    DZABDZFZUEAGZBDZAHZUIIZUKBDUEUFUGJUEUGUJUFABPKUHUKLZAIZULUHAMZUMANUNUFU
    EUOUGAQOARUMASTUKAUAUBUIUKBUCUD $.
  $}

  ${
    $d T x $.
    $( A nonempty Tarski class contains the empty set.  (Contributed by FL,
       30-Dec-2010.)  (Revised by Mario Carneiro, 18-Jun-2013.) $)
    tsk0 $p |- ( ( T e. Tarski /\ T =/= (/) ) -> (/) e. T ) $=
    ( vx.wal c0 wne ctsk wcel cv wex wi wss 0ss tskss mp3an3 expcom exlimiv
    n0 sylbi impcom ) ACDZAEFZCAFZSBGZAFZBHTUAIZBAPUCUDBTUCUATUCCUBJUAUBKUB
    CALMNOQR $.
  $}

  ${
    $( One is an element of a nonempty Tarski class.  (Contributed by FL,
       22-Feb-2011.) $)
    tsk1 $p |- ( ( T e. Tarski /\ T =/= (/) ) -> 1o e. T ) $=
    ( ctsk wcel c0 wne wa c1o csn df1o2 tsk0 tsksn syldan eqeltrid ) ABCZAD
    EZFGDHZAINODACPACAJDAKLM $.
  $}

  ${
    $( Two is an element of a nonempty Tarski class.  (Contributed by FL,
       22-Feb-2011.)  (Proof shortened by Mario Carneiro, 20-Sep-2014.) $)
    tsk2 $p |- ( ( T e. Tarski /\ T =/= (/) ) -> 2o e. T ) $=
    ( ctsk wcel c0 wne c1o c2o tsk1 wa csuc con0 1on tsksuc mp3an2 eqeltrid
    df-2o syldan ) ABCZADEFACZGACAHRSIGFJZAPRFKCSTACLFAMNOQ $.
  $}

  ${
    $( If a Tarski class is not empty, it has more than two elements.
       (Contributed by FL, 22-Feb-2011.) $)
    2domtsk $p |- ( ( T e. Tarski /\ T =/= (/) ) -> 2o ~< T ) $=
    ( ctsk wcel c0 wne c2o csdm wbr tsk2 tsksdom syldan ) ABCADEFACFAGHAIFA
    JK $.
  $}

  ${
    $d T x $.  $d T y $.  $d x y $.
    $( A nonempty Tarski class is infinite, because it contains all the
       finite levels of the cumulative hierarchy.  (This proof does not use
       ~ ax-inf .)  (Contributed by Mario Carneiro, 24-Jun-2013.) $)
    tskr1om $p |- ( ( T e. Tarski /\ T =/= (/) ) -> ( R1 " _om ) C_ T ) $=
    ( vy.tru vx.wal ctsk wcel c0 wne wa cr1 com cima cv cfv wceq wrex fveq2
    wi csuc eleq1d r10 tsk0 eqeltrid cpw tskpw con0 nnon syl imbitrrid expd
    r1suc adantrd finds2 eleq1 imbi2d syl5ibcom rexlimiv wfun r1fun fvelima
    mpan syl11 ssrdv ) ADEZAFGZHZBIJKZACLZIMZBLZNZCJOZVEVIAEZVIVFEZVJVEVLQZ
    CJVGJEVEVHAEZQVJVNVOFIMZAEVIIMZAEZVIRZIMZAEZVECBVGFNVHVPAVGFIPSVGVINVHV
    QAVGVIIPSVGVSNVHVTAVGVSIPSVEVPFATAUAUBVIJEZVCVRWAQVDWBVCVRWAVCVRHWAWBVQ
    UCZAEVQAUDWBVTWCAWBVIUEEVTWCNVIUFVIUJUGSUHUIUKULVJVOVLVEVHVIAUMUNUOUPIU
    QVMVKURCVIJIUSUTVAVB $.
  $}

  ${
    $d T x $.  $d T y $.  $d x y $.
    $( A nonempty Tarski class contains the whole finite cumulative
       hierarchy.  (This proof does not use ~ ax-inf .)  (Contributed by
       NM, 22-Feb-2011.)  Restate using the defined ` HF ` symbol.
       (Revised by Eric Schmidt, 24-Sep-2026.) $)
    tskhf $p |- ( ( T e. Tarski /\ T =/= (/) ) -> HF C_ T ) $=
    ( vy.tru vx.wal ctsk wcel c0 wne wa chf cv cr1 com cima wrex cuni df-hf
    eleq2i wi wtr syld bitri wss cfv wceq wfun r1fun fvelima mpan r1tr treq
    eluni2 mpbii rexlimivw trss 3syl adantl tskr1om sseld tskss 3exp adantr
    imp rexlimdva biimtrid ssrdv ) ADEZAFGZHZBIABJZIEZVICJZEZCKLMZNZVHVIAEZ
    VJVIVMOZEVNIVPVIPQCVIVMUKUAVHVLVOCVMVHVKVMEZHVLVIVKUBZVOVQVLVRRZVHVQVIK
    UCZVKUDZBLNZVKSZVSKUEVQWBUFBVKLKUGUHWAWCBLWAVTSWCVIUIVTVKUJULUMVKVIUNUO
    UPVHVQVRVORZVHVQVKAEZWDVHVMAVKAUQURVFWEWDRVGVFWEVRVOVKVIAUSUTVATVBTVCVD
    VE $.
  $}

  ${
    $( A nonempty Tarski class is infinite.  (Contributed by FL,
       22-Feb-2011.) $)
    tskinf $p |- ( ( T e. Tarski /\ T =/= (/) ) -> _om ~<_ T ) $=
    ( ctsk wcel c0 wne wa com cr1 cima cen wbr cdom con0 cvv wf1 wss omsson
    r111 omex f1imaen mp2an ensymi simpl tskr1om ssdomg endomtr sylancr
    sylc ) ABCZADEZFZGHGIZJKULALKZGALKULGMNHOGMPULGJKRQMNGHSTUAUBUKUIULAPUM
    UIUJUCAUDULABUEUHGULAUFUG $.
  $}

  ${
    $( If ` A ` and ` B ` are members of a Tarski class, their unordered
       pair is also an element of the class.  JFM CLASSES2 th. 3 (partly).
       (Contributed by FL, 22-Feb-2011.)  (Proof shortened by Mario
       Carneiro, 20-Jun-2013.) $)
    tskpr $p |- ( ( T e. Tarski /\ A e. T /\ B e. T ) -> { A , B } e. T ) $=
    ( ctsk wcel w3a cpr wss csdm wbr simp1 3adant1 wa com cdom cfn isfinite
    prssi prfi mpbi c0 ne0i tskinf sylan2 sdomdomtr sylancr 3adant3 tskssel
    wne syl3anc ) CDEZACEZBCEZFUKABGZCHZUNCIJZUNCEUKULUMKULUMUOUKABCRLUKULU
    PUMUKULMUNNIJZNCOJZUPUNPEUQABSUNQTULUKCUAUIURCAUBCUCUDUNNCUEUFUGUNCUHUJ
    $.
  $}

  ${
    $( If ` A ` and ` B ` are members of a Tarski class, their ordered pair
       is also an element of the class.  JFM CLASSES2 th. 4.  (Contributed
       by FL, 22-Feb-2011.) $)
    tskop $p |- ( ( T e. Tarski /\ A e. T /\ B e. T ) -> <. A , B >. e. T ) $=
    ( ctsk wcel w3a cop csn dfopg 3adant1 simp1 tsksn 3adant3 tskpr syl3anc
    cpr wceq eqeltrd ) CDEZACEZBCEZFZABGZAHZABPZPZCTUAUCUFQSABCCIJUBSUDCEZU
    ECEUFCESTUAKSTUGUAACLMABCNUDUECNOR $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d B x $.  $d B y $.  $d B z $.
    $d T x $.  $d T y $.  $d T z $.  $d x y $.  $d x z $.  $d y z $.
    $( A Cartesian product of two parts of a Tarski class is a part of the
       class.  (Contributed by FL, 22-Feb-2011.)  (Proof shortened by Mario
       Carneiro, 20-Jun-2013.) $)
    tskxpss $p |- ( ( T e. Tarski /\ A C_ T /\ B C_ T ) -> ( A X. B ) C_ T ) $=
    ( vz vx.wal vy.tru ctsk wcel wss cxp wa cv cop wceq wrex elxp2 wi tskop
    w3a eleq1a 3expib rexlimdvv biimtrid ssrdv xpss12 expcom syl2im 3impib
    syl sstr ) CGHZACIZBCIZABJZCIZUKCCJZCIZULUMKUNUPIZUOUKDUPCDLZUPHUSELZFL
    ZMZNZFCOECOUKUSCHZEUSCFCPUKVCVDECCFUKUTCHZVACHZVCVDQZUKVEVFSVBCHVGUTVAC
    RVBCUSTUIUAUBUCUDACBCUEURUQUOUNUPCUJUFUGUH $.
  $}

  ${
    $d T y $.
    $( A Tarski class is well-orderable.  (Contributed by Mario Carneiro,
       20-Jun-2013.) $)
    tskwe2 $p |- ( T e. Tarski -> T e. dom card ) $=
    ( vy.tru ctsk wcel cv csdm wbr cpw crab wss ccrd cdm wral elpwi tskssel
    wi 3exp syl5 ralrimiv rabss sylibr tskwe mpdan ) ACDZBEZAFGZBAHZIAJZAKL
    DUDUFUEADZPZBUGMUHUDUJBUGUEUGDUEAJZUDUJUEANUDUKUFUIUEAOQRSUFBUGATUABACU
    BUC $.
  $}

  ${
    $d A t $.  $d A z $.  $d t z $.
    $( The intersection of a collection of Tarski classes is a Tarski
       class.  (Contributed by FL, 17-Apr-2011.)  (Proof shortened by Mario
       Carneiro, 20-Sep-2014.) $)
    inttsk $p |- ( ( A C_ Tarski /\ A =/= (/) ) -> |^| A e. Tarski ) $=
    ( vz vt ctsk wss wa wcel cv cpw wral cen wbr wo ralrimiva sylibr elint2
    syl2anc wn cdom cvv wne cint simpll sselda elinti adantll tskpwss ssint
    c0 imp tskpw vpwex jca elpwi rexnal intex bilani ad2antrr simplr ssdomg
    wrex vex intss1 ad2antrl mpsyl simprr simplll simprl sseldd sstrd tsken
    sylc mt3d ensymd domentr sbth rexlimdvaa biimtrrid con1d imbitrrdi orrd
    ord sylan2 wb eltsk2g syl mpbir2and ) ADEZAUIUAZFZAUBZDGZBHZIZWKEZWNWKG
    ZFZBWKJZWMWKKLZWMWKGZMZBWKIZJZWJWQBWKWJWTFZWOWPXDWNCHZEZCAJWOXDXFCAXDXE
    AGZFZXEDGZWMXEGZXFXDADXEWHWIWTUCUDZWTXGXJWJWTXGXJWMAXEUEUJUFZWMXEUGQNCW
    NAUHOXDWNXEGZCAJWPXDXMCAXHXIXJXMXKXLWMXEUKQNCWNABULPOUMNWJXABXBWMXBGWJW
    MWKEZXAWMWKUNWJXNFZWSWTXOWSRXJCAJZWTXOXPWSXPRXJRZCAVAXOWSXJCAUOXOXQWSCA
    XOXGXQFZFZWMWKSLZWKWMSLZWSXSWKTGZXNXTWJYBXNXRWIYBWHAUPUQZURWJXNXRUSZWMW
    KTUTVLXSWKXESLZXEWMKLYAXETGXSWKXEEZYECVBXGYFXOXQXEAVCVDZWKXETUTVEXSWMXE
    XSWMXEKLZXJXOXGXQVFXSYHXJXSXIWMXEEYHXJMXSADXEWHWIXNXRVGXOXGXQVHVIXSWMWK
    XEYDYGVJWMXEVKQWBVMVNWKXEWMVOQWMWKVPQVQVRVSCWMABVBPVTWAWCNWJYBWLWRXCFWD
    YCBWKTWEWFWG $.
  $}

  ${
    $d A w $.  $d A x $.  $d A y $.  $d A z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( ` ( R1 `` A ) ` for ` A ` a strongly inaccessible cardinal is
       equipotent to ` A ` .  (Contributed by Mario Carneiro,
       6-Jun-2013.) $)
    inar1 $p |- ( A e. Inacc -> ( R1 ` A ) ~~ A ) $=
    ( vx.wal vy.tru vz wcel cr1 cfv cdom wbr con0 wceq syl2anc wral wa csdm
    syl wi c0 cvv wss vw cina cen cv ciun wlim cwina inawina winaon winalim
    cxp r1lim onelon sylan csuc eleq1 breq1d imbi12d weq wne ne0i imbitrrid
    fveq2 0sdomg r10 breq1i imbitrrdi 3syl word eloni ordtr trsuc ex adantl
    wtr ccrd cpw r1suc fvex cardid ensymi ax-mp eqbrtrdi wb winacard eleq2d
    pwen cardsdom sylancr bitr3d elina simp3bi pweq rspccv sylbird ensdomtr
    ccf imp syl2an expr imim12d cun vex mpan nfcv nfiu1 iunex ssiun2 ssdomg
    nfbr wel mpsyl endomtr vtoclgaf iundom mp2an mp2 domtr domentr ad2antlr
    com eqbrtrd wn wrex wfn sylibr eleq1d ralimdva sseq2d biimtrid ad2antrl
    wf impr sylibd wo iunon a1i mprg onelss mpd ssun2 xpdom2 xpdom1 limomss
    rgen unex ssun1 sstrdi infxpidm eleq1a ordirr nsyli ad2ant2r simpll wex
    ccom cres limord elon cardf r1fnon dffn2 mpbi fco onss fssres ffn simpr
    simplll ontr1 syl12anc embantd fvres fvco3 eqtrd sylibrd ffnfv sylanbrc
    biimpd eleq2 biimpa eliun cardon onelssi reximdva syl5 expdimp ralrimiv
    wfun ffun resfunexg feq1 fveq1 rexbidv ralbidv anbi12d spcev cfflb syld
    syl6an simp2bi sseq1d mt2d eqcom ordequn sylancl mtord sylc iunss unssd
    ontri1 sylsyld id iuneq1 uneq12d 0elon elimel elexi onun2i dedth adantr
    cif mpbid orcomd ord iscard simprbi breq1 domsdomtr exp43 com4l tfinds2
    onsseleq impd mpcom sdomdom ralrimiva winainf cdm fdmi eleqtrrdi onssr1
    infxpen sbth ) AUBEZAFGZAHIZAVUFHIZVUFAUCIVUEVUFAAUKZHIVUIAUCIZVUGVUEVU
    FBABUDZFGZUEZVUIHVUEAJEZAUFZVUFVUMKVUEAUGEZVUNAUHZAUIZPZVUEVUPVUOVUQAUJ
    PBAJULLVUEVUNVULAHIZBAMVUMVUIHIVUSVUEVUTBAVUEVUKAEZNZVULAOIZVUTVUKJEZVV
    BVVCVUEVUNVVAVVDVUSAVUKUMUNVVDVUEVVAVVCVVAVVCQRAEZRFGZAOIZQZCUDZAEZVVIF
    GZAOIZQZVVIUOZAEZVVNFGZAOIZQZVUEBCVUKRKZVVAVVEVVCVVGVUKRAUPVVSVULVVFAOV
    UKRFVCUQURBCUSZVVAVVJVVCVVLVUKVVIAUPVVTVULVVKAOVUKVVIFVCUQURVUKVVNKZVVA
    VVOVVCVVQVUKVVNAUPVWAVULVVPAOVUKVVNFVCUQURVUEVUPVUNVVHVUQVURVUNVVERAOIZ
    VVGVVEVWBVUNARUTZARVAAJVDVBVVFRAOVEVFVGVHVVIJEZVUEVVMVVRQVWDVUENVVOVVJV
    VLVVQVUEVVOVVJQZVWDVUEVUNAVOZVWEVUSVUNAVIZVWFAVJZAVKPVWFVVOVVJAVVIVLVMV
    HVNVWDVUEVVLVVQVWDVVPVVKVPGZVQZUCIVWJAOIZVVQVUEVVLNVWDVVPVVKVQZVWJUCVVI
    VRVVKVWIUCIZVWLVWJUCIVWIVVKVVKVVIFVSZVTWAZVVKVWIWGWBWCVUEVVLVWKVUEVVLVW
    IAEZVWKVUEVUPVWPVVLWDVUQVUPVWIAVPGZEZVWPVVLVUPVWQAVWIAWEZWFVUPVVKSEZVUN
    VWRVVLWDZVWNVURVVKASJWHZWIWJPVUEDUDZVQZAOIZDAMZVWPVWKQVUEVWCAWQGZAKZVXF
    DAWKZWLVXEVWKDVWIAVXCVWIKVXDVWJAOVXCVWIWMUQWNPWOWRVVPVWJAWPWSWTXAVMVVAV
    UKUFZVUEVVMCVUKMZVVCVVAVXJVUEVXKVVCVVAVXJNZVUEVXKNZNZVULVUKCVUKVWIUEZXB
    ZHIZVXPAOIZVVCVXJVXQVVAVXMVXJVULDVUKVXCFGZUEZVXPHVUKSEZVXJVULVXTKBXCZDV
    UKSULXDVXJVXTVUKVXOUKZHIZVYCVXPHIZVXTVXPHIVYAVXSVXOHIZDVUKMVYDVYBVYFDVU
    KVVKVXOHIZVYFCVXCVUKCVXCXECVXSVXOHCVXSXECHXECVUKVWIXFXJCDUSVVKVXSVXOHVV
    IVXCFVCUQCBXKZVWMVWIVXOHIZVYGVWOVXOSEVYHVWIVXOTVYICVUKVWIVYBVVKVPVSXGZC
    VUKVWIXHVWIVXOSXIXLVVKVWIVXOXMWIXNUUEDVUKVXOVXSSXOXPVXJVYCVXPVXPUKZHIZV
    YKVXPUCIZVYEVYCVUKVXPUKZHIZVYNVYKHIZVYLVXOVXPHIZVYOVXPSEZVXOVXPTVYQVUKV
    XOVYBVYJUUFZVXOVUKUUAVXOVXPSXIXQVXOVXPVUKVYBUUBWBVUKVXPHIZVYPVYRVUKVXPT
    VYTVYSVUKVXOUUGZVUKVXPSXIXQVUKVXPVXPVYSUUCWBVYCVYNVYKXRXPVXJYAVXPHIZVYM
    VYRVXJYAVXPTWUBVYSVXJYAVUKVXPVUKUUDWUAUUHYAVXPSXIXLVXPUUIPVYCVYKVXPXSWI
    VXTVYCVXPXRWIYBXTVXNVXPAEZVXRVXNVXPAKZYCWUCVXNWUDAVUKKZAVXOKZVVAVUEWUEY
    CZVXJVXKVVAVUEWUGVVAWUEAAEZVUEVUKAAUUJVUEVUNVWGWUHYCVUSVWHAUUKVHUULWRUU
    MVXNWUFVVAVVAVXJVXMUUNZVXNWUFAVUKTZVVAYCZVXNWUFVXGVUKTZWUJVXNWUFVUKAUAU
    DZYLZVXCVVIWUMGZTZCVUKYDZDAMZNZUAUUOZWULVXNVUKAVPFUUPZVUKUUQZYLZWUFVXCV
    VIWVBGZTZCVUKYDZDAMZWUTVXNWVBVUKYEZWVDAEZCVUKMZWVCVXNVVDVUKJWVBYLZWVHVX
    JVVDVVAVXMVXJVUKVIZVVDVUKUURVUKVYBUUSYFZXTZVVDJJWVAYLZVUKJTWVKSJVPYLJSF
    YLZWVOUUTFJYEWVPUVAJFUVBUVCZJSJVPFUVDXPZVUKUVEJJVUKWVAUVFWIVUKJWVBUVGVH
    VXLVUEVXKWVJVXLVUENZVVMWVICVUKWVSVYHNZVVMVWPWVIWVTVVJVVLVWPWVTVUNVYHVVA
    VVJVUEVUNVXLVYHVUSXTZWVSVYHUVHVVAVXJVUEVYHUVIVUNVYHVVANVVJVVIVUKAUVJWRU
    VKWVTVVLVWPWVTVWRVVLVWPWVTVWTVUNVXAVWNWWAVXBWIWVTVWQAVWIVUEVWQAKZVXLVYH
    VUEVUPWWBVUQVWSPZXTWFWJUVSUVLZWVTWVDVWIAWVSVVDVYHWVDVWIKVXJVVDVVAVUEWVM
    XTVVDVYHNZWVDVVIWVAGZVWIVYHWVDWWFKVVDVVIVUKWVAUVMVNWWEWVPVWDWWFVWIKWVQV
    UKVVIUMJSVVIVPFUVNWIUVOZUNYGUVPYHYMCVUKAWVBUVQUVRVXNVVDWUFWVGQWVNVVDWUF
    WVGVVDWUFNWVFDAVVDWUFVXCAEZWVFWUFWWHNVXCVXOEZVVDWVFWUFWWHWWIAVXOVXCUVTU
    WAWWIVXCVWIEZCVUKYDVVDWVFCVXCVUKVWIUWBVVDWWJWVECVUKWWJWVEWWEVXCVWITVWIV
    XCVVKUWCZUWDWWEWVDVWIVXCWWGYIVBUWEYJUWFUWGUWHVMPWUSWVCWVGNUAWVBWVAUWIZV
    YAWVBSEWVOWWLWVRJJWVAUWJWBVYBWVAVUKSUWKXPWUMWVBKZWUNWVCWURWVGVUKAWUMWVB
    UWLWWMWUQWVFDAWWMWUPWVECVUKWWMWUOWVDVXCVVIWUMWVBUWMYIUWNUWOUWPUWQUWTVXN
    VUNVVDWUTWULQVUEVUNVXLVXKVUSYKZWVNAVUKDCUAUWRLUWSVUEWULWUJWDVXLVXKVUEVX
    GAVUKVUEVWCVXHVXFVXIUXAUXBYKYNVXNVUNVVDWUJWUKWDWWNWVNAVUKUXKLYNUXCVXNVV
    DVXOJEZWUDWUEWUFYOZQWVNVWIJEZWWOCVUKVYAWWQCVUKMWWOVYBCVUKVWISYPXDWWQVYH
    WWKYQYRWUDAVXPKZVVDWWONWWPVXPAUXDVVDWVLVXOVIWWRWWPQWWOVUKVJVXOVJAVUKVXO
    UXEWSYJUXFUXGVXNWUDWUCVXNWUCWUDVXNVXPATZWUCWUDYOZVXNVUKVXOAVXNVUNVVAVUK
    ATWWNWUIAVUKYSUXHVXNVWIATZCVUKMZVXOATVXLVUEVXKWXBWVSVVMWXACVUKWVTVUNVVM
    VWPWXAWWAWWDAVWIYSUXLYHYMCVUKVWIAUXIYFUXJVXLVXPJEZVUNWWSWWTWDVXMVXJWXCV
    VAVXJVVDWXCWVMVVDWXCVVDVUKRUYBZCWXDVWIUEZXBZJEVUKRVUKWXDKZVXPWXFJWXGVUK
    WXDVXOWXEWXGUXMCVUKWXDVWIUXNUXOYGWXDWXEVUKRJUXPUXQZWWQWXEJEZCWXDWXDSEWW
    QCWXDMWXIWXDJWXHUXRCWXDVWISYPXDWWQVVIWXDEWWKYQYRUXSUXTPVNVUEVUNVXKVUSUY
    AVXPAUYMWSUYCUYDUYEYTVXNWWBVXCAOIZDAMZWUCVXRQVUEWWBVXLVXKWWCYKWWBVUNWXK
    DAUYFUYGWXJVXRDVXPAVXCVXPAOUYHWNVHYTVULVXPAUYILUYJUYKUYLUYNUYOVULAUYPPU
    YQBAAVULJXOLYBVUEVUNYAATZVUJVUSVUEVUPWXLVUQAUYRPAVUCLVUFVUIAXSLVUFSEVUE
    AVUFTZVUHAFVSVUEVUPAFUYSZEWXMVUQVUPAJWXNVURJSFWVQUYTVUAAVUBVHAVUFSXIXLV
    UFAVUDL $.
  $}

  ${
    $( Alternate proof of ~ hfom , shorter as a consequence of ~ inar1 ,
       but requiring AC. (Contributed by Mario Carneiro, 27-May-2013.)
       Restate using the defined ` HF ` symbol.  (Revised by Eric Schmidt,
       24-Sep-2026.)  (Proof modification is discouraged.)
       (New usage is discouraged.) $)
    hfomALT $p |- HF ~~ _om $=
    ( chf com cr1 cfv cen dfhf2 cina wcel wbr omina inar1 ax-mp eqbrtri ) A
    BCDZBEFBGHNBEIJBKLM $.
  $}

  ${
    $d A w $.  $d A x $.  $d A y $.  $d A z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Any set must be at least as large as the cofinality of its rank,
       because the ranks of the elements of ` A ` form a cofinal map into
       ` ( rank `` A ) ` .  (Contributed by Mario Carneiro,
       27-May-2013.) $)
    rankcf $p |- -. A ~< ( cf ` ( rank ` A ) ) $=
    ( vx.wal vy.tru vw vz crnk cfv c0 wceq con0 wrex wcel ccf csdm wbr cdom
    wa c1o syl wi cv csuc cvv wlim w3o wn rankon onzsl mpbi sdom0 fveq2 cf0
    eqtrdi breq2d mtbiri cfsuc sylan9eqr wne nsuceq0 neeq1 mpbiri cr1 0elon
    cdm r1fnon fndmi eleqtrri rankonid necon3i cima rankvaln necon1ai breq2
    cuni 0sdom1dom vex 0sdom bitr3i vtoclbg mpbird adantl eqbrtrd rexlimiva
    wb domnsym csn cab wss nlim0 limeq con4i r1elssi sselda ranksnb rankelb
    limsuc sylibd eqeltrd eleq1a rexlimdva abssdv vsnex dfiun2 iunid eqtr3i
    imp ciun fveq2i snwf 3syl abrexexg eleq1 sseq1 r1elss rankuni2b eqtr3id
    abrexco unieqi eqtri eqtr2di cfslb mpd3an23 2fveq3 breq12 mpdan mpancom
    fvex rexeq abbidv imbi12d cmpt crn eqid rnmpt ccrd cfon sdomdom ondomen
    wfo sylancr fnmpti dffn4 fodomnum mpisyl eqbrtrrid vtoclg domtr pm2.01d
    wfn syl6an 3jaoi ax-mp ) AFGZHIZUUMBUAZUBZIZBJKZUUMUCLZUUMUDZQZUEZAUUMM
    GZNOZUFZUUMJLUVBAUGBUUMUHUIUUNUVEUURUVAUUNUVDAHNOAUJUUNUVCHANUUNUVCHMGH
    UUMHMUKULUMUNUOUURUVCAPOZUVEUUQUVFBJUUOJLZUUQQUVCRAPUUQUVGUVCUUPMGRUUMU
    UPMUKUUOUPUQUUQRAPOZUVGUUQUUMHURZUVHUUQUVIUUPHURUUOUSUUMUUPHUTVAUVIUVHA
    HURZAHUUMHAHIUUMHFGZHAHFUKHVBVDZLUVKHIHJUVLVCJVBVEVFVGHVHUIUMVIUVIAVBJV
    JVNZLZUVHUVJWDUVNUUMHAVKZVLRCUAZPOZUVPHURZUVHUVJCAUVMUVPARPVMUVPAHUTUVQ
    HUVPNOUVRUVPVOUVPCVPVQVRVSSVTSWAWBWCUVCAWEZSUUTUVEUUSUUTUVDUUTUVCDUAZUU
    OWFZFGZIZBAKZDWGZPOZUVDUWEAPOZUVEUUTUWEUUMWHUWEVNZUUMIZUWFUUTUWDDUUMUUT
    UWCUVTUUMLZBAUUTUUOALZQZUWBUUMLUWCUWJTUWLUWBUUOFGZUBZUUMUWLUUOUVMLZUWBU
    WNIUUTAUVMUUOUUTUVNAUVMWHUVNUUTUVNUFUUNUUTUFUVOUUNUUTHUDWIUUMHWJUOSWKZA
    WLZSWMUUOWNSUUTUWKUWNUUMLZUUTUWKUWMUUMLZUWRUUTUVNUWKUWSTUWPUUOAWOSUUMUW
    MWPWQXFWRUWBUUMUVTWSSWTXAUUTUVNUWIUWPUVNUUMEUVPUWAIZBAKZCWGZEUAZFGZXGZU
    WHUVNUUMUXBVNZFGZUXEUXFAFBAUWAXGUXFABAUWACBXBZXCBAXDXEXHUVNUXBUVMLZUXGU
    XEIUVNUXIUXBUVMWHZUVNUXACUVMUVNUWTUVPUVMLZBAUVNUWKQUWOUWAUVMLUWTUXKTUVN
    AUVMUUOUWQWMUUOXIUWAUVMUVPWSXJWTXAUVNUXBUCLUXIUXJWDBAUWACUVMXKUXCUVMLUX
    CUVMWHUXIUXJEUXBUCUXCUXBUVMXLUXCUXBUVMXMUXCEVPXNVSSVTEUXBXOSXPUXEUVTUXD
    IEUXBKDWGZVNUWHEUXBUXDDUXCFYGXCUXLUWEDAUWAECBUXDUWBUXHUXCUWAFUKXQXRXSXT
    SUUMUWEAFYGYAYBUUTUVNUVDUWGTZUWPUVPUVPFGZMGZNOZUWCBUVPKZDWGZUVPPOZTUXMC
    AUVMUVPAIZUXPUVDUXSUWGUXTUXOUVCIUXPUVDWDUVPAMFYCUVPAUXOUVCNYDYEUXRUWEIU
    XTUXSUWGWDUXTUXQUWDDUWCBUVPAYHYIUXRUWEUVPAPYDYFYJUXPUXRBUVPUWBYKZYLZUVP
    PBUVPUWBDUYAUYAYMZYNUXPUVPYOVDLZUVPUYBUYAYSZUYBUVPPOUXPUXOJLUVPUXOPOUYD
    UXNYPUVPUXOYQUXOUVPYRYTUYAUVPUUIUYEBUVPUWBUYAUWAFYGUYCUUAUVPUYAUUBUIUVP
    UYBUYAUUCUUDUUEUUFSUWFUWGQUVFUVEUVCUWEAUUGUVSSUUJUUHWAUUKUUL $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( ` ( R1 `` A ) ` for ` A ` a strongly inaccessible cardinal is a
       Tarski class.  (Contributed by Mario Carneiro, 8-Jun-2013.) $)
    inatsk $p |- ( A e. Inacc -> ( R1 ` A ) e. Tarski ) $=
    ( vx.wal vy.tru wcel cr1 cfv wss wa wral wbr wo wi con0 wceq syl sylbid
    wb imp csdm cvv cina cv cpw ctsk cwina inawina wrex ciun winaon winalim
    cen wlim r1lim eleq2d eliun bitrdi csuc onelon sylan r1pw limsuc r1ord2
    syl2anc sseld rexlimdva cuni elssuni r1tr2 sstrdi jccil ralrimiva r1suc
    crnk rankr1ai biimtrrdi fvex elsuc sylib orcomd cdom wn ad2antlr ssdomg
    elpwi mpsyl ccf rankcf fveq2 c0 wne elina simp2bi sylan9eqr mtbii inar1
    breq2d sdomentr expcom adantr mtod adantlr bren2 sylanbrc ex cdm r1elwf
    cima r1fnon fndmi eleqtrrdi rankr1ag biimprd orim12d mpd eltsk2g ax-mp
    ) AUADZBUBZUCZAEFZGZXSXTDZHZBXTIZXRXTUKJZXRXTDZKZBXTUCZIZXTUDDZXQYCBXTX
    QYFHYBYAXQYFYBXQAUEDZYFYBLAUFZYKYFXRCUBZEFZDZCAUGZYBYKYFXRCAYNUHZDYPYKX
    TYQXRYKAMDZAULZXTYQNAUIZAUJZCAMUMVCUNCXRAYNUOUPYKYOYBCAYKYMADZHZYOXSYMU
    QZEFZDZYBUUCYMMDZYOUUFQYKYRUUBUUGYTAYMURUSXRYMUTOUUCUUEXTXSYKUUBUUEXTGZ
    YKUUBUUDADZUUHYKYSUUBUUIQUUAAYMVAOYKYRUUIUUHLYTUUDAVBOPRVDPVEPORYBXSXTV
    FXTXSXTVGAVHVIVJVKXQYGBYHXQXRYHDZHZXRVMFZANZUULADZKYGUUKUUNUUMUUKUULAUQ
    ZDZUUNUUMKXQUUJUUPXQUUJXRUUOEFZDZUUPXQYRUURUUJQXQYKYRYLYTOZYRUUQYHXRAVL
    UNOZXRUUOVNVORUULAXRVMVPVQVRVSUUKUUMYEUUNYFUUKUUMYEUUKUUMHZXRXTVTJZXRXT
    SJZWAZYEXTTDZUVAXRXTGZUVBAEVPZUUJUVFXQUUMXRXTWDWBXRXTTWCWEXQUUMUVDUUJXQ
    UUMHZUVCXRASJZUVHXRUULWFFZSJUVIXRWGUVHUVJAXRSUUMXQUVJAWFFZAUULAWFWHXQAW
    IWJUVKANXSASJBAIBAWKWLWMWPWNXQUVCUVILZUUMXQXTAUKJZUVLAWOUVCUVMUVIXRXTAW
    QWROWSWTXAXRXTXBXCXDUUKYFUUNUUKXREMXGVFDZAEXEZDZYFUUNQXQUUJUVNXQUUJUURU
    VNUUTXRUUOXFVORXQUVPUUJXQAMUVOUUSMEXHXIXJWSXRAXKVCXLXMXNVKUVEYJYDYIHQUV
    GBXTTXOXPXC $.
  $}

  ${
    $( The set of hereditarily finite sets is a Tarski class.  (The
       Tarski-Grothendieck Axiom is not needed for this theorem.)
       (Contributed by Mario Carneiro, 28-May-2013.)  Restate using the
       defined ` HF ` symbol.  (Revised by Eric Schmidt, 24-Sep-2026.) $)
    hftsk $p |- HF e. Tarski $=
    ( chf com cr1 cfv ctsk dfhf2 cina wcel omina inatsk ax-mp eqeltri ) ABC
    DZEFBGHMEHIBJKL $.
  $}

  ${
    $d A x $.  $d T x $.  $d T y $.  $d x y $.
    $( A Tarski class contains all ordinals smaller than it.  (Contributed
       by Mario Carneiro, 8-Jun-2013.) $)
    tskord $p |- ( ( T e. Tarski /\ A e. On /\ A ~< T ) -> A e. T ) $=
    ( vx.wal vy.tru con0 wcel csdm cv wa wi wceq breq1 anbi2d eleq1 imbi12d
    wbr wral wss syld imp ctsk simplrl cdom onelss ssdomg adantlr domsdomtr
    simplrr syl2anc pm2.27 ralimdva dfss3 tskssel biimtrrid com23 adantl ex
    3exp tfis3 3impib 3com12 ) AEFZBUAFZABGPZABFZVBVCVDVEVCCHZBGPZIZVFBFZJV
    CDHZBGPZIZVJBFZJZVCVDIZVEJCADVFVJKZVHVLVIVMVPVGVKVCVFVJBGLMVFVJBNOVFAKZ
    VHVOVIVEVQVGVDVCVFABGLMVFABNOVFEFZVHVNDVFQZVIVRVHVSVIJVRVHIZVSVMDVFQZVI
    VTVNVMDVFVTVJVFFZIZVCVKVNVMJVRVCVGWBUBWCVJVFUCPZVGVKVRWBWDVHVRWBWDVRWBV
    JVFRWDVFVJUDVJVFEUESTUFVRVCVGWBUHVJVFBUGUIVLVMUJUIUKVHWAVIJZVRVCVGWEVCW
    AVGVIWAVFBRZVCVGVIJDVFBULVCWFVGVIVFBUMURUNUOTUPSUQUOUSUTVA $.
  $}

  ${
    $d T w $.  $d T x $.  $d T y $.  $d T z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( An even more direct relationship than ~ r1tskina to get an
       inaccessible cardinal out of a Tarski class: the size of any
       nonempty Tarski class is an inaccessible cardinal.  (Contributed by
       Mario Carneiro, 9-Jun-2013.) $)
    tskcard $p |- ( ( T e. Tarski /\ T =/= (/) ) -> ( card ` T ) e. Inacc ) $=
    ( vx.wal vz vy.tru ctsk wcel c0 wa ccrd cfv ccf wceq csdm wbr cmap cdom
    cv wss adantr syl2anc vw wne cpw wral cina cardeq0 necon3bid biimpar wn
    cale con0 crab cint char cmpt eqid pwcfsdom com vpwex canth2 cen cardon
    co simpl oneli adantl cardsdomelir tskord syl3anc tskpwss syldan ssdomg
    sylc cardidg ensymd domentr sdomdomtr sylancr ralrimiva wrex inawinalem
    tskpw winainflem mp3an2 sylan2 cardidm cardaleph sylancl fveq2d oveq12d
    wi ax-mp breq12d mpbiri w3a simp1 simp3 wf fvex elmap fssxp sylbi ssrdv
    cxp ex cfle sstr mpan tskxpss 3exp com23 mpd sstr2 syl2im simp2 wfn cvv
    mpdi ffn fndmeng ensdomtr syl2an tskssel 3expia imp domnsym syl mt2d wo
    cfon onsseli mpbi ori elina syl3anbrc ) AEFZAGUBZHZAIJZGUBZYSKJZYSLZBQZ
    UCZYSMNZBYSUDZYSUEFYPYTYQYPYSGAGAEUFUGUHZYRUUAYSFZUIUUBYRUUHYSYSUUAOVCZ
    MNZYRUUJYSUUCUJJRBUKULUMZUJJZUULUULKJZOVCZMNUUKCUACUUMCQUAQJUNJUOZUUOUP
    UQYRYSUULUUIUUNMYRURYSRZYSIJYSLYSUULLYRYTUUFUUPUUGYPUUFYQYPUUEBYSYPUUCY
    SFZHZUUDUUDUCZMNUUSYSPNZUUEUUDBUSUTUURUUSAPNZAYSVANZUUTUURYPUUSARZUVAYP
    UUQVDZYPUUQUUCAFZUVCUURYPUUCUKFZUUCAMNZUVEUVDUUQUVFYPYSUUCAVBZVEVFUUQUV
    GYPUUCAVGVFUUCAVHVIZYPUVEUUDAFUVCUUCAWBUUDAVJVKVKUUSAEVLVMYPUVBUUQYPYSA
    AEVNVOZSUUSAYSVPTUUDUUSYSVQVRVSSZUUFYTUUCDQMNDYSVTBYSUDZUUPYSUKFZUUFUVL
    WKUVHBYSDWAWLYTUVMUVLUUPUVHBYSDWCWDWETAWFBYSWGWHZYRYSUULUUAUUMOUVNYRYSU
    ULKUVNWIWJWMWNYPUUHUUJUIZWKYQYPUUHUVOYPUUHHZUUIYSPNZUVOUVPUUIAPNZUVBUVQ
    YPUUHUUIARZUVRUVPBUUIAYPUUHUUCUUIFZUVEYPUUHUVTWOZYPUUCARZUVGUVEYPUUHUVT
    WPZUWAUVTYPUWBYPUUHUVTWQZUWCUVTUUCUUAYSXDZRZYPUWEARZUWBUVTUUAYSUUCWRZUW
    FYSUUAUUCAIWSYSKWSZWTZUUAYSUUCXAXBYPYSARZUWGYPBYSAYPUUQUVEUVIXEXCYPUWKU
    UAARZUWGUUAYSRZUWKUWLYSXFZUUAYSAXGXHYPUWLUWKUWGYPUWLUWKUWGUUAYSAXIXJXKX
    RXLUUCUWEAXMXNVMUWAUVTUUHUVGUWDYPUUHUVTXOUVTUUCUUAVANUUAAMNUVGUUHUVTUUA
    UUCUVTUWHUUAUUCVANZUWJUWHUUCUUAXPUUAXQFUWOUUAYSUUCXSUWIUUAXQUUCXTWHXBVO
    UUAAVGUUCUUAAYAYBTUUCAYCVIYDXCYPUVSUVRUUIAEVLYEVKYPUVBUUHUVJSUUIAYSVPTU
    UIYSYFYGXESYHUUHUUBUWMUUHUUBYIUWNUUAYSYSYJUVHYKYLYMYGUVKBYSYNYO $.
  $}

  ${
    $d A x $.
    $( There is a direct relationship between transitive Tarski classes and
       inaccessible cardinals: the stages of the cumulative hierarchy of
       sets that are Tarski classes are exactly the stages at the strongly
       inaccessible cardinals.  (Contributed by Mario Carneiro,
       8-Jun-2013.) $)
    r1tskina $p |- ( A e. On -> ( ( R1 ` A ) e. Tarski <-> ( A = (/) \/ A e.
  Inacc ) ) ) $=
    ( vx.wal con0 wcel cr1 cfv ctsk c0 wceq cina wo wne ccrd cen wbr simplr
    wa wn syl2anc csdm df-ne simpll crnk csuc cima cuni sseli rankr1c mpbii
    onwf eqid syl simpld r1fnon fndmi eleq2i rankonid bitr3i fveq2 neleqtrd
    cdm sylbi adantl wss onssr1 sylbir tsken sylan2 ord mt3d carden2b simpl
    cv wral adantr sselda tsksdom ensymd sdomentr ralrimiva iscard sylanbrc
    eqtr3d on0eln0 biimpar r1sdom syldan eqbrtrrid fvex 0sdom sylib adantlr
    r10 tskcard eqeltrrd ex biimtrrid orrd eqtrdi 0tsk eqeltrdi inatsk jaoi
    impbid1 ) ACDZAEFZGDZAHIZAJDZKZXEXGXJXEXGQZXHXIXHRAHLZXKXIAHUAXKXLXIXKX
    LQZXFMFZAJXMAMFZXNAXMAXFNOZXOXNIXMXGXEXPXEXGXLPZXEXGXLUBXGXEQZXPAXFDZXE
    XSRXGXEAUCFZEFZXFAXEAYADRZAXTUDEFDZXEAECUEUFZDZYBYCQZCYDAUJUGYEXTXTIYFX
    TUKAXTUHUIULUMXEXTAIZYAXFIXEAEVAZDZYGYHCACEUNUOUPZAUQURXTAEUSVBUTVCXRXP
    XSXEXGAXFVDZXPXSKXEYIYKYJAVEVFZAXFVGVHVIVJZSAXFVKULXKXOAIZXLXKXEBVMZATO
    ZBAVNYNXEXGVLXKYPBAXKYOADZQZYOXFTOZXFANOZYPYRXGYOXFDYSXEXGYQPZXKAXFYOXE
    YKXGYLVOVPYOXFVQSYRXGXEYTUUAXEXGYQUBXRAXFYMVRSYOXFAVSSVTBAWAWBVOWCXMXGX
    FHLZXNJDXQXEXLUUBXGXEXLQZHXFTOUUBUUCHHEFZXFTWMXEXLHADZUUDXFTOXEUUEXLAWD
    WEAHWFWGWHXFAEWIWJWKWLXFWNSWOWPWQWRWPXHXGXIXHXFHGXHXFUUDHAHEUSWMWSWTXAA
    XBXCXD $.
  $}

  ${
    $d A f $.  $d A x $.  $d A y $.  $d A z $.  $d T f $.  $d T x $.
    $d T y $.  $d T z $.  $d f x $.  $d f y $.  $d f z $.  $d x y $.
    $d x z $.  $d y z $.
    $( The union of an element of a transitive Tarski class is in the set.
       (Contributed by Mario Carneiro, 22-Jun-2013.) $)
    tskuni $p |- ( ( T e. Tarski /\ Tr T /\ A e. T ) -> U. A e. T ) $=
    ( cbvex4vw.vf vz vx.wal vy.tru wcel cen wbr cv wa wceq wrex csdm adantr
    syl2anc cdom syl wss wi ctsk wtr w3a cuni wn ccrd cfv wf1o wex cima cab
    wne ccf tsksdom cardidg ensymd sdomentr cmpt crn eqid rnmpt con0 cardon
    cdm wfo sdomdom ondomen sylancr adantl imaex fnmpti dffn4 mpbi fodomnum
    wfn mpisyl eqbrtrrid domsdomtr sylancom adantll mpdan cina ne0i tskcard
    vex sylan2 cpw wral elina simp2bi breqtrrd 3adant2 wlim inawina winalim
    cwina 3syl eqeq1 rexbidv elab imassrn f1ofo sseqtrid ad2antlr wf1 f1of1
    c0 forn elssuni f1imaen syl2an simpl1 trss imp 3adant1 adantlr ensdomtr
    sselda sseq1 breq1 anbi12d biimprcd rexlimdva biimtrid ralrimiv cfslb2n
    fvex mpd ciun dfiun2 ralrimivw iunss sylibr wf foelrn 3ad2ant2 3ad2ant1
    fof ex expcom eluni2 nfv nfiu1 nfel2 ssiun2 fnfvima syl3anc sseldd 3exp
    simp3 rexlimd eleq1a syl6 rexlimdv sylsyld ssrdv eqssd eqtr3id necon3ai
    pm2.01da nexdv entr bren sylib mtod wo uniss df-tr biimpi sylan9ss syld
    ffn tsken 3impb ord ) BUAGZBUBZABGZUCZAUDZBHIZUEUVTBGZUVSUWAUVTBUFUGZCJ
    ZUHZCUIZUVSUWECUVSUWEUVSUWEKZDJZUWDEJZUJZLZEAMZDUKZUDZUWCULZUWEUEUWGUWM
    UWCUMUGZNIZUWOUVSUWQUWEUVPUVRUWQUVQUVPUVRKZUWMUWCUWPNUWRAUWCNIZUWMUWCNI
    ZUWRABNIBUWCHIZUWSABUNUVPUXAUVRUVPUWCBBUAUOUPZOABUWCUQPUVRUWSUWTUVPUVRU
    WSUWMAQIUWTUVRUWSKZUWMEAUWJURZUSZAQEAUWJDUXDUXDUTZVAUXCAUFVDGZAUXEUXDVE
    ZUXEAQIUWSUXGUVRUWSUWCVBGAUWCQIUXGBVCAUWCVFUWCAVGVHVIUXDAVOUXHEAUWJUXDU
    WDUWICWEVJZUXFVKAUXDVLVMAUXEUXDVNVPVQUWMAUWCVRVSVTWAUWRUWCWBGZUWPUWCLZU
    VRUVPBXGULUXJBAWCBWDWFZUXJUWCXGULUXKUWIWGUWCNIEUWCWHEUWCWIWJZRWKWLOUWGU
    WCWMZFJZUWCSZUXOUWPNIZKZFUWMWHUWQUWOTUWGUXJUWCWPGUXNUVSUXJUWEUVPUVRUXJU
    VQUXLWLOZUWCWNUWCWOWQUWGUXRFUWMUXOUWMGUXOUWJLZEAMZUWGUXRUWLUYADUXOFWEUW
    HUXOLUWKUXTEAUWHUXOUWJWRWSWTUWGUXTUXREAUWGUWIAGZKZUWJUWCSZUWJUWPNIZUXTU
    XRTUWEUYDUVSUYBUWEUWDUSZUWJUWCUWDUWIXAUWEUVTUWCUWDVEZUYFUWCLUVTUWCUWDXB
    ZUVTUWCUWDXHRXCZXDUYCUWJUWCUWPNUYCUWJUWIHIZUWIUWCNIZUWJUWCNIUWEUYBUYJUV
    SUWEUVTUWCUWDXEUWIUVTSZUYJUYBUVTUWCUWDXFUWIAXIZUVTUWCUWIUWDEWEXJXKVTUVS
    UYBUYKUWEUVSUYBKZUWIBNIZUXAUYKUYNUVPUWIBGUYOUVPUVQUVRUYBXLZUVSABUWIUVQU
    VRABSZUVPUVQUVRUYQBAXMZXNXOXRUWIBUNPUYNUVPUXAUYPUXBRUWIBUWCUQPXPUWJUWIU
    WCXQPUWGUXKUYBUWGUXJUXKUXSUXMROWKUXTUXRUYDUYEKUXTUXPUYDUXQUYEUXOUWJUWCX
    SUXOUWJUWPNXTYAYBPYCYDYEFUWCUWMBUFYGYFPYHUWEUWNUWCUWEUWNEAUWJYIZUWCEAUW
    JDUXIYJUWEUYSUWCUWEUYDEAWHUYSUWCSUWEUYDEAUYIYKEAUWJUWCYLYMUWEFUWCUYSUWE
    UYGUXOUWCGZUXOUYSGZTUYHUYGUVTUWCUWDYNZUYTUXOUWHUWDUGZLZDUVTMZVUAUVTUWCU
    WDYRUYGUYTVUEDUVTUWCUXOUWDYOYSVUBVUDVUADUVTVUBUWHUVTGZVUCUYSGZVUDVUATVU
    FUWHUWIGZEAMVUBVUGEUWHAUUAVUBVUHVUGEAVUBEUUBEVUCUYSEAUWJUUCUUDVUBUYBVUH
    VUGVUBUYBVUHUCZUWJUYSVUCUYBVUBUWJUYSSVUHEAUWJUUEYPVUIUWDUVTVOZUYLVUHVUC
    UWJGVUBUYBVUJVUHUVTUWCUWDUVLYQUYBVUBUYLVUHUYMYPVUBUYBVUHUUJUVTUWIUWDUWH
    UUFUUGUUHUUIUUKYDVUCUYSUXOUULUUMUUNUUORUUPUUQUURUUSRUUTUVAUVPUVQUWAUWFT
    UVRUWAUVPUWFUWAUVPKUVTUWCHIZUWFUVPUWAUXAVUKUXBUVTBUWCUVBWFUVTUWCCUVCUVD
    YTYQUVEUVSUWAUWBUVPUVQUVRUWAUWBUVFZUVQUVRKUVPUVTBSZVULUVQUVRVUMUVQUVRUY
    QVUMUYRUYQUVQVUMUYQUVQUVTBUDZBABUVGUVQVUNBSBUVHUVIUVJYTUVKXNUVTBUVMWFUV
    NUVOYH $.
  $}

  ${
    $d T x $.  $d T y $.  $d x y $.
    $( A nonempty transitive Tarski class is a weak universe.  (Contributed
       by Mario Carneiro, 2-Jan-2017.) $)
    tskwun $p |- ( ( T e. Tarski /\ Tr T /\ T =/= (/) ) -> T e. WUni ) $=
    ( vx.wal vy.tru ctsk wcel wtr c0 wne w3a cwun cuni cpw wral simp2 simp3
    cv cpr wi 3ad2ant1 ralrimiva tskuni 3expa 3adantl3 tskpw 3ad2antl1 3exp
    wa tskpr imp31 3jca wb iswun mpbir3and ) ADEZAFZAGHZIZAJEZUOUPBPZKAEZUS
    LAEZUSCPZQAEZCAMZIZBAMZUNUOUPNUNUOUPOUQVEBAUQUSAEZUGZUTVAVDUNUOVGUTUPUN
    UOVGUTUSAUAUBUCUNUOVGVAUPUSAUDUEVHVCCAUQVGVBAEZVCUNUOVGVIVCRRUPUNVGVIVC
    USVBAUHUFSUITUJTUNUOURUOUPVFIUKUPBCADULSUM $.
  $}

  ${
    $( The intersection of an element of a transitive Tarski class is an
       element of the class.  (Contributed by FL, 17-Apr-2011.)  (Revised
       by Mario Carneiro, 20-Sep-2014.) $)
    tskint $p |- ( ( ( T e. Tarski /\ Tr T ) /\ A e. T /\ A =/= (/) ) -> |^| A
      e.
  T ) $=
    ( ctsk wcel wtr wa c0 wne w3a cuni cint wss simp1l tskuni 3expa 3adant3
    intssuni 3ad2ant3 tskss syl3anc ) BCDZBEZFZABDZAGHZIUAAJZBDZAKZUFLZUHBD
    UAUBUDUEMUCUDUGUEUAUBUDUGABNOPUEUCUIUDAQRUFUHBST $.
  $}

  ${
    $( The union of two elements of a transitive Tarski class is in the
       set.  (Contributed by Mario Carneiro, 20-Sep-2014.) $)
    tskun $p |- ( ( ( T e. Tarski /\ Tr T ) /\ A e. T /\ B e. T ) -> ( A u. B )
  e. T ) $=
    ( ctsk wcel wtr wa w3a cpr cuni wceq uniprg 3adant1 simp1l simp1r tskpr
    cun 3adant1r tskuni syl3anc eqeltrrd ) CDEZCFZGZACEZBCEZHZABIZJZABQZCUE
    UFUIUJKUDABCCLMUGUBUCUHCEZUICEUBUCUEUFNUBUCUEUFOUBUEUFUKUCABCPRUHCSTUA
    $.
  $}

  ${
    $( The Cartesian product of two elements of a transitive Tarski class
       is an element of the class.  JFM CLASSES2 th. 67 (partly).
       (Contributed by FL, 15-Apr-2011.)  (Proof shortened by Mario
       Carneiro, 20-Sep-2014.) $)
    tskxp $p |- ( ( ( T e. Tarski /\ Tr T ) /\ A e. T /\ B e. T ) -> ( A X. B )
  e. T ) $=
    ( ctsk wcel wtr wa w3a cwun c0 wne ne0i tskwun 3expa sylan2 simp2 simp3
    3adant3 wunxp ) CDEZCFZGZACEZBCEZHABCUBUCCIEZUDUCUBCJKZUECALTUAUFUECMNO
    RUBUCUDPUBUCUDQS $.
  $}

  ${
    $( Set exponentiation is an element of a transitive Tarski class.  JFM
       CLASSES2 th. 67 (partly).  (Contributed by FL, 15-Apr-2011.)  (Proof
       shortened by Mario Carneiro, 20-Sep-2014.) $)
    tskmap $p |- ( ( ( T e. Tarski /\ Tr T ) /\ A e. T /\ B e. T ) -> ( A ^m B
      )
  e. T ) $=
    ( ctsk wcel wtr wa w3a cwun c0 wne ne0i tskwun 3expa sylan2 simp2 simp3
    3adant3 wunmap ) CDEZCFZGZACEZBCEZHABCUBUCCIEZUDUCUBCJKZUECALTUAUFUECMN
    ORUBUCUDPUBUCUDQS $.
  $}

  ${
    $( A transitive Tarski class is closed under small unions.
       (Contributed by Mario Carneiro, 22-Jun-2013.) $)
    tskurn $p |- ( ( ( T e. Tarski /\ Tr T ) /\ A e. T /\ F : A --> T ) -> U.
      ran
  F e. T ) $=
    ( ctsk wcel wtr wa wf w3a crn cuni simp1l simp1r wss csdm 3ad2ant3 sylc
    wbr syl2anc syl3anc frn cdom ccrd cdm wfo tskwe2 syl simp2 trss wfn ffn
    ssnum dffn4 sylib fodomnum tsksdom domsdomtr tskssel tskuni ) BDEZBFZGZ
    ABEZABCHZIZUTVACJZBEZVFKBEUTVAVCVDLZUTVAVCVDMZVEUTVFBNZVFBORZVGVHVDVBVJ
    VCABCUAPVEVFAUBRZABORZVKVEAUCUDZEZAVFCUEZVLVEBVNEZABNZVOVEUTVQVHBUFUGVE
    VAVCVRVIVBVCVDUHZBAUIQBAULSVDVBVPVCVDCAUJVPABCUKACUMUNPAVFCUOQVEUTVCVMV
    HVSABUPSVFABUQSVFBURTVFBUST $.
  $}

  ${
    $d A x $.  $d T x $.
    $( The powerclass of an infinite set is an infinite set, and
       vice-versa.  Here ` T ` is a transitive Tarski universe.
       (Contributed by RP, 21-Mar-2020.) $)
    pwinfi3 $p |- ( ( T e. Tarski /\ Tr T ) -> ( A e. ( T \ Fin ) <-> ~P A e. (
      T
  \ Fin ) ) ) $=
    ( vx.wal ctsk wcel wtr wa cv cuni cpw wral cfn cdif wb tskuni 3expia wi
    tskpw ex adantr jcad ralrimiv pwinfig syl ) BDEZBFZGZCHZIBEZUHJBEZGZCBK
    ABLMZEAJULENUGUKCBUGUHBEZUIUJUEUFUMUIUHBOPUEUMUJQUFUEUMUJUHBRSTUAUBCABU
    CUD $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Grothendieck universes
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
$( The class of all Grothendieck universes. $)
    $( Extend class notation to include the class of all Grothendieck
       universes. $)
    cgru $a class Univ $.
  $}

  ${
    $d u x $.  $d u y $.  $d x y $.
    $( A Grothendieck universe is a set that is closed with respect to all
       the operations that are common in set theory: pairs, powersets,
       unions, intersections, Cartesian products etc.  Grothendieck and
       alii, S&eacute;minaire de G&eacute;om&eacute;trie Alg&eacute;brique
       4, Expos&eacute; I, p. 185.  It was designed to give a precise
       meaning to the concepts of categories of sets, groups...
       (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    df-gru $a |- Univ = { u | ( Tr u /\ A. x e. u ( ~P x e. u /\ A. y e. u { x
      ,
  y } e. u /\ A. y e. ( u ^m x ) U. ran y e. u ) ) } $.
  $}

  ${
    $d U u $.  $d U x $.  $d U y $.  $d u x $.  $d u y $.  $d x y $.
    $( Properties of a Grothendieck universe.  (Contributed by Mario
       Carneiro, 9-Jun-2013.) $)
    elgrug $p |- ( U e. V -> ( U e. Univ <-> ( Tr U /\ A. x e. U ( ~P x e. U /\
  A. y e. U { x , y } e. U /\ A. y e. ( U ^m x ) U. ran y e. U ) ) ) ) $=
    ( vu cv wtr cpw wcel cpr wral crn cuni cmap co wa cgru eleq2 raleqbi1dv
    w3a wceq treq oveq1 raleqbidv 3anbi123d anbi12d df-gru elab2g ) EFZGZAF
    ZHZUIIZUKBFZJZUIIZBUIKZUNLMZUIIZBUIUKNOZKZTZAUIKZPCGZULCIZUOCIZBCKZURCI
    ZBCUKNOZKZTZACKZPECQDUICUAZUJVDVCVLUICUBVBVKAUICVMUMVEUQVGVAVJUICULRUPV
    FBUICUICUORSVMUSVHBUTVIUICUKNUCUICURRUDUESUFABEUGUH $.
  $}

  ${
    $d U x $.  $d U y $.  $d x y $.
    $( A Grothendieck universe is transitive.  (Contributed by Mario
       Carneiro, 2-Jan-2017.) $)
    grutr $p |- ( U e. Univ -> Tr U ) $=
    ( vx.wal vy.tru cgru wcel wtr cv cpw cpr wral crn cuni co w3a wa elgrug
    cmap ibi simpld ) ADEZAFZBGZHAEUBCGZIAECAJUCKLAECAUBQMJNBAJZTUAUDOBCADP
    RS $.
  $}

  ${
    $( A Grothendieck universe is transitive, so each element is a subset
       of the universe.  (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    gruelss $p |- ( ( U e. Univ /\ A e. U ) -> A C_ U ) $=
    ( cgru wcel wtr wss grutr trss imp sylan ) BCDBEZABDZABFZBGKLMBAHIJ $.
  $}

  ${
    $d A x $.  $d A y $.  $d U x $.  $d U y $.  $d x y $.
    $( A Grothendieck universe contains the powerset of each of its
       members.  (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    grupw $p |- ( ( U e. Univ /\ A e. U ) -> ~P A e. U ) $=
    ( vy.tru vx.wal cgru wcel cpw cv cpr wral crn cuni co w3a wi wtr elgrug
    cmap wa ibi simprd simp1 ralimi wceq pweq eleq1d rspccv 3syl imp ) BEFZ
    ABFZAGZBFZUJCHZGZBFZUNDHZIBFDBJZUQKLBFDBUNRMJZNZCBJZUPCBJUKUMOUJBPZVAUJ
    VBVASCDBEQTUAUTUPCBUPURUSUBUCUPUMCABUNAUDUOULBUNAUEUFUGUHUI $.
  $}

  ${
    $( Any subset of an element of a Grothendieck universe is also an
       element.  (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    gruss $p |- ( ( U e. Univ /\ A e. U /\ B C_ A ) -> B e. U ) $=
    ( cgru wcel wss wa cpw elpw2g adantl grupw gruelss syldan sseld sylbird
    wb 3impia ) CDEZACEZBAFZBCEZRSGZTBAHZEZUASUDTPRBACIJUBUCCBRSUCCEUCCFACK
    UCCLMNOQ $.
  $}

  ${
    $d A x $.  $d A y $.  $d B x $.  $d B y $.  $d U x $.  $d U y $.
    $d x y $.
    $( A Grothendieck universe contains pairs derived from its elements.
       (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    grupr $p |- ( ( U e. Univ /\ A e. U /\ B e. U ) -> { A , B } e. U ) $=
    ( vx.wal vy.tru cgru wcel cpr cv wral cpw crn cuni cmap w3a wceq eleq1d
    wi co rspccv wtr elgrug ibi simprd preq2 3ad2ant2 com12 ralimdv syl5com
    wa preq1 syl6 com23 3imp ) CFGZACGZBCGZABHZCGZUOUQUPUSUOUQDIZBHZCGZDCJZ
    UPUSRUOUTKCGZUTEIZHZCGZECJZVELMCGECUTNSJZOZDCJZUQVCUOCUAZVKUOVLVKUJDECF
    UBUCUDUQVJVBDCVJUQVBVHVDUQVBRVIVGVBEBCVEBPVFVACVEBUTUEQTUFUGUHUIVBUSDAC
    UTAPVAURCUTABUKQTULUMUN $.
  $}

  ${
    $d A x $.  $d A y $.  $d F x $.  $d F y $.  $d U x $.  $d U y $.
    $d x y $.
    $( A Grothendieck universe contains the range of any function which
       takes values in the universe (see ~ gruiun for a more intuitive
       version).  (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    gruurn $p |- ( ( U e. Univ /\ A e. U /\ F : A --> U ) -> U. ran F e. U ) $=
    ( vx.wal vy.tru cgru wcel wf crn cuni wa cmap co elmapg wi cv wral wceq
    cpw rspccv cpr w3a wtr elgrug simprd rneq unieqd eleq1d 3ad2ant3 ralimi
    ibi oveq2 eleq2d imbi1d 3syl imp sylbird 3impia ) BFGZABGZABCHZCIZJZBGZ
    USUTKVACBALMZGZVDBACFBNUSUTVFVDOZUSDPZSBGZVHEPZUABGEBQZVJIZJZBGZEBVHLMZ
    QZUBZDBQZCVOGZVDOZDBQUTVGOUSBUCZVRUSWAVRKDEBFUDUKUEVQVTDBVPVIVTVKVNVDEC
    VOVJCRZVMVCBWBVLVBVJCUFUGUHTUIUJVTVGDABVHARZVSVFVDWCVOVECVHABLULUMUNTUO
    UPUQUR $.
  $}

  ${
    $d A x $.  $d U x $.
    $( If ` B ( x ) ` is a family of elements of ` U ` and the index set
       ` A ` is an element of ` U ` , then the indexed union
       ` U_ x e. A B ` is also an element of ` U ` , where ` U ` is a
       Grothendieck universe.  (Contributed by Mario Carneiro,
       9-Jun-2013.) $)
    gruiun $p |- ( ( U e. Univ /\ A e. U /\ A. x e. A B e. U ) -> U_ x e. A B
      e.
  U ) $=
    ( cgru wcel wral ciun wa cmpt crn cuni wf wfn wss eqid rnmptss sylanbrc
    fnmpt df-f gruurn 3expia syl5com dfiun3g eleq1d sylibrd com12 3impia )
    DEFZBDFZCDFABGZABCHZDFZUKUIUJIZUMUKUNABCJZKZLZDFZUMUKBDUOMZUNURUKUOBNUP
    DOUSABCUODUOPZSABCDUOUTQBDUOTRUIUJUSURBDUOUAUBUCUKULUQDABCDUDUEUFUGUH
    $.
  $}

  ${
    $d A x $.  $d U x $.
    $( A Grothendieck universe contains unions of its elements.
       (Contributed by Mario Carneiro, 17-Jun-2013.) $)
    gruuni $p |- ( ( U e. Univ /\ A e. U ) -> U. A e. U ) $=
    ( vx.wal cgru wcel wa cuni cv ciun uniiun wral wss gruelss dfss3 gruiun
    sylib mpd3an3 eqeltrid ) BDEZABEZFZAGCACHZIZBCAJSTUBBECAKZUCBEUAABLUDAB
    MCABNPCAUBBOQR $.
  $}

  ${
    $( A Grothendieck universe contains the range of any function which
       takes values in the universe (see ~ gruiun for a more intuitive
       version).  (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    grurn $p |- ( ( U e. Univ /\ A e. U /\ F : A --> U ) -> ran F e. U ) $=
    ( cgru wcel w3a crn cuni cpw wss simp1 gruurn grupw syl2anc pwuni gruss
    wf a1i syl3anc ) BDEZABEZABCQZFZTCGZHZIZBEZUDUFJZUDBETUAUBKZUCTUEBEUGUI
    ABCLUEBMNUHUCUDORUFUDBPS $.
  $}

  ${
    $( A Grothendieck universe contains image sets drawn from its members.
       (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    gruima $p |- ( ( U e. Univ /\ Fun F /\ ( F " A ) C_ U ) -> ( A e. U -> ( F
      "
  A ) e. U ) ) $=
    ( cgru wcel wfun cima wss w3a wa cdm cin cres crn wrel wceq simpl2 3syl
    wf syl3anc funrel df-ima resres resdm reseq1d eqtr3id rneqd simpr inss2
    eqtr4id simpl1 a1i gruss wfn wfo funforn fof sylbi inss1 fssres sylancl
    ffn simpl3 eqsstrrd df-f sylanbrc grurn eqeltrd ex ) BDEZCFZCAGZBHZIZAB
    EZVLBEVNVOJZVLCCKZALZMZNZBVPVKCOZVLVTPVJVKVMVOQZCUAWAVLCAMZNVTCAUBWAVSW
    CWAVSCVQMZAMWCCVQAUCWAWDCACUDUEUFUGUJRZVPVJVRBEZVRBVSSZVTBEVJVKVMVOUKZV
    PVJVOVRAHZWFWHVNVOUHWIVPVQAUIULAVRBUMTVPVSVRUNZVTBHWGVPVKVRCNZVSSZWJWBV
    KVQWKCSZVRVQHWLVKVQWKCUOWMCUPVQWKCUQURVQAUSVQWKVRCUTVAVRWKVSVBRVPVTVLBW
    EVJVKVMVOVCVDVRBVSVEVFVRBVSVGTVHVI $.
  $}

  ${
    $( Any element of an element of a Grothendieck universe is also an
       element of the universe.  (Contributed by Mario Carneiro,
       9-Jun-2013.) $)
    gruel $p |- ( ( U e. Univ /\ A e. U /\ B e. A ) -> B e. U ) $=
    ( cgru wcel wa gruelss sseld 3impia ) CDEZACEZBAEBCEJKFACBACGHI $.
  $}

  ${
    $( A Grothendieck universe contains the singletons of its elements.
       (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    grusn $p |- ( ( U e. Univ /\ A e. U ) -> { A } e. U ) $=
    ( cgru wcel wa csn cpr dfsn2 grupr 3anidm23 eqeltrid ) BCDZABDZEAFAAGZB
    AHLMNBDAABIJK $.
  $}

  ${
    $( A Grothendieck universe contains ordered pairs of its elements.
       (Contributed by Mario Carneiro, 10-Jun-2013.) $)
    gruop $p |- ( ( U e. Univ /\ A e. U /\ B e. U ) -> <. A , B >. e. U ) $=
    ( cgru wcel w3a cop csn dfopg 3adant1 simp1 grusn 3adant3 grupr syl3anc
    cpr wceq eqeltrd ) CDEZACEZBCEZFZABGZAHZABPZPZCTUAUCUFQSABCCIJUBSUDCEZU
    ECEUFCESTUAKSTUGUAACLMABCNUDUECNOR $.
  $}

  ${
    $d A x $.  $d B x $.  $d U x $.
    $( A Grothendieck universe contains binary unions of its elements.
       (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    gruun $p |- ( ( U e. Univ /\ A e. U /\ B e. U ) -> ( A u. B ) e. U ) $=
    ( vx.wal cgru wcel w3a cun cpr cv ciun cuni wceq uniprg 3adant1 eqtr3di
    uniiun wral simp1 eleq1a grupr wa wo elpr jaao biimtrid ralrimiv gruiun
    vex syl3anc eqeltrd ) CEFZACFZBCFZGZABHZDABIZDJZKZCUOUQLZUPUSUMUNUTUPMU
    LABCCNODUQQPUOULUQCFURCFZDUQRZUSCFULUMUNSABCUAUMUNVBULUMUNUBZVADUQURUQF
    URAMZURBMZUCVCVAURABDUIUDUMVDVAUNVEACURTBCURTUEUFUGODUQURCUHUJUK $.
  $}

  ${
    $( A Grothendieck universe contains binary cartesian products of its
       elements.  (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    gruxp $p |- ( ( U e. Univ /\ A e. U /\ B e. U ) -> ( A X. B ) e. U ) $=
    ( cgru w3a cun cxp gruun cpw grupw xpsspw gruss mp3an3 syldan 3ad2antl1
    wcel wss mpdan ) CDPZACPZBCPZEABFZCPZABGZCPZABCHSTUCUEUASUCUBIZCPZUEUBC
    JSUGUFIZCPZUEUFCJSUIUDUHQUEABKUHUDCLMNNOR $.
  $}

  ${
    $( A Grothendieck universe contains all powers of its elements.
       (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    grumap $p |- ( ( U e. Univ /\ A e. U /\ B e. U ) -> ( A ^m B ) e. U ) $=
    ( cgru wcel w3a cxp cpw co wss simp1 gruxp 3com23 grupw syl2anc mapsspw
    cmap a1i gruss syl3anc ) CDEZACEZBCEZFZUABAGZHZCEZABQIZUFJZUHCEUAUBUCKZ
    UDUAUECEZUGUJUAUCUBUKBACLMUECNOUIUDABPRUFUHCST $.
  $}

  ${
    $d A x $.  $d U x $.
    $( A Grothendieck universe contains indexed cartesian products of its
       elements.  (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    gruixp $p |- ( ( U e. Univ /\ A e. U /\ A. x e. A B e. U ) -> X_ x e. A B
      e.
  U ) $=
    ( cgru wcel wral w3a ciun cmap co wss simp1 gruiun simp2 grumap syl3anc
    cixp ixpssmapg 3ad2ant3 gruss ) DEFZBDFZCDFABGZHZUBABCIZBJKZDFZABCRZUGL
    ZUIDFUBUCUDMZUEUBUFDFUCUHUKABCDNUBUCUDOUFBDPQUDUBUJUCABCDSTUGUIDUAQ $.
  $}

  ${
    $d A x $.  $d U x $.
    $( A Grothendieck universe contains indexed intersections of its
       elements.  (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    gruiin $p |- ( ( U e. Univ /\ E. x e. A B e. U ) -> |^|_ x e. A B e. U ) $=
    ( cgru wcel wrex ciin nfv nfii1 nfel1 cv wss iinss2 gruss syl3an3 com23
    3exp rexlimd imp ) DEFZCDFZABGABCHZDFZUAUBUDABUAAIAUCDABCJKUAUBALBFZUDU
    AUBUEUDUEUAUBUCCMUDABCNCUCDOPRQST $.
  $}

  ${
    $d A x $.  $d F x $.  $d U x $.
    $( A Grothendieck universe contains all functions on its elements.
       (Contributed by Mario Carneiro, 10-Jun-2013.) $)
    gruf $p |- ( ( U e. Univ /\ A e. U /\ F : A --> U ) -> F e. U ) $=
    ( vx.wal cgru wcel wf w3a cv cfv cop cmpt crn simp3 feqmptd fvex fnasrn
    eqtrdi wa simpl1 gruel 3expa 3adantl3 ffvelcdm 3ad2antl3 syl3anc fmpttd
    gruop grurn syld3an3 eqeltrd ) BEFZABFZABCGZHZCDADIZUPCJZKZLZMZBUOCDAUQ
    LUTUODABCULUMUNNODAUQUPCPQRULUMUNABUSGUTBFUODAURBUOUPAFZSULUPBFZUQBFZUR
    BFULUMUNVATULUMVAVBUNULUMVAVBAUPBUAUBUCUNULVAVCUMABUPCUDUEUPUQBUHUFUGAB
    USUIUJUK $.
  $}

  ${
    $d A y $.  $d B y $.  $d U y $.
    $( A Grothendieck universe contains all subsets of itself that are
       equipotent to an element of the universe.  (Contributed by Mario
       Carneiro, 9-Jun-2013.) $)
    gruen $p |- ( ( U e. Univ /\ A C_ U /\ ( B e. U /\ B ~~ A ) ) -> A e. U )
      $=
    ( vy.tru cgru wcel wss cen wbr wa wi cv wf1o wex bren wfo f1ofo w3a crn
    wf wceq simp3l forn syl fof fss sylan syl3an3 eqeltrrd 3expia expd syl5
    grurn exlimdv com3r expdimp syl7bi impd ancoms 3impia ) CEFZACGZBCFZBAH
    IZJZACFZVBVAVEVFKVBVAJZVCVDVFVDBADLZMZDNZVGVCVFBADOVBVAVCVJVFKVAVCJZVJV
    BVFVKVIVBVFKZDVIBAVHPZVKVLBAVHQVKVMVBVFVAVCVMVBJZVFVAVCVNRZVHSZACVOVMVP
    AUAVAVCVMVBUBBAVHUCUDVNVAVCBCVHTZVPCFVMBAVHTVBVQBAVHUEBACVHUFUGBCVHUMUH
    UIUJUKULUNUOUPUQURUSUT $.
  $}

  ${
    $d U x $.  $d U y $.  $d x y $.
    $( A nonempty Grothendieck universe is a weak universe.  (Contributed
       by Mario Carneiro, 2-Jan-2017.) $)
    gruwun $p |- ( ( U e. Univ /\ U =/= (/) ) -> U e. WUni ) $=
    ( vx.wal vy.tru cgru wcel c0 wne wa cwun wtr cv cuni cpw cpr wral grutr
    w3a adantr adantlr ralrimiva simpr gruuni grupw grupr ad4ant134 3jca wb
    iswun mpbir3and ) ADEZAFGZHZAIEZAJZUKBKZLAEZUOMAEZUOCKZNAEZCAOZQZBAOZUJ
    UNUKAPRUJUKUAULVABAULUOAEZHZUPUQUTUJVCUPUKUOAUBSUJVCUQUKUOAUCSVDUSCAUJV
    CURAEUSUKUOURAUDUETUFTUJUMUNUKVBQUGUKBCADUHRUI $.
  $}

  ${
    $d A u $.  $d A x $.  $d A y $.  $d u x $.  $d u y $.  $d x y $.
    $( The intersection of a family of universes is a universe.
       (Contributed by Mario Carneiro, 9-Jun-2013.) $)
    intgru $p |- ( ( A C_ Univ /\ A =/= (/) ) -> |^| A e. Univ ) $=
    ( vx.wal vy.tru vu cgru wss wa cvv wcel wtr cv sylbi ral2imi vex elint2
    wral 3imtr4g adantlr wi 3expia c0 wne cint cpw cpr crn cuni cmap co w3a
    intex bilani dfss3 grutr ralimi trint syl adantr grupw vpwex imp r19.26
    ex grupr sylbir prex sylan2b ralrimiv wf wb elmapg elvd ad2antlr intss1
    sylan2 ralrimiva gruurn syl5 rnex uniex imbitrrdi sylbid sylanb biimpar
    fss 3jca elgrug syl12anc ) AEFZAUAUBZGAUCZHIZWKJZBKZUDZWKIZWNCKZUEZWKIZ
    CWKPZWQUFZUGZWKIZCWKWNUHUIZPZUJZBWKPZWKEIZWJWLWIAUKZULWIWMWJWIDKZJZDAPZ
    WMWIXJEIZDAPZXLDAEUMZXMXKDAXJUNUOLDAUPUQURWIXNWJXGXOXNWJGZXFBWKXPWNWKIZ
    GZWPWTXEXNXQWPWJXNXQWPXNWNXJIZDAPZWOXJIZDAPXQWPXMXSYADAXMXSYAWNXJUSVCMD
    WNABNOZDWOABUTOQVARXNXQWTWJXNXQGZWSCWKXQXNXTWQWKIZWSSYBXNXTGZWQXJIZDAPZ
    WRXJIZDAPZYDWSYEXMXSGZDAPZYGYISXMXSDAVBZYJYFYHDAXMXSYFYHWNWQXJVDTMVEDWQ
    ACNZODWRAWNWQVFOQVGVHRXRXCCXDXRWQXDIZWNWKWQVIZXCWJYNYOVJZXNXQWJWLYPXIWL
    YPBWKWNWQHHVKVLLVMXNXQYOXCSWJYCYOXBXJIZDAPZXCYOWNXJWQVIZDAPZYCYRYOYSDAX
    JAIYOWKXJFYSXJAVNWNWKXJWQWEVOVPXQXNXTYTYRSZYBYEYKUUAYLYJYSYQDAXMXSYSYQW
    NXJWQVQTMVEVGVRDXBAXAWQYMVSVTOWARWBVHWFVPWCWLXHWMXGGBCWKHWGWDWH $.
  $}

  ${
    $d A u $.  $d A x $.  $d A y $.  $d U u $.  $d u x $.  $d u y $.
    $d x y $.
    $( The intersection of a universe with a class that acts like a
       universe is another universe.  (Contributed by Mario Carneiro,
       10-Jun-2013.) $)
    ingru $p |- ( ( Tr A /\ A. x e. A ( ~P x e. A /\ A. y e. A { x , y } e. A
      /\
  A. y ( y : x --> A -> U. ran y e. A ) ) ) -> ( U e. Univ -> ( U i^i A ) e.
  Univ ) ) $=
    ( vu cgru wcel wtr cv wral wi w3a wa ssralv ax-mp elin simplbi2 ral2imi
    wss cvv cpw cpr wf crn cuni wal wceq ineq1 eleq1d imbi2d cmap co elgrug
    cin ibi trin ex inss1 inss2 syl2im im2anan9 vex mapss mp2an inex1 elmap
    fss mpan2 sylbi imim1i alimi ralrid 3impa df-3an 3imtr4g syl wb vtoclga
    imbitrrdi com12 ) DFGBHZAIZUAZBGZWBCIZUBZBGZCBJZWBBWEUCZWEUDUEZBGZKZCUF
    ZLZABJZMZDBUNZFGZWPEIZBUNZFGZKWPWRKEDFWSDUGZXAWRWPXBWTWQFWSDBUHUIUJWSFG
    ZWPWTHZWCWTGZWFWTGZCWTJZWJWTGZCWTWBUKULZJZLZAWTJZMZXAXCWSHZWCWSGZWFWSGZ
    CWSJZWJWSGZCWSWBUKULZJZLZAWSJZMZWPXMKXCYCACWSFUMUOXNWAXDYBWOXLXNWAXDWSB
    UPUQYBYAAWTJZWOWNAWTJZXLWTWSSZYBYDKWSBURZYAAWTWSNOWTBSZWOYEKWSBUSZWNAWT
    BNOYAWNXKAWTYAWDWHMZWMMZXEXGMZXJMZWNXKXOXQXTYKYMKXOXQMYJYLXTWMXJXOWDXEX
    QWHXGXEXOWDWCWSBPQXQXPCWTJZWHWGCWTJZXGYFXQYNKYGXPCWTWSNOYHWHYOKYIWGCWTB
    NOXPWGXFCWTXFXPWGWFWSBPQRUTVAXTXRCXIJZWMWKCXIJXJXIXSSZXTYPKWSTGYFYQEVBZ
    YGWTWSWBTVCVDXRCXIXSNOWMWKCXIWLWEXIGZWKKCYSWIWKYSWBWTWEUCZWIWTWBWEWSBYR
    VEZAVBVFYTYHWIYIWBWTBWEVGVHVIVJVKVLXRWKXHCXIXHXRWKWJWSBPQRUTVAVMWDWHWMV
    NXEXGXJVNVORUTVAVPWTTGXAXMVQUUAACWTTUMOVSVRVT $.
  $}

  ${
    $d x y $.
    $( The wellfounded part of a universe is another universe.
       (Contributed by Mario Carneiro, 17-Jun-2013.) $)
    wfgru $p |- ( U e. Univ -> ( U i^i U. ( R1 " On ) ) e. Univ ) $=
    ( vx.wal vy.tru cr1 con0 cima cuni wtr cv cpw wcel cpr wral crn wal w3a
    wf wi cgru wss cin dftr3 r1elssi mprgbir pwwf biimpi prwf ralrimiva frn
    vex rnex r1elss uniwf bitr3i sylib ax-gen a1i 3jca rgen ingru mp2an ) D
    EFGZHZBIZJVBKZVDCIZLVBKZCVBMZVDVBVFQZVFNZGVBKZRZCOZPZBVBMASKAVBUASKRVCV
    DVBTBVBBVBUBVDUCUDVNBVBVDVBKZVEVHVMVOVEVDUEUFVOVGCVBVDVFUGUHVMVOVLCVIVJ
    VBTZVKVDVBVFUIVPVJVBKVKVJVFCUJUKULVJUMUNUOUPUQURUSBVBCAUTVA $.
  $}

  ${
    $d A x $.  $d A y $.  $d B x $.  $d B y $.  $d U x $.  $d U y $.
    $d x y $.
    $( Each ordinal that is comparable with an element of the universe is
       in the universe.  (Contributed by Mario Carneiro, 10-Jun-2013.) $)
    grudomon $p |- ( ( U e. Univ /\ A e. On /\ ( B e. U /\ A ~<_ B ) ) -> A e.
      U
  ) $=
    ( vx.wal vy.tru wcel cdom wa con0 wi cv wceq breq1 eleq1 imbi12d imbi2d
    wbr wral cvv wss cgru r19.21v w3a simpl1 vex onelss ssdomg mpsyl simplr
    imp sylan domtr syl2anc pm2.27 syl ralimdva dfss3 cen wex domeng biimpa
    3ad2ant3 simpl2 gruss 3expia 3adant1 adantr ensym anim12d1 eximdv gruen
    wb ancomsd 3com23 3exp exlimdv sylsyld mpd biimtrrid syld ex 3expib a2d
    com23 biimtrid tfis3 com3l impr 3impia ) CUAFZBCFZABGQZHZAIFZACFZWJWMWN
    WOWJWKWLWNWOJWNWJWKHZWLWOWPDKZBGQZWQCFZJZJZWPEKZBGQZXBCFZJZJZWPWLWOJZJD
    AEWQXBLZWTXEWPXHWRXCWSXDWQXBBGMWQXBCNOPWQALZWTXGWPXIWRWLWSWOWQABGMWQACN
    OPXFEWQRWPXEEWQRZJWQIFZXAWPXEEWQUBXKWPXJWTXKWJWKXJWTJXKWJWKUCZWRXJWSXLW
    RXJWSJXLWRHZXJXDEWQRZWSXMXEXDEWQXMXBWQFZHZXCXEXDJXPXBWQGQZWRXCXMXKXOXQX
    KWJWKWRUDWQSFXKXOHXBWQTZXQDUEXKXOXRWQXBUFUJXBWQSUGUHUKXLWRXOUIXBWQBULUM
    XCXDUNUOUPXNWQCTZXMWSEWQCUQXMWQXBURQZXBBTZHZEUSZXSWSJZXLWRYCWKXKWRYCVLW
    JEWQBCUTVBVAXMWJYCXDXBWQURQZHZEUSYDXKWJWKWRVCXMYBYFEXMYAXTYFXMYAXDXTYEX
    LYAXDJZWRWJWKYGXKWJWKYAXDBXBCVDVEVFVGWQXBVHVIVMVJWJYFYDEWJYFXSWSWJXSYFW
    SWQXBCVKVNVOVPVQVRVSVTWAWDWBWCWEWFWGWHWIVN $.
  $}

  ${
    $d A x $.  $d A y $.  $d U x $.  $d U y $.  $d x y $.
    gruina.h1 $e |- A = ( U i^i On ) $.
    $( If a Grothendieck universe ` U ` is nonempty, then the height of the
       ordinals in ` U ` is a strongly inaccessible cardinal.  (Contributed
       by Mario Carneiro, 17-Jun-2013.) $)
    gruina $p |- ( ( U e. Univ /\ U =/= (/) ) -> A e. Inacc ) $=
    ( vx.wal vy.tru wcel c0 wne cfv wceq csdm wbr wral con0 wss adantr sylc
    wa cen sylancr cgru ccf cv cpw cina wex wi n0 cin 0ss gruss mp3an3 elin
    0elon sylanblrc eleqtrrdi ne0d expcom exlimiv sylbi impcom word cvv wtr
    wn cep wwe grutr tron trin sylancl inss2 epweon mp2 df-ord inex1g elon2
    wess sylanbrc eqeltrid eloni ordirr syl biimpri mtod ccrd cuni cab cint
    wlim com wrex inss1 eqsstri sseli cdom vpwex canth2 cardid ensymi grupw
    pwex syldan endom cardon grudomon mp3an2 mpanr2 onelss ssdomg sdomdomtr
    ax-mp endomtr sylan2 ralrimiva inawinalem winainflem syl3anc vex sdomtr
    iscard cardlim sseq2 limeq bibi12d mpbii mpbid cflm syl2anc eleq1 abssi
    wb mpbiri fvex eqeltrrdi intex sylibr onint eqeltrd eqeq1 anbi1d exbidv
    elab sylib simp2rr simp1l simp2rl sstrdi 3ad2ant3 simp2l eqbrtrdi gruen
    w3a syl112anc gruuni 3exp exlimdv mpd cfon cfle onsseleq mpan ord elina
    wo syl3anbrc ) BUAFZBGHZRZAGHZAUBIZAJZDUCZUDZAKLZDAMZAUEFUVHUVGUVJUVHUV
    MBFZDUFUVGUVJUGZDBUHUVQUVRDUVGUVQUVJUVGUVQRZAGUVSGBNUIZAUVSGBFZGNFGUVTF
    UVGUVQGUVMOUWAUVMUJUVMGBUKULUNGBNUMUOCUPUQURUSUTVAZUVIANFZUVKAFZVEUVLUV
    GUWCUVHUVGAUVTNCUVGUVTVBZUVTVCFUVTNFUVGUVTVDZUVTVFVGZUWEUVGBVDNVDUWFBVH
    VIBNVJVKUVTNONVFVGUWGBNVLVMUVTNVFVRVNUVTVOUOBNUAVPUVTVQVSVTZPZUVIUWDABF
    ZUVIUWCUWJVEUWIUWCUWJAAFZUWCAVBUWKVEAWAAWBWCUWJUWCUWKUWJUWCRZAUVTAAUVTF
    UWLABNUMWDCUPURWEWCUVIUVKEUCZWFIZJZUWMAOZAUWMWGZJZRZRZEUFZUWDUWJUGZUVIU
    VKUVMUWNJZUWSRZEUFZDWHZFUXAUVIUVKUXFWIZUXFUVIUWCAWJZUVKUXGJUWIUVIWKAOZU
    XHUVIUVJUWCUVMUWMKLEAWLDAMZUXIUWBUWIUVGUXJUVHUVGUWCUVPUXJUWHUVGUVODAUVM
    AFZUVGUVQUVOABUVMAUVTBCBNWMWNZWOUVSUVNUVNUDZKLUXMAWPLZUVOUVNDWQZWRUVSUX
    MUXMWFIZSLUXPAWPLZUXNUXPUXMUXMUVNUXOXBWSZWTUVSUWCUXPAOZUXQUVGUWCUVQUWHP
    UVGUVQUXMBFZUXSUVGUVQUVNBFUXTUVMBXAUVNBXAXCUVGUXTRZUWCUXPAFZUXSUVGUWCUX
    TUWHPUYAUXPBFZUXPNFZUYBUVGUXTUXPUXMWPLZUYCUXPUXMSLUYEUXRUXPUXMXDXLUVGUY
    DUXTUYERUYCUXMXEZUXPUXMBXFXGXHUYFUYCUYDRZUXPUVTAUXPUVTFUYGUXPBNUMWDCUPV
    KAUXPXIQXCUXPANXJQUXMUXPAXMTUVNUXMAXKTXNZXOZDAEXPQPDAEXQXRUVGUXIUXHYLZU
    VHUVGAWFIZAJZUYJUVGUWCUVMAKLZDAMUYLUWHUVGUYMDAUVGUXKRUVMUVNKLUVOUYMUVMD
    XSWRUYHUVMUVNAXTTXODAYAVSUYLWKUYKOZUYKWJZYLUYJAYBUYLUYNUXIUYOUXHUYKAWKY
    CUYKAYDYEYFWCPYGDANEYHYIZUVIUXFNOUXFGHZUXGUXFFUXEDNUXDUVMNFZEUXCUYRUWSU
    XCUYRUWNNFUWMXEUVMUWNNYJYMPUSYKUVIUXGVCFUYQUVIUXGUVKVCUYPAUBYNZYOUXFYPY
    QUXFYRTYSUXEUXADUVKUYSUVMUVKJZUXDUWTEUYTUXCUWOUWSUVMUVKUWNYTUUAUUBUUCUU
    DUVIUWTUXBEUVIUWTUWDUWJUVIUWTUWDUUMZAUWQBUWPUWRUWOUVIUWDUUEVUAUVGUWMBFZ
    UWQBFUVGUVHUWTUWDUUFZVUAUVGUWMBOUVKBFZUVKUWMSLVUBVUCVUAUWMABUWPUWRUWOUV
    IUWDUUGUXLUUHUWDUVIVUDUWTABUVKUXLWOUUIVUAUVKUWNUWMSUVIUWOUWSUWDUUJUWMEX
    SWSUUKUWMUVKBUULUUNUWMBUUOYIYSUUPUUQUURWEUWCUWDUVLUVKNFZUWCUWDUVLUVEZAU
    USVUEUWCRUVKAOVUFAUUTUVKAUVAYFUVBUVCQUVGUVPUVHUYIPDAUVDUVF $.
  $}

  ${
    $d A x $.  $d A y $.  $d U x $.  $d U y $.  $d x y $.
    grur1a.h1 $e |- A = ( U i^i On ) $.
    $( A characterization of Grothendieck universes, part 1.  (Contributed
       by Mario Carneiro, 23-Jun-2013.) $)
    grur1a $p |- ( U e. Univ -> ( R1 ` A ) C_ U ) $=
    ( vx.wal vy.tru wcel cr1 cfv wss c0 wceq wi con0 fveq2 3syl sseli eleq1
    wa wral eleq1d cgru cin inss1 eqsstri sseq2 ss0 r10 eqtrdi 0ss eqsstrdi
    mpbii a1i cv ciun cina cwina gruina inawina wlim winaon winalim syl2anc
    wne r1lim inss2 csuc imbi12d simpr elelsuc word ne0d sylan2 ordsucelsuc
    wb eloni imbitrrid mpd cpw grupw ex adantr r1suc biimprcd embantd com23
    syl6 com4r ontr1 pm2.27 expd com3r sylc imp ralimdva gruiun 3expia syld
    cvv biimprd sylan9r exp32 com34 tfinds2 impcom gruelss syldan ralrimiva
    vex mpan iunss sylibr eqsstrd pm2.61dne ) BUAFZAGHZBIZBJBJKZXPLXNXQAJIZ
    AJKZXPXQABIXRABMUBZBCBMUCUDZBJAUEUKAUFXSXOJBXSXOJGHZJAJGNUGUHBUIUJOULXN
    BJVCZXPXNYCRZXODADUMZGHZUNZBYDAUOFZAUPFZXOYGKZABCUQZAURZYIAMFZAUSYJAUTZ
    AVADAMVDVBOXNYGBIZYCXNYFBIZDASYOXNYPDAXNYEAFZYFBFZYPYQXNYRYQYEMFZXNYRLA
    MYEAXTMCBMVEUDPYSXNYQYRYQYRLJAFZJBFZLZEUMZAFZUUCGHZBFZLZUUCVFZAFZUUHGHZ
    BFZLXNDEYEJKZYQYTYRUUAYEJAQUULYFJBUULYFYBJYEJGNUGUHTVGYEUUCKZYQUUDYRUUF
    YEUUCAQUUMYFUUEBYEUUCGNTVGYEUUHKZYQUUIYRUUKYEUUHAQUUNYFUUJBYEUUHGNTVGUU
    BXNABJYAPULXNUUGUUIUUCMFZUUKXNUUIUUGUUOUUKLZXNUUIUUGUUPLXNUUIRZUUDUUFUU
    PUUQUUIUUDXNUUIVHUUIUUDUUQUUHAVFFZUUHAVIUUQYMAVJUUDUURVNUUIXNYCYMUUIBUU
    HABUUHYAPVKYDYHYIYMYKYLYNOZVLAVOUUCAVMOVPVQUUQUUFUUEVRZBFZUUPXNUUFUVALU
    UIXNUUFUVAUUEBVSVTWAUUOUUKUVAUUOUUJUUTBUUCWBTWCWFWDVTWEWGYEUSZXNYQUUGEY
    ESZYRUVBXNYQUVCYRLXNYQRZUVCEYEUUEUNZBFZUVBYRUVDUVCUUFEYESZUVFUVDUUGUUFE
    YEUVDUUCYEFZUUGUUFLZUVDYQYMUVHUVILXNYQVHYQXNYCYMYQBYEABYEYAPZVKUUSVLYMU
    VHYQUVIYMUVHYQUVIYMUVHYQRUUDUVIUUCYEAWHUUDUUFWIWFWJWKWLWMWNYQXNYEBFZUVG
    UVFLUVJXNUVKUVGUVFEYEUUEBWOWPVLWQUVBYRUVFUVBYFUVEBYEWRFUVBYFUVEKDXHEYEW
    RVDXITWSWTXAXBXCWKVQXDYFBXEXFXGDAYFBXJXKWAXLVTXM $.
  $}

  ${
    $d A x $.  $d A y $.  $d U x $.  $d U y $.  $d x y $.
    grur1.h1 $e |- A = ( U i^i On ) $.
    $( A characterization of Grothendieck universes, part 2.  (Contributed
       by Mario Carneiro, 24-Jun-2013.) $)
    grur1 $p |- ( ( U e. Univ /\ U e. U. ( R1 " On ) ) -> U = ( R1 ` A ) ) $=
    ( vy.tru vx.wal wcel cr1 con0 wa cfv wss crnk wceq syl cvv ad2ant2r wbr
    wn wi ccf cgru cima cuni cv wrex wex nss fveqeq2 rspcev ex ad2antrl ctc
    simplr simprl r1elssi sseld sylc tcrank eleq2d wtr gruelss grutr adantr
    vex tcmin ax-mp syl2anc wfun wf rankf ffun fvelima ssrexv syl2im sylbid
    mpan wo simprr cdm wb cina cwina c0 wne ne0i gruina sylan2 inawina 3syl
    winaon r1fnon fndm eleqtrrdi rankr1ag mtbid rankon word eloni ordtri3or
    wfn w3o syl2an sylancr 3orass sylib ord mpd mpjaod biimtrid cdom simpll
    exlimdv fveq2 ad2antll csdm wral elina simp2bi eqtrd rankcf fvex domtri
    cpw mp2an mpbir eqbrtrrdi grudomon syl112anc elin biimpri ordirr adantl
    cin pm2.21dd rexlimdvaa syld pm2.18d grur1a eqssd ) BUAFZBGHUBUCZFZIZBA
    GJZUUCBUUDKZUUCUUERZDUDZLJZAMZDBUEZUUEUUFEUDZBFZUUKUUDFZRZIZEUFUUCUUJEB
    UUDUGUUCUUOUUJEUUCUUOUUJUUCUUOIZUUKLJZAMZUUJAUUQFZUULUURUUJSUUCUUNUULUU
    RUUJUUIUURDUUKBUUGUUKALUHUIUJUKUUPUUSALUUKULJZUBZFZUUJUUPUUQUVAAUUPUUKU
    UAFZUUQUVAMUUPUUBUULUVCYTUUBUUOUMUUCUULUUNUNUUBBUUAUUKBUOUPUQZUUKURNUSY
    TUULUVBUUJSUUBUUNYTUULIZUUTBKZUVBUUIDUUTUEZUUJUVEUUKBKZBUTZUVFUUKBVAYTU
    VIUULBVBVCUUKOFUVHUVIIUVFSEVDUUKBOVEVFVGLVHZUVBUVGUUAHLVIUVJVJUUAHLVKVF
    DAUUTLVLVPUUIDUUTBVMVNPVOUUPUUQAFZRZUURUUSVQZUUPUUMUVKUUCUULUUNVRUUPUVC
    AGVSZFZUUMUVKVTUVDYTUULUVOUUBUUNUVEAHUVNUVEAWAFZAWBFZAHFZUULYTBWCWDZUVP
    BUUKWEABCWFZWGAWHZAWJZWIZGHWTUVNHMWKHGWLVFWMPUUKAWNVGWOYTUULUVLUVMSUUBU
    UNUVEUVKUVMUVEUVKUURUUSXAZUVKUVMVQUVEUUQHFZUVRUWDUUKWPUWCUWEUUQWQAWQZUW
    DUVRUUQWRAWRZUUQAWSXBXCUVKUURUUSXDXEXFPXGXHUJXLXIUUCUUIUUEDBUUCUUGBFZUU
    IIZIZABFZUVRUUEUWJYTUVRUWHAUUGXJQUWKYTUUBUWIXKUWJUVPUVQUVRYTUWHUVPUUBUU
    IUWHYTUVSUVPBUUGWEUVTWGPZUWAUWBWIZUUCUWHUUIUNUWJAUUHTJZUUGXJUWJUWNATJZA
    UUIUWNUWOMUUCUWHUUHATXMXNUWJUVPUWOAMZUWLUVPAWCWDUWPUUKYCAXOQEAXPEAXQXRN
    XSUWNUUGXJQZUUGUWNXOQRZUUGXTUWNOFUUGOFUWQUWRVTUUHTYADVDUWNUUGOOYBYDYEYF
    AUUGBYGYHUWMUWKUVRIZAAFZUUEUWSABHYMZAAUXAFUWSABHYIYJCWMUVRUWTRZUWKUVRUW
    FUXBUWGAYKNYLYNVGYOYPYQYTUUDBKUUBABCYRVCYS $.
  $}

  ${
    $d T x $.  $d T y $.  $d x y $.
    $( Grothendieck universes are the same as transitive Tarski classes,
       part one: a transitive Tarski class is a universe.  (The hard work
       is in ~ tskuni .)  (Contributed by Mario Carneiro, 17-Jun-2013.) $)
    grutsk1 $p |- ( ( T e. Tarski /\ Tr T ) -> T e. Univ ) $=
    ( vx.wal vy.tru ctsk wcel wtr wa cgru cv cpw cpr wral crn cuni cmap w3a
    co adantlr ralrimiva wb simpr tskpw tskpr 3expa wf elmapg tskurn 3expia
    sylbid ralrimiv 3jca elgrug adantr mpbir2and ) ADEZAFZGZAHEZUPBIZJAEZUS
    CIZKAEZCALZVAMNAEZCAUSOQZLZPZBALZUOUPUAUQVGBAUQUSAEZGZUTVCVFUOVIUTUPUSA
    UBRUOVIVCUPUOVIGVBCAUOVIVAAEVBUSVAAUCUDSRVJVDCVEVJVAVEEZUSAVAUEZVDUOVIV
    KVLTUPAUSVADAUFRUQVIVLVDUSAVAUGUHUIUJUKSUOURUPVHGTUPBCADULUMUN $.
  $}

  ${
    $d x y $.
    $( Grothendieck universes are the same as transitive Tarski classes.
       (The proof in the forward direction requires Foundation.)
       (Contributed by Mario Carneiro, 24-Jun-2013.) $)
    grutsk $p |- Univ = { x e. Tarski | Tr x } $=
    ( vy.tru cgru cv wtr ctsk crab wcel wa c0 wceq wi 0tsk eleq1 mpbiri a1i
    wne con0 cin cr1 cfv cima cuni cvv vex unir1 eleqtrri eqid grur1 adantr
    mpan2 cina gruina inatsk syl eqeltrd pm2.61dne grutr jca grutsk1 impbii
    ex treq elrab bitr4i eqriv ) BCADZEZAFGZBDZCHZVJFHZVJEZIZVJVIHVKVNVKVLV
    MVKVLVJJVJJKZVLLVKVOVLJFHMVJJFNOPVKVJJQZVLVKVPIZVJVJRSZTUAZFVKVJVSKZVPV
    KVJTRUBUCZHVTVJUDWABUEUFUGVRVJVRUHZUIUKUJVQVRULHVSFHVRVJWBUMVRUNUOUPVBU
    QVJURUSVJUTVAVHVMAVJFVGVJVCVDVEVF $.
  $}

  ${
    $( Remove hypothesis from ~ grur1 .  Illustration of how to remove a
       "definitional hypothesis".  This makes its uses longer, but the
       theorem feels more self-contained.  It looks preferable when the
       defined term appears only once in the conclusion.  (Contributed by
       BJ, 14-Sep-2019.) $)
    bj-grur1 $p |- ( ( U e. Univ /\ U e. U. ( R1 " On ) ) -> U = ( R1 ` ( U i^i
  On ) ) ) $=
    ( con0 cin eqid grur1 ) ABCZAFDE $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Collection inside Grothendieck universes
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    gru0eld.h1 $e |- ( ph -> G e. Univ ) $.
    gru0eld.h2 $e |- ( ph -> A e. G ) $.
    $( A nonempty Grothendieck universe contains the empty set.
       (Contributed by Rohan Ridenour, 11-Aug-2023.) $)
    gru0eld $p |- ( ph -> (/) e. G ) $=
    ( cgru wcel c0 wss 0ss a1i gruss syl3anc ) ACFGBCGHBIZHCGDENABJKBHCLM
    $.
  $}

  ${
    grusucd.h1 $e |- ( ph -> G e. Univ ) $.
    grusucd.h2 $e |- ( ph -> A e. G ) $.
    $( Grothendieck universes are closed under ordinal successor.
       (Contributed by Rohan Ridenour, 9-Aug-2023.) $)
    grusucd $p |- ( ph -> suc A e. G ) $=
    ( csuc csn cun df-suc cgru wcel grusn syl2anc gruun syl3anc eqeltrid )
    ABFBBGZHZCBIACJKZBCKZQCKZRCKDEASTUADEBCLMBQCNOP $.
  $}

  ${
    $d A x $.  $d A y $.  $d G x $.  $d G y $.  $d ph x $.  $d ph y $.
    $d x y $.
    grur1cld.h1 $e |- ( ph -> G e. Univ ) $.
    grur1cld.h2 $e |- ( ph -> A e. G ) $.
    $( Grothendieck universes are closed under the cumulative hierarchy
       function.  (Contributed by Rohan Ridenour, 8-Aug-2023.) $)
    grur1cld $p |- ( ph -> ( R1 ` A ) e. G ) $=
    ( vy.tru con0 wcel cr1 cfv wa adantr wi wceq eleq1 fveq2 eleq1d imbi12d
    c0 syl3anc vx.wal cv r10 gru0eld eqeltrid a1d w3a simpl1 simpl2 wss syl
    csuc cgru simpr sssucid a1i gruss mpd cpw r1suc 3ad2ant2 3ad2ant1 simp3
    simpl3 grupw syl2anc eqeltrd wlim wral ciun simpl1l word limord ordelss
    ex r1lim ralrimiva ralim sylc gruiun tfindsd wn cdm r1fnon fndmi eleq2i
    ndmfv sylnbir adantl pm2.61dan ) ABGHZBIJZCHZAWKKZBCHZWMAWOWKELWNUAUBZC
    HZWPIJZCHZMSCHZSIJZCHZMFUBZCHZXCIJZCHZMZXCULZCHZXHIJZCHZMWOWMMUABFWPSNZ
    WQWTWSXBWPSCOXLWRXACWPSIPQRWPXCNZWQXDWSXFWPXCCOXMWRXECWPXCIPQRWPXHNZWQX
    IWSXKWPXHCOXNWRXJCWPXHIPQRWPBNZWQWOWSWMWPBCOXOWRWLCWPBIPQRWNXBWTAXBWKAX
    ASCUCABCDEUDZUELUFWNXCGHZXGUGZXIXKXRXIKZWNXQXFXKWNXQXGXIUHZWNXQXGXIUIXS
    XDXFXSCUMHZXIXCXHUJZXDXSWNYAXTAYAWKDLZUKXRXIUNYBXSXCUOUPXHXCCUQTWNXQXGX
    IVDURWNXQXFUGZXJXEUSZCXQWNXJYENXFXCUTVAYDYAXFYECHWNXQYAXFYCVBWNXQXFVCXE
    CVEVFVGTVOWNWPVHZXGFWPVIZUGZWQWSYHWQKZWRFWPXEVJZCYIWQYFWRYJNYHWQUNZWNYF
    YGWQUIZFWPCVPVFYIYAWQXFFWPVIZYJCHYIWNYAWNYFYGWQUHYCUKYKYIYGXDFWPVIZYMWN
    YFYGWQVDYIAYFWQYNAWKYFYGWQVKYLYKAYFWQUGZXDFWPYOXCWPHZKZYAWQXCWPUJZXDYQA
    YAAYFWQYPUHDUKAYFWQYPVDYQWPVLZYPYRYQYFYSAYFWQYPUIWPVMUKYOYPUNWPXCVNVFWP
    XCCUQTVQTXDXFFWPVRVSFWPXECVTTVGVOAWKUNWAURAWKWBZKWLSCYTWLSNZAWKBIWCZHUU
    AUUBGBGIWDWEWFBIWGWHWIAWTYTXPLVGWJ $.
  $}

  ${
    grurankcld.h1 $e |- ( ph -> G e. Univ ) $.
    grurankcld.h2 $e |- ( ph -> A e. G ) $.
    $( Grothendieck universes are closed under the rank function.
       (Contributed by Rohan Ridenour, 9-Aug-2023.) $)
    grurankcld $p |- ( ph -> ( rank ` A ) e. G ) $=
    ( crnk cfv con0 cin cgru wcel cima cuni wceq elexd unir1 eleqtrrdi eqid
    cr1 cvv grur1 syl2anc eleqtrd r1rankcld eleqtrrd ) ABFGCHIZSGZCABUFABCU
    GEACJKCSHLMZKCUGNDACTUHACJDOPQUFCUFRUAUBZUCUDUIUE $.
  $}

  ${
    grurankrcld.h1 $e |- ( ph -> G e. Univ ) $.
    grurankrcld.h2 $e |- ( ph -> ( rank ` A ) e. G ) $.
    grurankrcld.h3 $e |- ( ph -> A e. V ) $.
    $( If a Grothendieck universe contains a set's rank, it contains that
       set.  (Contributed by Rohan Ridenour, 9-Aug-2023.) $)
    grurankrcld $p |- ( ph -> A e. G ) $=
    ( cgru wcel crnk cfv cr1 wss grur1cld r1rankid syl gruss syl3anc ) ACHI
    BJKZLKZCIBTMZBCIEASCEFNABDIUAGBDOPTBCQR $.
  $}

  ${
    gruscottcld.h1 $e |- ( ph -> G e. Univ ) $.
    gruscottcld.h2 $e |- ( ph -> B e. G ) $.
    gruscottcld.h3 $e |- ( ph -> B e. Scott A ) $.
    $( If a Grothendieck universe contains an element of a Scott's trick
       set, it contains the Scott's trick set.  (Contributed by Rohan
       Ridenour, 11-Aug-2023.) $)
    gruscottcld $p |- ( ph -> Scott A e. G ) $=
    ( cscott cvv crnk cfv scottrankd grurankcld grusucd eqeltrd scottex a1i
    csuc wcel grurankrcld ) ABHZDIEAUAJKCJKZRDABCGLAUBDEACDEFMNOUAISABPQT
    $.
  $}

  ${
    $d A x $.  $d A y $.  $d A z $.  $d F x $.  $d F y $.  $d F z $.
    $d G x $.  $d G z $.  $d ph x $.  $d ph z $.  $d x y $.  $d x z $.
    $d y z $.
    grucollcld.h1 $e |- ( ph -> G e. Univ ) $.
    grucollcld.h2 $e |- ( ph -> F C_ ( G X. G ) ) $.
    grucollcld.h3 $e |- ( ph -> A e. G ) $.
$( Violates a DV condition on ~ cpcolld.
  @{
    @d ph a @.  @d x y z a @.
    @( ~ cp with an explicit witness, constructed using ` Coll ` .
       (Contributed by Rohan Ridenour, 11-Aug-2023.) @)
    cpcoll @p
      |- A. x e. z ( E. y ph -> E. y e. ( { <. x , y >. | ph } Coll z ) ph ) @=
  ( va wex cv copab ccoll wrex wsb wel nfs1v nfex wceq ax6e sbequ12r wbr nfcv
  wi biimprcd eximdv mpi exlimi wa simpl nfopab2 nfbr weq cop wcel df-br opabid
  bitri breq2 bitr3id biimpi adantl cpcolld nfcoll nfv cbvrexf sylibr rexbii ex
  sbiev sylib exlimdv syl5 rgen ) ACFZACDGZABCHZIZJZTBVLVKACEKZEFZBDLZVOAVQCVPC
  EACEMNAEGZCGZOZEFVQECPAWAVPEWAVPAAECQUAUBUCUDVRVPVOEVRVPVOVRVPUEZBGZVTVMRZCVN
  JZVOWBWCVSVMRZEVNJWEWBBEVLVMVRVPUFVPWFVRVPWFAWFCECWCVSVMCWCSABCUGZCVSSUHZAWDC
  EUIWFWDWCVTUJVMUKAWCVTVMULABCUMUNZVTVSWCVMUOZUPVFUQURUSWDWFCEVNCVLVMWGCVLSUTE
  VNSWDEVAWHWJVBVCWDACVNWIVDVGVEVHVIVJ @.
  @}

  @{
    @d ph w @.  @d x y z w @.
    @( Alternate proof of ~ cp using cpcoll .  (Contributed by Rohan
       Ridenour, 11-Aug-2023.)  (Proof modification is discouraged.)  Use ~ cp
       instead.  (New usage is discouraged.) @)
    rr-cp @p |- E. w A. x e. z ( E. y ph -> E. y e. w ph ) @=
      ( wex cv wrex wral copab ccoll cvv wcel elex collexd elv wceq nfcv nfcoll
      wi nfopab1 nfeq2 nfopab2 rexeqf imbi2d ralbid cpcoll ceqsexv2d ) ACFZACEG
      ZHZTZBDGZIUIACUMABCJZKZHZTZBUMIEUOUOLMDUMLMUMUNLUMLNOPUJUOQZULUQBUMBUJUOB
      UMUNABCUABUMRSUBURUKUPUIACUJUOCUJRCUMUNABCUCCUMRSUDUEUFABCDUGUH @.
  @}
  $)
    $( A Grothendieck universe contains the output of a collection
       operation whenever its left input is a relation on the universe, and
       its right input is in the universe.  (Contributed by Rohan Ridenour,
       11-Aug-2023.) $)
    grucollcld $p |- ( ph -> ( F Coll A ) e. G ) $=
    ( vx.wal vy.tru vz ccoll cv wbr cab cscott wcel wa c0 simpr ad2antrr wn
    ciun dfcoll2 cgru wral wceq gru0eld eqeltrd wex wi neq0 breq2 elscottab
    cxp adantl wss ssbrd mpd brxp simprbi gruscottcld expcom exlimiv impcom
    syl sylbi pm2.61dan ralrimiva gruiun syl3anc eqeltrid ) ABCKHBHLZILZCMZ
    INZOZUBZDHBICUCADUDPZBDPZVPDPZHBUEVQDPEGAVTHBAVLBPZQZVPRUFZVTWBWCQZVPRD
    WBWCSWDBDAVRWAWCETAVSWAWCGTUGUHWCUAZWBVTWEJLZVPPZJUIWBVTUJZJVPUKWGWHJWB
    WGVTWBWGQZVOWFDAVRWAWGETWIVLWFDDUNZMZWFDPZWIVLWFCMZWKWGWMWBVNWMIJVMWFVL
    CULUMUOWICWJVLWFACWJUPWAWGFTUQURWKVLDPWLVLWFDDUSUTVEWBWGSVAVBVCVFVDVGVH
    HBVPDVIVJVK $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  A minimal closure characterization of universes
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d U f $.  $d U i $.  $d U k $.  $d U l $.  $d U m $.  $d U n $.
    $d U p $.  $d U q $.  $d U r $.  $d U u $.  $d U v $.  $d U w $.
    $d U z $.  $d f i $.  $d f k $.  $d f l $.  $d f m $.  $d f n $.
    $d f p $.  $d f q $.  $d f r $.  $d f u $.  $d f v $.  $d f w $.
    $d f z $.  $d i k $.  $d i l $.  $d i m $.  $d i n $.  $d i p $.
    $d i q $.  $d i r $.  $d i u $.  $d i v $.  $d i w $.  $d i z $.
    $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.  $d k r $.
    $d k u $.  $d k v $.  $d k w $.  $d k z $.  $d l m $.  $d l n $.
    $d l p $.  $d l q $.  $d l r $.  $d l u $.  $d l v $.  $d l w $.
    $d l z $.  $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d m u $.
    $d m v $.  $d m w $.  $d m z $.  $d n p $.  $d n q $.  $d n r $.
    $d n u $.  $d n v $.  $d n w $.  $d n z $.  $d p q $.  $d p r $.
    $d p u $.  $d p v $.  $d p w $.  $d p z $.  $d q v $.  $d q w $.
    $d q z $.  $d r u $.  $d r w $.  $d r z $.  $d u w $.  $d u z $.
    $d v w $.  $d v z $.  $d w z $.
    ismnu.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l C_
      n
  /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    $( The hypothesis of this theorem defines a class M of sets that we
       temporarily call "minimal universes", and which will turn out in
       ~ grumnueq to be exactly Grothendicek universes.  Minimal universes
       are sets which satisfy the predicate on ` y ` in ~ rr-groth , except
       for the ` x e. y ` clause.

       A minimal universe is closed under subsets ( ~ mnussd ), powersets
       ( ~ mnupwd ), and an operation which is similar to a combination of
       collection and union ( ~ mnuop3d ), from which closure under pairing
       ( ~ mnuprd ), unions ( ~ mnuunid ), and function ranges ( ~ mnurnd )
       can be deduced, from which equivalence with Grothendieck universes
       ( ~ grumnueq ) can be deduced.  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    ismnu $p |- ( U e. V -> ( U e. M <-> A. z e. U ( ~P z C_ U /\ A. f E. w e.
      U
  ( ~P z C_ w /\ A. i e. z ( E. v e. U ( i e. v /\ v e. f ) -> E. u e. f ( i e.
  u /\ U. u C_ w ) ) ) ) ) ) $=
    ( cv wss wa cpw wel wrex cuni wi wral wal weq simpr pweqd simpl sseq12d
    wb w3a 3adant3 adantr simpl3 eleq12d simpl13 anbi12d simpl11 cbvrexdva2
    unieqd simpl2 imbi12d 3expa simpll2 cbvraldva2 simpl1 cbvaldvaw elab2g
    wceq ) PRZUAZHRZSZVNJRZSZONUBZNIUBZTZNVOUCZOMUBZMRZUDZVQSZTZMIRZUCZUEZO
    VMUFZTZJVOUCZIUGZTZPVOUFARZUAZFSZWQBRZSZGCUBZCEUBZTZCFUCZGDUBZDRZUDZWSS
    ZTZDERZUCZUEZGWPUFZTZBFUCZEUGZTZAFUFHFKLVOFVLZWOXQPVOFAXRPAUHZTZVPWRWNX
    PXTVNWQVOFXTVMWPXRXSUIUJZXRXSUKZULXTWMXOIEXRXSIEUHZWMXOUMXRXSYCUNZWLXNJ
    VOFBYDJBUHZTZVRWTWKXMYFVNWQVQWSYDVNWQVLZYEXRXSYGYCYAUOUPYDYEUIULYFWJXLO
    VMWPGYDYEOGUHZWJXLUMYDYEYHUNZWBXDWIXKYIWAXCNVOFCYINCUHZTZVSXAVTXBYKORZG
    RZNRZCRZYDYEYHYJUQYIYJUIZURYKYNYOWHXJYPXRXSYCYEYHYJUSURUTXRXSYCYEYHYJVA
    VBYIWGXIMWHXJDYIMDUHZTZWCXEWFXHYRYLYMWDXFYDYEYHYQUQYIYQUIZURYRWEXGVQWSY
    RWDXFYSVCYDYEYHYQVDULUTXRXSYCYEYHYQUSVBVEVFXRXSYCYEYHVGVHUTXRXSYCYEVIVB
    VFVJUTYBVHQVK $.
  $}

  ${
    $d A f $.  $d A i $.  $d A w $.  $d A z $.  $d U f $.  $d U i $.
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d U u $.  $d U v $.  $d U w $.  $d U z $.  $d f i $.
    $d f k $.  $d f l $.  $d f m $.  $d f n $.  $d f p $.  $d f q $.
    $d f r $.  $d f u $.  $d f v $.  $d f w $.  $d f z $.  $d i k $.
    $d i l $.  $d i m $.  $d i n $.  $d i p $.  $d i q $.  $d i r $.
    $d i u $.  $d i v $.  $d i w $.  $d i z $.  $d k l $.  $d k m $.
    $d k n $.  $d k p $.  $d k q $.  $d k r $.  $d k u $.  $d k v $.
    $d k w $.  $d k z $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.
    $d l r $.  $d l u $.  $d l v $.  $d l w $.  $d l z $.  $d m n $.
    $d m p $.  $d m q $.  $d m r $.  $d m u $.  $d m v $.  $d m w $.
    $d m z $.  $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n v $.
    $d n w $.  $d n z $.  $d p q $.  $d p r $.  $d p u $.  $d p v $.
    $d p w $.  $d p z $.  $d q v $.  $d q w $.  $d q z $.  $d r u $.
    $d r w $.  $d r z $.  $d u w $.  $d u z $.  $d v w $.  $d v z $.
    $d w z $.
    mnuop123d.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
  C_ n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\
  U. r C_ n ) ) ) ) } $.
    mnuop123d.h2 $e |- ( ph -> U e. M ) $.
    mnuop123d.h3 $e |- ( ph -> A e. U ) $.
    $( Operations of a minimal universe.  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    mnuop123d $p |- ( ph -> ( ~P A C_ U /\ A. f E. w e. U ( ~P A C_ w /\ A. i
      e.
  A ( E. v e. U ( i e. v /\ v e. f ) -> E. u e. f ( i e. u /\ U. u C_ w ) ) ) )
  ) $=
    ( wa vz cv cpw wss wel wrex cuni wi wral wceq pweq sseq1d raleq anbi12d
    wal rexbidv albidv wcel ismnu ibi syl rspcdva ) AUAUBZUCZGUDZVDCUBZUDZH
    DUEDFUETDGUFHEUEEUBUGVFUDTEFUBUFUHZHVCUIZTZCGUFZFUOZTZBUCZGUDZVNVFUDZVH
    HBUIZTZCGUFZFUOZTUAGBVCBUJZVEVOVLVTWAVDVNGVCBUKZULWAVKVSFWAVJVRCGWAVGVP
    VIVQWAVDVNVFWBULVHHVCBUMUNUPUQUNAGLURZVMUAGUIZRWCWDUACDEFGHIJKLLMNOPQUS
    UTVASVB $.
  $}

  ${
    $d A f $.  $d A i $.  $d A w $.  $d U f $.  $d U i $.  $d U k $.
    $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.  $d U r $.
    $d U u $.  $d U v $.  $d U w $.  $d f i $.  $d f k $.  $d f l $.
    $d f m $.  $d f n $.  $d f p $.  $d f q $.  $d f r $.  $d f u $.
    $d f v $.  $d f w $.  $d i k $.  $d i l $.  $d i m $.  $d i n $.
    $d i p $.  $d i q $.  $d i r $.  $d i u $.  $d i v $.  $d i w $.
    $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.  $d k r $.
    $d k u $.  $d k v $.  $d k w $.  $d l m $.  $d l n $.  $d l p $.
    $d l q $.  $d l r $.  $d l u $.  $d l v $.  $d l w $.  $d m n $.
    $d m p $.  $d m q $.  $d m r $.  $d m u $.  $d m v $.  $d m w $.
    $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n v $.  $d n w $.
    $d p q $.  $d p r $.  $d p u $.  $d p v $.  $d p w $.  $d q v $.
    $d q w $.  $d r u $.  $d r w $.  $d u w $.  $d v w $.
    mnussd.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l C_
      n
  /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnussd.h2 $e |- ( ph -> U e. M ) $.
    mnussd.h3 $e |- ( ph -> A e. U ) $.
    mnussd.h4 $e |- ( ph -> B C_ A ) $.
    $( Minimal universes are closed under subsets.  (Contributed by Rohan
       Ridenour, 13-Aug-2023.) $)
    mnussd $p |- ( ph -> B e. U ) $=
    ( vi vv cbvex4vw.vf vu vw cpw wss cv wel wa wrex cuni wi wral mnuop123d
    wal simpld sselpwd sseldd ) ABUBZDCAUPDUCUPUAUDZUCQRUERSUEUFRDUGQTUETUD
    UHUQUCUFTSUDUGUIQBUJUFUADUGSULABUARTSDQEFGHIJKLMNOUKUMACBDOPUNUO $.
  $}

  ${
    $d A x $.  $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.
    $d U q $.  $d U r $.  $d U x $.  $d k l $.  $d k m $.  $d k n $.
    $d k p $.  $d k q $.  $d k r $.  $d l m $.  $d l n $.  $d l p $.
    $d l q $.  $d l r $.  $d m n $.  $d m p $.  $d m q $.  $d m r $.
    $d n p $.  $d n q $.  $d n r $.  $d p q $.  $d p r $.  $d ph x $.
    mnuss2d.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnuss2d.h2 $e |- ( ph -> U e. M ) $.
    mnuss2d.h3 $e |- ( ph -> E. x e. U A C_ x ) $.
    $( ~ mnussd with arguments provided with an existential quantifier.
       (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    mnuss2d $p |- ( ph -> A e. U ) $=
    ( cv wss wcel wa adantr simprl simprr mnussd rexlimddv ) ACBPZQZCDRBDOA
    UEDRZUFSZSUECDEFGHIJKLMADHRUHNTAUGUFUAAUGUFUBUCUD $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d n p $.  $d n q $.
    $d n r $.  $d p q $.  $d p r $.
    mnu0eld.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnu0eld.h2 $e |- ( ph -> U e. M ) $.
    mnu0eld.h3 $e |- ( ph -> A e. U ) $.
    $( A nonempty minimal universe contains the empty set.  (Contributed by
       Rohan Ridenour, 13-Aug-2023.) $)
    mnu0eld $p |- ( ph -> (/) e. U ) $=
    ( c0 wss 0ss a1i mnussd ) ABOCDEFGHIJKLMNOBPABQRS $.
  $}

  ${
    $d A f $.  $d A i $.  $d A w $.  $d F f $.  $d F i $.  $d F u $.
    $d F v $.  $d F w $.  $d U f $.  $d U i $.  $d U k $.  $d U l $.
    $d U m $.  $d U n $.  $d U p $.  $d U q $.  $d U r $.  $d U u $.
    $d U v $.  $d U w $.  $d V f $.  $d f i $.  $d f k $.  $d f l $.
    $d f m $.  $d f n $.  $d f p $.  $d f ph $.  $d f q $.  $d f r $.
    $d f u $.  $d f v $.  $d f w $.  $d i k $.  $d i l $.  $d i m $.
    $d i n $.  $d i p $.  $d i q $.  $d i r $.  $d i u $.  $d i v $.
    $d i w $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d k u $.  $d k v $.  $d k w $.  $d l m $.  $d l n $.
    $d l p $.  $d l q $.  $d l r $.  $d l u $.  $d l v $.  $d l w $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d m u $.  $d m v $.
    $d m w $.  $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n v $.
    $d n w $.  $d p q $.  $d p r $.  $d p u $.  $d p v $.  $d p w $.
    $d q v $.  $d q w $.  $d r u $.  $d r w $.  $d u w $.  $d v w $.
    mnuop23d.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnuop23d.h2 $e |- ( ph -> U e. M ) $.
    mnuop23d.h3 $e |- ( ph -> A e. U ) $.
    mnuop23d.h4 $e |- ( ph -> F e. V ) $.
    $( Second and third operations of a minimal universe.  (Contributed by
       Rohan Ridenour, 13-Aug-2023.) $)
    mnuop23d $p |- ( ph -> E. w e. U ( ~P A C_ w /\ A. i e. A ( E. v e. U ( i
      e.
  v /\ v e. F ) -> E. u e. F ( i e. u /\ U. u C_ w ) ) ) ) $=
    ( cbvex4vw.vf wcel cpw cv wss wel wa wrex cuni wi wral mnuop123d simprd
    wal wceq eleq2 anbi2d rexbidv rexeq imbi12d ralbidv spcgv sylc ) AKMUCB
    UDZCUEZUFZGDUGZDUBUGZUHZDFUIZGEUGEUEUJVFUFUHZEUBUEZUIZUKZGBULZUHZCFUIZU
    BUOZVGVHDUEZKUCZUHZDFUIZVLEKUIZUKZGBULZUHZCFUIZUAAVEFUFVSABCDEUBFGHIJLN
    OPQRSTUMUNVRWHUBKMVMKUPZVQWGCFWIVPWFVGWIVOWEGBWIVKWCVNWDWIVJWBDFWIVIWAV
    HVMKVTUQURUSVLEVMKUTVAVBURUSVCVD $.
  $}

  ${
    $d A i $.  $d A w $.  $d U i $.  $d U k $.  $d U l $.  $d U m $.
    $d U n $.  $d U p $.  $d U q $.  $d U r $.  $d U u $.  $d U v $.
    $d U w $.  $d i k $.  $d i l $.  $d i m $.  $d i n $.  $d i p $.
    $d i q $.  $d i r $.  $d i u $.  $d i v $.  $d i w $.  $d k l $.
    $d k m $.  $d k n $.  $d k p $.  $d k q $.  $d k r $.  $d k u $.
    $d k v $.  $d k w $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.
    $d l r $.  $d l u $.  $d l v $.  $d l w $.  $d m n $.  $d m p $.
    $d m q $.  $d m r $.  $d m u $.  $d m v $.  $d m w $.  $d n p $.
    $d n q $.  $d n r $.  $d n u $.  $d n v $.  $d n w $.  $d p q $.
    $d p r $.  $d p u $.  $d p v $.  $d p w $.  $d ph w $.  $d q v $.
    $d q w $.  $d r u $.  $d r w $.  $d u w $.  $d v w $.
    mnupwd.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l C_
      n
  /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnupwd.h2 $e |- ( ph -> U e. M ) $.
    mnupwd.h3 $e |- ( ph -> A e. U ) $.
    $( Minimal universes are closed under powersets.  (Contributed by Rohan
       Ridenour, 13-Aug-2023.) $)
    mnupwd $p |- ( ph -> ~P A e. U ) $=
    ( vw vi vv vu c0 wrex cpw cv wss wel wcel wa cuni wral cvv 0ex mnuop23d
    wi a1i simpl reximi syl mnuss2d ) AOBUAZCDEFGHIJKLMAUROUBZUCZPQUDQUBSUE
    UFQCTPRUDRUBUGUSUCUFRSTULPBUHZUFZOCTUTOCTABOQRCPDEFSGUIHIJKLMNSUIUEAUJU
    MUKVBUTOCUTVAUNUOUPUQ $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d n p $.  $d n q $.
    $d n r $.  $d p q $.  $d p r $.
    mnusnd.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l C_
      n
  /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnusnd.h2 $e |- ( ph -> U e. M ) $.
    mnusnd.h3 $e |- ( ph -> A e. U ) $.
    $( Minimal universes are closed under singletons.  (Contributed by
       Rohan Ridenour, 13-Aug-2023.) $)
    mnusnd $p |- ( ph -> { A } e. U ) $=
    ( cpw csn mnupwd wss snsspw a1i mnussd ) ABOZBPZCDEFGHIJKLMABCDEFGHIJKL
    MNQUCUBRABSTUA $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d n p $.  $d n q $.
    $d n r $.  $d p q $.  $d p r $.
    mnuprssd.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnuprssd.h2 $e |- ( ph -> U e. M ) $.
    mnuprssd.h3 $e |- ( ph -> C e. U ) $.
    mnuprssd.h4 $e |- ( ph -> A C_ C ) $.
    mnuprssd.h5 $e |- ( ph -> B C_ C ) $.
    $( A minimal universe contains pairs of subsets of an element of the
       universe.  (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    mnuprssd $p |- ( ph -> { A , B } e. U ) $=
    ( cpw sselpwd cpr mnupwd prssd mnussd ) ADSZBCUAEFGHIJKLMNOADEFGHIJKLMN
    OPUBABCUEABDEPQTACDEPRTUCUD $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d n p $.  $d n q $.
    $d n r $.  $d p q $.  $d p r $.
    mnuprss2d.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
  C_ n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\
  U. r C_ n ) ) ) ) } $.
    mnuprss2d.h2 $e |- ( ph -> U e. M ) $.
    mnuprss2d.h3 $e |- ( ph -> C e. U ) $.
    mnuprss2d.h4 $e |- A C_ C $.
    mnuprss2d.h5 $e |- B C_ C $.
    $( Special case of ~ mnuprssd .  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    mnuprss2d $p |- ( ph -> { A , B } e. U ) $=
    ( wss a1i mnuprssd ) ABCDEFGHIJKLMNOPBDSAQTCDSARTUA $.
  $}

  ${
    $d A i $.  $d A w $.  $d F i $.  $d F u $.  $d F v $.  $d F w $.
    $d U i $.  $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.
    $d U q $.  $d U r $.  $d U u $.  $d U v $.  $d U w $.  $d i k $.
    $d i l $.  $d i m $.  $d i n $.  $d i p $.  $d i ph $.  $d i q $.
    $d i r $.  $d i u $.  $d i v $.  $d i w $.  $d k l $.  $d k m $.
    $d k n $.  $d k p $.  $d k q $.  $d k r $.  $d k u $.  $d k v $.
    $d k w $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d l u $.  $d l v $.  $d l w $.  $d m n $.  $d m p $.  $d m q $.
    $d m r $.  $d m u $.  $d m v $.  $d m w $.  $d n p $.  $d n q $.
    $d n r $.  $d n u $.  $d n v $.  $d n w $.  $d p q $.  $d p r $.
    $d p u $.  $d p v $.  $d p w $.  $d ph v $.  $d ph w $.  $d q v $.
    $d q w $.  $d r u $.  $d r w $.  $d u w $.  $d v w $.
    mnuop3d.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnuop3d.h2 $e |- ( ph -> U e. M ) $.
    mnuop3d.h3 $e |- ( ph -> A e. U ) $.
    mnuop3d.h4 $e |- ( ph -> F C_ U ) $.
    $( Third operation of a minimal universe.  (Contributed by Rohan
       Ridenour, 13-Aug-2023.) $)
    mnuop3d $p |- ( ph -> E. w e. U A. i e. A ( E. v e. F i e. v -> E. u e. F (
      i
  e. u /\ U. u C_ w ) ) ) $=
    ( cpw cv wss wel wcel wa wrex cuni wral sselpwd mnuop23d adantrd pm3.22
    wi sseld jca2 reximdv2 imim1d ralimdv adantld reximdv mpd ) ABUACUBZUCZ
    GDUDZDUBZKUEZUFZDFUGZGEUDEUBUHVCUCUFEKUGZUNZGBUIZUFZCFUGVEDKUGZVJUNZGBU
    IZCFUGABCDEFGHIJKLFUAMNOPQRSAKFLRTUJUKAVMVPCFAVLVPVDAVKVOGBAVNVIVJAVEVH
    DKFAVGVEUFVFFUEZVHAVGVQVEAKFVFTUOULVGVEUMUPUQURUSUTVAVB $.
  $}

  ${
    $d A a $.  $d F a $.  $d F i $.  $d F u $.  $d a ph $.  $d a u $.
    $d a w $.  $d i u $.  $d i w $.  $d u w $.
    mnuprdlem1.h1 $e |- F = { { (/) , { A } } , { { (/) } , { B } } } $.
    mnuprdlem1.h2 $e |- ( ph -> A e. U ) $.
    mnuprdlem1.h3 $e |- ( ph -> B e. U ) $.
    mnuprdlem1.h4 $e |- ( ph -> A. i e. { (/) , { (/) } } E. u e. F ( i e. u /\
  U. u C_ w ) ) $.
    $( Lemma for ~ mnuprd .  (Contributed by Rohan Ridenour,
       11-Aug-2023.) $)
    mnuprdlem1 $p |- ( ph -> A e. w ) $=
    ( va cv wcel c0 cuni wa cpr wceq wss csn eleq1 anbi1d rexbidv 0ex prid1
    wrex rspcdva adantr wn simprl simpr 0nep0 snn0d necomd nelprd elnelneqd
    a1i wne adantrr adantrl wo elpri eleq2s orcomd ord sylc unieqd cun snex
    unipr uncom un0 3eqtri eqtrdi simprrr snssg biimprd eleq2w unieq sseq1d
    eqsstrrd anbi12d rexlimddvcbvw ) ABDNZOZPMNZOZWHQZWFUAZRZPENZOZWMQZWFUA
    ZRZEHMAGNZWMOZWPRZEHUHWQEHUHGPPUBZSZPWRPTZWTWQEHXCWSWNWPWRPWMUCUDUELPXB
    OAPXAUFUGUSUIAWHHOZWLRZRZBFOZBUBZWFUAZWGAXGXEJUJXFXHWJWFXFWJPXHSZQZXHXF
    WHXJXFXDWHXACUBZSZTZUKZWHXJTZAXDWLULAWLXOXDAWIXOWKAWIRWHXMPAWIUMAPXMOUK
    WIAPXAXLPXAUTAUNUSAXLPACFKUOUPUQUJURVAVBXDXNXPXDXPXNXPXNVCWHXJXMSHWHXJX
    MVDIVEVFVGVHVIXKPXHVJXHPVJXHPXHUFBVKVLPXHVMXHVNVOVPAXDWIWKVQWCXGWGXIBWF
    FVRVSVHWMWHTZWNWIWPWKEPMVTXQWOWJWFWMWHWAWBWDWE $.
  $}

  ${
    $d B a $.  $d F a $.  $d F i $.  $d F u $.  $d a ph $.  $d a u $.
    $d a w $.  $d i u $.  $d i w $.  $d u w $.
    mnuprdlem2.h1 $e |- F = { { (/) , { A } } , { { (/) } , { B } } } $.
    mnuprdlem2.h2 $e |- ( ph -> B e. U ) $.
    mnuprdlem2.h3 $e |- ( ph -> -. A = (/) ) $.
    mnuprdlem2.h4 $e |- ( ph -> A. i e. { (/) , { (/) } } E. u e. F ( i e. u /\
  U. u C_ w ) ) $.
    $( Lemma for ~ mnuprd .  (Contributed by Rohan Ridenour,
       11-Aug-2023.) $)
    mnuprdlem2 $p |- ( ph -> B e. w ) $=
    ( va cv wcel c0 csn wa cpr wceq cuni wss wrex eleq1 anbi1d rexbidv snex
    prid2 a1i rspcdva simpl wn simprl simpr wne 0nep0 necomi 0ex sneqr nsyl
    eqcomd neqned nelprd adantr elnelneqd adantrr adantrl elpri eleq2s sylc
    wo ord unieqd cun unipr df-pr eqtr4i eqtrdi simprrr eqsstrrd wb sylancr
    cvv prssg biimprd simprd eleq2w unieq sseq1d anbi12d rexlimddvcbvw ) AC
    DNZOZPQZMNZOZWOUAZWLUBZRZWNENZOZWTUAZWLUBZRZEHMAGNZWTOZXCRZEHUCXDEHUCGP
    WNSZWNXEWNTZXGXDEHXIXFXAXCXEWNWTUDUEUFLWNXHOAPWNPUGZUHUIUJAWOHOZWSRZRZP
    WLOZWMXMAPCSZWLUBZXNWMRZAXLUKXMXOWQWLXMWQWNCQZSZUAZXOXMWOXSXMXKWOPBQZSZ
    TZULZWOXSTZAXKWSUMAWSYDXKAWPYDWRAWPRWOYBWNAWPUNAWNYBOULWPAWNPYAWNPUOAPW
    NUPUQUIAWNYAABPTWNYATZKYFPBPBURUSVAUTVBVCVDVEVFVGXKYCYEYCYEVKWOYBXSSHWO
    YBXSVHIVIVLVJVMXTWNXRVNXOWNXRXJCUGVOPCVPVQVRAXKWPWRVSVTAXQXPAPWCOCFOXQX
    PWAURJPCWLWCFWDWBWEVJWFWTWOTZXAWPXCWREWNMWGYGXBWQWLWTWOWHWIWJWK $.
  $}

  ${
    $d A a $.  $d B a $.  $d F a $.  $d F v $.  $d a i $.  $d a ph $.
    $d a v $.  $d i v $.
    mnuprdlem3.h1 $e |- F = { { (/) , { A } } , { { (/) } , { B } } } $.
    mnuprdlem3.h2 $e |- F/ i ph $.
    $( Lemma for ~ mnuprd .  (Contributed by Rohan Ridenour,
       11-Aug-2023.) $)
    mnuprdlem3 $p |- ( ph -> A. i e. { (/) , { (/) } } E. v e. F i e. v ) $=
    ( va cv wcel wrex c0 csn cpr wa wceq prid1 a1i simplr elpri 0ex 3eltr4d
    wo simpr prex eleqtrri rspcime snex prid2 jaodan sylan2 elequ2 cbvrexvw
    sylib ex ralrimi ) AEJZDJKZDFLZEMMNZOZHAURVBKZUTAVCPURIJZKZIFLZUTVCAURM
    QZURVAQZUDVFURMVAUAAVGVFVHAVGPZVEIMBNZOZFVIVDVKQZPZMVKURVDMVKKVMMVJUBRS
    AVGVLTVIVLUEUCVKFKVIVKVKVACNZOZOZFVKVOMVJUFRGUGSUHAVHPZVEIVOFVQVDVOQZPZ
    VAVOURVDVAVOKVSVAVNMUIRSAVHVRTVQVRUEUCVOFKVQVOVPFVKVOVAVNUFUJGUGSUHUKUL
    VEUSIFDIDEUMUNUOUPUQ $.
  $}

  ${
    $d A a $.  $d A w $.  $d B a $.  $d B w $.  $d F a $.  $d F i $.
    $d F u $.  $d F v $.  $d F w $.  $d U a $.  $d U i $.  $d U k $.
    $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.  $d U r $.
    $d U u $.  $d U v $.  $d U w $.  $d a i $.  $d a ph $.  $d a u $.
    $d a v $.  $d a w $.  $d i k $.  $d i l $.  $d i m $.  $d i n $.
    $d i p $.  $d i ph $.  $d i q $.  $d i r $.  $d i u $.  $d i v $.
    $d i w $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d k u $.  $d k v $.  $d k w $.  $d l m $.  $d l n $.
    $d l p $.  $d l q $.  $d l r $.  $d l u $.  $d l v $.  $d l w $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d m u $.  $d m v $.
    $d m w $.  $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n v $.
    $d n w $.  $d p q $.  $d p r $.  $d p u $.  $d p v $.  $d p w $.
    $d ph v $.  $d ph w $.  $d q v $.  $d q w $.  $d r u $.  $d r w $.
    $d u w $.  $d v w $.
    mnuprdlem4.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P
      l
  C_ n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\
  U. r C_ n ) ) ) ) } $.
    mnuprdlem4.h2 $e |- F = { { (/) , { A } } , { { (/) } , { B } } } $.
    mnuprdlem4.h3 $e |- ( ph -> U e. M ) $.
    mnuprdlem4.h4 $e |- ( ph -> A e. U ) $.
    mnuprdlem4.h5 $e |- ( ph -> B e. U ) $.
    mnuprdlem4.h6 $e |- ( ph -> -. A = (/) ) $.
    $( Lemma for ~ mnuprd .  General case.  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    mnuprdlem4 $p |- ( ph -> { A , B } e. U ) $=
    ( vi va vv vu vw cv wcel wa cpr wel wrex cuni wss wi c0 csn wral mnusnd
    mnu0eld 0ss ssid mnuprss2d snsspr1 snsspr2 eqsstrid mnuop3d simprl wceq
    prssd eleq2w anbi12d adantl adantr nfra1 nfan mnuprdlem3 ralim ad2antll
    wb nfv mpd mnuprdlem1 mnuprdlem2 jca rspcedvd rexlimddv simprrl simprrr
    wn mnussd ) ABUAUEZUFZCWJUFZUGZBCUHZDUFUADATUBUIUBHUJZTUCUIUCUEUKUDUEZU
    LUGUCHUJZUMZTUNUNUOZUHZUPZWMUADUJUDDAWTUDUBUCDTEFGHIJKLMNPAUNWSWSDEFGIJ
    KLMNPAUNDEFGIJKLMNPABDEFGIJKLMNPQURUQWSUSWSUTVAAHUNBUOZUHZWSCUOZUHZUHDO
    AXCXEDAUNXBXBDEFGIJKLMNPABDEFGIJKLMNPQUQXBUSXBUTVAAWSXDUNCUHDEFGIJKLMNP
    AUNCCDEFGIJKLMNPRCUSCUTVAUNCVBUNCVCVAVHVDVEAWPDUFZXAUGZUGZWMBWPUFZCWPUF
    ZUGZUAWPDAXFXAVFWJWPVGZWMXKVRXHXLWKXIWLXJUABUDVIUACUDVIVJVKXHXIXJXHBCUD
    UCDTHOABDUFXGQVLACDUFXGRVLZXHWOTWTUPZWQTWTUPZXHBCUBTHOAXGTATVSXFXATXFTV
    SWRTWTVMVNVNVOXAXNXOUMAXFWOWQTWTVPVQVTZWAXHBCUDUCDTHOXMABUNVGWHXGSVLXPW
    BWCWDWEAWJDUFZWMUGZUGZWJWNDEFGIJKLMNADIUFXRPVLAXQWMVFXSBCWJAXQWKWLWFAXQ
    WKWLWGVHWIWE $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d n p $.  $d n q $.
    $d n r $.  $d p q $.  $d p r $.
    mnuprd.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l C_
      n
  /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnuprd.h2 $e |- ( ph -> U e. M ) $.
    mnuprd.h3 $e |- ( ph -> A e. U ) $.
    mnuprd.h4 $e |- ( ph -> B e. U ) $.
    $( Minimal universes are closed under pairing.  (Contributed by Rohan
       Ridenour, 13-Aug-2023.) $)
    mnuprd $p |- ( ph -> { A , B } e. U ) $=
    ( c0 cpr wcel adantr wceq wa simpr 0ss eqsstrdi ssidd mnuprssd csn eqid
    wn mnuprdlem4 pm2.61dan ) ABQUAZBCRDSAUMUBZBCCDEFGHIJKLMADHSZUMNTACDSZU
    MPTUNBQCAUMUCCUDUEUNCUFUGAUMUJZUBBCDEFGQBUHRQUHCUHRRZHIJKLMURUIAUOUQNTA
    BDSUQOTAUPUQPTAUQUCUKUL $.
  $}

  ${
    $d A a $.  $d A i $.  $d A u $.  $d A v $.  $d A w $.  $d U a $.
    $d U i $.  $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.
    $d U q $.  $d U r $.  $d U u $.  $d U v $.  $d U w $.  $d a i $.
    $d a ph $.  $d a u $.  $d a v $.  $d a w $.  $d i k $.  $d i l $.
    $d i m $.  $d i n $.  $d i p $.  $d i ph $.  $d i q $.  $d i r $.
    $d i u $.  $d i v $.  $d i w $.  $d k l $.  $d k m $.  $d k n $.
    $d k p $.  $d k q $.  $d k r $.  $d k u $.  $d k v $.  $d k w $.
    $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.  $d l u $.
    $d l v $.  $d l w $.  $d m n $.  $d m p $.  $d m q $.  $d m r $.
    $d m u $.  $d m v $.  $d m w $.  $d n p $.  $d n q $.  $d n r $.
    $d n u $.  $d n v $.  $d n w $.  $d p q $.  $d p r $.  $d p u $.
    $d p v $.  $d p w $.  $d ph v $.  $d ph w $.  $d q v $.  $d q w $.
    $d r u $.  $d r w $.  $d u w $.  $d v w $.
    mnuunid.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnuunid.h2 $e |- ( ph -> U e. M ) $.
    mnuunid.h3 $e |- ( ph -> A e. U ) $.
    $( Minimal universes are closed under union.  (Contributed by Rohan
       Ridenour, 13-Aug-2023.) $)
    mnuunid $p |- ( ph -> U. A e. U ) $=
    ( va vi cv wcel wss wi vv vu vw cuni csn wrex wral snssd mnuop3d simprl
    wa weq wb sseq2 adantl elssuni rgen simprr eleq2 rexsng syl wceq sseq1d
    unieq anbi12d imbi12d anclb bitr4di imbi2d pm5.4 bitrdi ralbidv2 adantr
    mpbid sstr2 ral2imi mpsyl unissb sylibr rspcedvd rexlimddv mnuss2d ) AO
    BUDZCDEFGHIJKLMAPQZUAQZRZUABUEZUFZWDUBQZRZWIUDZUCQZSZUKZUBWGUFZTZPBUGZW
    COQZSZOCUFUCCABUCUAUBCPDEFWGGHIJKLMNABCNUHUIAWLCRZWQUKZUKZWSWCWLSZOWLCA
    WTWQUJOUCULWSXCUMXBWRWLWCUNUOXBWDWLSZPBUGZXCWDWCSZPBUGXBXCPBUGZXEXFPBWD
    BUPUQXBWQXGAWTWQURAWQXGUMXAAWPXCPBBAWDBRZWPTXHXHXCTZTXIAWPXIXHAWPXHXHXC
    UKZTXIAWHXHWOXJABCRZWHXHUMNWFXHUABCWEBWDUSUTVAAXKWOXJUMNWNXJUBBCWIBVBZW
    JXHWMXCWIBWDUSXLWKWCWLWIBVDVCVEUTVAVFXHXCVGVHVIXHXCVJVKVLVMVNXFXCXDPBWD
    WCWLVOVPVQPBWLVRVSVTWAWB $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d n p $.  $d n q $.
    $d n r $.  $d p q $.  $d p r $.
    mnuund.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l C_
      n
  /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnuund.h2 $e |- ( ph -> U e. M ) $.
    mnuund.h3 $e |- ( ph -> A e. U ) $.
    mnuund.h4 $e |- ( ph -> B e. U ) $.
    $( Minimal universes are closed under binary unions.  (Contributed by
       Rohan Ridenour, 13-Aug-2023.) $)
    mnuund $p |- ( ph -> ( A u. B ) e. U ) $=
    ( cpr cuni cun wcel wceq uniprg syl2anc mnuprd mnuunid eqeltrrd ) ABCQZ
    RZBCSZDABDTCDTUHUIUAOPBCDDUBUCAUGDEFGHIJKLMNABCDEFGHIJKLMNOPUDUEUF $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d n p $.  $d n q $.
    $d n r $.  $d p q $.  $d p r $.
    mnutrcld.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnutrcld.h2 $e |- ( ph -> U e. M ) $.
    mnutrcld.h3 $e |- ( ph -> A e. U ) $.
    mnutrcld.h4 $e |- ( ph -> B e. A ) $.
    $( Minimal universes contain the elements of their elements.
       (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    mnutrcld $p |- ( ph -> B e. U ) $=
    ( cuni mnuunid wcel wss elssuni syl mnussd ) ABQZCDEFGHIJKLMNABDEFGHIJK
    LMNORACBSCUDTPCBUAUBUC $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d U x $.  $d U y $.  $d k l $.  $d k m $.  $d k n $.
    $d k p $.  $d k q $.  $d k r $.  $d l m $.  $d l n $.  $d l p $.
    $d l q $.  $d l r $.  $d m n $.  $d m p $.  $d m q $.  $d m r $.
    $d n p $.  $d n q $.  $d n r $.  $d p q $.  $d p r $.  $d ph x $.
    $d ph y $.  $d x y $.
    mnutrd.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l C_
      n
  /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnutrd.h2 $e |- ( ph -> U e. M ) $.
    $( Minimal universes are transitive.  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    mnutrd $p |- ( ph -> Tr U ) $=
    ( vx.wal vy.tru wel cv wcel wa wi wal wtr adantr simprr simprl mnutrcld
    ex alrimivv dftr2 sylibr ) AMNOZNPZBQZRZMPZBQZSZNTMTBUAAUPMNAUMUOAUMRUK
    UNBCDEFGHIJKABFQUMLUBAUJULUCAUJULUDUEUFUGMBNUHUI $.
  $}

  ${
    $d A a $.  $d A i $.  $d A u $.  $d A v $.  $d F a $.  $d F i $.
    $d F u $.  $d F v $.  $d a i $.  $d a u $.  $d a v $.  $d a w $.
    $d i u $.  $d i v $.  $d i w $.  $d u w $.
    mnurndlem1.h1 $e |- ( ph -> F : A --> U ) $.
    mnurndlem1.h2 $e |- A e. _V $.
    mnurndlem1.h3 $e |- ( ph -> A. i e. A ( E. v e. ran ( a e. A |-> { a , { (
      F
  ` a ) , A } } ) i e. v -> E. u e. ran ( a e. A |-> { a , { ( F ` a ) , A } }
  ) ( i e. u /\ U. u C_ w ) ) ) $.
    $( Lemma for ~ mnurnd .  (Contributed by Rohan Ridenour,
       12-Aug-2023.) $)
    mnurndlem1 $p |- ( ph -> ran F C_ w ) $=
    ( cv wcel wral wss wa cpr wceq cvv wfn cfv ffnd cuni cmpt wrex wi prid1
    crn vex simpr eleqtrrid eqid prex a1i fveq2 preq1d preq12d rr-elrnmpt3d
    id adantl rspcime rgen ralim mpisyl wb rgenw eleq2 unieq sseq1d anbi12d
    rexrnmptw ax-mp wn simplrl prid2 elnotel elnelneq2d elpri orcomd fveq2d
    ord sylc simplrr cun unipr sseq1i unss bicomi simprbi fvex prss simplbi
    sylbi 3syl eqeltrd ex rexlimiva com12 ralimia syl fnfvrnss syl2anc ) AH
    BUAGMZHUBZCMZNZGBOZHUIXFPABFHJUCAXDEMZNZXIUDZXFPZQZEIBIMZXNHUBZBRZRZUEZ
    UIZUFZGBOZXHAXDDMZNZDXSUFZXTUGGBOYDGBOYALYDGBXDBNZYCDXDXEBRZRZXSYEYBYGS
    ZQXDYGYBXDYFGUJUHYEYHUKULYEIBXQXDYGXRTXRUMZYEUTYGTNYEXDYFUNUOXNXDSZXQYG
    SYEYJXNXDXPYFYJUTYJXOXEBXNXDHUPUQURVAUSVBVCYDXTGBVDVEXTXGGBXTYEXGXTXDXQ
    NZXQUDZXFPZQZIBUFZYEXGUGZXQTNZIBOXTYOVFYQIBXNXPUNVGXMYNIBXQEXRTYIXIXQSZ
    XJYKXLYMXIXQXDVHYRXKYLXFXIXQVIVJVKVLVMYNYPIBXNBNZYNQZYEXGYTYEQZXEXOXFUU
    AXDXNHUUAYKXDXPSZVNXDXNSZYSYKYMYEVOUUAXDXPBYTYEUKXPBNVNZUUABXPNUUDXOBKV
    PBXPVQVMUOVRYKUUBUUCYKUUCUUBXDXNXPVSVTWBWCWAUUAYMXPXFPZXOXFNZYSYKYMYEWD
    YMXNXPWEZXFPZUUEYLUUGXFXNXPIUJXOBUNWFWGUUHXNXFPZUUEUUIUUEQUUHXNXPXFWHWI
    WJWNUUEUUFBXFNZUUFUUJQUUEXOBXFXNHWKKWLWIWMWOWPWQWRWNWSWTXAGBXFHXBXC $.
  $}

  ${
    $d A a $.  $d A b $.  $d A i $.  $d A u $.  $d A v $.  $d A w $.
    $d F a $.  $d F b $.  $d F i $.  $d F u $.  $d F v $.  $d F w $.
    $d U a $.  $d U b $.  $d U i $.  $d U k $.  $d U l $.  $d U m $.
    $d U n $.  $d U p $.  $d U q $.  $d U r $.  $d U u $.  $d U v $.
    $d U w $.  $d a b $.  $d a i $.  $d a ph $.  $d a u $.  $d a v $.
    $d a w $.  $d b i $.  $d b ph $.  $d b u $.  $d b v $.  $d b w $.
    $d i k $.  $d i l $.  $d i m $.  $d i n $.  $d i p $.  $d i ph $.
    $d i q $.  $d i r $.  $d i u $.  $d i v $.  $d i w $.  $d k l $.
    $d k m $.  $d k n $.  $d k p $.  $d k q $.  $d k r $.  $d k u $.
    $d k v $.  $d k w $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.
    $d l r $.  $d l u $.  $d l v $.  $d l w $.  $d m n $.  $d m p $.
    $d m q $.  $d m r $.  $d m u $.  $d m v $.  $d m w $.  $d n p $.
    $d n q $.  $d n r $.  $d n u $.  $d n v $.  $d n w $.  $d p q $.
    $d p r $.  $d p u $.  $d p v $.  $d p w $.  $d ph v $.  $d ph w $.
    $d q v $.  $d q w $.  $d r u $.  $d r w $.  $d u w $.  $d v w $.
    mnurndlem2.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P
      l
  C_ n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\
  U. r C_ n ) ) ) ) } $.
    mnurndlem2.h2 $e |- ( ph -> U e. M ) $.
    mnurndlem2.h3 $e |- ( ph -> A e. U ) $.
    mnurndlem2.h4 $e |- ( ph -> F : A --> U ) $.
    mnurndlem2.h5 $e |- A e. _V $.
    $( Lemma for ~ mnurnd .  Deduction theorem input.  (Contributed by
       Rohan Ridenour, 13-Aug-2023.) $)
    mnurndlem2 $p |- ( ph -> ran F e. U ) $=
    ( va cv wcel vb vi vv vu vw crn cfv cpr cmpt wrex cuni wss wa wi adantr
    wral simpr mnutrcld ffvelcdmda mnuprd ralrimiva eqid rnmptss syl simprl
    mnuop3d wb sseq2 adantl wf simprr mnurndlem1 rspcedvd rexlimddv mnuss2d
    weq ) AUAGUFZCDEFHIJKLMNAUBSZUCSTUCRBRSZVSGUGZBUHZUHZUIZUFZUJVRUDSZTWEU
    KUESZULUMUDWDUJUNUBBUPZVQUASZULZUACUJUECABUEUCUDCUBDEFWDHIJKLMNOAWBCTZR
    BUPWDCULAWJRBAVSBTZUMZVSWACDEFHIJKLMACHTWKNUOZWLBVSCDEFHIJKLMWMABCTWKOU
    OZAWKUQURWLVTBCDEFHIJKLMWMABCVSGPUSWNUTUTVARBWBCWCWCVBVCVDVFAWFCTZWGUMZ
    UMZWIVQWFULZUAWFCAWOWGVEUAUEVPWIWRVGWQWHWFVQVHVIWQBUEUCUDCUBGRABCGVJWPP
    UOQAWOWGVKVLVMVNVO $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d n p $.  $d n q $.
    $d n r $.  $d p q $.  $d p r $.
    mnurnd.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l C_
      n
  /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnurnd.h2 $e |- ( ph -> U e. M ) $.
    mnurnd.h3 $e |- ( ph -> A e. U ) $.
    mnurnd.h4 $e |- ( ph -> F : A --> U ) $.
    $( Minimal universes contain ranges of functions from an element of the
       universe to the universe.  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    mnurnd $p |- ( ph -> ran F e. U ) $=
    ( cvv wcel c0 wf cif elexd iftrued eqeltrd mpbird 0ex elimel mnurndlem2
    feq2d ) ABQRZBSUAZCDEFGHIJKLMNAUKBCAUJBSABCOUBUCZOUDAUKCGTBCGTPAUKBCGUL
    UIUEBSQUFUGUH $.
  $}

  ${
    $d U k $.  $d U l $.  $d U m $.  $d U n $.  $d U p $.  $d U q $.
    $d U r $.  $d U x $.  $d U y $.  $d k l $.  $d k m $.  $d k n $.
    $d k p $.  $d k q $.  $d k r $.  $d l m $.  $d l n $.  $d l p $.
    $d l q $.  $d l r $.  $d m n $.  $d m p $.  $d m q $.  $d m r $.
    $d n p $.  $d n q $.  $d n r $.  $d p q $.  $d p r $.  $d ph x $.
    $d ph y $.  $d x y $.
    mnugrud.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    mnugrud.h2 $e |- ( ph -> U e. M ) $.
    $( Minimal universes are Grothendieck universes.  (Contributed by Rohan
       Ridenour, 13-Aug-2023.) $)
    mnugrud $p |- ( ph -> U e. Univ ) $=
    ( vx.wal vy.tru wcel cv wral wa adantr ralrimiva cgru wtr cpw cuni cmap
    cpr crn co w3a mnutrd simpr mnupwd ad2antrr mnuprd elmapi adantl mnurnd
    wf mnuunid 3jca wb elgrug syl mpbir2and ) ABUAOZBUBZMPZUCBOZVGNPZUFBOZN
    BQZVIUGZUDBOZNBVGUEUHZQZUIZMBQZABCDEFGHIJKLUJAVPMBAVGBOZRZVHVKVOVSVGBCD
    EFGHIJKABFOZVRLSAVRUKZULVSVJNBVSVIBOZRVGVIBCDEFGHIJKAVTVRWBLUMVSVRWBWAS
    VSWBUKUNTVSVMNVNVSVIVNOZRZVLBCDEFGHIJKAVTVRWCLUMZWDVGBCDEVIFGHIJKWEVSVR
    WCWASWCVGBVIURVSVIBVGUOUPUQUSTUTTAVTVEVFVQRVALMNBFVBVCVD $.
  $}

  ${
    $d F h $.  $d F i $.  $d F j $.  $d F u $.  $d F v $.  $d F w $.
    $d G a $.  $d G f $.  $d G h $.  $d G i $.  $d G j $.  $d G k $.
    $d G l $.  $d G m $.  $d G n $.  $d G p $.  $d G q $.  $d G r $.
    $d G u $.  $d G v $.  $d G w $.  $d G z $.  $d a ph $.  $d a z $.
    $d f h $.  $d f i $.  $d f j $.  $d f k $.  $d f l $.  $d f m $.
    $d f n $.  $d f p $.  $d f ph $.  $d f q $.  $d f r $.  $d f u $.
    $d f v $.  $d f w $.  $d f z $.  $d h i $.  $d h j $.  $d h ph $.
    $d h u $.  $d h v $.  $d h w $.  $d h z $.  $d i j $.  $d i k $.
    $d i l $.  $d i m $.  $d i n $.  $d i p $.  $d i ph $.  $d i q $.
    $d i r $.  $d i u $.  $d i v $.  $d i w $.  $d i z $.  $d j ph $.
    $d j u $.  $d j v $.  $d j w $.  $d j z $.  $d k l $.  $d k m $.
    $d k n $.  $d k p $.  $d k q $.  $d k r $.  $d k u $.  $d k v $.
    $d k w $.  $d k z $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.
    $d l r $.  $d l u $.  $d l v $.  $d l w $.  $d l z $.  $d m n $.
    $d m p $.  $d m q $.  $d m r $.  $d m u $.  $d m v $.  $d m w $.
    $d m z $.  $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n v $.
    $d n w $.  $d n z $.  $d p q $.  $d p r $.  $d p u $.  $d p v $.
    $d p w $.  $d p z $.  $d ph v $.  $d ph w $.  $d ph z $.  $d q v $.
    $d q w $.  $d q z $.  $d r u $.  $d r w $.  $d r z $.  $d u v $.
    $d u w $.  $d u z $.  $d v w $.  $d v z $.  $d w z $.
    grumnudlem.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P
      l
  C_ n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\
  U. r C_ n ) ) ) ) } $.
    grumnudlem.h2 $e |- ( ph -> G e. Univ ) $.
    grumnudlem.h3 $e |- F = ( { <. b , c >. | E. d ( U. d = c /\ d e. f /\ b e.
      d
  ) } i^i ( G X. G ) ) $.
    grumnudlem.h4 $e |- ( ( i e. G /\ h e. G ) -> ( i F h <-> E. j ( U. j = h
      /\
  j e. f /\ i e. j ) ) ) $.
    grumnudlem.h5 $e |- ( ( h e. ( F Coll z ) /\ ( U. j = h /\ j e. f /\ i e. j
      )
  ) -> E. u e. f ( i e. u /\ U. u e. ( F Coll z ) ) ) $.
    $( Lemma for ~ grumnud .  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    grumnudlem $p |- ( ph -> G e. M ) $=
    ( vw vv va wcel cv cpw wss wel wa wrex cuni wral wal cgru gruss syl3an1
    3expia alrimiv pwss sylibr ccoll cun wceq ssun1 simp3 sseqtrrid simp1l3
    w3a wex wbr simp1r weq simpr unieqd simpl eqtr4d adantll simpll3 simprd
    wi eqeltrd simpld eleqtrrd 3jca simpl2 rr-spce simp1l1 syl simp2 gruuni
    syl2anc rspcime wb simpl1 gruel 3ad2ant1 sylan rexbidva mpbird cpcoll2d
    syl3anc rexex cxp copab cin inss2 eqsstri a1i grucollcld syl2an2r mpbid
    adantr rexcom4 rexlimiva exlimiv sylbi elssuni ssun2 sstrdi sseqtrrd ex
    adantl anim2d reximdv sylc rexlimdv3a ralrimiva 3expa grupw gruun ismnu
    jca ) ALMUIZBUJZUKZLULZYTUFUJZULZFUJZUGUJZUIZUGDUMZUNZUGLUOUUDCUJZUIZUU
    IUPZUUBULZUNZCDUJZUOZWEZFYSUQZUNZUFLUOZDURZUNZBLUQZAUVABLAYSLUIZUNZUUAU
    UTUVDUHUJZYSULZUVELUIZWEZUHURUUAUVDUVHUHAUVCUVFUVGALUSUIZUVCUVFUVGUBYSU
    VELUTVAVBVCUHYSLVDVEUVDUUSDUVDUURUFYTYSKVFZUPZVGZLAUVCUUBUVLVHZUURAUVCU
    VMVMZUUCUUQUVNUVLYTUUBYTUVKVIAUVCUVMVJVKUVNUUPFYSUVNFBUMZUNZUUHUUOUGLUV
    PUUELUIZUUHVMZUVMUUJUUKUVJUIZUNZCUUNUOZUUOAUVCUVMUVOUVQUUHVLUVRGUJZUPZE
    UJZVHZUWBUUNUIZUUDUWBUIZVMZGVNZEUVJUOZUWAUVRUUDUWDKVOZEUVJUOUWJUVRFYSEK
    UVNUVOUVQUUHVPUVRUWKELUOZUWKEVNUVRUWLUWIELUOUVRUWIEUUEUPZLUVRUWDUWMVHZU
    NZUWHGUUELUWOGUGVQZUNZUWEUWFUWGUWNUWPUWEUVRUWNUWPUNZUWCUWMUWDUWRUWBUUEU
    WNUWPVRVSUWNUWPVTWAWBUWQUWBUUEUUNUWOUWPVRZUWQUUFUUGUVPUVQUUHUWNUWPWCZWD
    WFUWQUUDUUEUWBUWQUUFUUGUWTWGUWSWHWIUVPUVQUUHUWNWJWKUVRUVIUVQUWMLUIUVRAU
    VIAUVCUVMUVOUVQUUHWLZUBWMZUVPUVQUUHWNUUELWOWPWQUVRUWKUWIELUVRUUDLUIZUWD
    LUIZUWKUWIWRZUVPUVQUXCUUHUVPUVIUVCUVOUXCUVPAUVIAUVCUVMUVOWSUBWMAUVCUVMU
    VOWJZUVNUVOVRYSUUDLWTXFXAZUDXBXCXDUWKELXGWMXEUVRUWKUWIEUVJUVRUXCUWDUVJU
    IZUXDUXEUXGUVRUXHUNUVIUVJLUIZUXHUXDUVRUVIUXHUXBXQUVRAUXHUVCUXIUXAUVRUVC
    UXHUVPUVQUVCUUHUXFXAXQUVDYSKLAUVIUVCUBXQZKLLXHZULUVDKSUJZUPRUJVHUXLUUNU
    IQUJUXLUIVMSVNQRXIZUXKXJUXKUCUXMUXKXKXLXMAUVCVRXNZXOUVRUXHVRUVJUWDLWTXF
    UDXOXCXPUWJUWHEUVJUOZGVNUWAUWHEUVJGXRUXOUWAGUWHUWAEUVJUEXSXTYAWMUVMUVTU
    UMCUUNUVMUVSUULUUJUVMUVSUULUVMUVSUNUUKUVLUUBUVSUUKUVLULUVMUVSUUKUVKUVLU
    UKUVJYBUVKYTYCYDYGUVMUVSVTYEYFYHYIYJYKYLYQYMUVDUVIYTLUIZUVKLUIZUVLLUIUX
    JAUVIUVCUXPUBYSLYNXBAUVIUVCUXIUXQUBUXNUVJLWOXOYTUVKLYOXFWQVCYQYLAUVIYRU
    VBWRUBBUFUGCDLFHIJMUSNOPTUAYPWMXD $.
  $}

  ${
    $d G f $.  $d G h $.  $d G i $.  $d G j $.  $d G k $.  $d G l $.
    $d G m $.  $d G n $.  $d G p $.  $d G q $.  $d G r $.  $d G u $.
    $d G z $.  $d b c $.  $d b d $.  $d b f $.  $d b h $.  $d b i $.
    $d b j $.  $d b u $.  $d c d $.  $d c f $.  $d c h $.  $d c i $.
    $d c j $.  $d c u $.  $d d f $.  $d d h $.  $d d i $.  $d d j $.
    $d d u $.  $d f h $.  $d f i $.  $d f j $.  $d f k $.  $d f l $.
    $d f m $.  $d f n $.  $d f p $.  $d f ph $.  $d f q $.  $d f r $.
    $d f u $.  $d f z $.  $d h i $.  $d h j $.  $d h ph $.  $d h u $.
    $d h z $.  $d i j $.  $d i k $.  $d i l $.  $d i m $.  $d i n $.
    $d i p $.  $d i ph $.  $d i q $.  $d i r $.  $d i u $.  $d i z $.
    $d j ph $.  $d j u $.  $d j z $.  $d k l $.  $d k m $.  $d k n $.
    $d k p $.  $d k q $.  $d k r $.  $d k u $.  $d k z $.  $d l m $.
    $d l n $.  $d l p $.  $d l q $.  $d l r $.  $d l u $.  $d l z $.
    $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d m u $.  $d m z $.
    $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n z $.  $d p q $.
    $d p r $.  $d p u $.  $d p z $.  $d ph z $.  $d q z $.  $d r u $.
    $d r z $.  $d u z $.
    grumnud.h1 $e |- M = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $.
    grumnud.h2 $e |- ( ph -> G e. Univ ) $.
    $( Grothendieck universes are minimal universes.  (Contributed by Rohan
       Ridenour, 12-Aug-2023.) $)
    grumnud $p |- ( ph -> G e. M ) $=
    ( vu vj vd vc vb cv wcel wa vz cbvex4vw.vf vh vi cuni w3a wex copab cxp
    wceq cin eqid wbr wb brxp brin rbaib sylbir vex weq simpr unieqd simplr
    eqeq12d elequ1 adantl eleq12 adantlr 3anbi123d cbvexdvaw bitrdi simplr3
    braba ccoll eleqtrrd simplr1 eqtrd simpll eqeltrd jca simpr2 grumnudlem
    rspcime ) AUAMUBUCUDNBCDORZUEZPRZUJZWDUBRZSZQRZWDSZUFZOUGZQPUHZEEUIZUKZ
    EFGHIQPOJKLWPULUDRZESUCRZESTZWQWRWPUMZWQWRWNUMZNRZUEZWRUJZXBWHSZWQXBSZU
    FZNUGZWSWQWRWOUMZWTXAUNWQWREEUOWTXAXIWQWRWNWOUPUQURWMXHQWQWRPWNUDUSUCUS
    WJWQUJZWFWRUJZTZWLXGONXLONUTZTZWGXDWIXEWKXFXNWEXCWFWRXNWDXBXLXMVAVBXJXK
    XMVCVDXMWIXEUNXLONUBVEVFXJXMWKXFUNXKWJWQWDXBVGVHVIVJWNULVMVKWRUARWPVNZS
    ZXGTZWQMRZSZXRUEZXOSZTMXBWHXQMNUTZTZXSYAYCWQXBXRXDXEXFXPYBVLXQYBVAZVOYC
    XTWRXOYCXTXCWRYCXRXBYDVBXDXEXFXPYBVPVQXPXGYBVRVSVTXPXDXEXFWAWCWB $.
  $}

  ${
    $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.  $d k r $.
    $d k x $.  $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.
    $d l x $.  $d m n $.  $d m p $.  $d m q $.  $d m r $.  $d m x $.
    $d n p $.  $d n q $.  $d n r $.  $d n x $.  $d p q $.  $d p r $.
    $d p x $.  $d q x $.  $d r x $.
    $( The class of Grothendieck universes is equal to the class of minimal
       universes.  (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    grumnueq $p |- Univ = { k | A. l e. k ( ~P l C_ k /\ A. m E. n e. k ( ~P l
      C_
  n /\ A. p e. l ( E. q e. k ( p e. q /\ q e. m ) -> E. r e. m ( p e. r /\ U. r
  C_ n ) ) ) ) } $=
    ( vx.wal cgru cv cpw wss wcel wa wrex cuni wi wral wal id grumnud eqriv
    cab eqid mnugrud impbii ) HIGJZKZAJZLUHCJZLFJZEJZMULBJZMNEUIOUKDJZMUNPU
    JLNDUMOQFUGRNCUIOBSNGUIRAUCZHJZIMZUPUOMZUQABCUPUODEFGUOUDZUQTUAURUPABCU
    ODEFGUSURTUEUFUB $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  ZFC Set Theory plus the Tarski-Grothendieck Axiom
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Introduce the Tarski-Grothendieck Axiom
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( The Tarski-Grothendieck Axiom.  For every set ` x ` there is an
       inaccessible cardinal ` y ` such that ` y ` is not in ` x ` .  The
       addition of this axiom to ZFC set theory provides a framework for
       category theory, thus for all practical purposes giving us a
       complete foundation for "all of mathematics".  This version of the
       axiom is used by the Mizar project
       ( http://www.mizar.org/JFM/Axiomatics/tarski.html ).  Unlike the ZFC
       axioms, this axiom is very long when expressed in terms of primitive
       symbols (see ~ grothprim ).  An open problem is finding a shorter
       equivalent.  (Contributed by NM, 18-Mar-2007.) $)
    ax-groth $a |- E. y ( x e. y /\ A. z e. y ( A. w ( w C_ z -> w e. y ) /\ E.
      w
  e. y A. v ( v C_ z -> v e. w ) ) /\ A. z ( z C_ y -> ( z ~~ y \/ z e. y ) ) )
  $.
  $}

  ${
    $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( The Tarski-Grothendieck axiom using abbreviations.  (Contributed by
       NM, 22-Jun-2009.) $)
    axgroth5 $p |- E. y ( x e. y /\ A. z e. y ( ~P z C_ y /\ E. w e. y ~P z C_
      w
  ) /\ A. z e. ~P y ( z ~~ y \/ z e. y ) ) $=
    ( vv wel cv cpw wss wrex wa wral cen wbr wo w3a wex wi wal pwss anbi12i
    biid rexbii ralbii wcel df-ral velpw imbi1i albii bitri 3anbi123i exbii
    ax-groth mpbir ) ABFZCGZHZBGZIZUQDGZIZDURJZKZCURLZUPURMNCBFOZCURHZLZPZB
    QUOUTUPIDBFRDSZEGUPIEDFRESZDURJZKZCURLZUPURIZVERZCSZPZBQABCDEUMVHVQBUOU
    OVDVMVGVPUOUBVCVLCURUSVIVBVKDUPURTVAVJDUREUPUTTUCUAUDVGUPVFUEZVERZCSVPV
    ECVFUFVSVOCVRVNVECURUGUHUIUJUKULUN $.
  $}

  ${
    $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Alternate version of the Tarski-Grothendieck Axiom.  (Contributed by
       NM, 18-Mar-2007.) $)
    axgroth2 $p |- E. y ( x e. y /\ A. z e. y ( A. w ( w C_ z -> w e. y ) /\ E.
      w
  e. y A. v ( v C_ z -> v e. w ) ) /\ A. z ( z C_ y -> ( y ~<_ z \/ z e. y ) )
  ) $=
    ( wel cv wss wi wal wrex wa wral cdom wbr wo w3a wex cen ax-groth sbthb
    cvv ssdomg biantrurd bitrdi orbi1d pm5.74i albii 3anbi3i exbii mpbir
    elv ) ABFZDGCGZHDBFIDJEGUNHEDFIEJDBGZKLCUOMZUNUOHZUOUNNOZCBFZPZIZCJZQZB
    RUMUPUQUNUOSOZUSPZIZCJZQZBRABCDETVCVHBVBVGUMUPVAVFCUQUTVEUQURVDUSUQURUN
    UONOZURLVDUQVIURUQVIIBUNUOUBUCULUDUNUOUAUEUFUGUHUIUJUK $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Short primitive forms of the universe axiom
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d U f $.  $d U v $.  $d U w $.  $d f v $.  $d f z $.  $d i v $.
    $d o s $.  $d o u $.  $d o w $.  $d s w $.  $d t v $.  $d t z $.
    $d u v $.  $d v w $.  $d v z $.  $d w z $.
    $( Express the predicate on ` U ` in ~ ismnu using only primitives.
       (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    ismnuprim $p |- ( A. z e. U ( ~P z C_ U /\ A. f E. w e. U ( ~P z C_ w /\ A.
      i
  e. z ( E. v e. U ( i e. v /\ v e. f ) -> E. u e. f ( i e. u /\ U. u C_ w ) )
  ) ) <-> A. z ( z e. U -> A. f -. A. w ( w e. U -> -. A. v -. ( ( A. t ( t e.
  v -> t e. z ) -> -. ( v e. U -> -. v e. w ) ) -> -. A. i ( i e. z -> ( v e. U
  -> ( i e. v -> ( v e. f -> -. A. u ( u e. f -> ( i e. u -> -. A. o ( o e. u
  -> A. s ( s e. o -> s e. w ) ) ) ) ) ) ) ) ) ) ) ) $=
    ( cv wss wel wa wrex wi wal wn bitri bitr3i cpw cuni 19.28v r19.42v w3a
    wral wcel 19.26 jcab albii pwss anbi12i 3bitr4i wex 19.23v 3anass exbii
    ralcom4 df-rex bitr4i imbi1i anass df-ss df-an imbi12i biid expanduniss
    ralbii 3impexp expandan expandrexn imbi2i expandral expandrex ) AKZUAZH
    LZVPBKZLZICMZCFMZNZCHOZIDMZDKZUBVRLZNZDFKZOZPZIVOUFZNZBHOZFQNZVRHUGECME
    AMPEQZCKZHUGZCBMZRPRZPZIAMWQVTWADFMWDJDMGJMGBMPGQPJQZRPZPDQRZPZPZPZPIQZ
    RPRZCQZRPBQRZFQZAHWNVQWMNZFQXKVQWMFUCXLXJFXLVQWLNZBHOXJVQWLBHUDXMXIBHXM
    WPVOLZWQWRNZPZWQVTWAUEZWIPZIVOUFZNZCQZXIYAXPCQZXSCQZNZXMXPXSCUHYDVQVSNZ
    WKNXMYBYEYCWKXNWQPZXNWRPZNZCQYFCQZYGCQZNYBYEYFYGCUHXPYHCXNWQWRUIUJVQYIV
    SYJCVOHUKCVOVRUKULUMYCXRCQZIVOUFWKXRIVOCURYKWJIVOYKXQCUNZWIPWJXQWICUOYL
    WCWIYLWQWBNZCUNWCXQYMCWQVTWAUPUQWBCHUSUTVASVHTULVQVSWKVBSSXTXHCXPWTXSXG
    XNWOXOWSEWPVOVCWQWRVDVEXRXFIVOXRWQVTWAWIPZPZPXFWQVTWAWIVIYOXEWQYNXDVTWI
    XCWAWGXBDWHWDWDWFXAWDVFJWEVRGVGVJVKVLVLVLSVMVJUJTVNTUJTVM $.
  $}

  ${
    $d f i $.  $d f k $.  $d f l $.  $d f m $.  $d f n $.  $d f p $.
    $d f q $.  $d f r $.  $d f u $.  $d f v $.  $d f w $.  $d f y $.
    $d f z $.  $d i k $.  $d i l $.  $d i m $.  $d i n $.  $d i p $.
    $d i q $.  $d i r $.  $d i u $.  $d i v $.  $d i w $.  $d i y $.
    $d i z $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d k u $.  $d k v $.  $d k w $.  $d k y $.  $d k z $.
    $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.  $d l u $.
    $d l v $.  $d l w $.  $d l y $.  $d l z $.  $d m n $.  $d m p $.
    $d m q $.  $d m r $.  $d m u $.  $d m v $.  $d m w $.  $d m y $.
    $d m z $.  $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n v $.
    $d n w $.  $d n y $.  $d n z $.  $d o s $.  $d o u $.  $d o w $.
    $d p q $.  $d p r $.  $d p u $.  $d p v $.  $d p w $.  $d p y $.
    $d p z $.  $d q v $.  $d q w $.  $d q y $.  $d q z $.  $d r u $.
    $d r w $.  $d r y $.  $d r z $.  $d s w $.  $d t v $.  $d t z $.
    $d u v $.  $d u w $.  $d u y $.  $d u z $.  $d v w $.  $d v y $.
    $d v z $.  $d w y $.  $d w z $.  $d y z $.
    $( Express "every set is contained in a Grothendieck universe" using
       only primitives.  The right side (without the outermost universal
       quantifier) is proven as ~ rr-grothprim .  (Contributed by Rohan
       Ridenour, 13-Aug-2023.) $)
    rr-grothprimbi $p |- ( A. x E. y e. Univ x e. y <-> A. x -. A. y ( x e. y
      ->
  -. A. z ( z e. y -> A. f -. A. w ( w e. y -> -. A. v -. ( ( A. t ( t e. v ->
  t e. z ) -> -. ( v e. y -> -. v e. w ) ) -> -. A. i ( i e. z -> ( v e. y -> (
  i e. v -> ( v e. f -> -. A. u ( u e. f -> ( i e. u -> -. A. o ( o e. u -> A.
  s ( s e. o -> s e. w ) ) ) ) ) ) ) ) ) ) ) ) ) $=
    ( cgru wrex cv wcel wi wal wn wa wss vk vm vn vr vq vp vl wel wex ancom
    df-rex biid cpw cuni wb cvv grumnueq ismnu elv ismnuprim bitri expandan
    wral expandexn albii ) ABUHZBLMZVFCNZBNZODNZVIOGNZENZOVKVHOPGQVLVIOZVLV
    JORPRPJNZVHOVMVNVLOZVLHNZOZFNZVPOVNVROZKNZVROINZVTOWAVJOPIQPKQRPPFQRPPP
    PJQRPREQRPDQRHQPCQZRPZBQRZAVGVILOZVFSZBUIWDVFBLUKWFWCBWFVFWESWCRWEVFUJV
    FVFWEWBVFULWEVHUMZVITWGVJTVOVQSEVIMVSVRUNVJTSFVPMPJVHVCSDVIMHQSCVIVCZWB
    WEWHUOBCDEFHVIJUAUBUCLUPUDUEUFUGUAUBUCUDUEUFUGUQURUSCDEFGHIVIJKUTVAVBVA
    VDVAVE $.
  $}

  ${
    $d U f $.  $d U g $.  $d U i $.  $d U u $.  $d U v $.  $d U w $.
    $d f g $.  $d f i $.  $d f u $.  $d f v $.  $d f w $.  $d f z $.
    $d g i $.  $d g u $.  $d g v $.  $d g w $.  $d g z $.  $d i u $.
    $d i v $.  $d i w $.  $d i z $.  $d u w $.  $d v z $.  $d w z $.
    $( Express the predicate on ` U ` and ` z ` in ~ ismnu in a shorter
       form while avoiding complicated definitions.  (Contributed by Rohan
       Ridenour, 10-Oct-2024.) $)
    ismnushort $p |- ( A. f e. ~P U E. w e. U ( ~P z C_ ( U i^i w ) /\ ( z i^i
      U.
  f ) C_ U. ( f i^i ~P ~P w ) ) <-> ( ~P z C_ U /\ A. f E. w e. U ( ~P z C_ w
  /\ A. i e. z ( E. v e. U ( i e. v /\ v e. f ) -> E. u e. f ( i e. u /\ U. u
  C_ w ) ) ) ) ) $=
    ( cbvex4vw.vg cv cpw cin wss cuni wa wrex wral wcel wi wal wex wel wtru
    simpl reximi ralimi 0elpw a1i wceq biidd rspcdv mptru inss1 sstr2 rexex
    c0 mpi ax5e syl 4syl inex2 elpw mpbir unieq ineq2d ineq1 unieqd sseq12d
    anbi2d rexbidv rspcv ax-mp alrimiv inss2 an12 bicomi anbi2i bitri exbii
    vex df-rex eluni 3bitr4i w3a simp1 biimpri 3adant1 sseldd sylib elinel1
    elin elin2d elinel2 cvv elpwpw simprbi jca anim2i eximi sylibr biimtrid
    3expia ralrimiva anim12i sylg elequ2 rexeq imbi12d ralbidv cbvalvw nfa1
    nfv nfan elpwi sp ssin biimpi ex adantr simp3 simpl2 simprr simprl 3jca
    eximdv 3anass bitr4i mpbiran imim12d ralimdv imbi1i impexp albii df-ral
    mpd df-ss imbitrrdi anim12d reximdv 3impia 3com23 3expa sylan2 ralrimia
    syl3an2 impbii ) AIZJZFBIZKZLZUUFEIZMZKZUUKUUHJJZKZMZLZNZBFOZEFJZPZUUGF
    LZUUGUUHLZGCUAZCIZUUKQZNZCFOZGDUAZDIZMUUHLZNZDUUKOZRZGUUFPZNZBFOZESZNZU
    VAUVBUVRUVAUUJBFOZEUUTPZUVTUVBBFOZUVBUUSUVTEUUTUURUUJBFUUJUUQUCUDUEUWAU
    VTRUBUVTUVTEUOUUTUOUUTQUBFUFUGUBUUKUOUHNUVTUIUJUKUUJUVBBFUUJUUIFLUVBFUU
    HULUUGUUIFUMUPUDUWBUVBBTUVBUVBBFUNUVBBUQURUSUVAUVCUVDUVEHIZQZNZCFOZUVLD
    UWCOZRZGUUFPZNZBFOZHSUVRUVAUUJUUFFUWCKZMZKZUWLUUNKZMZLZNZBFOZUWKHUVAUWS
    HUWLUUTQZUVAUWSRUWTUWLFLFUWCULUWLFUWCFHVSUTVAVBUUSUWSEUWLUUTUUKUWLUHZUU
    RUWRBFUXAUUQUWQUUJUXAUUMUWNUUPUWPUXAUULUWMUUFUUKUWLVCVDUXAUUOUWOUUKUWLU
    UNVEVFVGVHVIVJVKVLUWRUWJBFUUJUVCUWQUWIUUJUUIUUHLUVCFUUHVMUUGUUIUUHUMUPU
    WQUWHGUUFUWFGIZUWMQZUWQUXBUUFQZNUWGUVEFQZUWENZCTUVDUVEUWLQZNZCTUWFUXCUX
    FUXHCUXFUVDUXEUWDNZNUXHUXEUVDUWDVNUXIUXGUVDUXGUXIUVEFUWCWJVOVPVQVRUWECF
    VTCUXBUWLWAWBUWQUXDUXCUWGUWQUXDUXCWCZUVIUVJUWOQZNZDTZUWGUXJUXBUWPQUXMUX
    JUWNUWPUXBUWQUXDUXCWDUXDUXCUXBUWNQZUWQUXNUXDUXCNUXBUUFUWMWJWEWFWGDUXBUW
    OWAWHUXMUVJUWCQZUVLNZDTUWGUXLUXPDUXLUVIUXOUVKNZNUXPUXKUXQUVIUXKUXOUVKUX
    KFUWCUVJUVJUWLUUNWIWKUXKUVJUUNQZUVKUVJUWLUUNWLUXRUVJWMQZUVKUVJUUHWNZWOU
    RWPWQUVIUXOUVKVNWHWRUVLDUWCVTWSURXAWTXBXCUDXDUVQUWKEHUUKUWCUHZUVPUWJBFU
    YAUVOUWIUVCUYAUVNUWHGUUFUYAUVHUWFUVMUWGUYAUVGUWECFUYAUVFUWDUVDEHCXEVHVI
    UVLDUUKUWCXFXGXHVHVIXIWSWPUVSUUSEUUTUVBUVREUVBEXKUVQEXJXLUUKUUTQUVSUUKF
    LZUUSUUKFXMUVBUVRUYBUUSUVRUVBUVQUYBUUSUVQEXNUVBUYBUVQUUSUVBUYBUVQUUSUVB
    UYBNZUVPUURBFUYCUVCUUJUVOUUQUVBUVCUUJRUYBUVBUVCUUJUVBUVCNUUJUUGFUUHXOXP
    XQXRUYCUVOUXBUULQZUXBUUPQZRZGUUFPZUUQUYCUVNUYFGUUFUYCUYDUVHUVMUYEUVBUYB
    UYDUVHUVBUYBUYDWCZUXEUVDUVFWCZCTZUVHUYHUVGCTZUYJUYHUYDUYKUVBUYBUYDXSCUX
    BUUKWAWHUYHUVGUYICUYHUVGUYIUYHUVGNZUXEUVDUVFUYLUUKFUVEUVBUYBUYDUVGXTUYH
    UVDUVFYAZWGUYHUVDUVFYBUYMYCXQYDYNUVHUXEUVGNZCTUYJUVGCFVTUYIUYNCUXEUVDUV
    FYEVRYFWSXAUVMUYERUYCUYEUVMUVIUVJUUOQZNZDTUVJUUKQZUVLNZDTUYEUVMUYPUYRDU
    YPUVIUYQUVKNZNUYRUYOUYSUVIUYOUYQUXRNUYSUVJUUKUUNWJUXRUVKUYQUXRUXSUVKDVS
    UXTYGVPVQVPUYQUVIUVKVNYFVRDUXBUUOWAUVLDUUKVTWBWEUGYHYIUXBUUMQZUYERZGSUX
    DUYFRZGSUUQUYGVUAVUBGVUAUXDUYDNZUYERVUBUYTVUCUYEUXBUUFUULWJYJUXDUYDUYEY
    KVQYLGUUMUUPYOUYFGUUFYMWBYPYQYRYSYTUUDUUAUUBUUCUUE $.
  $}

  ${
    $d f i $.  $d f k $.  $d f l $.  $d f m $.  $d f n $.  $d f p $.
    $d f q $.  $d f r $.  $d f u $.  $d f v $.  $d f w $.  $d f y $.
    $d f z $.  $d i k $.  $d i l $.  $d i m $.  $d i n $.  $d i p $.
    $d i q $.  $d i r $.  $d i u $.  $d i v $.  $d i w $.  $d i y $.
    $d i z $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d k u $.  $d k v $.  $d k w $.  $d k y $.  $d k z $.
    $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.  $d l u $.
    $d l v $.  $d l w $.  $d l y $.  $d l z $.  $d m n $.  $d m p $.
    $d m q $.  $d m r $.  $d m u $.  $d m v $.  $d m w $.  $d m y $.
    $d m z $.  $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n v $.
    $d n w $.  $d n y $.  $d n z $.  $d p q $.  $d p r $.  $d p u $.
    $d p v $.  $d p w $.  $d p y $.  $d p z $.  $d q v $.  $d q w $.
    $d q y $.  $d q z $.  $d r u $.  $d r w $.  $d r y $.  $d r z $.
    $d u w $.  $d u y $.  $d u z $.  $d v w $.  $d v y $.  $d v z $.
    $d w y $.  $d w z $.  $d y z $.
    $( Alternative definition of ` Univ ` using only simple defined
       symbols.  (Contributed by Rohan Ridenour, 10-Oct-2024.) $)
    dfuniv2 $p |- Univ = { y | A. z e. y A. f e. ~P y E. w e. y ( ~P z C_ ( y
      i^i
  w ) /\ ( z i^i U. f ) C_ U. ( f i^i ~P ~P w ) ) } $=
    ( vi vv vu vk vm vn cv cpw cin wss cuni wa wrex wral cgru wel vr vq wal
    vp vl wcel wi wb cvv grumnueq ismnu elv ismnushort ralbii bitr4i eqabi
    ) BKZLZAKZCKZMNUQDKZOMVAUTLLMONPCUSQDUSLRZBUSRZASUSSUFZURUSNURUTNEFTFDT
    PFUSQEGTGKOUTNPGVAQUGEUQRPCUSQDUCPZBUSRZVCVDVFUHABCFGDUSEHIJSUIUAUBUDUE
    HIJUAUBUDUEUJUKULVBVEBUSBCFGDUSEUMUNUOUP $.
  $}

  ${
    $d f w $.  $d f y $.  $d f z $.  $d w y $.  $d w z $.  $d y z $.
    $( Express "every set is contained in a Grothendieck universe" in a
       short form while avoiding complicated definitions.  (Contributed by
       Rohan Ridenour, 8-Oct-2024.) $)
    rr-grothshortbi $p |- ( A. x E. y e. Univ x e. y <-> A. x E. y ( x e. y /\
      A.
  z e. y A. f e. ~P y E. w e. y ( ~P z C_ ( y i^i w ) /\ ( z i^i U. f ) C_ U. (
  f i^i ~P ~P w ) ) ) ) $=
    ( wel cgru wrex cv cpw cin wss cuni wa wral wcel df-rex exancom dfuniv2
    wex eqabri anbi2i exbii 3bitri albii ) ABFZBGHZUFCIZJBIZDIZKLUHEIZMKUKU
    JJJKMLNDUIHEUIJOCUIOZNZBTZAUGUIGPZUFNBTUFUONZBTUNUFBGQUOUFBRUPUMBUOULUF
    ULBGBCDESUAUBUCUDUE $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Derive the Power Set, Infinity and Choice Axioms
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Derive the Axiom of Power Sets ~ ax-pow from the Tarski-Grothendieck
       axiom ~ ax-groth .  That it follows is mentioned by Bob Solovay at
       https://fomarchive.ugent.be/2008-March/012783.html .  Note that
       ~ ax-pow is not used by the proof.  (Contributed by G&eacute;rard
       Lang, 22-Jun-2009.)  (New usage is discouraged.) $)
    grothpw $p |- E. y A. z ( A. w ( w e. z -> w e. x ) -> z e. y ) $=
    ( cv cpw cvv wcel wel wi wal wex wss wrex wa wral cen wbr wo w3a ralimi
    weq pweq sseq1d rspccv syl anim2i 3adant3 pm3.35 vex ssex 3syl axgroth5
    simpl exlimiiv axpweq mpbi ) AEZFZGHZDCIDAIJDKCBIZJCKBLABIZCEZFZBEZMZVD
    DEMDVENZOZCVEPZVCVEQRVASCVEFPZTZUTBVKVBVBUSVEMZJZOZVLUTVBVIVNVJVIVMVBVI
    VFCVEPVMVHVFCVEVFVGUNUAVFVLCURVECAUBVDUSVEVCURUCUDUEUFUGUHVBVLUIUSVEBUJ
    UKULABCDUMUOBURCDUPUQ $.
  $}

  ${
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Derive the Axiom of Power Sets from the Tarski-Grothendieck axiom
       ~ ax-groth .  Note that ~ ax-pow is not used by the proof.  Use
       ~ axpweq to obtain ~ ax-pow .  Use ~ pwex or ~ pwexg instead.
       (Contributed by G&eacute;rard Lang, 22-Jun-2009.)
       (New usage is discouraged.) $)
    grothpwex $p |- ~P x e. _V $=
    ( vy.tru vz vw cv wcel cpw wss wrex wa wral cen wbr wo w3a cvv wi simpl
    ralimi weq pweq sseq1d rspccv syl anim2i 3adant3 vex ssex 3syl axgroth5
    pm3.35 exlimiiv ) AEZBEZFZCEZGZUNHZUQDEHDUNIZJZCUNKZUPUNLMUPUNFNCUNGKZO
    ZUMGZPFZBVCUOUOVDUNHZQZJZVFVEUOVAVHVBVAVGUOVAURCUNKVGUTURCUNURUSRSURVFC
    UMUNCATUQVDUNUPUMUAUBUCUDUEUFUOVFUKVDUNBUGUHUIABCDUJUL $.
  $}

  ${
    $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( The Tarski-Grothendieck axiom using abbreviations.  This version is
       called Tarski's axiom: given a set ` x ` , there exists a set ` y `
       containing ` x ` , the subsets of the members of ` y ` , the power
       sets of the members of ` y ` , and the subsets of ` y ` of
       cardinality less than that of ` y ` .  (Contributed by NM,
       21-Jun-2009.) $)
    axgroth6 $p |- E. y ( x e. y /\ A. z e. y ( ~P z C_ y /\ ~P z e. y ) /\ A.
      z
  e. ~P y ( z ~< y -> z e. y ) ) $=
    ( vw vv wel cv cpw wss wcel wa wral wbr wi w3a wex wb wceq pweq sylbi
    csdm wrex cen wo axgroth5 biid sseq1d cbvralvw ssid sseq2 rspcev rspccv
    mpan2 pwss vpwex sseq1 eleq1 imbi12d spcv syl6 rexlimdv impbid2 ralbidv
    wal pm5.32i r19.26 3bitr4i wn cdom impexp cvv ssdomg elv pm4.71i imbi1i
    velpw brsdom bitri imbi2i 3bitr4ri pm5.74ri pm4.64 bitrdi ralbiia exbii
    3anbi123i mpbir ) ABFZCGZHZBGZIZWJWKJZKCWKLZWIWKUAMZCBFZNZCWKHZLZOZBPWH
    WLWJDGZIZDWKUBZKCWKLZWIWKUCMZWPUDZCWRLZOZBPABCDUEWTXHBWHWHWNXDWSXGWHUFW
    LCWKLZWMCWKLZKXIXCCWKLZKWNXDXIXJXKXIEGZHZWKIZEWKLZXJXKQWLXNCWKEWIXLRWJX
    MWKWIXLSUGUHXOWMXCCWKXOWMXCWMWJWJIZXCWJUIXBXPDWJWKXAWJWJUJUKUMXOXBWMDWK
    XODBFXAHZWKIZXBWMNZXNXREXAWKXLXARXMXQWKXLXASUGULXRXLXAIZEBFZNZEVDXSEXAW
    KUNYBXSEWJCUOXLWJRXTXBYAWMXLWJXAUPXLWJWKUQURUSTUTVAVBVCTVEWLWMCWKVFWLXC
    CWKVFVGWQXFCWRWIWRJWIWKIZWQXFQCWKVPYCWQXEVHZWPNZXFYCWQYEYCWIWKVIMZKZYEN
    YCYFYENZNYCYENYCWQNYCYFYEVJYCYGYEYCYFYCYFNBWIWKVKVLVMVNVOWQYHYCWQYFYDKZ
    WPNYHWOYIWPWIWKVQVOYFYDWPVJVRVSVTWAXEWPWBWCTWDWFWEWG $.
  $}

  ${
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( The Tarski-Grothendieck Axiom implies the Axiom of Infinity (in the
       form of ~ omex ).  Note that our proof depends on neither the Axiom
       of Infinity nor Regularity.  (Contributed by Mario Carneiro,
       19-Apr-2013.)  Use ~ omex instead.  (New usage is discouraged.) $)
    grothomex $p |- _om e. _V $=
    ( vy.tru vz vw vx.wal com cr1 cvv wcel con0 wss mp2an c0 cv cpw wral wa
    cfv wceq wi eleq1d cima cres wf1 wf1o r111 omsson f1ores f1of1 wel wrex
    ax-mp wfn r1fnon fvelimab csuc fveq2 weq r10 eleq1i biranri pweq rspccv
    nnon r1suc syl biimprcd syl6 com3r adantld finds2 eleq1 biimpd rexlimiv
    syl9 sylbi com12 ssrdv vex ssex wex 0ex anbi1d exbidv csdm wbr axgroth6
    wb w3a simpr ralimi anim2i 3adant3 eximii vtocl exlimiiv f1dmex ) EFEUA
    ZFEUBZUCZWQGHZEGHEWQWRUDZWSIGFUCEIJZXAUEUFIGEFUGKEWQWRUHUKLAMZHZBMZNZXC
    HZBXCOZPZWTAXIWQXCJWTXICWQXCCMZWQHZXICAUIZXKDMZFQZXJRZDEUJZXIXLSZFIULXB
    XKXPWGUMUFDIEXJFUNKXOXQDEXMEHXIXNXCHZXOXLXRLFQZXCHZXJFQZXCHZXJUOZFQZXCH
    ZXIDCXMLRZXNXSXCXMLFUPTDCUQXNYAXCXMXJFUPTXMYCRXNYDXCXMYCFUPTXTXDXHXSLXC
    URUSUTXJEHZXHYBYESXDXHYBYGYEXHYBYANZXCHZYGYESXGYIBYAXCXEYARXFYHXCXEYAVA
    TVBYGYEYIYGYDYHXCYGXJIHYDYHRXJVCXJVDVETVFVGVHVIVJXOXRXLXNXJXCVKVLVNVMVO
    VPVQWQXCAVRVSVEDAUIZXHPZAVTXIAVTDLWAYFYKXIAYFYJXDXHXMLXCVKWBWCYJXFXCJZX
    GPZBXCOZXEXCWDWEBAUISBXCNOZWHYKADABWFYJYNYKYOYNXHYJYMXGBXCYLXGWIWJWKWLW
    MWNWOEWQGWRWPK $.
  $}

  ${
    $d u x $.  $d u y $.  $d x y $.
    $( The Tarski-Grothendieck Axiom implies the Axiom of Choice (in the
       form of ~ cardeqv ).  This can be put in a more conventional form
       via ~ ween and ~ dfac8 .  Note that the mere existence of strongly
       inaccessible cardinals doesn't imply AC, but rather the particular
       form of the Tarski-Grothendieck axiom (see
       https://fomarchive.ugent.be/2008-March/012783.html ).  (Contributed
       by Mario Carneiro, 19-Apr-2013.)  (New usage is discouraged.) $)
    grothac $p |- dom card = _V $=
    ( vy.tru vu vx.wal ccrd cdm cvv cv wcel cpw wss wa wral csdm wbr wi w3a
    crab cdom vex syl2im weq pweq sseq1d eleq1d anbi12d rspcva simpld rabss
    biimpri canth2 sdomdom ax-mp ssdomg elv domtr sylancr tskwe mpan numdom
    expcom 3impia axgroth6 exlimiiv 2th eqriv ) ADEZFAGZVFHZVGFHVGBGZHZCGZI
    ZVIJZVLVIHZKZCVILZVKVIMNZVKVIHOCVIIZLZPVHBVJVPVSVHVJVPKZVGIZVIJZVSVQCVR
    QVIJZVHVTWBWAVIHZVOWBWDKCVGVICAUAZVMWBVNWDWEVLWAVIVKVGUBZUCWEVLWAVIWFUD
    UEUFUGWCVSVQCVRVIUHUIWBVGVIRNZWCVIVFHZVHWBVGWARNZWAVIRNZWGVGWAMNWIVGASZ
    UJVGWAUKULWBWJOBWAVIFUMUNVGWAVIUOUPVIFHWCWHBSCVIFUQURWHWGVHVIVGUSUTTTVA
    ABCVBVCWKVDVE $.
  $}

  ${
    $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Alternate version of the Tarski-Grothendieck Axiom. ~ axcc is used
       to derive this version.  (Contributed by NM, 26-Mar-2007.) $)
    axgroth3 $p |- E. y ( x e. y /\ A. z e. y ( A. w ( w C_ z -> w e. y ) /\ E.
      w
  e. y A. v ( v C_ z -> v e. w ) ) /\ A. z ( z C_ y -> ( ( y \ z ) ~<_ z \/ z
  e. y ) ) ) $=
    ( wel cv wss wi wal wrex wa wral cdom wbr wo w3a wex wb wcel cdif sseq1
    axgroth2 cuni weq elequ1 imbi12d mpi reximi eluni2 sylibr adantl ralimi
    ssid spvv dfss3 ccrd cdm com cvv vex grothac eleqtrri c0 wne ne0i sylan
    dominf infdif2 orbi1d imbi2d albidv sylan2 pm5.32i df-3an 3bitr4i exbii
    mp3an12i mpbir ) ABFZDGCGZHDBFIDJZEGZWAHZEDFZIZEJZDBGZKZLZCWHMZWAWHHZWH
    WAUAWANOZCBFZPZIZCJZQZBRVTWKWLWHWANOZWNPZIZCJZQZBRABCDEUCWRXCBVTWKLZWQL
    XDXBLWRXCXDWQXBWKVTWHWHUDZHZWQXBSWKWAXETZCWHMXFWJXGCWHWIXGWBWICDFZDWHKX
    GWGXHDWHWGWAWAHZXHWAUNWFXIXHIECECUEWDXIWEXHWCWAWAUBECDUFUGUOUHUIDWAWHUJ
    UKULUMCWHXEUPUKVTXFLZWPXACXJWOWTWLXJWMWSWNWHUQURZTWAXKTXJUSWHNOZWMWSSWH
    UTXKBVAZVBVCWAUTXKCVAVBVCVTWHVDVEXFXLWHAGVFWHXMVHVGWHWAVIVRVJVKVLVMVNVT
    WKWQVOVTWKXBVOVPVQVS $.
  $}

  ${
    $d u v $.  $d u w $.  $d u x $.  $d u y $.  $d u z $.  $d v w $.
    $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.  $d w z $.
    $d x y $.  $d x z $.  $d y z $.
    $( Alternate version of the Tarski-Grothendieck Axiom. ~ ax-ac is used
       to derive this version.  (Contributed by NM, 16-Apr-2007.) $)
    axgroth4 $p |- E. y ( x e. y /\ A. z e. y E. v e. y A. w ( w C_ z -> w e. (
      y
  i^i v ) ) /\ A. z ( z C_ y -> ( ( y \ z ) ~<_ z \/ z e. y ) ) ) $=
    ( vu wel cv wss wi wal wrex wa wral cdif w3a wex weq anbi2i 3bitr2i wbr
    cdom wo cin axgroth3 elequ2 imbi2d albidv cbvrexvw r19.42v sseq1 elequ1
    wcel imbi12d cbvalvw 19.26 pm4.76 elin imbi2i bitr4i albii rexbii exbii
    ralbii 3anbi2i mpbi ) ABGZDHZCHZIZDBGZJZDKZFHZVIIZFDGZJZFKZDBHZLZMZCVSN
    ZVIVSIVSVIOVIUBUACBGUCJCKZPZBQVGVJVHVSEHZUDUMZJZDKZEVSLZCVSNZWCPZBQABCD
    FUEWDWKBWBWJVGWCWAWICVSWAVMVOFEGZJZFKZEVSLZMVMWNMZEVSLWIVTWOVMVRWNDVSED
    ERZVQWMFWQVPWLVODEFUFUGUHUISVMWNEVSUJWPWHEVSWPVMVJDEGZJZDKZMVLWSMZDKWHW
    NWTVMWMWSFDFDRVOVJWLWRVNVHVIUKFDEULUNUOSVLWSDUPXAWGDXAVJVKWRMZJWGVJVKWR
    UQWFXBVJVHVSWEURUSUTVATVBTVDVEVCVF $.
  $}

  ${
    $d g h $.  $d g u $.  $d g v $.  $d g w $.  $d h u $.  $d h v $.
    $d h w $.  $d u v $.  $d u w $.  $d v w $.
    $( Lemma for ~ grothprim .  Expand the membership of an unordered pair
       into primitives.  (Contributed by NM, 29-Mar-2007.) $)
    grothprimlem $p |- ( { u , v } e. w <-> E. g ( g e. w /\ A. h ( h e. g <->
      (
  h = u \/ h = v ) ) ) ) $=
    ( cv cpr wcel weq wo cab wel wb wal wa wex dfpr2 eleq1i clabel bitri )
    CFZBFZGZAFZHECIEBIJZEKZUDHDALEDLUEMENODPUCUFUDEUAUBQRUEEUDDST $.
  $}

  ${
    $d g h $.  $d g t $.  $d g u $.  $d g v $.  $d g w $.  $d g x $.
    $d g y $.  $d g z $.  $d h t $.  $d h u $.  $d h v $.  $d h w $.
    $d h x $.  $d h y $.  $d h z $.  $d t u $.  $d t v $.  $d t w $.
    $d t x $.  $d t y $.  $d t z $.  $d u v $.  $d u w $.  $d u x $.
    $d u y $.  $d u z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( The Tarski-Grothendieck Axiom ~ ax-groth expanded into set theory
       primitives using 163 symbols (allowing the defined symbols ` /\ ` ,
       ` \/ ` , ` <-> ` , and ` E. ` ).  An open problem is whether a
       shorter equivalent exists (when expanded to primitives).
       (Contributed by NM, 16-Apr-2007.) $)
    grothprim $p |- E. y ( x e. y /\ A. z ( ( z e. y -> E. v ( v e. y /\ A. w (
  A. u ( u e. w -> u e. z ) -> ( w e. y /\ w e. v ) ) ) ) /\ E. w ( ( w e. z ->
  w e. y ) -> ( A. v ( ( v e. z -> E. t A. u ( E. g ( g e. w /\ A. h ( h e. g
  <-> ( h = v \/ h = u ) ) ) -> u = t ) ) /\ ( v e. y -> ( v e. z \/ E. u ( u
  e. z /\ E. g ( g e. w /\ A. h ( h e. g <-> ( h = u \/ h = v ) ) ) ) ) ) ) \/
  z e. y ) ) ) ) $=
    ( wel cv wcel wi wal wrex wral wo wex wa bitri wss cin cdif wbr w3a weq
    cdom wb axgroth4 3anass df-ss imbi12i albii rexbii df-rex ralbii df-ral
    cpr wmo vex difexi disjdifr brdom6disj orbi1i 19.44v 19.35 grothprimlem
    elin bitr4i mobii dfmo wn eldif pm5.6 anbi12i 19.26 imbi2i exbii anbi2i
    mpbi ) ABJZDKZCKZUAZWBBKZEKZUBLZMZDNZEWEOZCWEPZWCWEUAZWEWCUCZWCUGUDZCBJ
    ZQZMZCNZUEZBRWAWOEBJZFDJFCJZMFNZDBJZDEJSZMZDNZSERZMZDCJXCMZECJZHDJZIHJZ
    IEUFZIFUFZQUHINSHRZFGUFMFNGRZMZWTXJXAXKXLXNXMQUHINSHRZSFRZQMZSENZWOQZMZ
    DRZSCNZSZBRABCDEUIWSYFBWSWAWKWRSZSYFWAWKWRUJYGYEWAYGXHCNZYDCNZSYEWKYHWR
    YIWKXGCWEPYHWJXGCWEWJXFEWEOXGWIXFEWEWHXEDWDXBWGXDFWBWCUKWBWEWFVHULUMUNX
    FEWEUOTUPXGCWEUQTWQYDCWQXIWFFKZURWBLZFUSZEWCPZYJWFURWBLZFWCOZEWMPZSZWOQ
    ZMZDRZYDWQXIDNZYRDRZMYTWLUUAWPUUBDWCWEUKWPYQDRZWOQUUBWNUUCWOEWMWCFDWEWC
    BUTVACUTWCWEVBVCVDYQWODVEVIULXIYRDVFVIYSYCDYRYBXIYQYAWOYQXQENZXTENZSYAY
    MUUDYPUUEYMXPEWCPUUDYLXPEWCYLXOFUSXPYKXOFDFEHIVGVJXOFGVKTUPXPEWCUQTYPWF
    WMLZYOMZENUUEYOEWMUQUUGXTEUUGWTXJVLSZXSMXTUUFUUHYOXSWFWEWCVMYOXRFWCOXSY
    NXRFWCDEFHIVGUNXRFWCUOTULWTXJXSVNTUMTVOXQXTEVPVIVDVQVRTUMVOXHYDCVPVIVST
    VRVT $.
  $}

  ${
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( The Tarski-Grothendieck Axiom, using abbreviations.  (Contributed by
       Mario Carneiro, 28-May-2013.) $)
    grothtsk $p |- U. Tarski = _V $=
    ( vw vx.wal vy.tru vz ctsk cuni cvv cv wcel wa wex cpw wss wrex cen wbr
    wral wo w3a mpbir axgroth5 wb eltskg elv anbi2i 3anass bitr4i exbii vex
    eluni 2th eqriv ) AEFZGAHZUMIZUNGIUOUNBHZIZUPEIZJZBKZUTUQCHZLZUPMVBDHMD
    UPNJCUPQZVAUPOPVAUPIRCUPLQZSZBKABCDUAUSVEBUSUQVCVDJZJVEURVFUQURVFUBBCDU
    PGUCUDUEUQVCVDUFUGUHTBUNEUJTAUIUKUL $.
  $}

  ${
    $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( An equivalent to the Tarski-Grothendieck Axiom: there is a proper
       class of inaccessible cardinals.  (Contributed by Mario Carneiro,
       9-Jun-2013.) $)
    inaprc $p |- Inacc e/ _V $=
    ( vx.wal vy.tru vz vw cina cvv cuni con0 wss wcel ssriv wel wrex eluni2
    cv ctsk wa ccrd sylan2 wb wnel wceq word cwina inawina ssorduni ordsson
    winaon syl mp2b vex grothtsk eleqtrri mpbi cfv c0 wne ne0i tskcard csdm
    wbr tsksdom adantl cdm tskwe2 adantr cardsdomel mpbid rspcev rexlimdvaa
    eleq2 syl2an2 mpi sylibr eqssi ssonprc ax-mp mpbir ) EFUAZEGZHUBZVTHEHI
    ZVTUCVTHIAEHAOZEJWCUDJWCHJWCUEWCUHUIKZEUFVTUGUJBHVTBOZHJZBCLZCEMZWEVTJW
    FBDLZDPMZWHWEPGZJWJWEFWKBUKULUMDWEPNUNWFWIWHDPDOZPJZWIQZWLRUOZEJZWFWEWO
    JZWHWIWMWLUPUQWPWLWEURWLUSSWFWNQWEWLUTVAZWQWNWRWFWEWLVBVCWNWFWLRVDJZWRW
    QTWMWSWIWLVEVFWEWLVGSVHWGWQCWOECOWOWEVKVIVLVJVMCWEENVNKVOWBVSWATWDEVPVQ
    VR $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Universe forms derived from inaccessible ordinals
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    inagrud.h1 $e |- ( ph -> I e. Inacc ) $.
    $( Inaccessible levels of the cumulative hierarchy are Grothendieck
       universes.  (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    inagrud $p |- ( ph -> ( R1 ` I ) e. Univ ) $=
    ( cr1 cfv ctsk wcel wtr cgru cina inatsk syl r1tr grutsk1 sylancl ) ABD
    EZFGZPHPIGABJGQCBKLBMPNO $.
  $}

  ${
    $d A x $.
    $( Assuming the Tarski-Grothendieck axiom, every ordinal is contained
       in an inaccessible ordinal.  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    inaex $p |- ( A e. On -> E. x e. Inacc A e. x ) $=
    ( con0 wcel cv cina csuc cdif cint wceq wa wss cwina inawina winaon syl
    ssriv onmindif c0 cvv mpan adantr simpr eleqtrrd wne difss sstri inaprc
    neli ssdif0 wi sucexg ssexg expcom biimtrrid mtoi onint sylancr eldifad
    neqned rspcime ) BCDZBAEZDAFBGZHZIZFVBVCVFJZKBVFVCVBBVFDZVGFCLVBVHAFCVC
    FDVCMDVCCDVCNVCOPQZFBRUAUBVBVGUCUDVBVFFVDVBVECLVESUEVFVEDVEFCFVDUFVIUGV
    BVESVBVESJZFTDZFTUHUIVJFVDLZVBVKFVDUJVBVDTDZVLVKUKBCULVLVMVKFVDTUMUNPUO
    UPUTVEUQURUSVA $.
  $}

  ${
    $d x y $.  $d x z $.  $d y z $.
    $( Assuming the Tarski-Grothendieck axiom, every set is contained in a
       Grothendieck universe.  (Contributed by Rohan Ridenour,
       13-Aug-2023.) $)
    gruex $p |- E. y e. Univ x e. y $=
    ( vz cv crnk cfv wcel cina wrex cgru con0 rankon inaex ax-mp cr1 simplr
    wa wceq wb syl cwina inawina winaon ad2antrr vex rankr1a simpr eleqtrrd
    mpbird simpl inagrud rspcime rexlimiva ) ADZEFZCDZGZCHIZUNBDZGZBJIZUOKG
    URUNLCUOMNUQVACHUPHGZUQQZUTBUPOFZJVCUSVDRZQZUNVDUSVFUNVDGZUQVBUQVEPVFUP
    KGZVGUQSVBVHUQVEVBUPUAGVHUPUBUPUCTUDUNUPAUEUFTUIVCVEUGUHVCUPVBUQUJUKULU
    MN $.
  $}

  ${
    $d f i $.  $d f k $.  $d f l $.  $d f m $.  $d f n $.  $d f p $.
    $d f q $.  $d f r $.  $d f u $.  $d f v $.  $d f w $.  $d f y $.
    $d f z $.  $d i k $.  $d i l $.  $d i m $.  $d i n $.  $d i p $.
    $d i q $.  $d i r $.  $d i u $.  $d i v $.  $d i w $.  $d i y $.
    $d i z $.  $d k l $.  $d k m $.  $d k n $.  $d k p $.  $d k q $.
    $d k r $.  $d k u $.  $d k v $.  $d k w $.  $d k y $.  $d k z $.
    $d l m $.  $d l n $.  $d l p $.  $d l q $.  $d l r $.  $d l u $.
    $d l v $.  $d l w $.  $d l y $.  $d l z $.  $d m n $.  $d m p $.
    $d m q $.  $d m r $.  $d m u $.  $d m v $.  $d m w $.  $d m y $.
    $d m z $.  $d n p $.  $d n q $.  $d n r $.  $d n u $.  $d n v $.
    $d n w $.  $d n y $.  $d n z $.  $d p q $.  $d p r $.  $d p u $.
    $d p v $.  $d p w $.  $d p y $.  $d p z $.  $d q v $.  $d q w $.
    $d q y $.  $d q z $.  $d r u $.  $d r w $.  $d r y $.  $d r z $.
    $d u w $.  $d u y $.  $d u z $.  $d v w $.  $d v y $.  $d v z $.
    $d w y $.  $d w z $.  $d x y $.  $d y z $.
    $( An equivalent of ~ ax-groth using only simple defined symbols.
       (Contributed by Rohan Ridenour, 13-Aug-2023.) $)
    rr-groth $p |- E. y ( x e. y /\ A. z e. y ( ~P z C_ y /\ A. f E. w e. y (
      ~P
  z C_ w /\ A. i e. z ( E. v e. y ( i e. v /\ v e. f ) -> E. u e. f ( i e. u /\
  U. u C_ w ) ) ) ) ) $=
    ( vk vm vn vr vq cv wcel cgru wrex wss wa wex vp vl cpw cuni wral gruex
    wi wal df-rex exancom cvv grumnueq ismnu elv anbi2i exbii 3bitri mpbi
    wb ) ANBNZOZBPQZVACNZUCZUTRVDDNZRHNZENZOVGGNZOSEUTQVFFNZOVIUDVERSFVHQUG
    HVCUESDUTQGUHSCUTUEZSZBTZABUFVBUTPOZVASBTVAVMSZBTVLVABPUIVMVABUJVNVKBVM
    VJVAVMVJUSBCDEFGUTHIJKPUKLMUAUBIJKLMUAUBULUMUNUOUPUQUR $.
  $}

  ${
    $d f i $.  $d f u $.  $d f v $.  $d f w $.  $d f y $.  $d f z $.
    $d i u $.  $d i v $.  $d i w $.  $d i y $.  $d i z $.  $d o s $.
    $d o u $.  $d o w $.  $d s w $.  $d t v $.  $d t z $.  $d u v $.
    $d u w $.  $d u y $.  $d u z $.  $d v w $.  $d v y $.  $d v z $.
    $d w y $.  $d w z $.  $d x y $.  $d y z $.
    $( An equivalent of ~ ax-groth using only primitives.  This uses only
       123 symbols, which is significantly less than the previous record of
       163 established by ~ grothprim (which uses some defined symbols, and
       requires 229 symbols if expanded to primitives).  (Contributed by
       Rohan Ridenour, 13-Aug-2023.) $)
    rr-grothprim $p |- -. A. y ( x e. y -> -. A. z ( z e. y -> A. f -. A. w ( w
  e. y -> -. A. v -. ( ( A. t ( t e. v -> t e. z ) -> -. ( v e. y -> -. v e. w
  ) ) -> -. A. i ( i e. z -> ( v e. y -> ( i e. v -> ( v e. f -> -. A. u ( u e.
  f -> ( i e. u -> -. A. o ( o e. u -> A. s ( s e. o -> s e. w ) ) ) ) ) ) ) )
  ) ) ) ) $=
    ( wel cv wcel wi wal wn cgru wrex gruex ax-gen rr-grothprimbi mpbi spi
    ) ABLZCMZBMZNDMZUGNGMZEMZNUIUFNOGPUJUGNZUJUHNQOQOJMZUFNUKULUJNUJHMZNFMZ
    UMNULUNNKMZUNNIMZUONUPUHNOIPOKPQOOFPQOOOOJPQOQEPQODPQHPOCPQOBPQZAUEBRSZ
    APUQAPURAABTUAABCDEFGHIJKUBUCUD $.
  $}

  ${
    $d f w $.  $d f y $.  $d f z $.  $d w y $.  $d w z $.  $d x y $.
    $d y z $.
    $( A shorter equivalent of ~ ax-groth than ~ rr-groth using a few more
       simple defined symbols.  (Contributed by Rohan Ridenour,
       8-Oct-2024.) $)
    rr-grothshort $p |- E. y ( x e. y /\ A. z e. y A. f e. ~P y E. w e. y ( ~P
      z
  C_ ( y i^i w ) /\ ( z i^i U. f ) C_ U. ( f i^i ~P ~P w ) ) ) $=
    ( wel cv cpw cin wss cuni wrex wral wex cgru wal ax-gen rr-grothshortbi
    wa gruex mpbi spi ) ABFZCGZHBGZDGZIJUDEGZKIUGUFHHIKJSDUELEUEHMCUEMSBNZA
    UCBOLZAPUHAPUIAABTQABCDERUAUB $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Tarski map function
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
$( A function whose value is the smallest Tarski class
     containing a particular set. $)
    $( Extend class definition to include the map whose value is the
       smallest Tarski class. $)
    ctskm $a class tarskiMap $.
  $}

  ${
    $d x y $.
    $( A function that maps a set ` x ` to the smallest Tarski class that
       contains the set.  (Contributed by FL, 30-Dec-2010.) $)
    df-tskm $a |- tarskiMap = ( x e. _V |-> |^| { y e. Tarski | x e. y } ) $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( Value of our tarski map.  (Contributed by FL, 30-Dec-2010.)
       (Revised by Mario Carneiro, 20-Sep-2014.) $)
    tskmval $p |- ( A e. V -> ( tarskiMap ` A ) = |^| { x e. Tarski | A e. x }
      )
  $=
    ( vy.tru wcel cvv ctsk crab cint ctskm cfv wceq elex wrex cuni grothtsk
    cv eleqtrrdi eluni2 sylib intexrab eleq1 rabbidv inteqd df-tskm syl2anc
    fvmptg ) BCEZBFEBAQZEZAGHZIZFEZBJKULLBCMZUHUJAGNZUMUHBGOZEUOUHBFUPUNPRA
    BGSTUJAGUATDBDQZUIEZAGHZIULFFJUQBLZUSUKUTURUJAGUQBUIUBUCUDDAUEUGUF $.
  $}

  ${
    $d A x $.
    $( The set ` A ` is an element of the smallest Tarski class that
       contains ` A ` .  CLASSES1 th. 5.  (Contributed by FL, 30-Dec-2010.)
       (Proof shortened by Mario Carneiro, 21-Sep-2014.) $)
    tskmid $p |- ( A e. V -> A e. ( tarskiMap ` A ) ) $=
    ( vx.wal wcel cv ctsk crab cint ctskm wi wral id rgenw elintrabg mpbiri
    cfv tskmval eleqtrrd ) ABDZAACEDZCFGHZAIPSAUADTTJZCFKUBCFTLMTCAFBNOCABQ
    R $.
  $}

  ${
    $d A x $.
    $( A Tarski class that contains ` A ` is a Tarski class.  (Contributed
       by FL, 17-Apr-2011.)  (Proof shortened by Mario Carneiro,
       21-Sep-2014.) $)
    tskmcl $p |- ( tarskiMap ` A ) e. Tarski $=
    ( vx.wal cvv wcel ctskm cfv ctsk cv crab cint tskmval wss c0 wne ssrab2
    wrex cuni id grothtsk eleqtrrdi eluni2 sylibr inttsk sylancr eqeltrd wn
    sylib rabn0 fvprc 0tsk eqeltrdi pm2.61i ) ACDZAEFZGDUMUNABHDZBGIZJZGBAC
    KUMUPGLUPMNZUQGDUOBGOUMUOBGPZURUMAGQZDUSUMACUTUMRSTBAGUAUGUOBGUHUBUPUCU
    DUEUMUFUNMGAEUIUJUKUL $.
  $}

  ${
    $d A x $.  $d B x $.
    $( Being a part of ` ( tarskiMap `` A ) ` .  (Contributed by FL,
       17-Apr-2011.)  (Proof shortened by Mario Carneiro, 20-Sep-2014.) $)
    sstskm $p |- ( A e. V -> ( B C_ ( tarskiMap ` A ) <-> A. x e. Tarski ( A e.
      x
  -> B C_ x ) ) ) $=
    ( wcel ctskm cfv wss cv ctsk wa cint wi wral crab tskmval df-rab inteqi
    cab wal eqtrdi sseq2d impexp albii ssintab df-ral 3bitr4i bitrdi ) BDEZ
    CBFGZHCAIZJEZBUKEZKZASZLZHZUMCUKHZMZAJNZUIUJUPCUIUJUMAJOZLUPABDPVAUOUMA
    JQRUAUBUNURMZATULUSMZATUQUTVBVCAULUMURUCUDUNACUEUSAJUFUGUH $.
  $}

  ${
    $d A x $.  $d B x $.
    $( Belonging to ` ( tarskiMap `` A ) ` .  (Contributed by FL,
       17-Apr-2011.)  (Proof shortened by Mario Carneiro, 21-Sep-2014.) $)
    eltskm $p |- ( A e. V -> ( B e. ( tarskiMap ` A ) <-> A. x e. Tarski ( A e.
      x
  -> B e. x ) ) ) $=
    ( wcel ctskm cfv ctsk crab cint wral tskmval eleq2d cvv elex a1i tskmid
    cv wi eleq2 tskmcl wceq imbi12d rspcv ax-mp syl5com elintrabg pm5.21ndd
    syl6 wb bitrd ) BDEZCBFGZEZCBARZEZAHIJZEZUPCUOEZSZAHKZULUMUQCABDLMULCNE
    ZURVAURVBSULCUQOPULVAUNVBULBUMEZVAUNBDQUMHEVAVCUNSZSBUAUTVDAUMHUOUMUBUP
    VCUSUNUOUMBTUOUMCTUCUDUEUFCUMOUIVBURVAUJSULUPACHNUGPUHUK $.
  $}

