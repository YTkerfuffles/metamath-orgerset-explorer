$(
###############################################################################
  BASIC STRUCTURES
###############################################################################
$)


$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Extensible structures
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Basic definitions
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Extensible structures as structures with components
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $( Extend class notation with the class of structures with components
       numbered below ` A ` . $)
    cstr $a class Struct $.
  $}

  ${
    $d f x $.
    $( Define a structure with components in ` M ... N ` .  This is not a
       requirement for groups, posets, etc., but it is a useful assumption
       for component extraction theorems.

       As mentioned in the section header, an "extensible structure should
       be implemented as a function (a set of ordered pairs)".  The current
       definition, however, is less restrictive: it allows for classes
       which contain the empty set ` (/) ` to be extensible structures.
       Because of ~ 0nelfun , such classes cannot be functions.  Without
       the empty set, however, a structure must be a function, see
       ~ structn0fun : ` F Struct X -> Fun ( F \ { (/) } ) ` .

       Allowing an extensible structure to contain the empty set ensures
       that expressions like ` { <. A , B >. , <. C , D >. } ` are
       structures without asserting or implying that ` A ` , ` B ` , ` C `
       and ` D ` are sets (if ` A ` or ` B ` is a proper class, then
       ` <. A , B >. = (/) ` , see ~ opprc ).  This is used critically in
       ~ strle1 , ~ strle2 , ~ strle3 and ~ strleun to avoid sethood
       hypotheses on the "payload" sets: without this, ~ ipsstr and
       theorems like it will have many sethood assumptions, and may not
       even be usable in the empty context.  Instead, the sethood
       assumption is deferred until it is actually needed, e.g.,
       ~ ipsbase , which requires that the base set be a set but not any of
       the other components.  Usually, a concrete structure like ` CCfld `
       does not contain the empty set, and therefore is a function, see
       ~ cnfldfun .  (Contributed by Mario Carneiro, 29-Aug-2015.) $)
    df-struct $a |- Struct = { <. f , x >. | ( x e. ( <_ i^i ( NN X. NN ) ) /\
  Fun ( f \ { (/) } ) /\ dom f C_ ( ... ` x ) ) } $.
  $}

  ${
    $d f x $.
    $( The structure relation is a relation.  (Contributed by Mario
       Carneiro, 29-Aug-2015.) $)
    brstruct $p |- Rel Struct $=
    ( vx.wal cbvex4vw.vf cv cle cn cxp cin wcel c0 csn cdif cdm cfz cfv wss
    wfun w3a cstr df-struct relopabi ) ACZDEEFGHBCZIJKPUBLUAMNOQBRAABST $.
  $}

  ${
    $d F f $.  $d F x $.  $d X f $.  $d X x $.  $d f x $.
    $( The property of being a structure with components in
       ` ( 1st `` X ) ... ( 2nd `` X ) ` .  (Contributed by Mario Carneiro,
       29-Aug-2015.) $)
    isstruct2 $p |- ( F Struct X <-> ( X e. ( <_ i^i ( NN X. NN ) ) /\ Fun ( F
      \
  { (/) } ) /\ dom F C_ ( ... ` X ) ) ) $=
    ( vx.wal cbvex4vw.vf cstr cvv wcel wa cle cdif wfun cdm cfz cfv wss w3a
    cn cun cfn wceq wbr cxp cin c0 csn brstruct brrelex12i ssun1 undif1 wfn
    sseqtrri simp2 funfnd c1st c2nd cop elinel2 1st2nd2 syl 3ad2ant1 fveq2d
    df-ov fzfi eqeltrri eqeltrdi difss dmss ax-mp simp3 sstrid fnfi syl2anc
    co ssfid p0ex unexg sylancl ssexg sylancr elex jca simpr eleq1d difeq1d
    cv simpl funeqd dmeqd sseq12d 3anbi123d df-struct brabga pm5.21nii ) AB
    EUAAFGZBFGZHBIQQUBZUCZGZAUDUEZJZKZALZBMNZOZPZABEUFUGXEWNWOXEAWTWSRZOXFF
    GZWNAAWSRXFAWSUHAWSUIUKXEWTSGZWSFGXGXEWTWTLZUJXISGXHXEWTWRXAXDULUMXEXCX
    IXEXCBUNNZBUONZUPZMNZSXEBXLMWRXABXLTZXDWRBWPGXNBIWPUQBQQURUSUTVAXJXKMVM
    XMSXJXKMVBXJXKVCVDVEXEXIXBXCWTAOXIXBOAWSVFWTAVGVHWRXAXDVIVJVNXIWTVKVLVO
    WTWSSFVPVQAXFFVRVSWRXAWOXDBWQVTUTWACWEZWQGZDWEZWSJZKZXQLZXOMNZOZPXEDABC
    EFFXQATZXOBTZHZXPWRXSXAYBXDYEXOBWQYCYDWBZWCYEXRWTYEXQAWSYCYDWFZWDWGYEXT
    XBYAXCYEXQAYGWHYEXOBMYFVAWIWJCDWKWLWM $.
  $}

  ${
    $( A structure is a set.  (Contributed by AV, 10-Nov-2021.) $)
    structex $p |- ( G Struct X -> G e. _V ) $=
    ( cstr brstruct brrelex1i ) ABCDE $.
  $}

  ${
    $( A structure without the empty set is a function.  (Contributed by
       AV, 13-Nov-2021.) $)
    structn0fun $p |- ( F Struct X -> Fun ( F \ { (/) } ) ) $=
    ( cstr wbr cle cn cxp cin wcel c0 csn cdif wfun cdm cfz cfv wss simp2bi
    isstruct2 ) ABCDBEFFGHIAJKLMANBOPQABSR $.
  $}

  ${
    $( The property of being a structure with components in ` M ... N ` .
       (Contributed by Mario Carneiro, 29-Aug-2015.) $)
    isstruct $p |- ( F Struct <. M , N >. <-> ( ( M e. NN /\ N e. NN /\ M <_ N
      )
  /\ Fun ( F \ { (/) } ) /\ dom F C_ ( M ... N ) ) ) $=
    ( cop cstr wbr cle cn cxp cin wcel c0 csn cdif wfun cdm cfz wss w3a wa
    cfv isstruct2 df-3an brinxp2 df-br 3bitr2i biid sseq2i 3anbi123i bitr4i
    co df-ov ) ABCDZEFUMGHHIJZKZALMNOZAPZUMQUAZRZSBHKZCHKZBCGFZSZUPUQBCQUKZ
    RZSAUMUBVCUOUPUPVEUSVCUTVATVBTBCUNFUOUTVAVBUCHHBCGUDBCUNUEUFUPUGVDURUQB
    CQULUHUIUJ $.
  $}

  ${
    $( Two ways to express the relational part of a structure.
       (Contributed by Mario Carneiro, 29-Aug-2015.) $)
    structcnvcnv $p |- ( F Struct X -> `' `' F = ( F \ { (/) } ) ) $=
    ( cstr wbr ccnv c0 csn cdif wss cin wceq wn cvv cxp 0nelxp cnvcnv inss2
    wcel eqsstri cnvss sseli mto disjsn mpbir wb cnvcnvss reldisj ax-mp a1i
    mpbi wrel wfun structn0fun funrel syl dfrel2 sylib difss mp2b eqsstrrdi
    eqssd ) ABCDZAEZEZAFGZHZVDVFIZVBVDVEJFKZVGVHFVDRZLVIFMMNZRMMOVDVJFVDAVJ
    JVJAPAVJQSUAUBVDFUCUDVDAIVHVGUEAUFVDVEAUGUHUJUIVBVFVFEZEZVDVBVFUKZVLVFK
    VBVFULVMABUMVFUNUOVFUPUQVFAIVKVCIVLVDIAVEURVFATVKVCTUSUTVA $.
  $}

  ${
    $( The converse of the converse of a structure is a function.  Closed
       form of ~ structfun .  (Contributed by AV, 12-Nov-2021.) $)
    structfung $p |- ( F Struct X -> Fun `' `' F ) $=
    ( cstr wbr ccnv wfun c0 csn cdif structn0fun structcnvcnv funeqd mpbird
    ) ABCDZAEEZFAGHIZFABJNOPABKLM $.
  $}

  ${
    structfun.h1 $e |- F Struct X $.
    $( Convert between two kinds of structure closure.  (Contributed by
       Mario Carneiro, 29-Aug-2015.)  (Proof shortened by AV,
       12-Nov-2021.) $)
    structfun $p |- Fun `' `' F $=
    ( cstr wbr ccnv wfun structfung ax-mp ) ABDEAFFGCABHI $.
  $}

  ${
    structfn.h1 $e |- F Struct <. M , N >. $.
    $( Convert between two kinds of structure closure.  (Contributed by
       Mario Carneiro, 29-Aug-2015.) $)
    structfn $p |- ( Fun `' `' F /\ dom F C_ ( 1 ... N ) ) $=
    ( ccnv wfun cdm c1 cfz co wss cop structfun cn wcel cle wbr mpbi simp1i
    w3a c0 csn cdif isstruct simp3i cuz cfv elnnuz fzss1 ax-mp sstri pm3.2i
    cstr ) AEEFAGZHCIJZKABCLZDMUNBCIJZUOBNOZCNOZBCPQZTZAUAUBUCFZUNUQKZAUPUM
    QVAVBVCTDABCUDRZUEBHUFUGOZUQUOKURVEURUSUTVAVBVCVDSSBUHRBHCUIUJUKUL $.
  $}

  ${
    strleun.h1 $e |- F Struct <. A , B >. $.
    strleun.h2 $e |- G Struct <. C , D >. $.
    strleun.h3 $e |- B < C $.
    $( Combine two structures into one.  (Contributed by Mario Carneiro,
       29-Aug-2015.) $)
    strleun $p |- ( F u. G ) Struct <. A , D >. $=
    ( wbr cn wcel cle w3a wfun cdm wss simp1i mp2an ax-mp cun cop cstr cdif
    c0 csn cfz co isstruct mpbi simp2i simp3i nnrei ltleii letri 3pm3.2i wa
    cin wceq pm3.2i difss dmss sstri ss2in clt fzdisj sseq0 difundir funeqi
    funun mpbir dmun cuz cfv nnzi eluz2 mpbir3an fzss2 fzss1 unssi eqsstri
    cz ) EFUAZADUBUCJAKLZDKLZADMJZNWCUEUFZUDZOZWCPZADUGUHZQWDWEWFWDBKLZABMJ
    ZWDWLWMNZEWGUDZOZEPZABUGUHZQZEABUBUCJWNWPWSNGEABUIUJZRZRZCKLZWECDMJZXCW
    EXDNZFWGUDZOZFPZCDUGUHZQZFCDUBUCJXEXGXJNHFCDUIUJZRZUKZACMJZXDWFWMBCMJZX
    NWDWLWMXAULBCBWDWLWMXAUKZUMZCXCWEXDXLRZUMZIUNZABCAXBUMZXQXSUOSZXCWEXDXL
    ULZACDYAXSDXMUMZUOSUPWIWOXFUAZOZWPXGUQWOPZXFPZURZUEUSZYFWPXGWNWPWSWTUKX
    EXGXJXKUKUTYIWRXIURZQZYKUEUSZYJYGWRQYHXIQYLYGWQWRWOEQYGWQQEWGVAWOEVBTWN
    WPWSWTULZVCYHXHXIXFFQYHXHQFWGVAXFFVBTXEXGXJXKULZVCYGWRYHXIVDSBCVEJYMIAB
    CDVFTYIYKVGSWOXFVJSWHYEEFWGVHVIVKWJWQXHUAWKEFVLWQXHWKWQWRWKYNDBVMVNLZWR
    WKQYPBWBLDWBLBDMJZBXPVODXMVOXOXDYQXTYCBCDXQXSYDUOSBDVPVQBADVRTVCXHXIWKY
    OCAVMVNLZXIWKQYRAWBLCWBLXNAXBVOCXRVOYBACVPVQCADVSTVCVTWAWCADUIVQ $.
  $}

  ${
    strle1.h1 $e |- I e. NN $.
    strle1.h2 $e |- A = I $.
    $( Make a structure from a singleton.  (Contributed by Mario Carneiro,
       29-Aug-2015.) $)
    strle1 $p |- { <. A , X >. } Struct <. I , I >. $=
    ( cop csn cstr wbr cn wcel cle w3a c0 cdif wfun cdm cfz wss cvv 3pm3.2i
    co nnrei leidi difss eqeltri funsng mpan funss mpsyl fun0 sneqd difeq1d
    opprc2 difid eqtrdi funeqd mpbiri pm2.61i dmsnopss sneqi wceq nnzi fzsn
    wn cz ax-mp eqtr4i sseqtri isstruct mpbir3an ) ACFZGZBBFHIBJKZVNBBLIZMV
    MNGZOZPZVMQZBBRUBZSVNVNVODDBBDUCUDUACTKZVRVQVMSWAVMPZVRVMVPUEAJKWAWBABJ
    EDUFACJTUGUHVQVMUIUJWAVEZVRNPUKWCVQNWCVQVPVPONWCVMVPVPWCVLNACUNULUMVPUO
    UPUQURUSVSAGZVTACUTWDBGZVTABEVABVFKVTWEVBBDVCBVDVGVHVIVMBBVJVK $.
  $}

  ${
    strle2.h1 $e |- I e. NN $.
    strle2.h2 $e |- A = I $.
    strle2.h3 $e |- I < J $.
    strle2.h4 $e |- J e. NN $.
    strle2.h5 $e |- B = J $.
    $( Make a structure from a pair.  (Contributed by Mario Carneiro,
       29-Aug-2015.) $)
    strle2 $p |- { <. A , X >. , <. B , Y >. } Struct <. I , J >. $=
    ( cop cpr csn cun cstr df-pr strle1 strleun eqbrtri ) AELZBFLZMUANZUBNZ
    OCDLPUAUBQCCDDUCUDACEGHRBDFJKRIST $.
  $}

  ${
    strle3.h1 $e |- I e. NN $.
    strle3.h2 $e |- A = I $.
    strle3.h3 $e |- I < J $.
    strle3.h4 $e |- J e. NN $.
    strle3.h5 $e |- B = J $.
    strle3.h6 $e |- J < K $.
    strle3.h7 $e |- K e. NN $.
    strle3.h8 $e |- C = K $.
    $( Make a structure from a triple.  (Contributed by Mario Carneiro,
       29-Aug-2015.) $)
    strle3 $p |- { <. A , X >. , <. B , Y >. , <. C , Z >. } Struct <. I , K >.
  $=
    ( cop ctp cpr csn cun cstr df-tp strle2 strle1 strleun eqbrtri ) AGRZBH
    RZCIRZSUIUJTZUKUAZUBDFRUCUIUJUKUDDEFFULUMABDEGHJKLMNUECFIPQUFOUGUH $.
  $}

  ${
    $d E a $.  $d E b $.  $d F b $.  $d W a $.  $d W b $.  $d a b $.
    $d a ps $.  $d a w $.  $d b ps $.  $d b w $.
    sbcie2s.h1 $e |- A = ( E ` W ) $.
    sbcie2s.h2 $e |- B = ( F ` W ) $.
    sbcie2s.h3 $e |- ( ( a = A /\ b = B ) -> ( ph <-> ps ) ) $.
    $( A special version of class substitution commonly used for
       structures.  (Contributed by Thierry Arnoux, 14-Mar-2019.)  (Revised
       by SN, 2-Mar-2025.) $)
    sbcie2s $p |- ( w = W -> ( [. ( E ` w ) / a ]. [. ( F ` w ) / b ]. ph <->
      ps
  ) ) $=
    ( cv wceq cfv fvex fveq2 eqtr4di eqeq2d wb biimpd a1i syl2and sbc2iedv
    wa wi ) ENZHOZABIUHFPZUHGPZJUHFQUHGQUIINZUJOZULCOZJNZUKOZUODOZABUAZUIUM
    UNUIUJCULUIUJHFPCUHHFRKSTUBUIUPUQUIUKDUOUIUKHGPDUHHGRLSTUBUNUQUFURUGUIM
    UCUDUE $.
  $}

  ${
    $d E a $.  $d E b $.  $d E c $.  $d F b $.  $d F c $.  $d G c $.
    $d W a $.  $d W b $.  $d W c $.  $d a b $.  $d a c $.  $d a ph $.
    $d a w $.  $d b c $.  $d b ph $.  $d b w $.  $d c ph $.  $d c w $.
    sbcie3s.h1 $e |- A = ( E ` W ) $.
    sbcie3s.h2 $e |- B = ( F ` W ) $.
    sbcie3s.h3 $e |- C = ( G ` W ) $.
    sbcie3s.h4 $e |- ( ( a = A /\ b = B /\ c = C ) -> ( ph <-> ps ) ) $.
    $( A special version of class substitution commonly used for
       structures.  (Contributed by Thierry Arnoux, 15-Mar-2019.) $)
    sbcie3s $p |- ( w = W -> ( [. ( E ` w ) / a ]. [. ( F ` w ) / b ]. [. ( G `
      w
  ) / c ]. ps <-> ph ) ) $=
    ( cv wceq cfv wsbc cvv fvexd wa wb simpllr fveq2 ad3antrrr eqtrd simplr
    eqtr4di simpr syl3anc bicomd sbcied ) ERZJSZBMUPITZUAZLUPHTZUAAKUPGTZUB
    UQUPGUCUQKRZVASZUDZUSALUTUBVDUPHUCVDLRZUTSZUDZBAMURUBVGUPIUCVGMRZURSZUD
    ZABVJVBCSVEDSVHFSABUEVJVBJGTZCVJVBVAVKUQVCVFVIUFUQVAVKSVCVFVIUPJGUGUHUI
    NUKVJVEJHTZDVJVEUTVLVDVFVIUJUQUTVLSVCVFVIUPJHUGUHUIOUKVJVHJITZFVJVHURVM
    VGVIULUQURVMSVCVFVIUPJIUGUHUIPUKQUMUNUOUOUO $.
  $}

  ${
    $d F m $.  $d F n $.  $d X m $.  $d X n $.  $d m n $.
    $( The domain of an extensible structure is finite.  (Contributed by
       Eric Schmidt, 29-Sep-2026.) $)
    dmstructfi $p |- ( F Struct X -> dom F e. Fin ) $=
    ( vm vn cstr wbr cv cop wceq cn wrex cdm cfn wcel cle cxp cfz rexlimdvw
    wss reximi cin c0 csn cdif wfun isstruct2 simp1bi wa elinxp simpl sylbi
    cfv syl breq2 biimpcd fzfi w3a isstruct simp3bi ssfi sylancr syl6 mpd
    co ) ABEFZBCGZDGZHZIZDJKZCJKZALZMNZVEBOJJPUANZVKVEVNAUBUCUDUEZVLBQULSAB
    UFUGVNVIVHONZUHZDJKZCJKVKCJJDBOUIVRVJCJVQVIDJVIVPUJTTUKUMVEVJVMCJVEVIVM
    DJVEVIAVHEFZVMVIVEVSBVHAEUNUOVSVFVGQVDZMNVLVTSZVMVFVGUPVSVFJNVGJNVFVGOF
    UQVOWAAVFVGURUSVTVLUTVAVBRRVC $.
  $}

  ${
    $d F m $.  $d F n $.  $d X m $.  $d X n $.  $d m n $.
    $( The domain of an extensible structure is a subset of ` NN ` .
       (Contributed by Eric Schmidt, 29-Sep-2026.) $)
    dmstructnn $p |- ( F Struct X -> dom F C_ NN ) $=
    ( vm vn cstr wbr cv cop wceq wrex wss cle wcel cfz reximi sylbi syl w3a
    cn rexlimdvw cdm cxp cin c0 csn cdif cfv isstruct2 simp1bi elinxp simpl
    wfun wa breq2 biimpcd co isstruct simp3bi simp11 fzssnn sstrd syl6 mpd
    ) ABEFZBCGZDGZHZIZDSJZCSJZAUAZSKZVDBLSSUBUCMZVJVDVMAUDUEUFULZVKBNUGKABU
    HUIVMVHVGLMZUMZDSJZCSJVJCSSDBLUJVQVICSVPVHDSVHVOUKOOPQVDVIVLCSVDVHVLDSV
    DVHAVGEFZVLVHVDVRBVGAEUNUOVRVKVEVFNUPZSVRVESMZVFSMZVEVFLFZRZVNVKVSKZAVE
    VFUQZURVRVTVSSKVRWCVNWDRVTWEVTWAWBVNWDUSPVEVFUTQVAVBTTVC $.
  $}

  ${
    $( The range of an extensible structure is finite.  (Contributed by
       Eric Schmidt, 29-Sep-2026.) $)
    rnstructfi $p |- ( F Struct X -> ran F e. Fin ) $=
    ( cstr wbr crn ccnv cdm cima cfn imadmrn rncnvcnv eqtri wfun structfung
    wcel dmcnvcnv dmstructfi eqeltrid imafi syl2anc eqeltrrid ) ABCDZAEZAFF
    ZUDGZHZIUFUDEUCUDJAKLUBUDMUEIOUFIOABNUBUEAGIAPABQRUDUESTUA $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Substitution of components
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $( Set components of a structure. $)
    csts $a class sSet $.
  $}

  ${
    $d e s $.
    $( Set a component of an extensible structure.  This function is useful
       for taking an existing structure and "overriding" one of its
       components.  For example, ~ df-ress adjusts the base set to match
       its second argument, which has the effect of making subgroups,
       subspaces, subrings etc. from the original structures.  Or
       ~ df-mgp , which takes a ring and overrides its addition operation
       with the multiplicative operation, so that we can consider the
       "multiplicative group" using group and monoid theorems, which expect
       the operation to be in the ` +g ` slot instead of the ` .r ` slot.
       (Contributed by Mario Carneiro, 1-Dec-2014.) $)
    df-sets $a |- sSet = ( s e. _V , e e. _V |-> ( ( s |` ( _V \ dom { e } ) )
      u.
  { e } ) ) $.
  $}

  ${
    $d e s $.
    $( The structure override operator is a proper operator.  (Contributed
       by Stefan O'Rear, 29-Jan-2015.) $)
    reldmsets $p |- Rel dom sSet $=
    ( v.vs ve cvv cv csn cdm cdif cres cun csts df-sets reldmmpo ) ACCBADCB
    DEZFGHMIJABKL $.
  $}

  ${
    $d A e $.  $d A s $.  $d S e $.  $d S s $.  $d e s $.
    $( Value of the structure replacement function.  (Contributed by Mario
       Carneiro, 30-Apr-2015.) $)
    setsvalg $p |- ( ( S e. V /\ A e. W ) -> ( S sSet A ) = ( ( S |` ( _V \ dom
      {
  A } ) ) u. { A } ) ) $=
    ( v.vs ve wcel cvv csts co csn cdm cdif cres cun wceq elex wa resexg cv
    adantr unexg sylancl simpl simpr sneqd difeq2d reseq12d uneq12d df-sets
    snex dmeqd ovmpoga mpd3an3 syl2an ) BCGBHGZAHGZBAIJBHAKZLZMZNZUROZPZADG
    BCQADQUPUQVBHGZVCUPUQRVAHGZURHGVDUPVEUQBUTHSUAAUKVAURHHUBUCEBAFHHETZHFT
    ZKZLZMZNZVHOVBIHVFBPZVGAPZRZVKVAVHURVNVFBVJUTVLVMUDVNVIUSHVNVHURVNVGAVL
    VMUEUFZULUGUHVOUIEFUJUMUNUO $.
  $}

  ${
    $( Value of the structure replacement function.  (Contributed by Mario
       Carneiro, 1-Dec-2014.)  (Revised by Mario Carneiro, 30-Apr-2015.) $)
    setsval $p |- ( ( S e. V /\ B e. W ) -> ( S sSet <. A , B >. ) = ( ( S |` (
  _V \ { A } ) ) u. { <. A , B >. } ) ) $=
    ( wcel cop csts co cvv csn cdm cdif cres cun wceq opex setsvalg dmsnopg
    mpan2 difeq2d reseq2d uneq1d sylan9eq ) CDFZBEFZCABGZHIZCJUGKZLZMZNZUIO
    ZCJAKZMZNZUIOUEUGJFUHUMPABQUGCDJRTUFULUPUIUFUKUOCUFUJUNJABESUAUBUCUD $.
  $}

  ${
    $( The value of the structure replacement function for its first
       argument is its second argument.  (Contributed by SO,
       12-Jul-2018.) $)
    fvsetsid $p |- ( ( F e. V /\ X e. W /\ Y e. U ) -> ( ( F sSet <. X , Y >. )
      `
  X ) = Y ) $=
    ( wcel w3a cop csts co cfv cvv csn cdif cres cun wceq setsval cdm simp2
    3adant2 fveq1d simp3 neldifsn cin dmres inss1 eqsstri sseli mto fsnunfv
    wn a1i syl3anc eqtrd ) BCGZEDGZFAGZHZEBEFIZJKZLEBMENOZPZVANQZLZFUTEVBVE
    UQUSVBVERUREFBCASUBUCUTURUSEVDTZGZUMZVFFRUQURUSUAUQURUSUDVIUTVHEVCGEMUE
    VGVCEVGVCBTZUFVCBVCUGVCVJUHUIUJUKUNVDDAEFULUOUP $.
  $}

  ${
    $( The structure replacement function is a function.  (Contributed by
       SO, 12-Jul-2018.) $)
    fsets $p |- ( ( ( F e. V /\ F : A --> B ) /\ X e. A /\ Y e. B ) -> ( F sSet
  <. X , Y >. ) : A --> B ) $=
    ( wcel wf wa w3a cop csts co cvv csn cdif cres cun feq1d mpbird wss wfn
    difss fssres mpan2 wceq ffn fnresdm syl reseq1d cin resres invdif eqtri
    reseq2i eqtr3di adantl fsnunf2 syl3an1 wb simp1l simp3 setsval syl2anc
    ) CDGZABCHZIZEAGZFBGZJZABCEFKZLMZHZABCNEOZPZQZVKORZHZVGAVNPZBVPHZVHVIVR
    VFVTVEVFVTVSBCVSQZHZVFVSAUAWBAVNUCABVSCUDUEVFVSBVPWAVFCAQZVOQZVPWAVFWCC
    VOVFCAUBWCCUFABCUGACUHUIUJWDCAVOUKZQWACAVOULWEVSCAVNUMUOUNUPSTUQABVPEFU
    RUSVJVEVIVMVRUTVEVFVHVIVAVGVHVIVBVEVIIABVLVQEFCDBVCSVDT $.
  $}

  ${
    $( The domain of a structure with replacement is the domain of the
       original structure extended by the index of the replacement.
       (Contributed by AV, 7-Jun-2021.) $)
    setsdm $p |- ( ( G e. V /\ E e. W ) -> dom ( G sSet <. I , E >. ) = ( dom G
  u. { I } ) ) $=
    ( wcel wa cop csts co cdm cvv csn cdif cres cun wceq a1i cin eqtrid
    opex sylan2 dmeqd dmun dmres dmsnopg adantl difeq2d ineq1d incom invdif
    setsvalg eqtri eqtrdi uneq12d undif1 3eqtrd ) BDFZAEFZGZBCAHZIJZKBLVAMZ
    KZNZOZVCPZKZBKZCMZNZVJPZVIVJPZUTVBVGUSURVALFZVBVGQVNUSCAUARVABDLULUBUCU
    TVHVFKZVDPVLVFVCUDUTVOVKVDVJUTVOVEVISZVKBVEUEUTVPLVJNZVISZVKUTVEVQVIUTV
    DVJLUSVDVJQURCAEUFUGZUHUIVRVIVQSVKVQVIUJVIVJUKUMUNTVSUOTVLVMQUTVIVJUPRU
    Q $.
  $}

  ${
    $( A structure with replacement is a function if the original structure
       is a function.  (Contributed by AV, 7-Jun-2021.) $)
    setsfun $p |- ( ( ( G e. V /\ Fun G ) /\ ( I e. U /\ E e. W ) ) -> Fun ( G
  sSet <. I , E >. ) ) $=
    ( wcel wfun wa cop csts cvv cdm cin c0 wceq adantl adantr ineq1i a1i co
    csn cdif cres cun funres funsng dmres in32 disjdifr 0in 3eqtri syl21anc
    eqtri funun wb opex setsvalg sylan2 funeqd mpbird ) CEGZCHZIZDAGBFGIZIZ
    CDBJZKUAZHZCLVGUBZMZUCZUDZVJUEZHZVFVMHZVJHZVMMZVKNZOPZVOVDVPVEVCVPVBVLC
    UFQRVEVQVDDBAFUGQVTVFVSVLCMZNZVKNZOVRWBVKCVLUHSWCVLVKNZWANOWANOVLWAVKUI
    WDOWAVKLUJSWAUKULUNTVMVJUOUMVDVIVOUPVEVDVHVNVCVBVGLGZVHVNPWEVCDBUQTVGCE
    LURUSUTRVA $.
  $}

  ${
    $( A structure with replacement without the empty set is a function if
       the original structure without the empty set is a function.  This
       variant of ~ setsfun is useful for proofs based on ~ isstruct2 which
       requires ` Fun ( F \ { (/) } ) ` for ` F ` to be an extensible
       structure.  (Contributed by AV, 7-Jun-2021.) $)
    setsfun0 $p |- ( ( ( G e. V /\ Fun ( G \ { (/) } ) ) /\ ( I e. U /\ E e. W
      )
  ) -> Fun ( ( G sSet <. I , E >. ) \ { (/) } ) ) $=
    ( wcel c0 csn cdif wfun wa cvv cdm cres cun cin wceq adantl a1i csts co
    cop funres adantr funsng dmres ineq1i in32 disjdifr 0in 3eqtri syl21anc
    eqtri funun difundir resdifcom wne elex anim12i sylibr disjsn2 disjdif2
    opnz 3syl uneq12d eqtrid funeqd mpbird wb opex setsvalg sylan2 difeq1d
    ) CEGZCHIZJZKZLZDAGZBFGZLZLZCDBUCZUAUBZVPJZKZCMWDIZNZJZOZWHPZVPJZKZWCWN
    VQWJOZWHPZKZWCWOKZWHKZWONZWIQZHRZWQVSWRWBVRWRVOWJVQUDSUEWBWSVSDBAFUFSXB
    WCXAWJVQNZQZWIQZHWTXDWIVQWJUGUHXEWJWIQZXCQHXCQHWJXCWIUIXFHXCWIMUJUHXCUK
    ULUNTWOWHUOUMWCWMWPWCWMWKVPJZWHVPJZPWPWKWHVPUPWCXGWOXHWHXGWORWCCWJVPUQT
    WCWDHURZWHVPQHRXHWHRWBXIVSWBDMGZBMGZLXIVTXJWAXKDAUSBFUSUTDBVDVASWDHVBWH
    VPVCVEVFVGVHVIVSWGWNVJWBVSWFWMVSWEWLVPVRVOWDMGZWEWLRXLVRDBVKTWDCEMVLVMV
    NVHUEVI $.
  $}

  ${
    setsn0fun.h1 $e |- ( ph -> S Struct X ) $.
    setsn0fun.h2 $e |- ( ph -> I e. U ) $.
    setsn0fun.h3 $e |- ( ph -> E e. W ) $.
    $( The value of the structure replacement function (without the empty
       set) is a function if the structure (without the empty set) is a
       function.  (Contributed by AV, 7-Jun-2021.)  (Revised by AV,
       16-Nov-2021.) $)
    setsn0fun $p |- ( ph -> Fun ( ( S sSet <. I , E >. ) \ { (/) } ) ) $=
    ( cstr wbr cop csts cdif wfun wi wa wcel cvv co c0 structn0fun structex
    csn setsfun0 sylanl1 expcom syl2anc com12 mpdan mpcom ) BGKLZABEDMNUAUB
    UEZOPZHUMBUNOPZAUOQBGUCAUMUPRZUOAECSZDFSZUQUOQIJUQURUSRZUOUMBTSUPUTUOBG
    UDCDBETFUFUGUHUIUJUKUL $.
  $}

  ${
    $( An extensible structure with a replaced slot is an extensible
       structure.  (Contributed by AV, 14-Nov-2021.) $)
    setsstruct2 $p |- ( ( ( G Struct X /\ E e. V /\ I e. NN ) /\ Y = <. if ( I
      <_
  ( 1st ` X ) , I , ( 1st ` X ) ) , if ( I <_ ( 2nd ` X ) , ( 2nd ` X ) , I )
  >. ) -> ( G sSet <. I , E >. ) Struct Y ) $=
    ( cstr wbr wcel cn w3a cfv cle wa cfz wss wi 3adant2 adantl sylbi co c0
    c1st cif c2nd cop wceq csts cxp cin csn cdif wfun cdm isstruct2 elin wb
    elxp6 eleq1 adantr simp3 simp1l ifcld nnred simp1r cr nnre anim12i min1
    ancomd max1 letrd df-br sylib opelxpd elind 3exp sylbid impcom 3ad2ant1
    syl imp cvv structex structn0fun jca simp2 setsfun0 syl12anc cun setsdm
    syl2anc fveq2 df-ov sseq2d df-3an cz nnz 3anim123i ssfzunsnext sseqtrdi
    eqtr4di sylan2 ex biimtrrid expd com12 eqsstrd syl3anbrc breq2 mpbird )
    BEGHZADIZCJIZKZFCEUCLZMHZCXPUDZCEUELZMHZXSCUDZUFZUGZNBCAUFUHUAZFGHZYDYB
    GHZXOYFYCXOYBMJJUIZUJZIZYDUBUKZULUMZYDUNZYBOLZPYFXLXNYIXMXLXNYIXLEYHIZB
    YJULUMZBUNZEOLZPZKZXNYIQZBEUOZYNYOYTYRYNEMIZEYGIZNZYTEMYGUPZUUCUUBYTUUC
    EXPXSUFZUGZXPJIZXSJIZNZNZUUBYTQEJJURZUUKUUBUUFMIZYTUUGUUBUUMUQUUJEUUFMU
    SUTUUJUUMYTQUUGUUJUUMXNYIUUJUUMXNKZMYGYBUUNXRYAMHYBMIUUNXRCYAUUNXRUUNXQ
    CXPJUUJUUMXNVAZUUHUUIUUMXNVBVCZVDUUNCUUOVDUUNYAUUNXTXSCJUUHUUIUUMXNVEUU
    OVCZVDUUNCVFIZXPVFIZNXRCMHUUNUUSUURUUJXNUUSUURNUUMUUJUUSXNUURUUHUUSUUIX
    PVGUTCVGZVHRVJCXPVIWAUUNUURXSVFIZNCYAMHUUNUVAUURUUJXNUVAUURNUUMUUJUVAXN
    UURUUIUVAUUHXSVGSUUTVHRVJCXSVKWAVLXRYAMVMVNUUNXRYAJJUUPUUQVOVPVQSVRTVST
    VTTWBRXOBWCIZYONZXNXMYKXLXMUVCXNXLUVBYOBEWDZBEWEWFVTXLXMXNVAXLXMXNWGZJA
    BCWCDWHWIXOYLYPCUKWJZYMXOUVBXMYLUVFUGXLXMUVBXNUVDVTUVEABCWCDWKWLXLXNUVF
    YMPZXMXLXNUVGXLYSXNUVGQZUUAYNYRUVHYOYNYRUVHYNUUDYRUVHQZUUEUUCUVIUUBUUCU
    UKUVIUULUUKYRYPXPXSOUAZPZUVHUUGYRUVKUQUUJUUGYQUVJYPUUGYQUUFOLUVJEUUFOWM
    XPXSOWNXBWOUTUUJUVKUVHQUUGUVKUUJUVHUVKUUJXNUVGUUJXNNUUHUUIXNKZUVKUVGUUH
    UUIXNWPUVKUVLUVGUVLUVKXPWQIZXSWQIZCWQIZKZUVGUUHUVMUUIUVNXNUVOXPWRXSWRCW
    RWSUVKUVPNUVFXRYAOUAYMYPCXPXSWTXRYAOWNXAXCXDXEXFXGSVRTSTWBRTWBRXHYDYBUO
    XIUTYCYEYFUQXOFYBYDGXJSXK $.
  $}

  ${
    $d E y $.  $d G y $.  $d I y $.  $d X y $.
    $( An extensible structure with a replaced slot is an extensible
       structure.  (Contributed by AV, 14-Nov-2021.) $)
    setsexstruct2 $p |- ( ( G Struct X /\ E e. V /\ I e. NN ) -> E. y ( G sSet
      <.
  I , E >. ) Struct y ) $=
    ( cstr wbr wcel cn w3a cop csts co cv c1st cfv cle cif cvv eqidd spcedv
    c2nd opex a1i wceq setsstruct2 mpdan breq2 ) CFGHBEIDJIKZCDBLMNZAOZGHUK
    DFPQZRHDUMSZDFUCQZRHUODSZLZGHZATUQUQTIUJUNUPUDUEUJUQUQUFURUJUQUABCDEFUQ
    UGUHULUQUKGUIUB $.
  $}

  ${
    $( An extensible structure with a replaced slot is an extensible
       structure.  (Contributed by AV, 9-Jun-2021.)  (Revised by AV,
       14-Nov-2021.) $)
    setsstruct $p |- ( ( E e. V /\ I e. ( ZZ>= ` M ) /\ G Struct <. M , N >. )
      ->
  ( G sSet <. I , E >. ) Struct <. M , if ( I <_ N , N , I ) >. ) $=
    ( wcel cfv cop wbr w3a cn cle cif wceq wa wi c1 cz 3ad2ant1 cuz cstr co
    c1st c2nd csts c0 csn cdif wfun cdm cfz wss isstruct simp2 simp3l nnge1
    1z eluzuzle sylancr elnnuz imbitrrdi adantld a1d 3imp 3jca op1stg eqidd
    breq2d ifbieq12d 3adant3 adantr eluz2 rexrd 3ad2ant2 simp3 sylbi adantl
    cxr zre impcom xrmineq syl eqtr2d 3adant2 op2ndg eqcomd opeq12d pm2.43i
    jca 3exp expdcom setsstruct2 ) AFGZCDUAHGZBDEIZUBJZKWQWNCLGZKZDCEMJZECN
    ZIZCWPUDHZMJZCXCNZCWPUEHZMJZXFCNZIOZPZBCAIUFUCXBUBJWNWOWQXJWQWNWOXJWQWN
    WOPZXJQZWQDLGZELGZDEMJZKZBUGUHUIUJZBUKDEULUCUMZKWQXLQZBDEUNXPXQXSXRXPWQ
    XKXJXPWQXKKZWSXIXTWQWNWRXPWQXKUOXPWQWNWOUPXPWQXKWRXPXKWRQZWQXMXNYAXOXMW
    OWRWNXMWOCRUAHGZWRXMRSGRDMJWOYBQURDUQDRCUSUTCVAVBVCTVDVEVFXTDXEXAXHXPXK
    DXEOWQXPXKPZXECDMJZCDNZDXPXEYEOZXKXMXNYFXOXMXNPZXDYDCXCCDYGXCDCMDELLVGZ
    VIYGCVHZYHVJVKVLYCCVSGZDVSGZDCMJZKZYEDOXKXPYMWOXPYMQZWNWODSGZCSGZYLKZYN
    DCVMYQYMXPYQYJYKYLYPYOYJYLYPCCVTVNVOYOYPYKYLYODDVTVNTYOYPYLVPVFVDVQVRWA
    CDWBWCWDWEXPWQXAXHOZXKXMXNYRXOYGWTXGECXFCYGEXFCMYGXFEDELLWFWGZVIYSYIVJV
    KTWHWJWKTVQWIWLVEABCFWPXBWMWC $.
  $}

  ${
    wunsets.h1 $e |- ( ph -> U e. WUni ) $.
    wunsets.h2 $e |- ( ph -> S e. U ) $.
    wunsets.h3 $e |- ( ph -> A e. U ) $.
    $( Closure of structure replacement in a weak universe.  (Contributed
       by Mario Carneiro, 12-Jan-2017.) $)
    wunsets $p |- ( ph -> ( S sSet A ) e. U ) $=
    ( csts co cvv csn cdm cdif cres cun wcel wceq setsvalg syl2anc wunres
    wunsn wunun eqeltrd ) ACBHIZCJBKZLMZNZUEOZDACDPBDPUDUHQFGBCDDRSAUGUEDEA
    CUFDEFTABDEGUAUBUC $.
  $}

  ${
    $( The structure replacement function does not affect the value of
       ` S ` away from ` A ` .  (Contributed by Mario Carneiro,
       1-Dec-2014.)  (Revised by Mario Carneiro, 30-Apr-2015.) $)
    setsres $p |- ( S e. V -> ( ( S sSet <. A , B >. ) |` ( _V \ { A } ) ) = (
      S
  |` ( _V \ { A } ) ) ) $=
    ( wcel cop csts co cvv csn cdif cres cdm cun wceq wss ax-mp mpbir eqtri
    c0 opex setsvalg mpan2 reseq1d resundir dmsnopss sscon resabs1 cin wrel
    dmres disj2 wb relres reldm0 uneq12i un0 eqtrdi ) CDEZCABFZGHZIAJZKZLCI
    UTJZMZKZLZVDNZVCLZCVCLZUSVAVHVCUSUTIEVAVHOABUAUTCDIUBUCUDVIVGVCLZVDVCLZ
    NZVJVGVDVCUEVMVJTNVJVKVJVLTVCVFPZVKVJOVEVBPVNABUFVEVBIUGQZCVCVFUHQVLTOZ
    VLMZTOZVQVCVEUIZTVDVCUKVSTOVNVOVCVEULRSVLUJVPVRUMVDVCUNVLUOQRUPVJUQSSUR
    $.
  $}

  ${
    $( Replacing the same components twice yields the same as the second
       setting only.  (Contributed by Mario Carneiro, 2-Dec-2014.) $)
    setsabs $p |- ( ( S e. V /\ C e. W ) -> ( ( S sSet <. A , B >. ) sSet <. A
      ,
  C >. ) = ( S sSet <. A , C >. ) ) $=
    ( wcel wa cop csts co cvv csn cdif cres cun wceq setsres adantr setsval
    uneq1d ovexd sylan 3eqtr4d ) DEGZCFGZHZDABIZJKZLAMNZOZACIZMZPZDUJOZUMPU
    IULJKZDULJKUGUKUOUMUEUKUOQUFABDERSUAUEUILGUFUPUNQUEDUHJUBACUILFTUCACDEF
    TUD $.
  $}

  ${
    setscom.h1 $e |- A e. _V $.
    setscom.h2 $e |- B e. _V $.
    $( Different components can be set in any order.  (Contributed by Mario
       Carneiro, 5-Dec-2014.)  (Revised by Mario Carneiro, 30-Apr-2015.) $)
    setscom $p |- ( ( ( S e. V /\ A =/= B ) /\ ( C e. W /\ D e. X ) ) -> ( ( S
  sSet <. A , C >. ) sSet <. B , D >. ) = ( ( S sSet <. B , D >. ) sSet <. A ,
  C >. ) ) $=
    ( wcel wa csts co cvv csn cres cun wceq wss wne cdif rescom uneq1i un23
    cop setsval ad2ant2r reseq1d resundir wrel cdm cxp elex opelxpi sylancr
    eqtri ad2antrl opex relsn sylibr dmsnopss cin c0 disjsn2 ad2antlr disj2
    sylib sstrid relssres syl2anc uneq2d eqtrid eqtrd ad2ant2rl ad2antll wb
    uneq1d ssv ssconb mp2an 3eqtr4a ovex simprr simprl 3eqtr4d ) EFKZABUAZL
    ZCGKZDHKZLZLZEACUFZMNZOBPZUBZQZBDUFZPZRZEWSMNZOAPZUBZQZWNPZRZWOWSMNZXBW
    NMNZWMEXDQZWQQZXFRZWTRZEWQQZXDQZWTRZXFRZXAXGXMXOXFRZWTRXQXLXRWTXKXOXFEX
    DWQUCUDUDXOXFWTUEUQWMWRXLWTWMWRXJXFRZWQQZXLWMWOXSWQWGWJWOXSSWHWKACEFGUG
    UHUIWMXTXKXFWQQZRXLXJXFWQUJWMYAXFXKWMXFUKZXFULZWQTYAXFSWMWNOOUMZKZYBWMA
    OKCOKZYEIWJYFWIWKCGUNURACOOUOUPWNACUSUTVAWMYCXCWQACVBWMXCWPVCVDSZXCWQTZ
    WHYGWGWLABVEVFXCWPVGVHZVIXFWQVJVKVLVMVNVRWMXEXPXFWMXEXNWTRZXDQZXPWGWKXE
    YKSWHWJWGWKLXBYJXDBDEFHUGUIVOWMYKXOWTXDQZRXPXNWTXDUJWMYLWTXOWMWTUKZWTUL
    ZXDTYLWTSWMWSYDKZYMWMBOKDOKZYOJWKYPWIWJDHUNVPBDOOUOUPWSBDUSUTVAWMYNWPXD
    BDVBWMYHWPXDTZYIXCOTWPOTYHYQVQXCVSWPVSXCWPOVTWAVHVIWTXDVJVKVLVMVNVRWBWM
    WOOKWKXHXASEWNMWCWIWJWKWDBDWOOHUGUPWMXBOKWJXIXGSEWSMWCWIWJWKWEACXBOGUGU
    PWF $.
  $}

  ${
    setsidel.h1 $e |- ( ph -> S e. V ) $.
    setsidel.h2 $e |- ( ph -> B e. W ) $.
    setsidel.h3 $e |- R = ( S sSet <. A , B >. ) $.
    $( The injected slot is an element of the structure with replacement.
       (Contributed by AV, 10-Nov-2021.) $)
    setsidel $p |- ( ph -> <. A , B >. e. R ) $=
    ( cop cvv csn cdif cres cun wcel opex snid elun2 mp1i csts wceq setsval
    co syl2anc eqtrid eleqtrrd ) ABCKZELBMNOZUIMZPZDUIUKQUIULQAUIBCRSUIUKUJ
    TUAADEUIUBUEZULJAEFQCGQUMULUCHIBCEFGUDUFUGUH $.
  $}

  ${
    setsnidel.h1 $e |- ( ph -> S e. V ) $.
    setsnidel.h2 $e |- ( ph -> B e. W ) $.
    setsnidel.h3 $e |- R = ( S sSet <. A , B >. ) $.
    setsnidel.h4 $e |- ( ph -> C e. X ) $.
    setsnidel.h5 $e |- ( ph -> D e. Y ) $.
    setsnidel.h6 $e |- ( ph -> <. C , D >. e. S ) $.
    setsnidel.h7 $e |- ( ph -> A =/= C ) $.
    $( The injected slot is an element of the structure with replacement.
       (Contributed by AV, 10-Nov-2021.) $)
    setsnidel $p |- ( ph -> <. C , D >. e. R ) $=
    ( cvv wcel cop csn cdif cres cun wne necomd eldifsn sylanbrc wa opelres
    elexd wb syl mpbir2and elun1 csts wceq setsval syl2anc eqtrid eleqtrrd
    co ) ADEUAZGSBUBUCZUDZBCUAZUBZUEZFAVDVFTZVDVITAVJDVETZVDGTZADSTDBUFVKAD
    JOULABDRUGDSBUHUIQAEKTVJVKVLUJUMPVEDEGKUKUNUOVDVFVHUPUNAFGVGUQVCZVINAGH
    TCITVMVIURLMBCGHIUSUTVAVB $.
  $}

  ${
    $( The value of the structure replacement function is a set.
       (Contributed by AV, 10-Nov-2021.) $)
    setsv $p |- ( ( S e. V /\ B e. W ) -> ( S sSet <. A , B >. ) e. _V ) $=
    ( wcel wa cop csts cvv csn cdif cres cun setsval resexg snex a1i unexg
    co syl2an2r eqeltrd ) CDFZBEFZGZCABHZITCJAKLZMZUFKZNZJABCDEOUCUHJFUDUIJ
    FZUJJFCUGDPUKUEUFQRUHUIJJSUAUB $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Slots
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $( Extend class notation with the slot function. $)
    cslot $a class Slot A $.
  $}

  ${
    $d A x $.
    $( Define the slot extractor for extensible structures.  The class
       ` Slot A ` is a function whose argument can be any set, although it
       is meaningful only if that set is a member of an extensible
       structure (such as a partially ordered set ( ~ df-poset ) or a group
       ( ~ df-grp )).

       Note that ` Slot A ` is implemented as "evaluation at ` A ` ".  That
       is, ` ( Slot A `` S ) ` is defined to be ` ( S `` A ) ` , where
       ` A ` will typically be an index (which is implemented as a small
       natural number) of a component of an extensible structure ` S ` .
       Each extensible structure is a function defined on specific (natural
       number) "slots", and the function ` Slot A ` extracts the
       structure's component as a function value at a particular slot (with
       index ` A ` ).

       The special "structure" ` ndx ` , defined as the identity function
       restricted to ` NN ` , can be used to extract the number ` A ` from
       a slot, since ` ( Slot A `` ndx ) = A ` (see ~ ndxarg ).  This is
       typically used to refer to the number of a slot when defining
       structures without having to expose the detail of what that number
       is (for instance, we use the expression ` ( Base `` ndx ) ` in
       theorems and proofs instead of its hard-coded, numeric value 1), and
       discourage using the specific definition of slot extractors like
       ` Base = Slot 1 ` (see ~ df-base ).  Actually, these definitions are
       used in two basic theorems named *id (theorems of the form
       ` C = Slot ( C `` ndx ) ` ) and *ndx (theorems of the form
       ` ( C `` ndx ) = N ` ) only (see, for example, ~ baseid and
       ~ basendx ), except additionally in the discouraged theorem
       ~ baseval to demonstrate the representations of the value of the
       base set extractor.  The *id theorems are implementation independent
       equivalents of the definitions by the means of ~ ndxid , but the
       *ndx theorems still depend on the hard-coded values of the indices.
       Therefore, the usage of these *ndx theorems is also discouraged (for
       more details see the section header comment mmtheorems.html#cnx ).

       Example:  The group operation is the second component, i.e., the
       component in the second slot, of a group-like structure
       ` G = { <. ( Base `` ndx ) , B >. , <. ( +g `` ndx ) , .+ >. } ` .
       The slot extractor ` +g = Slot 2 ` (see ~ df-plusg ) applied on the
       structure ` G ` provides the group operation ` .+ = ( +g `` G ) ` .
       Expanding the definitions, we get
       ` .+ = ( Slot 2 `` G ) = ( G `` 2 ) = ( G `` ( +g `` ndx ) ) ` (for
       the last equation, see ~ plusgndx ).

       The class ` Slot ` cannot be defined as
       ` ( x e. _V |-> ( f e. _V |-> ( f `` x ) ) ) ` because each
       ` Slot A ` is a function on the proper class ` _V ` so is itself a
       proper class, and the values of functions are sets ( ~ fvex ).  It
       is necessary to allow proper classes as values of ` Slot A ` since
       for instance the class of all (base sets of) groups is proper.
       (Contributed by Mario Carneiro, 22-Sep-2015.) $)
    df-slot $a |- Slot A = ( x e. _V |-> ( x ` A ) ) $.
  $}

  ${
    $d A f $.  $d B f $.
    $( Equality theorem for the ` Slot ` construction.  The converse holds
       if ` A ` (or ` B ` ) is a set.  (Contributed by BJ, 27-Dec-2021.) $)
    sloteq $p |- ( A = B -> Slot A = Slot B ) $=
    ( cbvex4vw.vf wceq cvv cv cfv cmpt cslot fveq2 mpteq2dv df-slot 3eqtr4g
    ) ABDZCEACFZGZHCEBOGZHAIBINCEPQABOJKCALCBLM $.
  $}

  ${
    $d N x $.
    slotfn.h1 $e |- E = Slot N $.
    $( A slot is a function on sets, treated as structures.  (Contributed
       by Mario Carneiro, 22-Sep-2015.) $)
    slotfn $p |- E Fn _V $=
    ( vx.wal cvv cv cfv fvex cslot cmpt df-slot eqtri fnmpti ) DEBDFZGZABNH
    ABIDEOJCDBKLM $.
  $}

  ${
    $d N x $.  $d S x $.
    strfvnd.h1 $e |- E = Slot N $.
    strfvnd.h2 $e |- ( ph -> S e. V ) $.
    $( Deduction version of ~ strfvn .  (Contributed by Mario Carneiro,
       15-Nov-2014.) $)
    strfvnd $p |- ( ph -> ( E ` S ) = ( S ` N ) ) $=
    ( vx.wal wcel cvv cfv wceq elex cv fveq1 cslot cmpt df-slot eqtri fvex
    fvmpt 3syl ) ABEIBJIBCKDBKZLGBEMHBDHNZKZUCJCDUDBOCDPHJUEQFHDRSDBTUAUB
    $.
  $}

  ${
    strfvn.h1 $e |- S e. _V $.
    strfvn.h2 $e |- E = Slot N $.
    $( Value of a structure component extractor ` E ` .  Normally, ` E ` is
       a defined constant symbol such as ` Base ` ( ~ df-base ) and ` N `
       is the index of the component. ` S ` is a structure, i.e. a specific
       member of a class of structures such as ` Poset ` ( ~ df-poset )
       where ` S e. Poset ` .

       Hint:  Do not substitute ` N ` by a specific (positive) integer to
       be independent of a hard-coded index value.  Often, ` ( E `` ndx ) `
       can be used instead of ` N ` .  Alternatively, use ~ strfv instead
       of ~ strfvn .  (Contributed by NM, 9-Sep-2011.)  (Revised by Mario
       Carneiro, 6-Oct-2013.)  (New usage is discouraged.) $)
    strfvn $p |- ( E ` S ) = ( S ` N ) $=
    ( cfv wceq wtru cvv wcel a1i strfvnd mptru ) ABFCAFGHABCIEAIJHDKLM $.
  $}

  ${
    strfvss.h1 $e |- E = Slot N $.
    $( A structure component extractor produces a value which is contained
       in a set dependent on ` S ` , but not ` E ` .  This is sometimes
       useful for showing sethood.  (Contributed by Mario Carneiro,
       15-Aug-2015.) $)
    strfvss $p |- ( E ` S ) C_ U. ran S $=
    ( cvv wcel cfv crn cuni wss id strfvnd fvssunirn eqsstrdi wn c0 pm2.61i
    fvprc 0ss ) AEFZABGZAHIZJTUACAGUBTABCEDTKLACMNTOUAPUBABRUBSNQ $.
  $}

  ${
    wunstr.h1 $e |- E = Slot N $.
    wunstr.h2 $e |- ( ph -> U e. WUni ) $.
    wunstr.h3 $e |- ( ph -> S e. U ) $.
    $( Closure of a structure index in a weak universe.  (Contributed by
       Mario Carneiro, 12-Jan-2017.) $)
    wunstr $p |- ( ph -> ( E ` S ) e. U ) $=
    ( crn cuni cfv wunrn wununi wss strfvss a1i wunss ) ABIZJZBDKZCGARCGABC
    GHLMTSNABDEFOPQ $.
  $}

  ${
    str0.h1 $e |- F = Slot I $.
    $( All components of the empty set are empty sets.  (Contributed by
       Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario Carneiro,
       7-Dec-2014.) $)
    str0 $p |- (/) = ( F ` (/) ) $=
    ( c0 cfv 0ex strfvn 0fv eqtr2i ) DAEBDEDDABFCGBHI $.
  $}

  ${
    strfvi.h1 $e |- E = Slot N $.
    strfvi.h2 $e |- X = ( E ` S ) $.
    $( Structure slot extractors cannot distinguish between proper classes
       and ` (/) ` , so they can be protected using the identity function.
       (Contributed by Stefan O'Rear, 21-Mar-2015.) $)
    strfvi $p |- X = ( E ` ( _I ` S ) ) $=
    ( cfv cid cvv wcel wceq fvi eqcomd fveq2d wn str0 fvprc 3eqtr4a pm2.61i
    c0 eqtri ) DABGZAHGZBGZFAIJZUBUDKUEAUCBUEUCAAILMNUEOZTTBGUBUDBCEPABQUFU
    CTBAHQNRSUA $.
  $}

  ${
    fveqprc.h1 $e |- ( E ` (/) ) = (/) $.
    fveqprc.h2 $e |- Y = ( F ` X ) $.
    $( Lemma for showing the equality of values for functions like slot
       extractors ` E ` at a proper class.  Extracted from several former
       proofs of lemmas like ~ zlmlem .  (Contributed by AV,
       31-Oct-2024.) $)
    fveqprc $p |- ( -. X e. _V -> ( E ` X ) = ( E ` Y ) ) $=
    ( cvv wcel wn c0 cfv eqcomi fvprc eqtrid fveq2d 3eqtr4a ) CGHIZJJAKZCAK
    DAKRJELCAMQDJAQDCBKJFCBMNOP $.
  $}

  ${
    oveqprc.h1 $e |- ( E ` (/) ) = (/) $.
    oveqprc.h2 $e |- Z = ( X O Y ) $.
    oveqprc.h3 $e |- Rel dom O $.
    $( Lemma for showing the equality of values for functions like slot
       extractors ` E ` at a proper class.  Extracted from several former
       proofs of lemmas like ~ resvlem .  (Contributed by AV,
       31-Oct-2024.) $)
    oveqprc $p |- ( -. X e. _V -> ( E ` X ) = ( E ` Z ) ) $=
    ( cvv wcel wn c0 cfv eqcomi fvprc co ovprc1 eqtrid fveq2d 3eqtr4a ) CIJ
    KZLLAMZCAMEAMUBLFNCAOUAELAUAECDBPLGCDBHQRST $.
  $}

  ${
    $d A b $.  $d A k $.  $d E b $.  $d E k $.  $d K k $.  $d V b $.
    $d V k $.  $d b k $.
    slotresfo.h1 $e |- E Fn _V $.
    slotresfo.h2 $e |- ( k e. A -> ( E ` k ) e. V ) $.
    slotresfo.h3 $e |- ( b e. V -> K e. A ) $.
    slotresfo.h4 $e |- ( b e. V -> b = ( E ` K ) ) $.
    $( The condition of a structure component extractor restricted to a
       class being a surjection.  This combined with ~ fonex can be used to
       prove a class being proper.  (Contributed by Zhi Wang,
       20-Oct-2025.) $)
    slotresfo $p |- ( E |` A ) : A -onto-> V $=
    ( cv cfv wceq wrex wral wfn wss cvv mp2an wcel cres wfo crn ssv fnssres
    fvres eqeltrd rgen fnfvrnss df-f mpbir2an fveq2 eqeq2d rspcedvdw sylibr
    wf rexbiia dffo3 ) AECAUAZUBAEUSUPZFKZBKZUSLZMZBANZFEOUTUSAPZUSUCEQZCRP
    ARQVFGAUDRACUESZVFVCETZBAOVGVHVIBAVBATZVCVBCLZEVBACUFZHUGUHBAEUSUISAEUS
    UJUKVEFEVAETZVAVKMZBANVEVMVNVADCLZMBDAVBDMVKVOVAVBDCULUMIJUNVDVNBAVJVCV
    KVAVLUMUQUOUHBAEFUSURUK $.
  $}

  ${
    $d A f $.  $d B f $.
    $( Equality theorem for the ` Slot ` construction.  This is currently a
       duplicate of ~ sloteq but may diverge from it if/when a token Eval
       is introduced for evaluation in order to separate it from Slot and
       any of its possible modifications.  (Contributed by BJ,
       27-Dec-2021.)  (Proof modification is discouraged.) $)
    bj-evaleq $p |- ( A = B -> Slot A = Slot B ) $=
    ( cbvex4vw.vf wceq cvv cv cfv cmpt cslot fveq2 mpteq2dv df-slot 3eqtr4g
    ) ABDZCEACFZGZHCEBOGZHAIBINCEPQABOJKCALCBLM $.
  $}

  ${
    $d A f $.
    $( The evaluation at a class is a function from the universal class
       into the universal class.  (Contributed by BJ, 17-Mar-2026.) $)
    bj-evalf $p |- Slot A : _V --> _V $=
    ( cbvex4vw.vf cvv cv cfv cslot df-slot wcel fvexd fmpti ) BCCABDZEAFBAG
    KCHAKIJ $.
  $}

  ${
    $d A f $.
    $( The evaluation at a class is a function on the universal class.
       (General form of ~ slotfn ).  (Contributed by Mario Carneiro,
       22-Sep-2015.)  (Revised by BJ, 27-Dec-2021.) $)
    bj-evalfn $p |- Slot A Fn _V $=
    ( cbvex4vw.vf cvv cv cfv cslot fvex df-slot fnmpti ) BCABDZEAFAJGBAHI
    $.
  $}

  ${
    $d A f $.
    $( The evaluation at a class is a function.  (Contributed by BJ,
       27-Dec-2021.) $)
    bj-evalfun $p |- Fun Slot A $=
    ( cbvex4vw.vf cvv cv cfv cslot df-slot funmpt2 ) BCABDEAFBAGH $.
  $}

  ${
    $d A f $.  $d F f $.
    $( Value of the evaluation at a class.  Closed form of ~ strfvnd and
       ~ strfvn .  (Contributed by NM, 9-Sep-2011.)  (Revised by Mario
       Carneiro, 15-Nov-2014.)  (Revised by BJ, 27-Dec-2021.) $)
    bj-evalval $p |- ( F e. V -> ( Slot A ` F ) = ( F ` A ) ) $=
    ( cbvex4vw.vf wcel cvv cslot cfv wceq elex fveq1 df-slot fvex fvmpt syl
    cv ) BCEBFEBAGZHABHZIBCJDBADPZHRFQASBKDALABMNO $.
  $}

  ${
    $( The evaluation at a set of the identity function is that set.
       General form of ~ ndxarg .  The restriction to a set ` V ` is
       necessary since the argument of the function ` Slot A ` (like that
       of any function) has to be a set for the evaluation to be
       meaningful.  (Contributed by BJ, 27-Dec-2021.) $)
    bj-evalid $p |- ( ( V e. W /\ A e. V ) -> ( Slot A ` ( _I |` V ) ) = A ) $=
    ( wcel cid cres cslot cfv cvv wceq resiexg bj-evalval fvresi sylan9eq
    syl ) BCDZABDEBFZAGHZAQHZAPQIDRSJBCKAQILOBAMN $.
  $}

  ${
    $( Closed general form of ~ strndxid .  Both sides are equal to
       ` ( F `` A ) ` by ~ bj-evalid and ~ bj-evalval respectively, but
       ~ bj-evalidval adds something to ~ bj-evalid and ~ bj-evalval in
       that ` Slot A ` appears on both sides.  (Contributed by BJ,
       27-Dec-2021.) $)
    bj-evalidval $p |- ( ( V e. W /\ A e. V /\ F e. U ) -> ( F ` ( Slot A ` (
      _I
  |` V ) ) ) = ( Slot A ` F ) ) $=
    ( wcel w3a cid cres cfv wceq bj-evalid fveq2d 3adant3 bj-evalval eqcomd
    cslot wa 3ad2ant3 eqtrd ) DEFZADFZCBFZGHDIAQZJZCJZACJZCUDJZUAUBUFUGKUCU
    AUBRUEACADELMNUCUAUGUHKUBUCUHUGACBOPST $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Structure component indices
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $( Extend class notation with the structure component index
       extractor. $)
    cnx $a class ndx $.
  $}

  ${
    $( Define the structure component index extractor.  See Theorem
       ~ ndxarg to understand its purpose.  The restriction to ` NN `
       ensures that ` ndx ` is a set.  The restriction to some set is
       necessary since ` _I ` is a proper class.  In principle, we could
       have chosen ` CC ` or (if we revise all structure component
       definitions such as ~ df-base ) another set such as the set of
       finite ordinals ` _om ` ( ~ df-om ).  (Contributed by NM,
       4-Sep-2011.) $)
    df-ndx $a |- ndx = ( _I |` NN ) $.
  $}

  ${
    wunndx.h1 $e |- ( ph -> U e. WUni ) $.
    wunndx.h2 $e |- ( ph -> _om e. U ) $.
    $( Closure of the index extractor in an infinite weak universe.
       (Contributed by Mario Carneiro, 12-Jan-2017.) $)
    wunndx $p |- ( ph -> ndx e. U ) $=
    ( cnx cid cn cres df-ndx wuncn wss nnsscn a1i wunss wf1o f1oi f1of mp1i
    cc wf wunf eqeltrid ) AEFGHZBIAGGBUCCASGBCABCDJGSKALMNZUDGGUCOGGUCTAGPG
    GUCQRUAUB $.
  $}

  ${
    ndxarg.h1 $e |- E = Slot N $.
    ndxarg.h2 $e |- N e. NN $.
    $( Get the numeric argument from a defined structure component
       extractor such as ~ df-base .  (Contributed by Mario Carneiro,
       6-Oct-2013.) $)
    ndxarg $p |- ( E ` ndx ) = N $=
    ( cnx cfv cid cn cres cvv df-ndx wcel nnex resiexg ax-mp eqeltri strfvn
    fveq1i wceq fvresi 3eqtri ) EAFBEFBGHIZFZBEABEUBJKHJLUBJLMHJNOPCQBEUBKR
    BHLUCBSDHBTOUA $.
  $}

  ${
    ndxid.h1 $e |- E = Slot N $.
    ndxid.h2 $e |- N e. NN $.
    $( A structure component extractor is defined by its own index.  This
       theorem, together with ~ strfv below, is useful for avoiding direct
       reference to the hard-coded numeric index in component extractor
       definitions, such as the ` 1 ` in ~ df-base and the ` ; 1 0 ` in
       ~ df-ple , making it easier to change should the need arise.

       For example, we can refer to a specific poset with base set ` B `
       and order relation ` L ` using ` { <. ( Base `` ndx ) , B >. , `
       ` <. ( le `` ndx ) , L >. } ` rather than ` { <. 1 , B >. , `
       ` <. ; 1 0 , L >. } ` .  The latter, while shorter to state,
       requires revision if we later change ` ; 1 0 ` to some other number,
       and it may also be harder to remember.  (Contributed by NM,
       19-Oct-2012.)  (Revised by Mario Carneiro, 6-Oct-2013.)  (Proof
       shortened by BJ, 27-Dec-2021.) $)
    ndxid $p |- E = Slot ( E ` ndx ) $=
    ( cnx cfv wceq cslot ndxarg eqcomi sloteq eqtrid ax-mp ) BEAFZGZANHZGNB
    ABCDIJOABHPCBNKLM $.
  $}

  ${
    strndxid.h1 $e |- ( ph -> S e. V ) $.
    strndxid.h2 $e |- E = Slot N $.
    strndxid.h3 $e |- N e. NN $.
    $( The value of a structure component extractor is the value of the
       corresponding slot of the structure.  (Contributed by AV,
       13-Mar-2020.)  (New usage is discouraged.)  Use ~ strfvnd directly
       with ` N ` set to ` ( E `` ndx ) ` if possible. $)
    strndxid $p |- ( ph -> ( S ` ( E ` ndx ) ) = ( E ` S ) ) $=
    ( cfv cnx ndxid strfvnd eqcomd ) ABCIJCIZBIABCNECDGHKFLM $.
  $}

  ${
    setsidvald.h1 $e |- E = Slot N $.
    setsidvald.h2 $e |- ( ph -> S e. V ) $.
    setsidvald.h3 $e |- ( ph -> Fun S ) $.
    setsidvald.h4 $e |- ( ph -> N e. dom S ) $.
    $( Value of the structure replacement function, deduction version.

       Hint:  Do not substitute ` N ` by a specific (positive) integer to
       be independent of a hard-coded index value.  Often, ` ( E `` ndx ) `
       can be used instead of ` N ` .  (Contributed by AV, 14-Mar-2020.)
       (Revised by AV, 17-Oct-2024.) $)
    setsidvald $p |- ( ph -> S = ( S sSet <. N , ( E ` S ) >. ) ) $=
    ( cfv cop csts co cvv csn cdif cres cun wcel wceq setsval sylancl sneqd
    fvex strfvnd opeq2d uneq2d wfun cdm funresdfunsn syl2anc 3eqtrrd ) ABDB
    CJZKZLMZBNDOPQZUNOZRZUPDDBJZKZOZRZBABESUMNSUOURTGBCUDDUMBENUAUBAUQVAUPA
    UNUTAUMUSDABCDEFGUEUFUCUGABUHDBUISVBBTHIBDUJUKUL $.
  $}

  ${
    strfvd.h1 $e |- E = Slot ( E ` ndx ) $.
    strfvd.h2 $e |- ( ph -> S e. V ) $.
    strfvd.h3 $e |- ( ph -> Fun S ) $.
    strfvd.h4 $e |- ( ph -> <. ( E ` ndx ) , C >. e. S ) $.
    $( Deduction version of ~ strfv .  (Contributed by Mario Carneiro,
       15-Nov-2014.) $)
    strfvd $p |- ( ph -> C = ( E ` S ) ) $=
    ( cfv cnx strfvnd wfun cop wcel wceq funopfv sylc eqtr2d ) ACDJKDJZCJZB
    ACDTEFGLACMTBNCOUABPHITBCQRS $.
  $}

  ${
    strfv2d.h1 $e |- E = Slot ( E ` ndx ) $.
    strfv2d.h2 $e |- ( ph -> S e. V ) $.
    strfv2d.h3 $e |- ( ph -> Fun `' `' S ) $.
    strfv2d.h4 $e |- ( ph -> <. ( E ` ndx ) , C >. e. S ) $.
    strfv2d.h5 $e |- ( ph -> C e. W ) $.
    $( Deduction version of ~ strfv2 .  (Contributed by Mario Carneiro,
       30-Apr-2015.) $)
    strfv2d $p |- ( ph -> C = ( E ` S ) ) $=
    ( cfv cnx strfvnd ccnv cvv cres cnvcnv2 wcel wceq fvex fvres ax-mp wfun
    fveq1i eqtri cop cxp cin elexd opelxpi sylancr cnvcnv eleqtrrdi funopfv
    elind sylc eqtr3id eqtr2d ) ACDLMDLZCLZBACDUTEGHNAVAUTCOOZLZBVCUTCPQZLZ
    VAUTVBVDCRUEUTPSZVEVATMDUAZUTPCUBUCUFAVBUDUTBUGZVBSVCBTIAVHCPPUHZUIVBAC
    VIVHJAVFBPSVHVISVGABFKUJUTBPPUKULUPCUMUNUTBVBUOUQURUS $.
  $}

  ${
    strfv2.h1 $e |- S e. _V $.
    strfv2.h2 $e |- Fun `' `' S $.
    strfv2.h3 $e |- E = Slot ( E ` ndx ) $.
    strfv2.h4 $e |- <. ( E ` ndx ) , C >. e. S $.
    $( A variation on ~ strfv to avoid asserting that ` S ` itself is a
       function, which involves sethood of all the ordered pair components
       of ` S ` .  (Contributed by Mario Carneiro, 30-Apr-2015.) $)
    strfv2 $p |- ( C e. V -> C = ( E ` S ) ) $=
    ( wcel cvv a1i ccnv wfun cnx cfv cop id strfv2d ) ADIZABCJDGBJISEKBLLMS
    FKNCOAPBISHKSQR $.
  $}

  ${
    strfv.h1 $e |- S Struct X $.
    strfv.h2 $e |- E = Slot ( E ` ndx ) $.
    strfv.h3 $e |- { <. ( E ` ndx ) , C >. } C_ S $.
    $( Extract a structure component ` C ` (such as the base set) from a
       structure ` S ` (such as a member of ` Poset ` , ~ df-poset ) with a
       component extractor ` E ` (such as the base set extractor
       ~ df-base ).  By virtue of ~ ndxid , this can be done without having
       to refer to the hard-coded numeric index of ` E ` .  (Contributed by
       Mario Carneiro, 6-Oct-2013.)  (Revised by Mario Carneiro,
       29-Aug-2015.) $)
    strfv $p |- ( C e. V -> C = ( E ` S ) ) $=
    ( cstr wbr cvv wcel structex ax-mp structfun cnx cfv cop csn wss strfv2
    opex snss mpbir ) ABCDBEIJBKLFBEMNBEFOGPCQZARZBLUFSBTHUFBUEAUBUCUDUA $.
  $}

  ${
    strfv3.h1 $e |- ( ph -> U = S ) $.
    strfv3.h2 $e |- S Struct X $.
    strfv3.h3 $e |- E = Slot ( E ` ndx ) $.
    strfv3.h4 $e |- { <. ( E ` ndx ) , C >. } C_ S $.
    strfv3.h5 $e |- ( ph -> C e. V ) $.
    strfv3.h6 $e |- A = ( E ` U ) $.
    $( Variant on ~ strfv for large structures.  (Contributed by Mario
       Carneiro, 10-Jan-2017.) $)
    strfv3 $p |- ( ph -> A = C ) $=
    ( cfv wcel wceq strfv syl fveq2d eqtr4d eqtr4id ) ABEFOZCNACDFOZUCACGPC
    UDQMCDFGHJKLRSAEDFITUAUB $.
  $}

  ${
    strssd.h1 $e |- E = Slot ( E ` ndx ) $.
    strssd.h2 $e |- ( ph -> T e. V ) $.
    strssd.h3 $e |- ( ph -> Fun T ) $.
    strssd.h4 $e |- ( ph -> S C_ T ) $.
    strssd.h5 $e |- ( ph -> <. ( E ` ndx ) , C >. e. S ) $.
    $( Deduction version of ~ strss .  (Contributed by Mario Carneiro,
       15-Nov-2014.)  (Revised by Mario Carneiro, 30-Apr-2015.) $)
    strssd $p |- ( ph -> ( E ` T ) = ( E ` S ) ) $=
    ( cfv cnx cop sseldd strfvd cvv ssexd wss wfun funss sylc eqtr3d ) ABDE
    LCELABDEFGHIACDMELBNJKOPABCEQGACDFHJRACDSDTCTJICDUAUBKPUC $.
  $}

  ${
    strss.h1 $e |- T e. _V $.
    strss.h2 $e |- Fun T $.
    strss.h3 $e |- S C_ T $.
    strss.h4 $e |- E = Slot ( E ` ndx ) $.
    strss.h5 $e |- <. ( E ` ndx ) , C >. e. S $.
    $( Propagate component extraction to a structure ` T ` from a subset
       structure ` S ` .  (Contributed by Mario Carneiro, 11-Oct-2013.)
       (Revised by Mario Carneiro, 15-Jan-2014.) $)
    strss $p |- ( E ` T ) = ( E ` S ) $=
    ( cfv wceq wtru cvv wcel a1i wfun wss cnx cop strssd mptru ) CDJBDJKLAB
    CDMHCMNLEOCPLFOBCQLGORDJASBNLIOTUA $.
  $}

  ${
    setsid.h1 $e |- E = Slot ( E ` ndx ) $.
    $( Value of the structure replacement function at a replaced index.
       (Contributed by Mario Carneiro, 1-Dec-2014.)  (Revised by Mario
       Carneiro, 30-Apr-2015.) $)
    setsid $p |- ( ( W e. A /\ C e. V ) -> C = ( E ` ( W sSet <. ( E ` ndx ) ,
      C
  >. ) ) ) $=
    ( wcel wa cnx cfv cop cvv csn cres cun sylancl wceq c0 eqtri a1i fveq2d
    csts cdif setsval resexg adantr snex unexg strfvnd fvex fvres ax-mp cin
    snid resres disjdifr reseq2i res0 wrel cdm wss cxp elex opelxpi sylancr
    co adantl opex relsn sylibr dmsnopss relssres resundir un0 uncom eqtr3i
    uneq12d 3eqtr4g fveq1d eqtr3id fvsng sylancom eqtrd 3eqtrrd ) EAGZBDGZH
    ZEICJZBKZUBVFZCJELWHMZUCZNZWIMZOZCJWHWOJZBWGWJWOCWHBEADUDUAWGWOCWHLFWGW
    MLGZWNLGWOLGWEWQWFEWLAUEUFWIUGWMWNLLUHPUIWGWPWHWNJZBWGWPWHWOWKNZJZWRWHW
    KGWTWPQWHICUJZUNWHWKWOUKULWGWHWSWNWGWMWKNZWNWKNZORWNOZWSWNWGXBRXCWNXBRQ
    WGXBEWLWKUMZNZREWLWKUOXFERNRXEREWKLUPUQEURSSTWGWNUSZWNUTWKVAXCWNQWGWILL
    VBGZXGWGWHLGZBLGZXHXAWFXJWEBDVCVGWHBLLVDVEWIWHBVHVIVJWHBVKWNWKVLPVQWMWN
    WKVMWNROWNXDWNVNWNRVOVPVRVSVTWEWFXIWRBQXIWGXATWHBLDWAWBWCWD $.
  $}

  ${
    setsnid.h1 $e |- E = Slot ( E ` ndx ) $.
    setsnid.h2 $e |- ( E ` ndx ) =/= D $.
    $( Value of the structure replacement function at an untouched index.
       (Contributed by Mario Carneiro, 1-Dec-2014.)  (Revised by Mario
       Carneiro, 30-Apr-2015.)  (Proof shortened by AV, 7-Nov-2024.) $)
    setsnid $p |- ( E ` W ) = ( E ` ( W sSet <. D , C >. ) ) $=
    ( cvv wcel cfv cop csts co wceq cnx id strfvnd cres fvres ax-mp c0 ovex
    strfvn csn cdif setsres fveq1d wne fvex eldifsn mpbir2an 3eqtr3g eqtrid
    eqtr4d str0 eqcomi eqid reldmsets oveqprc pm2.61i ) DGHZDCIZDBAJZKLZCIZ
    MUTVANCIZDIZVDUTDCVEGEUTOPUTVDVEVCIZVFVCCVEDVBKUAEUBUTVEVCGBUCUDZQZIZVE
    DVHQZIZVGVFUTVEVIVKBADGUEUFVEVHHZVJVGMVMVEGHVEBUGNCUHFVEGBUIUJZVEVHVCRS
    VMVLVFMVNVEVHDRSUKULUMCKDVBVCTTCICVEEUNUOVCUPUQURUS $.
  $}

  ${
    bj-ndxarg.h1 $e |- E = Slot N $.
    bj-ndxarg.h2 $e |- N e. NN $.
    $( Proof of ~ ndxarg from ~ bj-evalid .  (Contributed by BJ,
       27-Dec-2021.)  (Proof modification is discouraged.) $)
    bj-ndxarg $p |- ( E ` ndx ) = N $=
    ( cn cvv wcel cnx cfv wceq nnex cid cres cslot df-ndx fveq12i bj-evalid
    wa eqtrid mp2an ) EFGZBEGZHAIZBJKDUAUBRUCLEMZBNZIBHUDAUECOPBEFQST $.
  $}

  ${
$( Tokens for component-setting in extensible structures $)
    $( Syntax for component-setting in extensible structures. $)
    cstrset $a class [s B / A ]s S $.
  $}

  ${
    $( Component-setting in extensible structures.  Define the extensible
       structure ` [s B / A ]s S ` , which is like the extensible structure
       ` S ` except that the value ` B ` has been put in the slot ` A `
       (replacing the current value if there was already one).  In such
       expressions, ` A ` is generally substituted for slot mnemonics like
       ` Base ` or ` +g ` or ` dist ` .  The ` _V ` in this definition was
       chosen to be closer to ~ df-sets , but since extensible structures
       are functions on ` NN ` , it will be more natural to replace it with
       ` NN ` when ~ df-strset becomes the main definition.  (Contributed
       by BJ, 13-Feb-2022.) $)
    df-strset $a |- [s B / A ]s S = ( ( S |` ( _V \ { ( A ` ndx ) } ) ) u. { <.
      (
  A ` ndx ) , B >. } ) $.
  $}

  ${
    $( Relation between ~ df-sets and ~ df-strset .  Temporary theorem kept
       during the transition from the former to the latter.  (Contributed
       by BJ, 13-Feb-2022.) $)
    setsstrset $p |- ( ( S e. V /\ B e. W ) -> [s B / A ]s S = ( S sSet <. ( A
      `
  ndx ) , B >. ) ) $=
    ( wcel cstrset cvv cnx cfv csn cdif cres cop cun csts df-strset setsval
    wa co eqtr4id ) CDFBEFSABCGCHIAJZKLMUBBNZKOCUCPTABCQUBBCDERUA $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Base sets
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $( Extend class notation with the class of all base set extractors. $)
    cbs $a class Base $.
  $}

  ${
    $( Define the base set (also called underlying set, ground set, carrier
       set, or carrier) extractor for extensible structures.  (Contributed
       by NM, 4-Sep-2011.)  (Revised by Mario Carneiro, 14-Aug-2015.)  Use
       its index-independent form ~ baseid instead.
       (New usage is discouraged.) $)
    df-base $a |- Base = Slot 1 $.
  $}

  ${
    baseval.h1 $e |- K e. _V $.
    $( Value of the base set extractor.  (Normally it is preferred to work
       with ` ( Base `` ndx ) ` rather than the hard-coded ` 1 ` in order
       to make structure theorems portable.  This is an example of how to
       obtain it when needed.)  (New usage is discouraged.)  (Contributed
       by NM, 4-Sep-2011.) $)
    baseval $p |- ( Base ` K ) = ( K ` 1 ) $=
    ( cbs c1 df-base strfvn ) ACDBEF $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-base .  (Contributed
       by NM, 20-Oct-2012.) $)
    baseid $p |- Base = Slot ( Base ` ndx ) $=
    ( cbs c1 df-base 1nn ndxid ) ABCDE $.
  $}

  ${
    $( The base set extractor is a function on ` _V ` .  (Contributed by
       Stefan O'Rear, 8-Jul-2015.) $)
    basfn $p |- Base Fn _V $=
    ( cbs cnx cfv baseid slotfn ) ABACDE $.
  $}

  ${
    $( The base set of the empty structure.  (Contributed by David A.
       Wheeler, 7-Jul-2016.) $)
    base0 $p |- (/) = ( Base ` (/) ) $=
    ( cbs cnx cfv baseid str0 ) ABACDE $.
  $}

  ${
    elbasfv.h1 $e |- S = ( F ` Z ) $.
    elbasfv.h2 $e |- B = ( Base ` S ) $.
    $( Utility theorem: reverse closure for any structure defined as a
       function.  (Contributed by Stefan O'Rear, 24-Aug-2015.) $)
    elbasfv $p |- ( X e. B -> Z e. _V ) $=
    ( wcel c0 wceq cvv n0i wn cbs cfv fvprc eqtrid fveq2d base0 3eqtr4g
    nsyl2 ) DAHAIJEKHZADLUBMZBNOINOAIUCBINUCBECOIFECPQRGSTUA $.
  $}

  ${
    elbasov.h1 $e |- Rel dom O $.
    elbasov.h2 $e |- S = ( X O Y ) $.
    elbasov.h3 $e |- B = ( Base ` S ) $.
    $( Utility theorem: reverse closure for any structure defined as a
       two-argument function.  (Contributed by Mario Carneiro,
       3-Oct-2015.) $)
    elbasov $p |- ( A e. B -> ( X e. _V /\ Y e. _V ) ) $=
    ( wcel c0 wceq cvv wa n0i wn cbs cfv co ovprc eqtrid fveq2d base0 nsyl2
    3eqtr4g ) ABJBKLEMJFMJNZBAOUFPZCQRKQRBKUGCKQUGCEFDSKHEFDGTUAUBIUCUEUD
    $.
  $}

  ${
    strov2rcl.h1 $e |- S = ( I F R ) $.
    strov2rcl.h2 $e |- B = ( Base ` S ) $.
    strov2rcl.h3 $e |- Rel dom F $.
    $( Partial reverse closure for any structure defined as a two-argument
       function.  (Contributed by Stefan O'Rear, 27-Mar-2015.)  (Proof
       shortened by AV, 2-Dec-2019.) $)
    strov2rcl $p |- ( X e. B -> I e. _V ) $=
    ( wcel cvv elbasov simpld ) FAJEKJBKJFACDEBIGHLM $.
  $}

  ${
    $( Index value of the base set extractor.  (Contributed by Mario
       Carneiro, 2-Aug-2013.)  Use of this theorem is discouraged since the
       particular value ` 1 ` for the index is an implementation detail,
       see section header comment mmtheorems.html#cnx for more information.
       (New usage is discouraged.) $)
    basendx $p |- ( Base ` ndx ) = 1 $=
    ( cbs c1 df-base 1nn ndxarg ) ABCDE $.
  $}

  ${
    $( The index value of the base set extractor is a positive integer.
       This property should be ensured for every concrete coding because
       otherwise it could not be used in an extensible structure (slots
       must be positive integers).  (Contributed by AV, 23-Sep-2020.)
       (Proof shortened by AV, 13-Oct-2024.) $)
    basendxnn $p |- ( Base ` ndx ) e. NN $=
    ( cnx cbs cfv c1 cn basendx 1nn eqeltri ) ABCDEFGH $.
  $}

  ${
    basndxelwund.h1 $e |- ( ph -> U e. WUni ) $.
    basndxelwund.h2 $e |- ( ph -> _om e. U ) $.
    $( The index of the base set is an element in a weak universe
       containing the natural numbers.  Formerly part of proof for
       ~ 1strwun .  (Contributed by AV, 27-Mar-2020.)  (Revised by AV,
       17-Oct-2024.) $)
    basndxelwund $p |- ( ph -> ( Base ` ndx ) e. U ) $=
    ( cnx cbs cfv baseid wunndx wunstr ) AEBFEFGHCABCDIJ $.
  $}

  ${
    basprssdmsets.h1 $e |- ( ph -> S Struct X ) $.
    basprssdmsets.h2 $e |- ( ph -> I e. U ) $.
    basprssdmsets.h3 $e |- ( ph -> E e. W ) $.
    basprssdmsets.h4 $e |- ( ph -> ( Base ` ndx ) e. dom S ) $.
    $( The pair of the base index and another index is a subset of the
       domain of the structure obtained by replacing/adding a slot at the
       other index in a structure having a base slot.  (Contributed by AV,
       7-Jun-2021.)  (Revised by AV, 16-Nov-2021.) $)
    basprssdmsets $p |- ( ph -> { ( Base ` ndx ) , I } C_ dom ( S sSet <. I , E
  >. ) ) $=
    ( cnx cbs cdm wcel wo elun sylibr syl cvv cfv cpr csn cun cop csts orcd
    co snidg olcd prssd wceq cstr wbr structex setsdm syl2anc sseqtrrd ) AL
    MUAZEUBBNZEUCZUDZBEDUEUFUHNZAUSEVBAUSUTOZUSVAOZPUSVBOAVDVEKUGUSUTVAQRAE
    UTOZEVAOZPEVBOAVGVFAECOVGIECUISUJEUTVAQRUKABTOZDFOVCVBULABGUMUNVHHBGUOS
    JDBETFUPUQUR $.
  $}

  ${
    opelstrbas.h1 $e |- ( ph -> S Struct X ) $.
    opelstrbas.h2 $e |- ( ph -> V e. Y ) $.
    opelstrbas.h3 $e |- ( ph -> <. ( Base ` ndx ) , V >. e. S ) $.
    $( The base set of a structure with a base set.  (Contributed by AV,
       10-Nov-2021.) $)
    opelstrbas $p |- ( ph -> V = ( Base ` S ) ) $=
    ( cbs cvv baseid cstr wbr wcel structex ccnv wfun structfung strfv2d
    syl ) ACBIJEKABDLMZBJNFBDOTAUABPPQFBDRTHGS $.
  $}

  ${
    1strstr.h1 $e |- G = { <. ( Base ` ndx ) , B >. } $.
    $( A constructed one-slot structure.  (Contributed by AV,
       15-Nov-2024.) $)
    1strstr $p |- G Struct <. ( Base ` ndx ) , ( Base ` ndx ) >. $=
    ( cnx cbs cfv cop csn cstr basendxnn eqid strle1 eqbrtri ) BDEFZAGHNNGI
    CNNAJNKLM $.
  $}

  ${
    1strbas.h1 $e |- G = { <. ( Base ` ndx ) , B >. } $.
    $( The base set of a constructed one-slot structure.  (Contributed by
       AV, 27-Mar-2020.)  (Proof shortened by AV, 15-Nov-2024.) $)
    1strbas $p |- ( B e. V -> B = ( Base ` G ) ) $=
    ( cbs cnx cfv cop 1strstr baseid csn eqimss2i strfv ) ABECFEGZNHABDIJBN
    AHKDLM $.
  $}

  ${
    1strwunbndx.h1 $e |- G = { <. ( Base ` ndx ) , B >. } $.
    1strwunbndx.h2 $e |- ( ph -> U e. WUni ) $.
    1strwunbndx.h3 $e |- ( ph -> ( Base ` ndx ) e. U ) $.
    $( A constructed one-slot structure in a weak universe containing the
       index of the base set extractor.  (Contributed by AV,
       27-Mar-2020.) $)
    1strwunbndx $p |- ( ( ph /\ B e. U ) -> G e. U ) $=
    ( wcel wa cnx cbs cfv cop csn cwun adantr simpr wunop wunsn eqeltrid )
    ABCHZIZDJKLZBMZNCEUBUDCACOHUAFPZUBUCBCUEAUCCHUAGPAUAQRST $.
  $}

  ${
    1strwun.h1 $e |- G = { <. ( Base ` ndx ) , B >. } $.
    1strwun.h2 $e |- ( ph -> U e. WUni ) $.
    1strwun.h3 $e |- ( ph -> _om e. U ) $.
    $( A constructed one-slot structure in a weak universe.  (Contributed
       by AV, 27-Mar-2020.)  (Proof shortened by AV, 17-Oct-2024.) $)
    1strwun $p |- ( ( ph /\ B e. U ) -> G e. U ) $=
    ( basndxelwund 1strwunbndx ) ABCDEFACFGHI $.
  $}

  ${
    2strstr.h1 $e |- G = { <. ( Base ` ndx ) , B >. , <. N , .+ >. } $.
    2strstr.h2 $e |- ( Base ` ndx ) < N $.
    2strstr.h3 $e |- N e. NN $.
    $( A constructed two-slot structure not depending on the hard-coded
       index value of the base set.  (Contributed by AV, 22-Sep-2020.)
       (Proof shortened by AV, 17-Oct-2024.) $)
    2strstr $p |- G Struct <. ( Base ` ndx ) , N >. $=
    ( cnx cbs cfv cop cpr cstr basendxnn eqid strle2 eqbrtri ) CHIJZAKDBKLR
    DKMERDRDABNROFGDOPQ $.
  $}

  ${
    2strbas.h1 $e |- G = { <. ( Base ` ndx ) , B >. , <. N , .+ >. } $.
    2strbas.h2 $e |- ( Base ` ndx ) < N $.
    2strbas.h3 $e |- N e. NN $.
    $( The base set of a constructed two-slot structure not depending on
       the hard-coded index value of the base set.  (Contributed by AV,
       22-Sep-2020.) $)
    2strbas $p |- ( B e. V -> B = ( Base ` G ) ) $=
    ( cbs cnx cfv cop 2strstr baseid csn cpr snsspr1 sseqtrri strfv ) ACIEJ
    IKZDLABCDFGHMNTALZOUADBLZPCUAUBQFRS $.
  $}

  ${
    2strop.h1 $e |- G = { <. ( Base ` ndx ) , B >. , <. N , .+ >. } $.
    2strop.h2 $e |- ( Base ` ndx ) < N $.
    2strop.h3 $e |- N e. NN $.
    2strop.h4 $e |- E = Slot N $.
    $( The other slot of a constructed two-slot structure not depending on
       the hard-coded index value of the base set.  (Contributed by AV,
       22-Sep-2020.) $)
    2strop $p |- ( .+ e. V -> .+ = ( E ` G ) ) $=
    ( cnx cbs cfv cop 2strstr ndxid csn cpr snsspr2 ndxarg opeq1i 3sstr4i
    sneqi strfv ) BDCFKLMZENABDEGHIOCEJIPEBNZQUEANZUFRKCMZBNZQDUGUFSUIUFUHE
    BCEJITUAUCGUBUD $.
  $}

  ${
    $( Avoid axioms in ~ base0 by using the discouraged ~ df-base .  This
       kind of axiom save is probably not worth it.  (Contributed by SN,
       16-Sep-2025.)  (Proof modification is discouraged.)
       (New usage is discouraged.) $)
    sn-base0 $p |- (/) = ( Base ` (/) ) $=
    ( cbs c1 df-base str0 ) ABCD $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Base set restrictions
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $( Extend class notation with the extensible structure builder
       restriction operator. $)
    cress $a class |`s $.
  $}

  ${
    $d w x $.
    $( Define a multifunction restriction operator for extensible
       structures, which can be used to turn statements about rings into
       statements about subrings, modules into submodules, etc.  This
       definition knows nothing about individual structures and merely
       truncates the ` Base ` set while leaving operators alone; individual
       kinds of structures will need to handle this behavior, by ignoring
       operators' values outside the range (like ` Ring ` ), defining a
       function using the base set and applying that (like ` TopGrp ` ), or
       explicitly truncating the slot before use (like ` MetSp ` ).

       (Credit for this operator goes to Mario Carneiro.)

       See ~ ressbas for the altered base set, and ~ resseqnbas
       ( ~ subrg0 , ~ ressplusg , ~ subrg1 , ~ ressmulr ) for the
       (un)altered other operations.  (Contributed by Stefan O'Rear,
       29-Nov-2014.) $)
    df-ress $a |- |`s = ( w e. _V , x e. _V |-> if ( ( Base ` w ) C_ x , w , (
      w
  sSet <. ( Base ` ndx ) , ( x i^i ( Base ` w ) ) >. ) ) ) $.
  $}

  ${
    $d a w $.
    $( The structure restriction is a proper operator, so it can be used
       with ~ ovprc1 .  (Contributed by Stefan O'Rear, 29-Nov-2014.) $)
    reldmress $p |- Rel dom |`s $=
    ( vw va cvv cv cbs cfv wss cnx cin cop csts cif cress df-ress reldmmpo
    co ) ACCBADZEFZBDZGQQHEFSRIJKPLMBANO $.
  $}

  ${
    $d A a $.  $d A w $.  $d B a $.  $d B w $.  $d W a $.  $d W w $.
    $d a w $.
    ressval.h1 $e |- R = ( W |`s A ) $.
    ressval.h2 $e |- B = ( Base ` W ) $.
    $( Value of structure restriction.  (Contributed by Stefan O'Rear,
       29-Nov-2014.) $)
    ressval $p |- ( ( W e. X /\ A e. Y ) -> R = if ( B C_ A , W , ( W sSet <. (
  Base ` ndx ) , ( A i^i B ) >. ) ) ) $=
    ( vw va wcel wa cress co wss cbs cfv csts cvv wceq cnx cin cop cif elex
    simpl ovex ifcl sylancl cv fveq2d eqtr4di simpr sseq12d ineq12d oveq12d
    opeq2d ifbieq12d df-ress ovmpoga mpd3an3 syl2an eqtrid ) DEKZAFKZLCDAMN
    ZBAOZDDUAPQZABUBZUCZRNZUDZGVDDSKZASKZVFVLTZVEDEUEAFUEVMVNVLSKZVOVMVNLVM
    VKSKVPVMVNUFDVJRUGVGDVKSUHUIIDAJSSIUJZPQZJUJZOZVQVQVHVSVRUBZUCZRNZUDVLM
    SVQDTZVSATZLZVTVGVQWCDVKWFVRBVSAWFVRDPQBWFVQDPWDWEUFZUKHULZWDWEUMZUNWGW
    FVQDWBVJRWGWFWAVIVHWFVSAVRBWIWHUOUQUPURJIUSUTVAVBVC $.
  $}

  ${
    ressid2.h1 $e |- R = ( W |`s A ) $.
    ressid2.h2 $e |- B = ( Base ` W ) $.
    $( General behavior of trivial restriction.  (Contributed by Stefan
       O'Rear, 29-Nov-2014.) $)
    ressid2 $p |- ( ( B C_ A /\ W e. X /\ A e. Y ) -> R = W ) $=
    ( wss wcel wceq wa cnx cbs cfv cin cop csts co cif ressval iftrue 3impb
    sylan9eqr ) BAIZDEJZAFJZCDKUFUGLUECUEDDMNOABPQRSZTDABCDEFGHUAUEDUHUBUDU
    C $.
  $}

  ${
    ressval2.h1 $e |- R = ( W |`s A ) $.
    ressval2.h2 $e |- B = ( Base ` W ) $.
    $( Value of nontrivial structure restriction.  (Contributed by Stefan
       O'Rear, 29-Nov-2014.) $)
    ressval2 $p |- ( ( -. B C_ A /\ W e. X /\ A e. Y ) -> R = ( W sSet <. (
      Base
  ` ndx ) , ( A i^i B ) >. ) ) $=
    ( wss wn wcel cnx cbs cfv cin cop csts co wceq wa cif ressval sylan9eqr
    iffalse 3impb ) BAIZJZDEKZAFKZCDLMNABOPQRZSUHUITUGCUFDUJUAUJABCDEFGHUBU
    FDUJUDUCUE $.
  $}

  ${
    ressbas.h1 $e |- R = ( W |`s A ) $.
    ressbas.h2 $e |- B = ( Base ` W ) $.
    $( Base set of a structure restriction.  (Contributed by Stefan O'Rear,
       26-Nov-2014.)  (Proof shortened by AV, 7-Nov-2024.) $)
    ressbas $p |- ( A e. V -> ( A i^i B ) = ( Base ` R ) ) $=
    ( cvv wcel cin cbs cfv wceq wss w3a fveq2d 3eqtr4a 3expib wn c0 sseqin2
    wa wi simp1 sylib ressid2 cnx cop csts simp2 fvexi inex2 baseid sylancl
    co setsid ressval2 eqtr4d in0 fvprc eqtrid ineq2d cress base0 reldmress
    pm2.61i eqcomi oveqprc eqtrd adantr pm2.61ian ) EHIZADIZABJZCKLZMZBANZV
    LVMUBVPUCVQVLVMVPVQVLVMOZBEKLZVNVOGVRVQVNBMVQVLVMUDBAUAUEVRCEKABCEHDFGU
    FPQRVQSZVLVMVPVTVLVMOZVNEUGKLVNUHUIUOZKLZVOWAVLVNHIVNWCMVTVLVMUJBABEKGU
    KULHVNKHEUMUPUNWACWBKABCEHDFGUQPURRVFVLSZVPVMWDVNVSVOWDATJTVNVSAUSWDBTA
    WDBVSTGEKUTZVAVBWEQKVCEACTTKLVDVGFVEVHVIVJVK $.
  $}

  ${
    ressbasssg.h1 $e |- R = ( W |`s A ) $.
    ressbasssg.h2 $e |- B = ( Base ` W ) $.
    $( The base set of a restriction to ` A ` is a subset of ` A ` and the
       base set ` B ` of the original structure.  (Contributed by SN,
       10-Jan-2025.) $)
    ressbasssg $p |- ( Base ` R ) C_ ( A i^i B ) $=
    ( cvv wcel cbs cfv cin wss ressbas ssid eqsstrrdi wn c0 cress reldmress
    co ovprc2 eqtrid fveq2d base0 0ss eqsstrri eqsstrdi pm2.61i ) AGHZCIJZA
    BKZLUIUJUKUKABCGDEFMUKNOUIPZUJQIJZUKULCQIULCDARTQEDARSUAUBUCUMQUKUDUKUE
    UFUGUH $.
  $}

  ${
    ressbas2.h1 $e |- R = ( W |`s A ) $.
    ressbas2.h2 $e |- B = ( Base ` W ) $.
    $( Base set of a structure restriction.  (Contributed by Mario
       Carneiro, 2-Dec-2014.) $)
    ressbas2 $p |- ( A C_ B -> A = ( Base ` R ) ) $=
    ( wss cin cbs cfv wceq dfss2 biimpi cvv wcel fvexi ssex ressbas eqtr3d
    syl ) ABGZABHZACIJZUAUBAKABLMUAANOUBUCKABBDIFPQABCNDEFRTS $.
  $}

  ${
    ressbasss.h1 $e |- R = ( W |`s A ) $.
    ressbasss.h2 $e |- B = ( Base ` W ) $.
    $( The base set of a restriction is a subset of the base set of the
       original structure.  (Contributed by Stefan O'Rear, 27-Nov-2014.)
       (Revised by Mario Carneiro, 30-Apr-2015.)  (Proof shortened by SN,
       25-Feb-2025.) $)
    ressbasss $p |- ( Base ` R ) C_ B $=
    ( cbs cfv cin ressbasssg inss2 sstri ) CGHABIBABCDEFJABKL $.
  $}

  ${
    ressbasssOLD.h1 $e |- R = ( W |`s A ) $.
    ressbasssOLD.h2 $e |- B = ( Base ` W ) $.
    $( Obsolete version of ~ ressbas as of 25-Feb-2025.  (Contributed by
       Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario Carneiro,
       30-Apr-2015.)  (New usage is discouraged.)
       (Proof modification is discouraged.) $)
    ressbasssOLD $p |- ( Base ` R ) C_ B $=
    ( cvv wcel cbs cfv wss ressbas inss2 eqsstrrdi wn c0 cress co reldmress
    cin ovprc2 eqtrid fveq2d base0 0ss eqsstrri eqsstrdi pm2.61i ) AGHZCIJZ
    BKUIUJABTBABCGDEFLABMNUIOZUJPIJZBUKCPIUKCDAQRPEDAQSUAUBUCULPBUDBUEUFUGU
    H $.
  $}

  ${
    ressbasss2.h1 $e |- R = ( W |`s A ) $.
    $( The base set of a restriction to ` A ` is a subset of ` A ` .
       (Contributed by SN, 10-Jan-2025.) $)
    ressbasss2 $p |- ( Base ` R ) C_ A $=
    ( cbs cfv cin eqid ressbasssg inss1 sstri ) BEFACEFZGAALBCDLHIALJK $.
  $}

  ${
    resseqnbas.h1 $e |- R = ( W |`s A ) $.
    resseqnbas.h2 $e |- C = ( E ` W ) $.
    resseqnbas.h3 $e |- E = Slot ( E ` ndx ) $.
    resseqnbas.h4 $e |- ( E ` ndx ) =/= ( Base ` ndx ) $.
    $( The components of an extensible structure except the base set remain
       unchanged on a structure restriction.  (Contributed by Mario
       Carneiro, 26-Nov-2014.)  (Revised by Mario Carneiro, 2-Dec-2014.)
       (Revised by AV, 19-Oct-2024.) $)
    resseqnbas $p |- ( A e. V -> C = ( E ` R ) ) $=
    ( wcel cfv cvv cbs w3a fveq2d 3expib wn cnx c0 wceq wss wa eqid ressid2
    wi cin cop csts ressval2 setsnid eqtr4di pm2.61i cress eqcomi reldmress
    co str0 oveqprc eqcomd adantr pm2.61ian eqtr4id ) AEKZBFDLZCDLZHFMKZVDV
    FVEUAZFNLZAUBZVGVDUCVHUFVJVGVDVHVJVGVDOCFDAVICFMEGVIUDZUEPQVJRZVGVDVHVL
    VGVDOZVFFSNLZAVIUGZUHUIUQZDLVEVMCVPDAVICFMEGVKUJPVOVNDFIJUKULQUMVGRZVHV
    DVQVEVFDUNFACTTDLDSDLIURUOGUPUSUTVAVBVC $.
  $}

  ${
    $( All restrictions of the empty set are trivial.  (Contributed by
       Stefan O'Rear, 29-Nov-2014.)  (Revised by Mario Carneiro,
       30-Apr-2015.) $)
    ress0 $p |- ( (/) |`s A ) = (/) $=
    ( cvv wcel c0 cress co wceq wss 0ss 0ex base0 ressid2 mp3an12 reldmress
    eqid ovprc2 pm2.61i ) ABCZDAEFZDGZDAHDBCRTAIJADSDBBSOKLMDAENPQ $.
  $}

  ${
    ressid.h1 $e |- B = ( Base ` W ) $.
    $( Behavior of trivial restriction.  (Contributed by Stefan O'Rear,
       29-Nov-2014.) $)
    ressid $p |- ( W e. X -> ( W |`s B ) = W ) $=
    ( wss wcel cvv cress co wceq ssid cbs fvexi eqid ressid2 mp3an13 ) AAEB
    CFAGFBAHIZBJAKABLDMAAQBCGQNDOP $.
  $}

  ${
    ressinbas.h1 $e |- B = ( Base ` W ) $.
    $( Restriction only cares about the part of the second set which
       intersects the base of the first.  (Contributed by Stefan O'Rear,
       29-Nov-2014.) $)
    ressinbas $p |- ( A e. X -> ( W |`s A ) = ( W |`s ( A i^i B ) ) ) $=
    ( wcel cvv cress co cin wceq elex wss w3a eqid ressid2 syl3an eqtr4d wn
    csts wa ssid incom dfss2 biimpi eqtrid sseqtrrid inex1g cnx cbs cfv cop
    3expb inass inidm ineq2i eqtr2i opeq2i oveq2i ressval2 inss1 sstr mpan2
    con3i 3eqtr4a pm2.61ian c0 reldmress ovprc1 adantr syl ) ADFAGFZCAHIZCA
    BJZHIZKZADLCGFZVLVPBAMZVQVLUAVPVRVQVLVPVRVQVLNVMCVOABVMCGGVMOZEPVRBVNMZ
    VQVQVLVNGFZVOCKVRBBVNBUBVRVNBAJZBABUCVRWBBKBAUDUEUFUGCGLZABGUHZVNBVOCGG
    VOOZEPQRUMVRSZVQVLVPWFVQVLNCUIUJUKZVNULZTICWGVNBJZULZTIZVMVOWHWJCTVNWIW
    GWIABBJZJVNABBUNWLBABUOUPUQURUSABVMCGGVSEUTWFVTSVQVQVLWAVOWKKVTVRVTVNAM
    VRABVABVNAVBVCVDWCWDVNBVOCGGWEEUTQVEUMVFVQSZVPVLWMVMVGVOCAHVHVICVNHVHVI
    RVJVFVK $.
  $}

  ${
    ressval3d.h1 $e |- R = ( S |`s A ) $.
    ressval3d.h2 $e |- B = ( Base ` S ) $.
    ressval3d.h3 $e |- E = ( Base ` ndx ) $.
    ressval3d.h4 $e |- ( ph -> S e. V ) $.
    ressval3d.h5 $e |- ( ph -> Fun S ) $.
    ressval3d.h6 $e |- ( ph -> E e. dom S ) $.
    ressval3d.h7 $e |- ( ph -> A C_ B ) $.
    $( Value of structure restriction, deduction version.  (Contributed by
       AV, 14-Mar-2020.)  (Revised by AV, 3-Jul-2022.)  (Proof shortened by
       AV, 17-Oct-2024.) $)
    ressval3d $p |- ( ph -> R = ( S sSet <. E , A >. ) ) $=
    ( csts co wceq cbs cvv a1i wss cop wn wa wo wi wpss sspss dfpss3 orbi1i
    bitri cnx cfv cin wcel simplr adantl simpl fvexi ssexg ressval2 syl3anc
    syl2an dfss2 biimpi eqcomd adantr opeq12d oveq2d eqtrd cress ressid syl
    ex oveq2 3eqtrd baseid cdm eqeltrrid setsidvald eqtrdi jaoi sylbi mpcom
    ) BCUAZADEFBUBZOPZQZNWEWECBUAUCZUDZBCQZUEZAWHUFZWEBCUGZWKUEWLBCUHWNWJWK
    BCUIUJUKWJWMWKWJAWHWJAUDZDEULRUMZBCUNZUBZOPZWGWOWIEGUOZBSUOZDWSQWEWIAUP
    AWTWJKUQWJWECSUOZXAAWEWIURXBACERIUSTBCSUTVCBCDEGSHIVAVBWOWRWFEOWOWFWRWO
    FWPBWQFWPQZWOJTWJBWQQZAWEXDWIWEWQBWEWQBQBCVDVEVFVGVGVHVFVIVJVNWKAWHWKAU
    DZDEEWPERUMZUBZOPZWGXEDEBVKPZECVKPZEDXIQXEHTWKXIXJQABCEVKVOVGXEWTXJEQAW
    TWKKUQCEGIVLVMVPAEXHQWKAERWPGVQKLAWPFEVRJMVSVTUQXEXGWFEOXEWFXGXEFWPBXFX
    CXEJTXEBCXFWKAURIWAVHVFVIVPVNWBWCWD $.
  $}

  ${
    $( Restriction composition law.  (Contributed by Stefan O'Rear,
       29-Nov-2014.)  (Proof shortened by Mario Carneiro, 2-Dec-2014.) $)
    ressress $p |- ( ( A e. X /\ B e. Y ) -> ( ( W |`s A ) |`s B ) = ( W |`s (
      A
  i^i B ) ) ) $=
    ( cvv wcel wa cress co cin wceq cbs cfv wss wn cop csts eqid syl wi w3a
    simplr simpr1 simpr2 ressval2 syl3anc inass in12 ressbas ineq2d eqtr2id
    cnx eqtri opeq2d oveq12d fvex inex2 setsabs sylancl eqtrd simpll simpr3
    ovexd inss1 sstr mpan2 nsyl inex1g 3eqtr4d exp31 ovex ressid2 3ad2antr3
    mp3an2 in32 simpl eqsstrd dfss2 sylib oveq2d ressinbas 3adant3r3 oveq1d
    3syl ex inss2 sstrid sseqin2 pm2.61ii 3expib c0 ress0 reldmress 3eqtr4a
    ovprc1 a1d pm2.61i ) CFGZADGZBEGZHZCAIJZBIJZCABKZIJZLZUAWSWTXAXGXCMNZBO
    ZCMNZAOZWSWTXAUBZXGUAXIPZXKPZXLXGXMXNHZXLHZXCUMMNZBXHKZQZRJZCXQXEXJKZQZ
    RJZXDXFXPXTCXQAXJKZQRJZYBRJZYCXPXCYEXSYBRXPXNWSWTXCYELXMXNXLUCZXOWSWTXA
    UDZXOWSWTXAUEZAXJXCCFDXCSZXJSZUFUGXPXRYAXQXPYABYDKZXRYAABXJKZKZYLABXJUH
    ZABXJUIUNXPYDXHBXPWTYDXHLZYIAXJXCDCYJYKUJZTUKULUOUPXPWSYAFGYFYCLYHXJXEC
    MUQURXQYDYACFFUSUTVAXPXMXCFGZXAXDXTLXMXNXLVBXPCAIVDXOWSWTXAVCBXHXDXCFEX
    DSZXHSZUFUGXPXJXEOZPWSXEFGZXFYCLXPXKUUAYGUUAXEAOXKABVEXJXEAVFVGVHYHXPWT
    UUBYIABDVIZTXEXJXFCFFXFSYKUFUGVJVKXIXLXGXIXLHZXDXCXFXIWSXAXDXCLZWTXIYRX
    AUUECAIVLBXHXDXCFEYSYTVMVOVNUUDCYDIJZCYAIJZXCXFUUDYDYACIUUDYAYDBKZYDABX
    JVPUUDYDBOUUHYDLUUDYDXHBUUDWTYPXIWSWTXAUEZYQTXIXLVQVRYDBVSVTULWAUUDWTXC
    UUFLUUIAXJCDYKWBTUUDWTUUBXFUUGLZUUIUUCXEXJCFYKWBZWEVJVAWFXKXLXGXKXLHZXD
    CBIJZXFUULXCCBIXKWSWTXCCLXAAXJXCCFDYJYKVMWCWDUULCYMIJZUUGUUMXFUULYMYACI
    UULYAYNYMYOUULYMAOYNYMLUULYMXJABXJWGXKXLVQWHYMAWIVTULWAUULXAUUMUUNLXKWS
    WTXAVCBXJCEYKWBTUULWTUUBUUJXKWSWTXAUEUUCUUKWEVJVAWFWJWKWSPZXGXBUUOWLBIJ
    WLXDXFBWMUUOXCWLBICAIWNWPWDCXEIWNWPWOWQWR $.
  $}

  ${
    $( Restriction absorption law.  (Contributed by Mario Carneiro,
       12-Jun-2015.) $)
    ressabs $p |- ( ( A e. X /\ B C_ A ) -> ( ( W |`s A ) |`s B ) = ( W |`s B )
      )
  $=
    ( wcel wss wa cress co cin cvv wceq ssexg ancoms ressress syldan bilani
    sseqin2 oveq2d eqtrd ) ADEZBAFZGZCAHIBHIZCABJZHIZCBHIUAUBBKEZUDUFLUBUAU
    GBADMNABCDKOPUCUEBCHUBUEBLUABARQST $.
  $}

  ${
    wunress.h1 $e |- ( ph -> U e. WUni ) $.
    wunress.h2 $e |- ( ph -> _om e. U ) $.
    wunress.h3 $e |- ( ph -> W e. U ) $.
    $( Closure of structure restriction in a weak universe.  (Contributed
       by Mario Carneiro, 12-Jan-2017.)  (Proof shortened by AV,
       28-Oct-2024.) $)
    wunress $p |- ( ph -> ( W |`s A ) e. U ) $=
    ( cvv wcel cress co wa cbs cfv wss cnx cin cop eqid c0 csts cif ressval
    wceq sylan basndxelwund incom baseid wunin eqeltrid wunop wunsets ifcld
    wunstr adantr eqeltrd ex wn reldmress ovprc2 eleq1d syl5ibrcom pm2.61d
    wun0 ) ABHIZDBJKZCIZAVEVGAVELVFDMNZBOZDDPMNZBVHQZRZUAKZUBZCADCIVEVFVNUD
    GBVHVFDCHVFSVHSUCUEAVNCIVEAVIDVMCGAVLDCEGAVJVKCEACEFUFAVKVHBQCBVHUGAVHB
    CEADCMVJUHEGUNUIUJUKULUMUOUPUQAVGVEURZTCIACEVDVOVFTCDBJUSUTVAVBVC $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Slot definitions
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend class notation with group (addition) operation. $)
    cplusg $a class +g $.
  $}

  ${
    $( Extend class notation with ring multiplication. $)
    cmulr $a class .r $.
  $}

  ${
    $( Extend class notation with involution. $)
    cstv $a class *r $.
  $}

  ${
    $( Extend class notation with scalar field. $)
    csca $a class Scalar $.
  $}

  ${
    $( Extend class notation with scalar product. $)
    cvsca $a class .s $.
  $}

  ${
    $( Extend class notation with Hermitian form (inner product). $)
    cip $a class .i $.
  $}

  ${
    $( Extend class notation with the topology component of a topological
       space. $)
    cts $a class TopSet $.
  $}

  ${
    $( Extend class notation with "less than or equal to" for posets. $)
    cple $a class le $.
  $}

  ${
    $( Extend class notation with the class of orthocomplementation
       extractors. $)
    coc $a class oc $.
  $}

  ${
    $( Extend class notation with the metric space distance function. $)
    cds $a class dist $.
  $}

  ${
    $( Extend class notation with the uniform structure. $)
    cunif $a class UnifSet $.
  $}

  ${
    $( Extend class notation with the hom-set structure. $)
    chom $a class Hom $.
  $}

  ${
    $( Extend class notation with the composition operation. $)
    cco $a class comp $.
  $}

  ${
    $( Extend class notation with the Euclidean function. $)
    ceuf $a class EuclF $.
  $}

  ${
    $( Define group operation.  In the context of less restrictive
       structures, this operation is also called magma, semigroup or monoid
       operation.  (Contributed by NM, 4-Sep-2011.)  (Revised by Mario
       Carneiro, 14-Aug-2015.)  Use its index-independent form ~ plusgid
       instead.  (New usage is discouraged.) $)
    df-plusg $a |- +g = Slot 2 $.
  $}

  ${
    $( Define ring multiplication.  (Contributed by NM, 4-Sep-2011.)
       (Revised by Mario Carneiro, 14-Aug-2015.)  Use its index-independent
       form ~ mulrid instead.  (New usage is discouraged.) $)
    df-mulr $a |- .r = Slot 3 $.
  $}

  ${
    $( Define the involution function of a *-ring.  (Contributed by NM,
       4-Sep-2011.)  (Revised by Mario Carneiro, 14-Aug-2015.)  Use its
       index-independent form ~ starvid instead.
       (New usage is discouraged.) $)
    df-starv $a |- *r = Slot 4 $.
  $}

  ${
    $( Define scalar field component of a vector space ` v ` .
       (Contributed by NM, 4-Sep-2011.)  (Revised by Mario Carneiro,
       14-Aug-2015.)  Use its index-independent form ~ scaid instead.
       (New usage is discouraged.) $)
    df-sca $a |- Scalar = Slot 5 $.
  $}

  ${
    $( Define scalar product.  (Contributed by NM, 4-Sep-2011.)  (Revised
       by Mario Carneiro, 14-Aug-2015.)  Use its index-independent form
       ~ vscaid instead.  (New usage is discouraged.) $)
    df-vsca $a |- .s = Slot 6 $.
  $}

  ${
    $( Define Hermitian form (inner product).  (Contributed by NM,
       4-Sep-2011.)  (Revised by Mario Carneiro, 14-Aug-2015.)  Use its
       index-independent form ~ ipid instead.
       (New usage is discouraged.) $)
    df-ip $a |- .i = Slot 8 $.
  $}

  ${
    $( Define the topology component of a topological space (structure).
       (Contributed by NM, 4-Sep-2011.)  (Revised by Mario Carneiro,
       14-Aug-2015.)  Use its index-independent form ~ tsetid instead.
       (New usage is discouraged.) $)
    df-tset $a |- TopSet = Slot 9 $.
  $}

  ${
    $( Define "less than or equal to" ordering extractor for posets and
       related structures.  (Contributed by NM, 4-Sep-2011.)  (Revised by
       Mario Carneiro, 14-Aug-2015.)  (Revised by AV, 9-Sep-2021.)  Use its
       index-independent form ~ pleid instead.
       (New usage is discouraged.) $)
    df-ple $a |- le = Slot ; 1 0 $.
  $}

  ${
    $( Define the orthocomplementation extractor for posets and related
       structures.  (Contributed by NM, 4-Sep-2011.)  (Revised by Mario
       Carneiro, 14-Aug-2015.)  Use its index-independent form ~ ocid
       instead.  (New usage is discouraged.) $)
    df-ocomp $a |- oc = Slot ; 1 1 $.
  $}

  ${
    $( Define the distance function component of a metric space
       (structure).  (Contributed by NM, 4-Sep-2011.)  (Revised by Mario
       Carneiro, 14-Aug-2015.)  Use its index-independent form ~ dsid
       instead.  (New usage is discouraged.) $)
    df-ds $a |- dist = Slot ; 1 2 $.
  $}

  ${
    $( Define the uniform structure component of a uniform space.
       (Contributed by Mario Carneiro, 14-Aug-2015.)  Use its
       index-independent form ~ unifid instead.
       (New usage is discouraged.) $)
    df-unif $a |- UnifSet = Slot ; 1 3 $.
  $}

  ${
    $( Define the hom-set component of a category.  (Contributed by Mario
       Carneiro, 2-Jan-2017.)  Use its index-independent form ~ homid
       instead.  (New usage is discouraged.) $)
    df-hom $a |- Hom = Slot ; 1 4 $.
  $}

  ${
    $( Define the composition operation of a category.  (Contributed by
       Mario Carneiro, 2-Jan-2017.)  Use its index-independent form ~ ccoid
       instead.  (New usage is discouraged.) $)
    df-cco $a |- comp = Slot ; 1 5 $.
  $}

  ${
    $( Define the Euclidean function.  (Contributed by Thierry Arnoux,
       22-Mar-2025.)  Use its index-independent form ~ eufid instead.
       (New usage is discouraged.) $)
    df-euf $a |- EuclF = Slot ; 2 1 $.
  $}

  ${
    $( Index value of the ~ df-plusg slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (New usage is discouraged.) $)
    plusgndx $p |- ( +g ` ndx ) = 2 $=
    ( cplusg c2 df-plusg 2nn ndxarg ) ABCDE $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-plusg .
       (Contributed by NM, 20-Oct-2012.) $)
    plusgid $p |- +g = Slot ( +g ` ndx ) $=
    ( cplusg c2 df-plusg 2nn ndxid ) ABCDE $.
  $}

  ${
    $( The index of the slot for the group operation in an extensible
       structure is a positive integer.  (Contributed by AV,
       17-Oct-2024.) $)
    plusgndxnn $p |- ( +g ` ndx ) e. NN $=
    ( cnx cplusg cfv c2 cn plusgndx 2nn eqeltri ) ABCDEFGH $.
  $}

  ${
    $( The index of the slot for the base set is less than the index of the
       slot for the group operation in an extensible structure.
       (Contributed by AV, 17-Oct-2024.) $)
    basendxltplusgndx $p |- ( Base ` ndx ) < ( +g ` ndx ) $=
    ( c1 c2 cnx cbs cfv cplusg clt 1lt2 basendx plusgndx 3brtr4i ) ABCDECFE
    GHIJK $.
  $}

  ${
    $( The slot for the base set is not the slot for the group operation in
       an extensible structure.  (Contributed by AV, 14-Nov-2021.)  (Proof
       shortened by AV, 17-Oct-2024.) $)
    basendxnplusgndx $p |- ( Base ` ndx ) =/= ( +g ` ndx ) $=
    ( cnx cbs cfv cplusg basendxnn nnrei basendxltplusgndx ltneii ) ABCZADC
    IEFGH $.
  $}

  ${
    grpstr.h1 $e |- G = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >. }
      $.
    $( A constructed group is a structure.  Version not depending on the
       implementation of the indices.  (Contributed by AV, 27-Oct-2024.) $)
    grpstr $p |- G Struct <. ( Base ` ndx ) , ( +g ` ndx ) >. $=
    ( cnx cplusg cfv basendxltplusgndx plusgndxnn 2strstr ) ABCEFGDHIJ $.
  $}

  ${
    grpbase.h1 $e |- G = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >. }
  $.
    $( The base set of a constructed group.  (Contributed by Mario
       Carneiro, 2-Aug-2013.)  (Revised by Mario Carneiro, 30-Apr-2015.)
       (Revised by AV, 27-Oct-2024.) $)
    grpbase $p |- ( B e. V -> B = ( Base ` G ) ) $=
    ( cnx cplusg cfv basendxltplusgndx plusgndxnn 2strbas ) ABCFGHDEIJK $.
  $}

  ${
    grpplusg.h1 $e |- G = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      }
  $.
    $( The operation of a constructed group.  (Contributed by Mario
       Carneiro, 2-Aug-2013.)  (Revised by Mario Carneiro, 30-Apr-2015.)
       (Revised by AV, 27-Oct-2024.) $)
    grpplusg $p |- ( .+ e. V -> .+ = ( +g ` G ) ) $=
    ( cplusg cnx cfv basendxltplusgndx plusgndxnn plusgid 2strop ) ABFCGFHD
    EIJKL $.
  $}

  ${
    ressplusg.h1 $e |- H = ( G |`s A ) $.
    ressplusg.h2 $e |- .+ = ( +g ` G ) $.
    $( ` +g ` is unaffected by restriction.  (Contributed by Stefan O'Rear,
       27-Nov-2014.) $)
    ressplusg $p |- ( A e. V -> .+ = ( +g ` H ) ) $=
    ( cplusg plusgid cnx cbs cfv basendxnplusgndx necomi resseqnbas ) ABDHE
    CFGIJKLJHLMNO $.
  $}

  ${
    grpbasex.h1 $e |- B e. _V $.
    grpbasex.h2 $e |- .+ e. _V $.
    grpbasex.h3 $e |- G = { <. 1 , B >. , <. 2 , .+ >. } $.
    $( The base of an explicitly given group.  Note:  This theorem has
       hard-coded structure indices for demonstration purposes.  It is not
       intended for general use; use ~ grpbase instead.
       (New usage is discouraged.)  (Contributed by NM, 17-Oct-2012.) $)
    grpbasex $p |- B = ( Base ` G ) $=
    ( cvv wcel cbs cfv wceq c1 cop cpr cnx cplusg basendx opeq1i plusgndx
    c2 preq12i eqtr4i grpbase ax-mp ) AGHACIJKDABCGCLAMZTBMZNOIJZAMZOPJZBMZ
    NFUHUEUJUFUGLAQRUITBSRUAUBUCUD $.
  $}

  ${
    grpplusgx.h1 $e |- B e. _V $.
    grpplusgx.h2 $e |- .+ e. _V $.
    grpplusgx.h3 $e |- G = { <. 1 , B >. , <. 2 , .+ >. } $.
    $( The operation of an explicitly given group.  Note:  This theorem has
       hard-coded structure indices for demonstration purposes.  It is not
       intended for general use; use ~ grpplusg instead.
       (New usage is discouraged.)  (Contributed by NM, 17-Oct-2012.) $)
    grpplusgx $p |- .+ = ( +g ` G ) $=
    ( cvv wcel cplusg cfv wceq c1 cop cpr cnx cbs basendx opeq1i plusgndx
    c2 preq12i eqtr4i grpplusg ax-mp ) BGHBCIJKEABCGCLAMZTBMZNOPJZAMZOIJZBM
    ZNFUHUEUJUFUGLAQRUITBSRUAUBUCUD $.
  $}

  ${
    $( Index value of the ~ df-mulr slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (New usage is discouraged.) $)
    mulrndx $p |- ( .r ` ndx ) = 3 $=
    ( cmulr c3 df-mulr 3nn ndxarg ) ABCDE $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-mulr .  (Contributed
       by Mario Carneiro, 8-Jun-2013.) $)
    mulridx $p |- .r = Slot ( .r ` ndx ) $=
    ( cmulr c3 df-mulr 3nn ndxid ) ABCDE $.
  $}

  ${
    $( The slot for the base set is not the slot for the ring
       (multiplication) operation in an extensible structure.  (Contributed
       by AV, 16-Feb-2020.)  (Proof shortened by AV, 28-Oct-2024.) $)
    basendxnmulrndx $p |- ( Base ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx cbs cfv c1 cmulr basendx 1re 1lt3 ltneii mulrndx neeqtrri eqnetri
    c3 ) ABCDAECZFDMNDMGHIJKL $.
  $}

  ${
    $( The slot for the group (addition) operation is not the slot for the
       ring (multiplication) operation in an extensible structure.
       (Contributed by AV, 16-Feb-2020.) $)
    plusgndxnmulrndx $p |- ( +g ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx cplusg cfv c2 cmulr plusgndx c3 2re 2lt3 mulrndx neeqtrri eqnetri
    ltneii ) ABCDAECZFDGNDGHIMJKL $.
  $}

  ${
    rngstr.h1 $e |- R = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >. ,
      <.
  ( .r ` ndx ) , .x. >. } $.
    $( A constructed ring is a structure.  (Contributed by Mario Carneiro,
       28-Sep-2013.)  (Revised by Mario Carneiro, 29-Aug-2015.) $)
    rngstr $p |- R Struct <. 1 , 3 >. $=
    ( cnx cbs cfv cop cplusg cmulr ctp c1 c3 cstr c2 1nn basendx 1lt2 2nn
    plusgndx 2lt3 3nn mulrndx strle3 eqbrtri ) CFGHZAIFJHZBIFKHZDILMNIOEUGU
    HUIMPNABDQRSTUAUBUCUDUEUF $.
  $}

  ${
    rngbase.h1 $e |- R = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >. ,
  <. ( .r ` ndx ) , .x. >. } $.
    $( The base set of a constructed ring.  (Contributed by Mario Carneiro,
       2-Oct-2013.)  (Revised by Mario Carneiro, 30-Apr-2015.) $)
    rngbase $p |- ( B e. V -> B = ( Base ` R ) ) $=
    ( cbs c1 c3 cop rngstr baseid cnx cfv csn cplusg cmulr snsstp1 sseqtrri
    ctp strfv ) ACGEHIJABCDFKLMGNAJZOUBMPNBJZMQNDJZTCUBUCUDRFSUA $.
  $}

  ${
    rngplusg.h1 $e |- R = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .x. >. } $.
    $( The additive operation of a constructed ring.  (Contributed by Mario
       Carneiro, 2-Oct-2013.)  (Revised by Mario Carneiro, 30-Apr-2015.) $)
    rngplusg $p |- ( .+ e. V -> .+ = ( +g ` R ) ) $=
    ( cplusg c1 c3 cop rngstr plusgid cnx cfv csn cbs ctp snsstp2 sseqtrri
    cmulr strfv ) BCGEHIJABCDFKLMGNBJZOMPNAJZUBMTNDJZQCUCUBUDRFSUA $.
  $}

  ${
    rngmulr.h1 $e |- R = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >. ,
  <. ( .r ` ndx ) , .x. >. } $.
    $( The multiplicative operation of a constructed ring.  (Contributed by
       Mario Carneiro, 2-Oct-2013.)  (Revised by Mario Carneiro,
       30-Apr-2015.) $)
    rngmulr $p |- ( .x. e. V -> .x. = ( .r ` R ) ) $=
    ( cmulr cop rngstr mulridx cnx cfv csn cbs cplusg ctp snsstp3 sseqtrri
    c1 c3 strfv ) DCGESTHABCDFIJKGLDHZMKNLAHZKOLBHZUBPCUCUDUBQFRUA $.
  $}

  ${
    $( Index value of the ~ df-starv slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (New usage is discouraged.) $)
    starvndx $p |- ( *r ` ndx ) = 4 $=
    ( cstv c4 df-starv 4nn ndxarg ) ABCDE $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-starv .
       (Contributed by Mario Carneiro, 6-Oct-2013.) $)
    starvid $p |- *r = Slot ( *r ` ndx ) $=
    ( cstv c4 df-starv 4nn ndxid ) ABCDE $.
  $}

  ${
    $( The slot for the involution function is not the slot for the base
       set in an extensible structure.  Formerly part of proof for
       ~ ressstarv .  (Contributed by AV, 18-Oct-2024.) $)
    starvndxnbasendx $p |- ( *r ` ndx ) =/= ( Base ` ndx ) $=
    ( cnx cstv cfv cbs wne c4 c1 1lt4 gtneii starvndx basendx neeq12i mpbir
    1re ) ABCZADCZEFGEGFNHIOFPGJKLM $.
  $}

  ${
    $( The slot for the involution function is not the slot for the base
       set in an extensible structure.  Formerly part of proof for
       ~ ressstarv .  (Contributed by AV, 18-Oct-2024.) $)
    starvndxnplusgndx $p |- ( *r ` ndx ) =/= ( +g ` ndx ) $=
    ( cnx cstv cfv cplusg wne c4 c2 2re 2lt4 gtneii starvndx plusgndx mpbir
    neeq12i ) ABCZADCZEFGEGFHIJOFPGKLNM $.
  $}

  ${
    $( The slot for the involution function is not the slot for the base
       set in an extensible structure.  Formerly part of proof for
       ~ ressstarv .  (Contributed by AV, 18-Oct-2024.) $)
    starvndxnmulrndx $p |- ( *r ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx cstv cfv cmulr wne c4 c3 3re 3lt4 gtneii starvndx mulrndx neeq12i
    mpbir ) ABCZADCZEFGEGFHIJOFPGKLMN $.
  $}

  ${
    ressmulr.h1 $e |- S = ( R |`s A ) $.
    ressmulr.h2 $e |- .x. = ( .r ` R ) $.
    $( ` .r ` is unaffected by restriction.  (Contributed by Stefan O'Rear,
       27-Nov-2014.) $)
    ressmulr $p |- ( A e. V -> .x. = ( .r ` S ) ) $=
    ( cmulr mulridx cnx cbs cfv basendxnmulrndx necomi resseqnbas ) ADCHEBF
    GIJKLJHLMNO $.
  $}

  ${
    ressstarv.h1 $e |- S = ( R |`s A ) $.
    ressstarv.h2 $e |- .* = ( *r ` R ) $.
    $( ` *r ` is unaffected by restriction.  (Contributed by Mario
       Carneiro, 9-Oct-2015.) $)
    ressstarv $p |- ( A e. V -> .* = ( *r ` S ) ) $=
    ( cstv starvid starvndxnbasendx resseqnbas ) ADCHEBFGIJK $.
  $}

  ${
    srngstr.h1 $e |- R = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .x. >. } u. { <. ( *r ` ndx ) , .* >. } ) $.
    $( A constructed star ring is a structure.  (Contributed by Mario
       Carneiro, 18-Nov-2013.)  (Revised by Mario Carneiro,
       14-Aug-2015.) $)
    srngstr $p |- R Struct <. 1 , 4 >. $=
    ( cnx cbs cfv cop cplusg cmulr ctp cstv csn cun c1 c4 cstr c3 eqid 3lt4
    rngstr 4nn starvndx strle1 strleun eqbrtri ) CGHIAJGKIBJGLIDJMZGNIZEJOZ
    PQRJSFQTRRUIUKABUIDUIUAUCUJREUDUEUFUBUGUH $.
  $}

  ${
    srngbase.h1 $e |- R = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( .r ` ndx ) , .x. >. } u. { <. ( *r ` ndx ) , .* >. } ) $.
    $( The base set of a constructed star ring.  (Contributed by Mario
       Carneiro, 18-Nov-2013.)  (Revised by Mario Carneiro, 6-May-2015.) $)
    srngbase $p |- ( B e. X -> B = ( Base ` R ) ) $=
    ( cbs c1 c4 cop srngstr baseid cnx cfv csn cplusg cmulr ctp snsstp1 cun
    cstv ssun1 sseqtrri sstri strfv ) ACHFIJKABCDEGLMNHOAKZPUGNQOBKZNRODKZS
    ZCUGUHUITUJUJNUBOEKPZUACUJUKUCGUDUEUF $.
  $}

  ${
    srngplusg.h1 $e |- R = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( .r ` ndx ) , .x. >. } u. { <. ( *r ` ndx ) , .* >. } ) $.
    $( The addition operation of a constructed star ring.  (Contributed by
       Mario Carneiro, 20-Jun-2015.) $)
    srngplusg $p |- ( .+ e. X -> .+ = ( +g ` R ) ) $=
    ( cplusg c1 c4 cop srngstr plusgid cnx cfv csn cbs cmulr ctp snsstp2
    cstv cun ssun1 sseqtrri sstri strfv ) BCHFIJKABCDEGLMNHOBKZPNQOAKZUGNRO
    DKZSZCUHUGUITUJUJNUAOEKPZUBCUJUKUCGUDUEUF $.
  $}

  ${
    srngmulr.h1 $e |- R = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( .r ` ndx ) , .x. >. } u. { <. ( *r ` ndx ) , .* >. } ) $.
    $( The multiplication operation of a constructed star ring.
       (Contributed by Mario Carneiro, 20-Jun-2015.) $)
    srngmulr $p |- ( .x. e. X -> .x. = ( .r ` R ) ) $=
    ( cmulr c1 c4 cop srngstr mulridx cnx cfv csn cbs cplusg ctp snsstp3
    cstv cun ssun1 sseqtrri sstri strfv ) DCHFIJKABCDEGLMNHODKZPNQOAKZNROBK
    ZUGSZCUHUIUGTUJUJNUAOEKPZUBCUJUKUCGUDUEUF $.
  $}

  ${
    srnginvl.h1 $e |- R = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( .r ` ndx ) , .x. >. } u. { <. ( *r ` ndx ) , .* >. } ) $.
    $( The involution function of a constructed star ring.  (Contributed by
       Mario Carneiro, 20-Jun-2015.) $)
    srnginvl $p |- ( .* e. X -> .* = ( *r ` R ) ) $=
    ( cstv c1 c4 cop srngstr starvid cnx cfv csn cbs cplusg cmulr ctp ssun2
    cun sseqtrri strfv ) ECHFIJKABCDEGLMNHOEKPZNQOAKNROBKNSODKTZUEUBCUEUFUA
    GUCUD $.
  $}

  ${
    $( Index value of the ~ df-sca slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (New usage is discouraged.) $)
    scandx $p |- ( Scalar ` ndx ) = 5 $=
    ( csca c5 df-sca 5nn ndxarg ) ABCDE $.
  $}

  ${
    $( Utility theorem: index-independent form of scalar ~ df-sca .
       (Contributed by Mario Carneiro, 19-Jun-2014.) $)
    scaid $p |- Scalar = Slot ( Scalar ` ndx ) $=
    ( csca c5 df-sca 5nn ndxid ) ABCDE $.
  $}

  ${
    $( The slot for the scalar is not the slot for the base set in an
       extensible structure.  (Contributed by AV, 21-Oct-2024.) $)
    scandxnbasendx $p |- ( Scalar ` ndx ) =/= ( Base ` ndx ) $=
    ( cnx csca cfv cbs wne c5 1re 1lt5 gtneii scandx basendx neeq12i mpbir
    c1 ) ABCZADCZEFNENFGHIOFPNJKLM $.
  $}

  ${
    $( The slot for the scalar field is not the slot for the group
       operation in an extensible structure.  Formerly part of proof for
       ~ mgpsca .  (Contributed by AV, 18-Oct-2024.) $)
    scandxnplusgndx $p |- ( Scalar ` ndx ) =/= ( +g ` ndx ) $=
    ( cnx csca cfv cplusg wne c5 c2 2re 2lt5 gtneii scandx plusgndx neeq12i
    mpbir ) ABCZADCZEFGEGFHIJOFPGKLMN $.
  $}

  ${
    $( The slot for the scalar field is not the slot for the ring
       (multiplication) operation in an extensible structure.  Formerly
       part of proof for ~ mgpsca .  (Contributed by AV, 29-Oct-2024.) $)
    scandxnmulrndx $p |- ( Scalar ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx csca cfv cmulr wne c5 c3 3lt5 gtneii scandx mulrndx neeq12i mpbir
    3re ) ABCZADCZEFGEGFNHIOFPGJKLM $.
  $}

  ${
    $( Index value of the ~ df-vsca slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (New usage is discouraged.) $)
    vscandx $p |- ( .s ` ndx ) = 6 $=
    ( cvsca c6 df-vsca 6nn ndxarg ) ABCDE $.
  $}

  ${
    $( Utility theorem: index-independent form of scalar product
       ~ df-vsca .  (Contributed by Mario Carneiro, 2-Oct-2013.)  (Revised
       by Mario Carneiro, 19-Jun-2014.) $)
    vscaid $p |- .s = Slot ( .s ` ndx ) $=
    ( cvsca c6 df-vsca 6nn ndxid ) ABCDE $.
  $}

  ${
    $( The slot for the scalar product is not the slot for the base set in
       an extensible structure.  Formerly part of proof for ~ rmodislmod .
       (Contributed by AV, 18-Oct-2024.) $)
    vscandxnbasendx $p |- ( .s ` ndx ) =/= ( Base ` ndx ) $=
    ( cnx cvsca cfv cbs wne c6 c1 1lt6 gtneii vscandx basendx neeq12i mpbir
    1re ) ABCZADCZEFGEGFNHIOFPGJKLM $.
  $}

  ${
    $( The slot for the scalar product is not the slot for the group
       operation in an extensible structure.  Formerly part of proof for
       ~ rmodislmod .  (Contributed by AV, 18-Oct-2024.) $)
    vscandxnplusgndx $p |- ( .s ` ndx ) =/= ( +g ` ndx ) $=
    ( cnx cvsca cfv cplusg wne c6 c2 2re 2lt6 gtneii vscandx plusgndx mpbir
    neeq12i ) ABCZADCZEFGEGFHIJOFPGKLNM $.
  $}

  ${
    $( The slot for the scalar product is not the slot for the ring
       (multiplication) operation in an extensible structure.  Formerly
       part of proof for ~ rmodislmod .  (Contributed by AV,
       29-Oct-2024.) $)
    vscandxnmulrndx $p |- ( .s ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx cvsca cfv cmulr wne c6 c3 3re 3lt6 gtneii vscandx mulrndx neeq12i
    mpbir ) ABCZADCZEFGEGFHIJOFPGKLMN $.
  $}

  ${
    $( The slot for the scalar product is not the slot for the scalar field
       in an extensible structure.  Formerly part of proof for
       ~ rmodislmod .  (Contributed by AV, 18-Oct-2024.) $)
    vscandxnscandx $p |- ( .s ` ndx ) =/= ( Scalar ` ndx ) $=
    ( cnx cvsca cfv csca wne c6 c5 5lt6 gtneii vscandx scandx neeq12i mpbir
    5re ) ABCZADCZEFGEGFNHIOFPGJKLM $.
  $}

  ${
    lmodstr.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( Scalar ` ndx ) , F >. } u. { <. ( .s ` ndx ) , .x. >. } ) $.
    $( A constructed left module or left vector space is a structure.
       (Contributed by Mario Carneiro, 1-Oct-2013.)  (Revised by Mario
       Carneiro, 29-Aug-2015.) $)
    lmodstr $p |- W Struct <. 1 , 6 >. $=
    ( cnx cbs cfv cop cplusg csca ctp cvsca csn cun c1 c6 cstr c5 1lt2 2lt5
    c2 1nn basendx 2nn 5nn scandx strle3 6nn vscandx strle1 strleun eqbrtri
    plusgndx 5lt6 ) EGHIZAJGKIZBJGLIZDJMZGNIZCJOZPQRJSFQTRRUTVBUQURUSQUCTAB
    DUDUEUAUFUOUBUGUHUIVARCUJUKULUPUMUN $.
  $}

  ${
    lmodbase.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( Scalar ` ndx ) , F >. } u. { <. ( .s ` ndx ) , .x. >. } ) $.
    $( The base set of a constructed left vector space.  (Contributed by
       Mario Carneiro, 2-Oct-2013.)  (Revised by Mario Carneiro,
       29-Aug-2015.) $)
    lmodbase $p |- ( B e. X -> B = ( Base ` W ) ) $=
    ( cbs c1 c6 cop lmodstr baseid cnx cfv csn cplusg csca ctp snsstp1 cun
    cvsca ssun1 sseqtrri sstri strfv ) AEHFIJKABCDEGLMNHOAKZPUGNQOBKZNRODKZ
    SZEUGUHUITUJUJNUBOCKPZUAEUJUKUCGUDUEUF $.
  $}

  ${
    lmodplusg.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( Scalar ` ndx ) , F >. } u. { <. ( .s ` ndx ) , .x. >. } ) $.
    $( The additive operation of a constructed left vector space.
       (Contributed by Mario Carneiro, 2-Oct-2013.)  (Revised by Mario
       Carneiro, 29-Aug-2015.) $)
    lmodplusg $p |- ( .+ e. X -> .+ = ( +g ` W ) ) $=
    ( cplusg c1 c6 cop lmodstr plusgid cnx cfv csn cbs csca ctp snsstp2 cun
    cvsca ssun1 sseqtrri sstri strfv ) BEHFIJKABCDEGLMNHOBKZPNQOAKZUGNRODKZ
    SZEUHUGUITUJUJNUBOCKPZUAEUJUKUCGUDUEUF $.
  $}

  ${
    lmodsca.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( Scalar ` ndx ) , F >. } u. { <. ( .s ` ndx ) , .x. >. } ) $.
    $( The set of scalars of a constructed left vector space.  (Contributed
       by Mario Carneiro, 2-Oct-2013.)  (Revised by Mario Carneiro,
       29-Aug-2015.) $)
    lmodsca $p |- ( F e. X -> F = ( Scalar ` W ) ) $=
    ( csca c1 c6 cop lmodstr scaid cnx cfv csn cbs cplusg ctp snsstp3 cvsca
    cun ssun1 sseqtrri sstri strfv ) DEHFIJKABCDEGLMNHODKZPNQOAKZNROBKZUGSZ
    EUHUIUGTUJUJNUAOCKPZUBEUJUKUCGUDUEUF $.
  $}

  ${
    lmodvsca.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( Scalar ` ndx ) , F >. } u. { <. ( .s ` ndx ) , .x. >. } ) $.
    $( The scalar product operation of a constructed left vector space.
       (Contributed by Mario Carneiro, 2-Oct-2013.)  (Revised by Mario
       Carneiro, 29-Aug-2015.) $)
    lmodvsca $p |- ( .x. e. X -> .x. = ( .s ` W ) ) $=
    ( cvsca c1 c6 cop lmodstr vscaid cnx cfv csn cbs cplusg csca ctp ssun2
    cun sseqtrri strfv ) CEHFIJKABCDEGLMNHOCKPZNQOAKNROBKNSODKTZUEUBEUEUFUA
    GUCUD $.
  $}

  ${
    $( Index value of the ~ df-ip slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (New usage is discouraged.) $)
    ipndx $p |- ( .i ` ndx ) = 8 $=
    ( cip c8 df-ip 8nn ndxarg ) ABCDE $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-ip .  (Contributed
       by Mario Carneiro, 6-Oct-2013.) $)
    ipid $p |- .i = Slot ( .i ` ndx ) $=
    ( cip c8 df-ip 8nn ndxid ) ABCDE $.
  $}

  ${
    $( The slot for the inner product is not the slot for the base set in
       an extensible structure.  (Contributed by AV, 21-Oct-2024.) $)
    ipndxnbasendx $p |- ( .i ` ndx ) =/= ( Base ` ndx ) $=
    ( cnx cip cfv cbs wne c8 c1 1re 1lt8 gtneii ipndx basendx neeq12i mpbir
    ) ABCZADCZEFGEGFHIJOFPGKLMN $.
  $}

  ${
    $( The slot for the inner product is not the slot for the group
       operation in an extensible structure.  (Contributed by AV,
       29-Oct-2024.) $)
    ipndxnplusgndx $p |- ( .i ` ndx ) =/= ( +g ` ndx ) $=
    ( cnx cip cfv cplusg wne c8 c2 2lt8 gtneii ipndx plusgndx neeq12i mpbir
    2re ) ABCZADCZEFGEGFNHIOFPGJKLM $.
  $}

  ${
    $( The slot for the inner product is not the slot for the ring
       (multiplication) operation in an extensible structure.  Formerly
       part of proof for ~ mgpsca .  (Contributed by AV, 29-Oct-2024.) $)
    ipndxnmulrndx $p |- ( .i ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx cip cfv cmulr wne c8 3re 3lt8 gtneii ipndx mulrndx neeq12i mpbir
    c3 ) ABCZADCZEFNENFGHIOFPNJKLM $.
  $}

  ${
    $( The slot for the scalar is not the index of other slots.  Formerly
       part of proof for ~ srasca and ~ sravsca .  (Contributed by AV,
       12-Nov-2024.) $)
    slotsdifipndx $p |- ( ( .s ` ndx ) =/= ( .i ` ndx ) /\ ( Scalar ` ndx ) =/=
      (
  .i ` ndx ) ) $=
    ( cnx cvsca cfv cip wne csca c6 c8 6re 6lt8 vscandx ipndx neeq12i mpbir
    ltneii c5 5re 5lt8 scandx pm3.2i ) ABCZADCZEZAFCZUBEZUCGHEGHIJOUAGUBHKL
    MNUEPHEPHQROUDPUBHSLMNT $.
  $}

  ${
    ipsstr.h1 $e |- A = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s ` ndx )
  , .x. >. , <. ( .i ` ndx ) , I >. } ) $.
    $( Lemma to shorten proofs of ~ ipsbase through ~ ipsvsca .
       (Contributed by Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario
       Carneiro, 29-Aug-2015.)  (Revised by Thierry Arnoux,
       16-Jun-2019.) $)
    ipsstr $p |- A Struct <. 1 , 8 >. $=
    ( cnx cbs cfv cop cplusg cmulr ctp csca cvsca c1 c8 c5 cip cstr c3 eqid
    cun rngstr c6 5nn scandx 5lt6 6nn vscandx 6lt8 8nn ipndx strle3 strleun
    3lt5 eqbrtri ) AIJKBLIMKCLINKFLOZIPKZDLIQKZELIUAKZGLOZUERSLUBHRUCTSUTVD
    BCUTFUTUDUFVAVBVCTUGSDEGUHUIUJUKULUMUNUOUPURUQUS $.
  $}

  ${
    ipsbase.h1 $e |- A = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s ` ndx )
  , .x. >. , <. ( .i ` ndx ) , I >. } ) $.
    $( The base set of a constructed inner product space.  (Contributed by
       Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario Carneiro,
       29-Aug-2015.)  (Revised by Thierry Arnoux, 16-Jun-2019.) $)
    ipsbase $p |- ( B e. V -> B = ( Base ` A ) ) $=
    ( cbs c1 c8 cop ipsstr baseid cnx cfv csn cplusg ctp cmulr snsstp1 csca
    cvsca cip cun ssun1 sseqtrri sstri strfv ) BAJHKLMABCDEFGINOPJQBMZRUKPS
    QCMZPUAQFMZTZAUKULUMUBUNUNPUCQDMPUDQEMPUEQGMTZUFAUNUOUGIUHUIUJ $.
  $}

  ${
    ipsaddg.h1 $e |- A = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s ` ndx )
  , .x. >. , <. ( .i ` ndx ) , I >. } ) $.
    $( The additive operation of a constructed inner product space.
       (Contributed by Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario
       Carneiro, 29-Aug-2015.)  (Revised by Thierry Arnoux,
       16-Jun-2019.) $)
    ipsaddg $p |- ( .+ e. V -> .+ = ( +g ` A ) ) $=
    ( cplusg c1 c8 cop ipsstr plusgid cnx cfv csn cbs ctp cmulr snsstp2 cip
    csca cvsca cun ssun1 sseqtrri sstri strfv ) CAJHKLMABCDEFGINOPJQCMZRPSQ
    BMZUKPUAQFMZTZAULUKUMUBUNUNPUDQDMPUEQEMPUCQGMTZUFAUNUOUGIUHUIUJ $.
  $}

  ${
    ipsmulr.h1 $e |- A = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s ` ndx )
  , .x. >. , <. ( .i ` ndx ) , I >. } ) $.
    $( The multiplicative operation of a constructed inner product space.
       (Contributed by Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario
       Carneiro, 29-Aug-2015.)  (Revised by Thierry Arnoux,
       16-Jun-2019.) $)
    ipsmulr $p |- ( .X. e. V -> .X. = ( .r ` A ) ) $=
    ( cmulr c1 c8 cop ipsstr mulridx cnx cfv csn cbs ctp snsstp3 csca cvsca
    cplusg cip cun ssun1 sseqtrri sstri strfv ) FAJHKLMABCDEFGINOPJQFMZRPSQ
    BMZPUDQCMZUKTZAULUMUKUAUNUNPUBQDMPUCQEMPUEQGMTZUFAUNUOUGIUHUIUJ $.
  $}

  ${
    ipssca.h1 $e |- A = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s ` ndx )
  , .x. >. , <. ( .i ` ndx ) , I >. } ) $.
    $( The set of scalars of a constructed inner product space.
       (Contributed by Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario
       Carneiro, 29-Aug-2015.)  (Revised by Thierry Arnoux,
       16-Jun-2019.) $)
    ipssca $p |- ( S e. V -> S = ( Scalar ` A ) ) $=
    ( csca c1 c8 cop ipsstr scaid cnx cfv csn cvsca ctp cip snsstp1 cbs cun
    cplusg cmulr ssun2 sseqtrri sstri strfv ) DAJHKLMABCDEFGINOPJQDMZRUKPSQ
    EMZPUAQGMZTZAUKULUMUBUNPUCQBMPUEQCMPUFQFMTZUNUDAUNUOUGIUHUIUJ $.
  $}

  ${
    ipsvsca.h1 $e |- A = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s ` ndx )
  , .x. >. , <. ( .i ` ndx ) , I >. } ) $.
    $( The scalar product operation of a constructed inner product space.
       (Contributed by Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario
       Carneiro, 29-Aug-2015.)  (Revised by Thierry Arnoux,
       16-Jun-2019.) $)
    ipsvsca $p |- ( .x. e. V -> .x. = ( .s ` A ) ) $=
    ( cvsca c1 c8 cop ipsstr vscaid cnx cfv csn csca ctp cip snsstp2 cplusg
    cbs cmulr cun ssun2 sseqtrri sstri strfv ) EAJHKLMABCDEFGINOPJQEMZRPSQD
    MZUKPUAQGMZTZAULUKUMUBUNPUDQBMPUCQCMPUEQFMTZUNUFAUNUOUGIUHUIUJ $.
  $}

  ${
    ipsip.h1 $e |- A = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >. ,
  <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s ` ndx )
  , .x. >. , <. ( .i ` ndx ) , I >. } ) $.
    $( The multiplicative operation of a constructed inner product space.
       (Contributed by Stefan O'Rear, 27-Nov-2014.)  (Revised by Mario
       Carneiro, 29-Aug-2015.)  (Revised by Thierry Arnoux,
       16-Jun-2019.) $)
    ipsip $p |- ( I e. V -> I = ( .i ` A ) ) $=
    ( cip c1 c8 cop ipsstr ipid cnx cfv csn csca ctp cvsca cbs cplusg cmulr
    snsstp3 cun ssun2 sseqtrri sstri strfv ) GAJHKLMABCDEFGINOPJQGMZRPSQDMZ
    PUAQEMZUKTZAULUMUKUEUNPUBQBMPUCQCMPUDQFMTZUNUFAUNUOUGIUHUIUJ $.
  $}

  ${
    resssca.h1 $e |- H = ( G |`s A ) $.
    resssca.h2 $e |- F = ( Scalar ` G ) $.
    $( ` Scalar ` is unaffected by restriction.  (Contributed by Mario
       Carneiro, 7-Dec-2014.) $)
    resssca $p |- ( A e. V -> F = ( Scalar ` H ) ) $=
    ( csca scaid scandxnbasendx resseqnbas ) ABDHECFGIJK $.
  $}

  ${
    ressvsca.h1 $e |- H = ( G |`s A ) $.
    ressvsca.h2 $e |- .x. = ( .s ` G ) $.
    $( ` .s ` is unaffected by restriction.  (Contributed by Mario
       Carneiro, 7-Dec-2014.) $)
    ressvsca $p |- ( A e. V -> .x. = ( .s ` H ) ) $=
    ( cvsca vscaid vscandxnbasendx resseqnbas ) ABDHECFGIJK $.
  $}

  ${
    ressip.h1 $e |- H = ( G |`s A ) $.
    ressip.h2 $e |- ., = ( .i ` G ) $.
    $( The inner product is unaffected by restriction.  (Contributed by
       Thierry Arnoux, 16-Jun-2019.) $)
    ressip $p |- ( A e. V -> ., = ( .i ` H ) ) $=
    ( cip ipid ipndxnbasendx resseqnbas ) ADCHEBFGIJK $.
  $}

  ${
    phlstr.h1 $e |- H = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( Scalar ` ndx ) , T >. } u. { <. ( .s ` ndx ) , .x. >. , <. ( .i ` ndx )
  , ., >. } ) $.
    $( A constructed pre-Hilbert space is a structure.  Starting from
       ~ lmodstr (which has 4 members), we chain ~ strleun once more,
       adding an ordered pair to the function, to get all 5 members.
       (Contributed by Mario Carneiro, 1-Oct-2013.)  (Revised by Mario
       Carneiro, 29-Aug-2015.) $)
    phlstr $p |- H Struct <. 1 , 8 >. $=
    ( cnx cbs cfv cop cplusg csca ctp cvsca csn cun cip c1 c8 df-pr 3eqtr4i
    cstr cpr uneq2i unass c6 eqid lmodstr ipndx strle1 6lt8 strleun eqbrtri
    8nn ) EHIJAKHLJBKHMJCKNZHOJDKZPZQZHRJZFKZPZQZSTKUCUPUQVAUDZQUPURVBQZQEV
    CVDVEUPUQVAUAUEGUPURVBUFUBSUGTTUSVBABDCUSUSUHUIUTTFUOUJUKULUMUN $.
  $}

  ${
    phlbase.h1 $e |- H = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( Scalar ` ndx ) , T >. } u. { <. ( .s ` ndx ) , .x. >. , <. ( .i ` ndx )
  , ., >. } ) $.
    $( The base set of a constructed pre-Hilbert space.  (Contributed by
       Mario Carneiro, 6-Oct-2013.)  (Revised by Mario Carneiro,
       29-Aug-2015.) $)
    phlbase $p |- ( B e. X -> B = ( Base ` H ) ) $=
    ( cbs c1 c8 cop phlstr baseid cnx cfv csn cplusg csca ctp snsstp1 cvsca
    cip cpr cun ssun1 sseqtrri sstri strfv ) AEIGJKLABCDEFHMNOIPALZQUJORPBL
    ZOSPCLZTZEUJUKULUAUMUMOUBPDLOUCPFLUDZUEEUMUNUFHUGUHUI $.
  $}

  ${
    phlplusg.h1 $e |- H = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( Scalar ` ndx ) , T >. } u. { <. ( .s ` ndx ) , .x. >. , <. ( .i ` ndx
  ) , ., >. } ) $.
    $( The additive operation of a constructed pre-Hilbert space.
       (Contributed by Mario Carneiro, 6-Oct-2013.)  (Revised by Mario
       Carneiro, 29-Aug-2015.) $)
    phlplusg $p |- ( .+ e. X -> .+ = ( +g ` H ) ) $=
    ( cplusg c1 c8 cop phlstr plusgid cnx cfv csn cbs csca ctp cip sseqtrri
    snsstp2 cvsca cpr cun ssun1 sstri strfv ) BEIGJKLABCDEFHMNOIPBLZQORPALZ
    UJOSPCLZTZEUKUJULUCUMUMOUDPDLOUAPFLUEZUFEUMUNUGHUBUHUI $.
  $}

  ${
    phlsca.h1 $e |- H = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( Scalar ` ndx ) , T >. } u. { <. ( .s ` ndx ) , .x. >. , <. ( .i ` ndx )
  , ., >. } ) $.
    $( The ring of scalars of a constructed pre-Hilbert space.
       (Contributed by Mario Carneiro, 6-Oct-2013.)  (Revised by Mario
       Carneiro, 29-Aug-2015.) $)
    phlsca $p |- ( T e. X -> T = ( Scalar ` H ) ) $=
    ( csca c1 c8 cop phlstr scaid cnx cfv csn cbs cplusg ctp cvsca sseqtrri
    snsstp3 cip cpr cun ssun1 sstri strfv ) CEIGJKLABCDEFHMNOIPCLZQORPALZOS
    PBLZUJTZEUKULUJUCUMUMOUAPDLOUDPFLUEZUFEUMUNUGHUBUHUI $.
  $}

  ${
    phlvsca.h1 $e |- H = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( Scalar ` ndx ) , T >. } u. { <. ( .s ` ndx ) , .x. >. , <. ( .i ` ndx )
  , ., >. } ) $.
    $( The scalar product operation of a constructed pre-Hilbert space.
       (Contributed by Mario Carneiro, 6-Oct-2013.)  (Revised by Mario
       Carneiro, 29-Aug-2015.) $)
    phlvsca $p |- ( .x. e. X -> .x. = ( .s ` H ) ) $=
    ( cvsca c1 c8 cop phlstr vscaid cnx cfv csn cip cpr snsspr1 cplusg csca
    cbs ctp cun ssun2 sseqtrri sstri strfv ) DEIGJKLABCDEFHMNOIPDLZQUJORPFL
    ZSZEUJUKTULOUCPALOUAPBLOUBPCLUDZULUEEULUMUFHUGUHUI $.
  $}

  ${
    phlip.h1 $e |- H = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >. ,
  <. ( Scalar ` ndx ) , T >. } u. { <. ( .s ` ndx ) , .x. >. , <. ( .i ` ndx )
  , ., >. } ) $.
    $( The inner product (Hermitian form) operation of a constructed
       pre-Hilbert space.  (Contributed by Mario Carneiro, 6-Oct-2013.)
       (Revised by Mario Carneiro, 29-Aug-2015.) $)
    phlip $p |- ( ., e. X -> ., = ( .i ` H ) ) $=
    ( cip c1 c8 cop phlstr ipid cnx cfv csn cvsca cpr snsspr2 cbs ctp ssun2
    cplusg csca cun sseqtrri sstri strfv ) FEIGJKLABCDEFHMNOIPFLZQORPDLZUJS
    ZEUKUJTULOUAPALOUDPBLOUEPCLUBZULUFEULUMUCHUGUHUI $.
  $}

  ${
    $( Index value of the ~ df-tset slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (New usage is discouraged.) $)
    tsetndx $p |- ( TopSet ` ndx ) = 9 $=
    ( cts c9 df-tset 9nn ndxarg ) ABCDE $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-tset .  (Contributed
       by NM, 20-Oct-2012.) $)
    tsetid $p |- TopSet = Slot ( TopSet ` ndx ) $=
    ( cts c9 df-tset 9nn ndxid ) ABCDE $.
  $}

  ${
    $( The index of the slot for the group operation in an extensible
       structure is a positive integer.  (Contributed by AV,
       31-Oct-2024.) $)
    tsetndxnn $p |- ( TopSet ` ndx ) e. NN $=
    ( cnx cts cfv c9 cn tsetndx 9nn eqeltri ) ABCDEFGH $.
  $}

  ${
    $( The index of the slot for the base set is less than the index of the
       slot for the topology in an extensible structure.  (Contributed by
       AV, 31-Oct-2024.) $)
    basendxlttsetndx $p |- ( Base ` ndx ) < ( TopSet ` ndx ) $=
    ( c1 c9 cnx cbs cfv cts clt 1lt9 basendx tsetndx 3brtr4i ) ABCDECFEGHIJ
    K $.
  $}

  ${
    $( The slot for the topology is not the slot for the base set in an
       extensible structure.  (Contributed by AV, 21-Oct-2024.)  (Proof
       shortened by AV, 31-Oct-2024.) $)
    tsetndxnbasendx $p |- ( TopSet ` ndx ) =/= ( Base ` ndx ) $=
    ( cnx cbs cfv cts basendxnn nnrei basendxlttsetndx gtneii ) ABCZADCIEFG
    H $.
  $}

  ${
    $( The slot for the topology is not the slot for the group operation in
       an extensible structure.  Formerly part of proof for ~ oppgtset .
       (Contributed by AV, 18-Oct-2024.) $)
    tsetndxnplusgndx $p |- ( TopSet ` ndx ) =/= ( +g ` ndx ) $=
    ( cnx cts cfv cplusg wne c9 c2 2re 2lt9 gtneii tsetndx plusgndx neeq12i
    mpbir ) ABCZADCZEFGEGFHIJOFPGKLMN $.
  $}

  ${
    $( The slot for the topology is not the slot for the ring
       multiplication operation in an extensible structure.  (Contributed
       by AV, 31-Oct-2024.) $)
    tsetndxnmulrndx $p |- ( TopSet ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx cts cfv cmulr wne c9 c3 3lt9 gtneii tsetndx mulrndx neeq12i mpbir
    3re ) ABCZADCZEFGEGFNHIOFPGJKLM $.
  $}

  ${
    $( The slot for the topology is not the slot for the involution in an
       extensible structure.  Formerly part of proof for ~ cnfldfunALT .
       (Contributed by AV, 11-Nov-2024.) $)
    tsetndxnstarvndx $p |- ( TopSet ` ndx ) =/= ( *r ` ndx ) $=
    ( cnx cts cfv cstv wne c9 c4 4lt9 gtneii tsetndx starvndx neeq12i mpbir
    4re ) ABCZADCZEFGEGFNHIOFPGJKLM $.
  $}

  ${
    $( The slots ` Scalar ` , ` .s ` and ` .i ` are different from the slot
       ` TopSet ` .  Formerly part of ~ sralem and proofs using it.
       (Contributed by AV, 29-Oct-2024.) $)
    slotstnscsi $p |- ( ( TopSet ` ndx ) =/= ( Scalar ` ndx ) /\ ( TopSet ` ndx
      )
  =/= ( .s ` ndx ) /\ ( TopSet ` ndx ) =/= ( .i ` ndx ) ) $=
    ( cnx cts cfv csca wne cvsca cip 5re 5lt9 gtneii tsetndx scandx neeq12i
    c9 c5 mpbir c6 6re 6lt9 c8 vscandx 8re 8lt9 ipndx 3pm3.2i ) ABCZADCZEZU
    FAFCZEZUFAGCZEZUHNOEONHIJUFNUGOKLMPUJNQEQNRSJUFNUIQKUAMPULNTETNUBUCJUFN
    UKTKUDMPUE $.
  $}

  ${
    topgrpstr.h1 $e |- W = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( TopSet ` ndx ) , J >. } $.
    $( A constructed topological group is a structure.  (Contributed by
       Mario Carneiro, 29-Aug-2015.) $)
    topgrpstr $p |- W Struct <. 1 , 9 >. $=
    ( cnx cbs cfv cop cplusg cts ctp c1 c9 cstr c2 1nn basendx 1lt2 2nn 9nn
    plusgndx 2lt9 tsetndx strle3 eqbrtri ) DFGHZAIFJHZBIFKHZCILMNIOEUGUHUIM
    PNABCQRSTUBUCUAUDUEUF $.
  $}

  ${
    topgrpbas.h1 $e |- W = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( TopSet ` ndx ) , J >. } $.
    $( The base set of a constructed topological group.  (Contributed by
       Mario Carneiro, 29-Aug-2015.) $)
    topgrpbas $p |- ( B e. X -> B = ( Base ` W ) ) $=
    ( cbs cop topgrpstr baseid cnx cfv csn cplusg cts ctp snsstp1 sseqtrri
    c1 c9 strfv ) ADGESTHABCDFIJKGLAHZMUBKNLBHZKOLCHZPDUBUCUDQFRUA $.
  $}

  ${
    topgrpplusg.h1 $e |- W = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( TopSet ` ndx ) , J >. } $.
    $( The additive operation of a constructed topological group.
       (Contributed by Mario Carneiro, 29-Aug-2015.) $)
    topgrpplusg $p |- ( .+ e. X -> .+ = ( +g ` W ) ) $=
    ( cplusg cop topgrpstr plusgid cnx cfv csn cbs cts ctp snsstp2 sseqtrri
    c1 c9 strfv ) BDGESTHABCDFIJKGLBHZMKNLAHZUBKOLCHZPDUCUBUDQFRUA $.
  $}

  ${
    topgrptset.h1 $e |- W = { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( TopSet ` ndx ) , J >. } $.
    $( The topology of a constructed topological group.  (Contributed by
       Mario Carneiro, 29-Aug-2015.) $)
    topgrptset $p |- ( J e. X -> J = ( TopSet ` W ) ) $=
    ( cts cop topgrpstr tsetid cnx cfv csn cbs cplusg ctp snsstp3 sseqtrri
    c1 c9 strfv ) CDGESTHABCDFIJKGLCHZMKNLAHZKOLBHZUBPDUCUDUBQFRUA $.
  $}

  ${
    resstset.h1 $e |- H = ( G |`s A ) $.
    resstset.h2 $e |- J = ( TopSet ` G ) $.
    $( ` TopSet ` is unaffected by restriction.  (Contributed by Mario
       Carneiro, 13-Aug-2015.) $)
    resstset $p |- ( A e. V -> J = ( TopSet ` H ) ) $=
    ( cts tsetid tsetndxnbasendx resseqnbas ) ADCHEBFGIJK $.
  $}

  ${
    $( Index value of the ~ df-ple slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (Revised by AV, 9-Sep-2021.)
       (New usage is discouraged.) $)
    plendx $p |- ( le ` ndx ) = ; 1 0 $=
    ( cple c1 cc0 cdc df-ple 10nn ndxarg ) ABCDEFG $.
  $}

  ${
    $( Utility theorem: self-referencing, index-independent form of
       ~ df-ple .  (Contributed by NM, 9-Nov-2012.)  (Revised by AV,
       9-Sep-2021.) $)
    pleid $p |- le = Slot ( le ` ndx ) $=
    ( cple c1 cc0 cdc df-ple 10nn ndxid ) ABCDEFG $.
  $}

  ${
    $( The index value of the order slot is a positive integer.  This
       property should be ensured for every concrete coding because
       otherwise it could not be used in an extensible structure (slots
       must be positive integers).  (Contributed by AV, 30-Oct-2024.) $)
    plendxnn $p |- ( le ` ndx ) e. NN $=
    ( cnx cple cfv c1 cc0 cdc cn plendx 10nn eqeltri ) ABCDEFGHIJ $.
  $}

  ${
    $( The index value of the ` Base ` slot is less than the index value of
       the ` le ` slot.  (Contributed by AV, 30-Oct-2024.) $)
    basendxltplendx $p |- ( Base ` ndx ) < ( le ` ndx ) $=
    ( c1 cc0 cdc cnx cbs cfv cple clt 1lt10 basendx plendx 3brtr4i ) AABCDE
    FDGFHIJKL $.
  $}

  ${
    $( The slot for the order is not the slot for the base set in an
       extensible structure.  (Contributed by AV, 21-Oct-2024.)  (Proof
       shortened by AV, 30-Oct-2024.) $)
    plendxnbasendx $p |- ( le ` ndx ) =/= ( Base ` ndx ) $=
    ( cnx cbs cfv cple basendxnn nnrei basendxltplendx gtneii ) ABCZADCIEFG
    H $.
  $}

  ${
    $( The slot for the "less than or equal to" ordering is not the slot
       for the group operation in an extensible structure.  Formerly part
       of proof for ~ oppgle .  (Contributed by AV, 18-Oct-2024.) $)
    plendxnplusgndx $p |- ( le ` ndx ) =/= ( +g ` ndx ) $=
    ( cnx cple cfv cplusg wne c1 cc0 cdc c2 2re 2lt10 gtneii plendx neeq12i
    plusgndx mpbir ) ABCZADCZEFGHZIEISJKLQSRIMONP $.
  $}

  ${
    $( The slot for the "less than or equal to" ordering is not the slot
       for the ring multiplication operation in an extensible structure.
       Formerly part of proof for ~ opsrmulr .  (Contributed by AV,
       1-Nov-2024.) $)
    plendxnmulrndx $p |- ( le ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx cple cfv cmulr wne c1 cc0 cdc c3 3re 3lt10 gtneii mulrndx neeq12i
    plendx mpbir ) ABCZADCZEFGHZIEISJKLQSRIOMNP $.
  $}

  ${
    $( The slot for the "less than or equal to" ordering is not the slot
       for the scalar in an extensible structure.  Formerly part of proof
       for ~ opsrsca .  (Contributed by AV, 1-Nov-2024.) $)
    plendxnscandx $p |- ( le ` ndx ) =/= ( Scalar ` ndx ) $=
    ( cnx cple cfv wne c1 cc0 cdc c5 5re 5lt10 gtneii plendx scandx neeq12i
    csca mpbir ) ABCZAOCZDEFGZHDHSIJKQSRHLMNP $.
  $}

  ${
    $( The slot for the "less than or equal to" ordering is not the slot
       for the scalar product in an extensible structure.  Formerly part of
       proof for ~ opsrvsca .  (Contributed by AV, 1-Nov-2024.) $)
    plendxnvscandx $p |- ( le ` ndx ) =/= ( .s ` ndx ) $=
    ( cnx cple cfv cvsca wne c1 cc0 cdc c6 6re 6lt10 gtneii vscandx neeq12i
    plendx mpbir ) ABCZADCZEFGHZIEISJKLQSRIOMNP $.
  $}

  ${
    $( The index of the slot for the distance is not the index of other
       slots.  Formerly part of proof for ~ cnfldfunALT .  (Contributed by
       AV, 11-Nov-2024.) $)
    slotsdifplendx $p |- ( ( *r ` ndx ) =/= ( le ` ndx ) /\ ( TopSet ` ndx )
      =/=
  ( le ` ndx ) ) $=
    ( cnx cstv cfv cple wne cts c4 cc0 cdc 4re 4lt10 ltneii starvndx plendx
    c1 neeq12i mpbir c9 9re 9lt10 tsetndx pm3.2i ) ABCZADCZEZAFCZUDEZUEGOHI
    ZEGUHJKLUCGUDUHMNPQUGRUHERUHSTLUFRUDUHUANPQUB $.
  $}

  ${
    otpsstr.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( TopSet ` ndx ) , J
      >.
  , <. ( le ` ndx ) , .<_ >. } $.
    $( Functionality of a topological ordered space.  (Contributed by Mario
       Carneiro, 12-Nov-2015.)  (Revised by AV, 9-Sep-2021.) $)
    otpsstr $p |- K Struct <. 1 , ; 1 0 >. $=
    ( cnx cbs cfv cop cts cple ctp c1 cc0 cdc cstr c9 1nn basendx 1lt9 10nn
    9nn tsetndx 9lt10 plendx strle3 eqbrtri ) CFGHZAIFJHZBIFKHZDILMMNOZIPEU
    HUIUJMQUKABDRSTUBUCUDUAUEUFUG $.
  $}

  ${
    otpsbas.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( TopSet ` ndx ) , J
      >.
  , <. ( le ` ndx ) , .<_ >. } $.
    $( The base set of a topological ordered space.  (Contributed by Mario
       Carneiro, 12-Nov-2015.)  (Revised by AV, 9-Sep-2021.) $)
    otpsbas $p |- ( B e. V -> B = ( Base ` K ) ) $=
    ( cbs c1 cc0 cdc cop otpsstr baseid cnx cfv csn cts cple ctp snsstp1
    sseqtrri strfv ) ACGEHHIJKABCDFLMNGOAKZPUCNQOBKZNRODKZSCUCUDUETFUAUB $.
  $}

  ${
    otpstset.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( TopSet ` ndx ) , J
      >.
  , <. ( le ` ndx ) , .<_ >. } $.
    $( The open sets of a topological ordered space.  (Contributed by Mario
       Carneiro, 12-Nov-2015.)  (Revised by AV, 9-Sep-2021.) $)
    otpstset $p |- ( J e. V -> J = ( TopSet ` K ) ) $=
    ( cts c1 cc0 cdc cop otpsstr tsetid cnx cfv csn cbs cple ctp snsstp2
    sseqtrri strfv ) BCGEHHIJKABCDFLMNGOBKZPNQOAKZUCNRODKZSCUDUCUETFUAUB $.
  $}

  ${
    otpsle.h1 $e |- K = { <. ( Base ` ndx ) , B >. , <. ( TopSet ` ndx ) , J >.
      ,
  <. ( le ` ndx ) , .<_ >. } $.
    $( The order of a topological ordered space.  (Contributed by Mario
       Carneiro, 12-Nov-2015.)  (Revised by AV, 9-Sep-2021.) $)
    otpsle $p |- ( .<_ e. V -> .<_ = ( le ` K ) ) $=
    ( cple c1 cc0 cdc cop otpsstr pleid cnx cfv csn cbs cts ctp snsstp3
    sseqtrri strfv ) DCGEHHIJKABCDFLMNGODKZPNQOAKZNROBKZUCSCUDUEUCTFUAUB $.
  $}

  ${
    ressle.h1 $e |- W = ( K |`s A ) $.
    ressle.h2 $e |- .<_ = ( le ` K ) $.
    $( ` le ` is unaffected by restriction.  (Contributed by Mario
       Carneiro, 3-Nov-2015.) $)
    ressle $p |- ( A e. V -> .<_ = ( le ` W ) ) $=
    ( cple pleid plendxnbasendx resseqnbas ) ACEHDBFGIJK $.
  $}

  ${
    $( Index value of the ~ df-ocomp slot.  (Contributed by Mario Carneiro,
       25-Oct-2015.)  (New usage is discouraged.) $)
    ocndx $p |- ( oc ` ndx ) = ; 1 1 $=
    ( coc c1 cdc df-ocomp 1nn0 1nn decnncl ndxarg ) ABBCDBBEFGH $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-ocomp .
       (Contributed by Mario Carneiro, 25-Oct-2015.) $)
    ocid $p |- oc = Slot ( oc ` ndx ) $=
    ( coc c1 cdc df-ocomp 1nn0 1nn decnncl ndxid ) ABBCDBBEFGH $.
  $}

  ${
    $( The slot for the orthocomplementation is not the slot for the base
       set in an extensible structure.  Formerly part of proof for
       ~ thlbas .  (Contributed by AV, 11-Nov-2024.) $)
    basendxnocndx $p |- ( Base ` ndx ) =/= ( oc ` ndx ) $=
    ( cnx cbs cfv coc wne c1 cdc 1re 1nn0 1lt10 declti ltneii basendx ocndx
    1nn neeq12i mpbir ) ABCZADCZEFFFGZEFTHFFFOIIJKLRFSTMNPQ $.
  $}

  ${
    $( The slot for the orthocomplementation is not the slot for the order
       in an extensible structure.  Formerly part of proof for ~ thlle .
       (Contributed by AV, 11-Nov-2024.) $)
    plendxnocndx $p |- ( le ` ndx ) =/= ( oc ` ndx ) $=
    ( cnx cple cfv coc wne c1 cc0 cdc 10re 1nn0 0nn0 1nn 0lt1 ltneii plendx
    declt ocndx neeq12i mpbir ) ABCZADCZEFGHZFFHZEUBUCIFGFJKLMPNTUBUAUCOQRS
    $.
  $}

  ${
    $( Index value of the ~ df-ds slot.  (Contributed by Mario Carneiro,
       14-Aug-2015.)  (New usage is discouraged.) $)
    dsndx $p |- ( dist ` ndx ) = ; 1 2 $=
    ( cds c1 c2 cdc df-ds 1nn0 2nn decnncl ndxarg ) ABCDEBCFGHI $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-ds .  (Contributed
       by Mario Carneiro, 23-Dec-2013.) $)
    dsid $p |- dist = Slot ( dist ` ndx ) $=
    ( cds c1 c2 cdc df-ds 1nn0 2nn decnncl ndxid ) ABCDEBCFGHI $.
  $}

  ${
    $( The index of the slot for the distance in an extensible structure is
       a positive integer.  Formerly part of proof for ~ tmslem .
       (Contributed by AV, 28-Oct-2024.) $)
    dsndxnn $p |- ( dist ` ndx ) e. NN $=
    ( cnx cds cfv c1 c2 cdc cn dsndx 1nn0 2nn decnncl eqeltri ) ABCDEFGHDEI
    JKL $.
  $}

  ${
    $( The index of the slot for the base set is less than the index of the
       slot for the distance in an extensible structure.  Formerly part of
       proof for ~ tmslem .  (Contributed by AV, 28-Oct-2024.) $)
    basendxltdsndx $p |- ( Base ` ndx ) < ( dist ` ndx ) $=
    ( c1 cdc cnx cbs cfv cds clt 1nn 2nn0 1nn0 1lt10 declti basendx 3brtr4i
    c2 dsndx ) AAOBCDECFEGAOAHIJKLMPN $.
  $}

  ${
    $( The slot for the distance is not the slot for the base set in an
       extensible structure.  (Contributed by AV, 21-Oct-2024.)  (Proof
       shortened by AV, 28-Oct-2024.) $)
    dsndxnbasendx $p |- ( dist ` ndx ) =/= ( Base ` ndx ) $=
    ( cnx cbs cfv cds basendxnn nnrei basendxltdsndx gtneii ) ABCZADCIEFGH
    $.
  $}

  ${
    $( The slot for the distance function is not the slot for the group
       operation in an extensible structure.  Formerly part of proof for
       ~ mgpds .  (Contributed by AV, 18-Oct-2024.) $)
    dsndxnplusgndx $p |- ( dist ` ndx ) =/= ( +g ` ndx ) $=
    ( cnx cds cfv cplusg wne c1 c2 cdc 2re 1nn 2lt10 declti gtneii plusgndx
    2nn0 dsndx neeq12i mpbir ) ABCZADCZEFGHZGEGUAIFGGJOOKLMSUATGPNQR $.
  $}

  ${
    $( The slot for the distance function is not the slot for the ring
       multiplication operation in an extensible structure.  (Contributed
       by AV, 31-Oct-2024.) $)
    dsndxnmulrndx $p |- ( dist ` ndx ) =/= ( .r ` ndx ) $=
    ( cnx cds cfv cmulr wne c1 c2 cdc 3re 1nn 2nn0 3nn0 3lt10 declti gtneii
    c3 dsndx mulrndx neeq12i mpbir ) ABCZADCZEFGHZPEPUCIFGPJKLMNOUAUCUBPQRS
    T $.
  $}

  ${
    $( The slots ` Scalar ` , ` .s ` and ` .i ` are different from the slot
       ` dist ` .  Formerly part of ~ sralem and proofs using it.
       (Contributed by AV, 29-Oct-2024.) $)
    slotsdnscsi $p |- ( ( dist ` ndx ) =/= ( Scalar ` ndx ) /\ ( dist ` ndx )
      =/=
  ( .s ` ndx ) /\ ( dist ` ndx ) =/= ( .i ` ndx ) ) $=
    ( cnx cds cfv csca wne cvsca cip c1 c2 cdc 1nn 2nn0 declti gtneii dsndx
    c5 neeq12i mpbir c6 c8 5re 5nn0 5lt10 scandx 6re 6nn0 6lt10 vscandx 8re
    8nn0 8lt10 ipndx 3pm3.2i ) ABCZADCZEZUNAFCZEZUNAGCZEZUPHIJZPEPVAUAHIPKL
    UBUCMNUNVAUOPOUDQRURVASESVAUEHISKLUFUGMNUNVAUQSOUHQRUTVATETVAUIHITKLUJU
    KMNUNVAUSTOULQRUM $.
  $}

  ${
    $( The slot for the distance function is not the slot for the topology
       in an extensible structure.  Formerly part of proof for ~ tngds .
       (Contributed by AV, 29-Oct-2024.) $)
    dsndxntsetndx $p |- ( dist ` ndx ) =/= ( TopSet ` ndx ) $=
    ( cnx cds cfv cts wne c1 c2 cdc c9 9re 1nn 2nn0 9nn0 9lt10 declti dsndx
    gtneii tsetndx neeq12i mpbir ) ABCZADCZEFGHZIEIUCJFGIKLMNOQUAUCUBIPRST
    $.
  $}

  ${
    $( The index of the slot for the distance is not the index of other
       slots.  Formerly part of proof for ~ cnfldfunALT .  (Contributed by
       AV, 11-Nov-2024.) $)
    slotsdifdsndx $p |- ( ( *r ` ndx ) =/= ( dist ` ndx ) /\ ( le ` ndx ) =/= (
  dist ` ndx ) ) $=
    ( cnx cstv cfv cds wne cple c4 c1 c2 cdc 4re 1nn 2nn0 4nn0 4lt10 ltneii
    dsndx neeq12i mpbir cc0 declti starvndx 10re 1nn0 0nn0 2nn declt plendx
    2pos pm3.2i ) ABCZADCZEZAFCZULEZUMGHIJZEGUPKHIGLMNOUAPUKGULUPUBQRSUOHTJ
    ZUPEUQUPUCHTIUDUEUFUIUGPUNUQULUPUHQRSUJ $.
  $}

  ${
    $( Index value of the ~ df-unif slot.  (Contributed by Thierry Arnoux,
       17-Dec-2017.)  (New usage is discouraged.) $)
    unifndx $p |- ( UnifSet ` ndx ) = ; 1 3 $=
    ( cunif c1 c3 cdc df-unif 1nn0 3nn decnncl ndxarg ) ABCDEBCFGHI $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-unif .  (Contributed
       by Thierry Arnoux, 17-Dec-2017.) $)
    unifid $p |- UnifSet = Slot ( UnifSet ` ndx ) $=
    ( cunif c1 c3 cdc df-unif 1nn0 3nn decnncl ndxid ) ABCDEBCFGHI $.
  $}

  ${
    $( The index of the slot for the uniform set in an extensible structure
       is a positive integer.  Formerly part of proof for ~ tuslem .
       (Contributed by AV, 28-Oct-2024.) $)
    unifndxnn $p |- ( UnifSet ` ndx ) e. NN $=
    ( cnx cunif cfv c1 c3 cdc cn unifndx 1nn0 3nn decnncl eqeltri ) ABCDEFG
    HDEIJKL $.
  $}

  ${
    $( The index of the slot for the base set is less than the index of the
       slot for the uniform set in an extensible structure.  Formerly part
       of proof for ~ tuslem .  (Contributed by AV, 28-Oct-2024.) $)
    basendxltunifndx $p |- ( Base ` ndx ) < ( UnifSet ` ndx ) $=
    ( c1 c3 cdc cnx cbs cfv cunif clt 1nn 3nn0 1lt10 declti basendx unifndx
    1nn0 3brtr4i ) AABCDEFDGFHABAIJOKLMNP $.
  $}

  ${
    $( The slot for the uniform set is not the slot for the base set in an
       extensible structure.  (Contributed by AV, 21-Oct-2024.) $)
    unifndxnbasendx $p |- ( UnifSet ` ndx ) =/= ( Base ` ndx ) $=
    ( cnx cbs cfv cunif basendxnn nnrei basendxltunifndx gtneii ) ABCZADCIE
    FGH $.
  $}

  ${
    $( The slot for the uniform set is not the slot for the topology in an
       extensible structure.  Formerly part of proof for ~ tuslem .
       (Contributed by AV, 28-Oct-2024.) $)
    unifndxntsetndx $p |- ( UnifSet ` ndx ) =/= ( TopSet ` ndx ) $=
    ( cnx cunif cfv cts wne c1 c3 cdc 9re 1nn 3nn0 9nn0 9lt10 declti gtneii
    c9 unifndx tsetndx neeq12i mpbir ) ABCZADCZEFGHZPEPUCIFGPJKLMNOUAUCUBPQ
    RST $.
  $}

  ${
    $( The index of the slot for the uniform set is not the index of other
       slots.  Formerly part of proof for ~ cnfldfunALT .  (Contributed by
       AV, 10-Nov-2024.) $)
    slotsdifunifndx $p |- ( ( ( +g ` ndx ) =/= ( UnifSet ` ndx ) /\ ( .r ` ndx
      )
  =/= ( UnifSet ` ndx ) /\ ( *r ` ndx ) =/= ( UnifSet ` ndx ) ) /\ ( ( le ` ndx
  ) =/= ( UnifSet ` ndx ) /\ ( dist ` ndx ) =/= ( UnifSet ` ndx ) ) ) $=
    ( cnx cfv wne c2 c1 c3 cdc 1nn 3nn0 declti ltneii unifndx neeq12i mpbir
    2nn0 c4 cc0 1nn0 3nn declt cplusg cunif cmulr cstv w3a cds wa 2re 2lt10
    cple plusgndx 3re 3lt10 mulrndx 4nn0 4lt10 starvndx 3pm3.2i 10re plendx
    4re 0nn0 3pos 2nn decnncl nnrei 2lt3 dsndx pm3.2i ) AUABZAUBBZCZAUCBZVK
    CZAUDBZVKCZUEAUJBZVKCZAUFBZVKCZUGVLVNVPVLDEFGZCDWAUHEFDHIOUIJKVJDVKWAUK
    LMNVNFWACFWAULEFFHIIUMJKVMFVKWAUNLMNVPPWACPWAVAEFPHIUOUPJKVOPVKWAUQLMNU
    RVRVTVREQGZWACWBWAUSEQFRVBSVCTKVQWBVKWAUTLMNVTEDGZWACWCWAWCEDRVDVEVFEDF
    ROSVGTKVSWCVKWAVHLMNVIVI $.
  $}

  ${
    ressunif.h1 $e |- H = ( G |`s A ) $.
    ressunif.h2 $e |- U = ( UnifSet ` G ) $.
    $( ` UnifSet ` is unaffected by restriction.  (Contributed by Thierry
       Arnoux, 7-Dec-2017.) $)
    ressunif $p |- ( A e. V -> U = ( UnifSet ` H ) ) $=
    ( cunif unifid unifndxnbasendx resseqnbas ) ABDHECFGIJK $.
  $}

  ${
    odrngstr.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( .r ` ndx ) , .x. >. } u. { <. ( TopSet ` ndx ) , J >. , <. ( le ` ndx
  ) , .<_ >. , <. ( dist ` ndx ) , D >. } ) $.
    $( Functionality of an ordered metric ring.  (Contributed by Mario
       Carneiro, 20-Aug-2015.)  (Proof shortened by AV, 15-Sep-2021.) $)
    odrngstr $p |- W Struct <. 1 , ; 1 2 >. $=
    ( cnx cbs cfv cop ctp c1 c2 cdc c9 cc0 1nn0 2nn cplusg cts cple cds cun
    cmulr cstr c3 eqid rngstr 9nn tsetndx 9lt10 10nn plendx 0nn0 2pos declt
    decnncl dsndx strle3 3lt9 strleun eqbrtri ) GIJKALIUAKCLIUFKDLMZIUBKZEL
    IUCKZFLIUDKZBLMZUENNOPZLUGHNUHQVJVEVIACVEDVEUIUJVFVGVHQNRPVJEFBUKULUMUN
    UONROSUPTUQURNOSTUSUTVAVBVCVD $.
  $}

  ${
    odrngbas.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( .r ` ndx ) , .x. >. } u. { <. ( TopSet ` ndx ) , J >. , <. ( le ` ndx
  ) , .<_ >. , <. ( dist ` ndx ) , D >. } ) $.
    $( The base set of an ordered metric ring.  (Contributed by Mario
       Carneiro, 20-Aug-2015.) $)
    odrngbas $p |- ( B e. V -> B = ( Base ` W ) ) $=
    ( cbs c1 c2 cdc cop odrngstr baseid cnx cfv csn ctp cplusg snsstp1 cple
    cmulr cts cds cun ssun1 sseqtrri sstri strfv ) AHJGKKLMNABCDEFHIOPQJRAN
    ZSULQUARCNZQUDRDNZTZHULUMUNUBUOUOQUERENQUCRFNQUFRBNTZUGHUOUPUHIUIUJUK
    $.
  $}

  ${
    odrngplusg.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
  >. , <. ( .r ` ndx ) , .x. >. } u. { <. ( TopSet ` ndx ) , J >. , <. ( le `
  ndx ) , .<_ >. , <. ( dist ` ndx ) , D >. } ) $.
    $( The addition operation of an ordered metric ring.  (Contributed by
       Mario Carneiro, 20-Aug-2015.) $)
    odrngplusg $p |- ( .+ e. V -> .+ = ( +g ` W ) ) $=
    ( cplusg c1 c2 cdc cop odrngstr plusgid cnx cfv csn ctp cbs snsstp2 cts
    cmulr cple cds cun ssun1 sseqtrri sstri strfv ) CHJGKKLMNABCDEFHIOPQJRC
    NZSQUARANZULQUDRDNZTZHUMULUNUBUOUOQUCRENQUERFNQUFRBNTZUGHUOUPUHIUIUJUK
    $.
  $}

  ${
    odrngmulr.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( .r ` ndx ) , .x. >. } u. { <. ( TopSet ` ndx ) , J >. , <. ( le ` ndx
  ) , .<_ >. , <. ( dist ` ndx ) , D >. } ) $.
    $( The multiplication operation of an ordered metric ring.
       (Contributed by Mario Carneiro, 20-Aug-2015.) $)
    odrngmulr $p |- ( .x. e. V -> .x. = ( .r ` W ) ) $=
    ( cmulr c1 c2 cdc cop odrngstr mulridx cnx cfv csn ctp cbs snsstp3 cple
    cplusg cts cds cun ssun1 sseqtrri sstri strfv ) DHJGKKLMNABCDEFHIOPQJRD
    NZSQUARANZQUDRCNZULTZHUMUNULUBUOUOQUERENQUCRFNQUFRBNTZUGHUOUPUHIUIUJUK
    $.
  $}

  ${
    odrngtset.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+
      >.
  , <. ( .r ` ndx ) , .x. >. } u. { <. ( TopSet ` ndx ) , J >. , <. ( le ` ndx
  ) , .<_ >. , <. ( dist ` ndx ) , D >. } ) $.
    $( The open sets of an ordered metric ring.  (Contributed by Mario
       Carneiro, 20-Aug-2015.) $)
    odrngtset $p |- ( J e. V -> J = ( TopSet ` W ) ) $=
    ( cts c1 c2 cdc cop odrngstr tsetid cnx cfv csn ctp cple snsstp1 cplusg
    cds cbs cmulr cun ssun2 sseqtrri sstri strfv ) EHJGKKLMNABCDEFHIOPQJREN
    ZSULQUARFNZQUDRBNZTZHULUMUNUBUOQUERANQUCRCNQUFRDNTZUOUGHUOUPUHIUIUJUK
    $.
  $}

  ${
    odrngle.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .x. >. } u. { <. ( TopSet ` ndx ) , J >. , <. ( le ` ndx )
  , .<_ >. , <. ( dist ` ndx ) , D >. } ) $.
    $( The order of an ordered metric ring.  (Contributed by Mario
       Carneiro, 20-Aug-2015.) $)
    odrngle $p |- ( .<_ e. V -> .<_ = ( le ` W ) ) $=
    ( cple c1 c2 cdc cop odrngstr pleid cnx cfv csn ctp cts cds snsstp2 cbs
    cplusg cmulr cun ssun2 sseqtrri sstri strfv ) FHJGKKLMNABCDEFHIOPQJRFNZ
    SQUARENZULQUBRBNZTZHUMULUNUCUOQUDRANQUERCNQUFRDNTZUOUGHUOUPUHIUIUJUK $.
  $}

  ${
    odrngds.h1 $e |- W = ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >.
      ,
  <. ( .r ` ndx ) , .x. >. } u. { <. ( TopSet ` ndx ) , J >. , <. ( le ` ndx )
  , .<_ >. , <. ( dist ` ndx ) , D >. } ) $.
    $( The metric of an ordered metric ring.  (Contributed by Mario
       Carneiro, 20-Aug-2015.) $)
    odrngds $p |- ( D e. V -> D = ( dist ` W ) ) $=
    ( cds c1 c2 cdc cop odrngstr dsid cnx cfv csn ctp cts snsstp3 cbs cmulr
    cple cplusg cun ssun2 sseqtrri sstri strfv ) BHJGKKLMNABCDEFHIOPQJRBNZS
    QUARENZQUERFNZULTZHUMUNULUBUOQUCRANQUFRCNQUDRDNTZUOUGHUOUPUHIUIUJUK $.
  $}

  ${
    ressds.h1 $e |- H = ( G |`s A ) $.
    ressds.h2 $e |- D = ( dist ` G ) $.
    $( ` dist ` is unaffected by restriction.  (Contributed by Mario
       Carneiro, 26-Aug-2015.) $)
    ressds $p |- ( A e. V -> D = ( dist ` H ) ) $=
    ( cds dsid dsndxnbasendx resseqnbas ) ABDHECFGIJK $.
  $}

  ${
    $( Index value of the ~ df-hom slot.  (Contributed by Mario Carneiro,
       7-Jan-2017.)  (New usage is discouraged.) $)
    homndx $p |- ( Hom ` ndx ) = ; 1 4 $=
    ( chom c1 c4 cdc df-hom 1nn0 4nn decnncl ndxarg ) ABCDEBCFGHI $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-hom .  (Contributed
       by Mario Carneiro, 7-Jan-2017.) $)
    homid $p |- Hom = Slot ( Hom ` ndx ) $=
    ( chom c1 c4 cdc df-hom 1nn0 4nn decnncl ndxid ) ABCDEBCFGHI $.
  $}

  ${
    $( Index value of the ~ df-cco slot.  (Contributed by Mario Carneiro,
       7-Jan-2017.)  (New usage is discouraged.) $)
    ccondx $p |- ( comp ` ndx ) = ; 1 5 $=
    ( cco c1 c5 cdc df-cco 1nn0 5nn decnncl ndxarg ) ABCDEBCFGHI $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-cco .  (Contributed
       by Mario Carneiro, 7-Jan-2017.) $)
    ccoid $p |- comp = Slot ( comp ` ndx ) $=
    ( cco c1 c5 cdc df-cco 1nn0 5nn decnncl ndxid ) ABCDEBCFGHI $.
  $}

  ${
    $( Index value of the Euclidean function slot.  Use ~ ndxarg .
       (Contributed by Thierry Arnoux, 22-Mar-2025.)
       (New usage is discouraged.) $)
    eufndx $p |- ( EuclF ` ndx ) = ; 2 1 $=
    ( ceuf c2 c1 cdc df-euf 2nn0 1nn decnncl ndxarg ) ABCDEBCFGHI $.
  $}

  ${
    $( Utility theorem: index-independent form of ~ df-euf .  (Contributed
       by Thierry Arnoux, 22-Mar-2025.) $)
    eufid $p |- EuclF = Slot ( EuclF ` ndx ) $=
    ( ceuf c2 c1 cdc df-euf 2nn0 1nn decnncl ndxid ) ABCDEBCFGHI $.
  $}

  ${
    $( The slot for the base set is not the slot for the Euclidean function
       in an extensible structure.  (Contributed by Thierry Arnoux,
       9-Nov-2026.) $)
    basendxneufndx $p |- ( Base ` ndx ) =/= ( EuclF ` ndx ) $=
    ( cnx cbs cfv ceuf basendxnn nnrei c1 c2 cdc clt 2nn 1nn0 1lt10 basendx
    declti eufndx 3brtr4i ltneii ) ABCZADCZSEFGHGISTJHGGKLLMONPQR $.
  $}

  ${
    $( The slot for the group (addition) is not the slot for the Euclidean
       function in an extensible structure.  (Contributed by Thierry
       Arnoux, 15-Nov-2026.) $)
    plusgndxneufndx $p |- ( +g ` ndx ) =/= ( EuclF ` ndx ) $=
    ( cnx cplusg cfv ceuf cn0 plusgndx 2nn0 eqeltri nn0rei cdc clt 2nn 1nn0
    c2 c1 2lt10 declti eufndx 3brtr4i ltneii ) ABCZADCZUAUANEFGHINNOJUAUBKN
    ONLMGPQFRST $.
  $}

  ${
    $( The slot for the ring (multiplication) is not the slot for the
       Euclidean function in an extensible structure.  (Contributed by
       Thierry Arnoux, 15-Nov-2026.) $)
    mulrndxneufndx $p |- ( .r ` ndx ) =/= ( EuclF ` ndx ) $=
    ( cnx cmulr cfv ceuf c3 cn0 mulrndx 3nn0 eqeltri nn0rei c2 cdc clt 1nn0
    c1 2nn 3lt10 declti eufndx 3brtr4i ltneii ) ABCZADCZUBUBEFGHIJEKOLUBUCM
    KOEPNHQRGSTUA $.
  $}

  ${
    $( The slot for the scalar product is not the slot for the Euclidean
       function in an extensible structure.  (Contributed by Thierry
       Arnoux, 15-Nov-2026.) $)
    vscandxneufndx $p |- ( .s ` ndx ) =/= ( EuclF ` ndx ) $=
    ( cnx cvsca cfv ceuf c6 cn0 vscandx 6nn0 eqeltri nn0rei c2 cdc clt 1nn0
    c1 2nn 6lt10 declti eufndx 3brtr4i ltneii ) ABCZADCZUBUBEFGHIJEKOLUBUCM
    KOEPNHQRGSTUA $.
  $}

  ${
    $( The slot for the scalar field is not the slot for the Euclidean
       function in an extensible structure.  (Contributed by Thierry
       Arnoux, 15-Nov-2026.) $)
    scandxneufndx $p |- ( Scalar ` ndx ) =/= ( EuclF ` ndx ) $=
    ( cnx csca cfv ceuf c5 cn0 scandx 5nn0 eqeltri nn0rei c2 c1 cdc clt 2nn
    1nn0 5lt10 declti eufndx 3brtr4i ltneii ) ABCZADCZUBUBEFGHIJEKLMUBUCNKL
    EOPHQRGSTUA $.
  $}

  ${
    resseuf.h1 $e |- H = ( G |`s A ) $.
    resseuf.h2 $e |- F = ( EuclF ` G ) $.
    $( The Euclidean function is unaffected by structure restriction.
       (Contributed by Thierry Arnoux, 9-Nov-2026.) $)
    resseuf $p |- ( A e. V -> F = ( EuclF ` H ) ) $=
    ( ceuf eufid cnx cbs cfv basendxneufndx necomi resseqnbas ) ABDHECFGIJK
    LJHLMNO $.
  $}

  ${
    $( The slots ` Base ` , ` Hom ` and ` comp ` are different.
       (Contributed by AV, 5-Mar-2020.)  (Proof shortened by AV,
       28-Oct-2024.) $)
    slotsbhcdif $p |- ( ( Base ` ndx ) =/= ( Hom ` ndx ) /\ ( Base ` ndx ) =/=
      (
  comp ` ndx ) /\ ( Hom ` ndx ) =/= ( comp ` ndx ) ) $=
    ( cnx cbs cfv wne c1 basendx cdc 1re 1nn 4nn0 1nn0 declti ltneii homndx
    c4 1lt10 neeqtrri eqnetri c5 ccondx chom cco 5nn0 deccl nn0rei 5nn 4lt5
    declt 3pm3.2i ) ABCZAUACZDUJAUBCZDUKULDUJEUKFEEOGZUKEUMHEOEIJKPLMNQRUJE
    ULFEESGZULEUNHESEIUCKPLMTQRUKUMULNUMUNULUMUNUMEOKJUDUEEOSKJUFUGUHMTQRUI
    $.
  $}

  ${
    $( The index of the slot for the "less than or equal to" ordering is
       not the index of other slots.  Formerly part of proof for
       ~ prstcleval .  (Contributed by AV, 12-Nov-2024.) $)
    slotsdifplendx2 $p |- ( ( le ` ndx ) =/= ( comp ` ndx ) /\ ( le ` ndx ) =/=
      (
  Hom ` ndx ) ) $=
    ( cnx cple cfv cco wne chom c1 cc0 cdc 10re 1nn0 0nn0 5nn ltneii plendx
    c5 declt neeq12i mpbir c4 5pos ccondx 4nn 4pos homndx pm3.2i ) ABCZADCZ
    EZUGAFCZEZUIGHIZGPIZEULUMJGHPKLMUAQNUGULUHUMOUBRSUKULGTIZEULUNJGHTKLUCU
    DQNUGULUJUNOUERSUF $.
  $}

  ${
    $( The index of the slot for the orthocomplementation is not the index
       of other slots.  Formerly part of proof for ~ prstcocval .
       (Contributed by AV, 12-Nov-2024.) $)
    slotsdifocndx $p |- ( ( oc ` ndx ) =/= ( comp ` ndx ) /\ ( oc ` ndx ) =/= (
  Hom ` ndx ) ) $=
    ( cnx coc cfv cco wne chom c1 cdc c5 1nn decnncl nnrei 5nn declt ltneii
    1nn0 ocndx neeq12i mpbir c4 1lt5 ccondx 4nn 1lt4 homndx pm3.2i ) ABCZAD
    CZEZUGAFCZEZUIGGHZGIHZEULUMULGGPJKLZGGIPPMUANOUGULUHUMQUBRSUKULGTHZEULU
    OUNGGTPPUCUDNOUGULUJUOQUERSUF $.
  $}

  ${
    resshom.h1 $e |- D = ( C |`s A ) $.
    resshom.h2 $e |- H = ( Hom ` C ) $.
    $( ` Hom ` is unaffected by restriction.  (Contributed by Mario
       Carneiro, 5-Jan-2017.) $)
    resshom $p |- ( A e. V -> H = ( Hom ` D ) ) $=
    ( chom homid cnx cbs cfv wne cco w3a slotsbhcdif simp1 ax-mp resseqnbas
    necomd ) ADCHEBFGIJKLZJHLZMZUAJNLZMZUBUDMZOZUBUAMPUGUAUBUCUEUFQTRS $.
  $}

  ${
    ressco.h1 $e |- D = ( C |`s A ) $.
    ressco.h2 $e |- .x. = ( comp ` C ) $.
    $( ` comp ` is unaffected by restriction.  (Contributed by Mario
       Carneiro, 5-Jan-2017.) $)
    ressco $p |- ( A e. V -> .x. = ( comp ` D ) ) $=
    ( cco ccoid cnx cbs cfv chom wne w3a slotsbhcdif simp2 ax-mp resseqnbas
    necomd ) ADCHEBFGIJKLZJMLZNZUAJHLZNZUBUDNZOZUDUANPUGUAUDUCUEUFQTRS $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Definition of the structure product
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
$( Function returning a subspace topology. $)
    $( Extend class notation with the function returning a subspace
       topology. $)
    crest $a class |`t $.
  $}

  ${
    $( Extend class notation with the topology extractor function. $)
    ctopn $a class TopOpen $.
  $}

  ${
    $d j x $.  $d j y $.  $d x y $.
    $( Function returning the subspace topology induced by the topology
       ` j ` and the set ` x ` .  (Contributed by FL, 20-Sep-2010.)
       (Revised by Mario Carneiro, 1-May-2015.) $)
    df-rest $a |- |`t = ( j e. _V , x e. _V |-> ran ( y e. j |-> ( y i^i x ) )
      )
  $.
  $}

  ${
    $( Define the topology extractor function.  This differs from ~ df-tset
       when a structure has been restricted using ~ df-ress ; in this case
       the ` TopSet ` component will still have a topology over the larger
       set, and this function fixes this by restricting the topology as
       well.  (Contributed by Mario Carneiro, 13-Aug-2015.) $)
    df-topn $a |- TopOpen = ( w e. _V |-> ( ( TopSet ` w ) |`t ( Base ` w ) ) )
  $.
  $}

  ${
    $d j x $.  $d j y $.  $d x y $.
    $( The subspace topology operator is a function on pairs.  (Contributed
       by Mario Carneiro, 1-May-2015.) $)
    restfn $p |- |`t Fn ( _V X. _V ) $=
    ( vj vx.wal vy.tru cvv cin cmpt crn crest df-rest vex mptex rnex fnmpoi
    cv ) ADDBCANZCNBNEZFZGHBCAIQCOPAJKLM $.
  $}

  ${
    $( The topology extractor function is a function on the universe.
       (Contributed by Mario Carneiro, 13-Aug-2015.) $)
    topnfn $p |- TopOpen Fn _V $=
    ( vw cvv cv cts cfv cbs crest co ctopn ovex df-topn fnmpti ) ABACZDEZMF
    EZGHINOGJAKL $.
  $}

  ${
    $d A j $.  $d A x $.  $d A y $.  $d J j $.  $d J x $.  $d J y $.
    $d j x $.  $d j y $.  $d x y $.
    $( The subspace topology induced by the topology ` J ` on the set
       ` A ` .  (Contributed by FL, 20-Sep-2010.)  (Revised by Mario
       Carneiro, 1-May-2015.) $)
    restval $p |- ( ( J e. V /\ A e. W ) -> ( J |`t A ) = ran ( x e. J |-> ( x
  i^i A ) ) ) $=
    ( vj vy.tru wcel cvv crest co cin cmpt crn wceq elex mptexg rnexg syl
    cv adantr wa simpl simpr ineq2d mpteq12dv rneqd df-rest ovmpoga mpd3an3
    syl2an ) CDHCIHZBIHZCBJKACATZBLZMZNZOZBEHCDPBEPULUMUQIHZURULUSUMULUPIHU
    SACUOIQUPIRSUAFCBGIIAFTZUNGTZLZMZNUQJIUTCOZVABOZUBZVCUPVFAUTVBCUOVDVEUC
    VFVABUNVDVEUDUEUFUGGAFUHUIUJUK $.
  $}

  ${
    $d A x $.  $d B x $.  $d J x $.
    $( The predicate "is an open set of a subspace topology".  (Contributed
       by FL, 5-Jan-2009.)  (Revised by Mario Carneiro, 15-Dec-2013.) $)
    elrest $p |- ( ( J e. V /\ B e. W ) -> ( A e. ( J |`t B ) <-> E. x e. J A =
      (
  x i^i B ) ) ) $=
    ( wcel wa crest co cv cin cmpt crn wceq wrex restval eleq2d eqid vex
    inex1 elrnmpti bitrdi ) DEGCFGHZBDCIJZGBADAKZCLZMZNZGBUGOADPUDUEUIBACDE
    FQRADUGBUHUHSUFCATUAUBUC $.
  $}

  ${
    $d A x $.  $d J x $.  $d S x $.
    $( Sufficient condition for being an open set in a subspace.
       (Contributed by Jeff Hankins, 11-Jul-2009.)  (Revised by Mario
       Carneiro, 15-Dec-2013.) $)
    elrestr $p |- ( ( J e. V /\ S e. W /\ A e. J ) -> ( A i^i S ) e. ( J |`t S
      )
  ) $=
    ( vx.wal wcel crest co wa cv wceq wrex eqid ineq1 rspceeqv mpan2 elrest
    cin imbitrrid 3impia ) CDGZBEGZACGZABSZCBHIGZUDUFUBUCJUEFKZBSZLFCMZUDUE
    UELUIUENFACUHUEUEUGABOPQFUEBCDERTUA $.
  $}

  ${
    $d A x $.
    $( Value of the structure restriction when the topology input is empty.
       (Contributed by Mario Carneiro, 13-Aug-2015.) $)
    0rest $p |- ( (/) |`t A ) = (/) $=
    ( vx.wal cvv wcel c0 crest co wceq cin cmpt crn restval mpan mpt0 rneqi
    cv 0ex rn0 eqtri wrel eqtrdi cdm relxp restfn fndmi releqi mpbir ovprc2
    cxp pm2.61i ) ACDZEAFGZEHUKULBEBPAIZJZKZEECDUKULUOHQBAECCLMUOEKEUNEBUMN
    ORSUAEAFFUBZTCCUIZTCCUCUPUQUQFUDUEUFUGUHUJ $.
  $}

  ${
    $d A x $.  $d J x $.  $d V x $.
    $( The subspace topology over a subset of the base set is the original
       topology.  (Contributed by Mario Carneiro, 13-Aug-2015.) $)
    restid2 $p |- ( ( A e. V /\ J C_ ~P A ) -> ( J |`t A ) = J ) $=
    ( vx.wal wcel cpw wss wa crest co cv cin cmpt crn cvv wceq pwexg adantr
    simpr ssexd simpl restval syl2anc cid cres sselda dfss2 sylib mpteq2dva
    elpwid mptresid eqtr4di rneqd rnresi eqtrdi eqtrd ) ACEZBAFZGZHZBAIJZDB
    DKZALZMZNZBUTBOEUQVAVEPUTBUROUQUROEUSACQRUQUSSZTUQUSUADABOCUBUCUTVEUDBU
    EZNBUTVDVGUTVDDBVBMVGUTDBVCVBUTVBBEHZVBAGVCVBPVHVBAUTBURVBVFUFUJVBAUGUH
    UIDBUKULUMBUNUOUP $.
  $}

  ${
    $d A x $.  $d A y $.  $d J x $.  $d J y $.  $d x y $.
    $( The subspace topology is a collection of subsets of the restriction
       set.  (Contributed by Mario Carneiro, 13-Aug-2015.) $)
    restsspw $p |- ( J |`t A ) C_ ~P A $=
    ( vx.wal vy.tru crest co cpw cv wcel wss cin wceq wrex cvv wa wb c0 n0i
    cxp syl wfn cdm restfn fndm ax-mp ndmov nsyl2 elrest inss2 sseq1 mpbiri
    ibi rexlimivw velpw sylibr ssriv ) CBAEFZAGZCHZUQIZUSAJZUSURIUTUSDHZAKZ
    LZDBMZVAUTVEUTBNIANIOZUTVEPUTUQQLVFUQUSRBANEENNSZUAEUBVGLUCVGEUDUEUFUGD
    USABNNUHTULVDVADBVDVAVCAJVBAUIUSVCAUJUKUMTCAUNUOUP $.
  $}

  ${
    $d A f $.  $d A x $.  $d A y $.  $d A z $.  $d J f $.  $d J x $.
    $d J y $.  $d J z $.  $d f x $.  $d f y $.  $d f z $.  $d x y $.
    $d x z $.  $d y z $.
    $( The finite intersections operator commutes with restriction.
       (Contributed by Mario Carneiro, 30-Aug-2015.) $)
    firest $p |- ( fi ` ( J |`t A ) ) = ( ( fi ` J ) |`t A ) $=
    ( vy.tru cbvex4vw.vf vz cvv wcel wa crest cfi cfv wceq cv cfn cin c0 wb
    wrex wral syl vx.wal co cint cpw cdif ovex elfi2 ax-mp wf eldifi adantl
    csn wex elin2d elfpw simplbi sseld elrest adantr sylibd ralrimiv eqeq2d
    wss ineq1 ac6sfi syl2anc ciin wne eldifsni ad2antlr iinin1 fvex simpllr
    crn wfn fniinfv simplll intrnfi syl13anc eqeltrd elrestr mp3an2i intiin
    ffn simpr iineq2 eqtrid eleq1d syl5ibrcom expimpd exlimdv mpd rexlimdva
    eleq1 biimtrid sylancr ineq1i eqtr4di ovexd 3expa ralrimiva ssralv sylc
    wi iinfi eqeltrrd imbi1d sylbid rexlimdv impbid eqrdv wn fi0 wrel relxp
    cdm cxp restfn fndmi releqi mpbir ovprc fveq2d ianor fvprc oveq1d 0rest
    wo eqtrdi ovprc2 jaoi sylbi 3eqtr4a pm2.61i ) BFGZAFGZHZBAIUBZJKZBJKZAI
    UBZLYQUAYSUUAYQUAMZYSGZUUBUUAGZUUCUUBCMZUCZLZCYRUDZNOZPULZUEZRZYQUUDYRF
    GZUUCUULQBAIUFCUUBYRFUGUHYQUUGUUDCUUKYQUUEUUKGZHZUUDUUGUUFUUAGZUUOUUEBD
    MZUIZEMZUUSUUQKZAOZLZEUUESZHZDUMZUUPUUOUUENGZUUSUUEAOZLZCBRZEUUESUVEUUO
    UUHNUUEUUNUUEUUIGZYQUUEUUIUUJUJUKZUNZUUOUVIEUUEUUOUUSUUEGUUSYRGZUVIUUOU
    UEYRUUSUUOUVJUUEYRVCZUVKUVJUVNUVFUUEYRUOUPTUQYQUVMUVIQUUNCUUSABFFURUSUT
    VAUVHUVBEUUEBCDUUEUUTLUVGUVAUUSUUEUUTAVDVBVEVFUUOUVDUUPDUUOUURUVCUUPUUO
    UURHZUUPUVCEUUEUVAVGZUUAGUVOUVPEUUEUUTVGZAOZUUAUVOUUEPVHZUVPUVRLUUNUVSY
    QUURUUEUUIPVIVJZEUUEAUUTVKTYTFGZUVOYPUVQYTGUVRUUAGBJVLZYOYPUUNUURVMUVOU
    VQUUQVNUCZYTUVOUUQUUEVOZUVQUWCLUURUWDUUOUUEBUUQWDUKEUUEUUQVPTUVOYOUURUV
    SUVFUWCYTGYOYPUUNUURVQUUOUURWEUVTUUOUVFUURUVLUSUUEBUUQFVRVSVTUVQAYTFFWA
    WBVTUVCUUFUVPUUAUVCUUFEUUEUUSVGZUVPEUUEWCZEUUEUUSUVAWFWGWHWIWJWKWLUUBUU
    FUUAWNWIWMWOYQUUDUUBUUSAOZLZEYTRZUUCYQUWAYPUUDUWIQUWBYOYPWEEUUBAYTFFURW
    PYQUWHUUCEYTYQUUSYTGZUUSUUFLZCBUDZNOZUUJUEZRZUWHUUCXDZYOUWJUWOQYPCUUSBF
    UGUSYQUWKUWPCUWNYQUUEUWNGZHZUWPUWKUUBUUFAOZLZUUCXDUWRUUCUWTUWSYSGUWREUU
    EUWGVGZUWSYSUWRUXAUWEAOZUWSUWRUVSUXAUXBLUWQUVSYQUUEUWMPVIUKZEUUEAUUSVKT
    UUFUWEAUWFWQWRUWRUUMUWGYRGZEUUESZUVSUVFUXAYSGUWRBAIWSUWRUUEBVCZUXDEBSZU
    XEUWRUUEUWMGZUXFUWQUXHYQUUEUWMUUJUJUKZUXHUXFUVFUUEBUOUPTYQUXGUWQYQUXDEB
    YOYPUUSBGUXDUUSABFFWAWTXAUSUXDEUUEBXBXCUXCUWRUWLNUUEUXIUNEUUEUWGYRFXEVS
    XFUUBUWSYSWNWIUWKUWHUWTUUCUWKUWGUWSUUBUUSUUFAVDVBXGWIWMXHXIXHXJXKYQXLZP
    JKPYSUUAXMUXJYRPJBAIIXPZXNFFXQZXNFFXOUXKUXLUXLIXRXSXTYAZYBYCUXJYOXLZYPX
    LZYHUUAPLZYOYPYDUXNUXPUXOUXNUUAPAIUBPUXNYTPAIBJYEYFAYGYIYTAIUXMYJYKYLYM
    YN $.
  $}

  ${
    restid.h1 $e |- X = U. J $.
    $( The subspace topology of the base set is the original topology.
       (Contributed by Jeff Hankins, 9-Jul-2009.)  (Revised by Mario
       Carneiro, 13-Aug-2015.) $)
    restid $p |- ( J e. V -> ( J |`t X ) = J ) $=
    ( wcel cvv cpw wss crest co wceq uniexg eqeltrid eqimss2i sspwuni mpbir
    cuni restid2 sylancl ) ABEZCFEACGHZACIJAKTCAQZFDABLMUAUBCHCUBDNACOPCAFR
    S $.
  $}

  ${
    $d B w $.  $d J w $.  $d W w $.
    topnval.h1 $e |- B = ( Base ` W ) $.
    topnval.h2 $e |- J = ( TopSet ` W ) $.
    $( Value of the topology extractor function.  (Contributed by Mario
       Carneiro, 13-Aug-2015.) $)
    topnval $p |- ( J |`t B ) = ( TopOpen ` W ) $=
    ( vw cvv wcel crest co ctopn cfv wceq cv cts cbs fveq2 eqtr4di c0 fvprc
    oveq12d df-topn ovex fvmpt eqcomd 0rest eqtrid oveq1d 3eqtr4a pm2.61i
    wn ) CGHZBAIJZCKLZMULUNUMFCFNZOLZUOPLZIJUMGKUOCMZUPBUQAIURUPCOLZBUOCOQE
    RURUQCPLAUOCPQDRUAFUBBAIUCUDUEULUKZSAIJSUMUNAUFUTBSAIUTBUSSECOTUGUHCKTU
    IUJ $.
  $}

  ${
    topnid.h1 $e |- B = ( Base ` W ) $.
    topnid.h2 $e |- J = ( TopSet ` W ) $.
    $( Value of the topology extractor function when the topology is
       defined over the same set as the base.  (Contributed by Mario
       Carneiro, 13-Aug-2015.) $)
    topnid $p |- ( J C_ ~P B -> J = ( TopOpen ` W ) ) $=
    ( cpw wss crest co ctopn cfv cvv wcel cbs fvexi restid2 topnval eqtr3di
    wceq mpan ) BAFGZBAHIZBCJKALMUAUBBSACNDOABLPTABCDEQR $.
  $}

  ${
    topnpropd.h1 $e |- ( ph -> ( Base ` K ) = ( Base ` L ) ) $.
    topnpropd.h2 $e |- ( ph -> ( TopSet ` K ) = ( TopSet ` L ) ) $.
    $( The topology extractor function depends only on the base and
       topology components.  (Contributed by NM, 18-Jul-2006.) $)
    topnpropd $p |- ( ph -> ( TopOpen ` K ) = ( TopOpen ` L ) ) $=
    ( cts cfv cbs crest co ctopn oveq12d eqid topnval 3eqtr3g ) ABFGZBHGZIJ
    CFGZCHGZIJBKGCKGAPRQSIEDLQPBQMPMNSRCSMRMNO $.
  $}

  ${
    $( Extend class notation with a function that converts a basis to its
       corresponding topology. $)
    ctg $a class topGen $.
  $}

  ${
    $( Extend class notation with a function whose value is a product
       topology. $)
    cpt $a class Xt_ $.
  $}

  ${
    $( Extend class notation with group identity element. $)
    c0g $a class 0g $.
  $}

  ${
    $( Extend class notation to include finitely supported group sums. $)
    cgsu $a class gsum $.
  $}

  ${
    $d e g $.  $d e x $.  $d g x $.
    $( Define group identity element.  Remark: this definition is required
       here because the symbol ` 0g ` is already used in ~ df-gsum .  The
       related theorems are provided later, see ~ grpidval .  (Contributed
       by NM, 20-Aug-2011.) $)
    df-0g $a |- 0g = ( g e. _V |-> ( iota e ( e e. ( Base ` g ) /\ A. x e. (
      Base
  ` g ) ( ( e ( +g ` g ) x ) = x /\ ( x ( +g ` g ) e ) = x ) ) ) ) $.
  $}

  ${
    $d f g $.  $d f m $.  $d f n $.  $d f o $.  $d f w $.  $d f x $.
    $d f y $.  $d g m $.  $d g n $.  $d g o $.  $d g w $.  $d g x $.
    $d g y $.  $d m n $.  $d m o $.  $d m w $.  $d m x $.  $d m y $.
    $d n o $.  $d n w $.  $d n x $.  $d n y $.  $d o w $.  $d o x $.
    $d o y $.  $d w x $.  $d w y $.  $d x y $.
    $( Define a finite group sum (also called "iterated sum") of a
       structure.  Given ` G gsum F ` where ` F : A --> ( Base `` G ) ` ,
       the set of indices is ` A ` and the values are given by ` F ` at
       each index.  A group sum over a multiplicative group may be viewed
       as a product.  The definition is meaningful in different contexts,
       depending on the size of the index set ` A ` and each demanding
       different properties of ` G ` .

       1.  If ` A = (/) ` and ` G ` has an identity element, then the sum
       equals this identity.  See ~ gsum0 .

       2.  If ` A = ( M ... N ) ` and ` G ` is any magma, then the sum is
       the sum of the elements, evaluated left-to-right, i.e.,
       ` ( ( F `` 1 ) + ( F `` 2 ) ) + ( F `` 3 ) ` , etc.  See ~ gsumval2
       and ~ gsumnunsn .

       3.  If ` A ` is a finite set (or is nonzero for finitely many
       indices) and ` G ` is a commutative monoid, then the sum adds up
       these elements in some order, which is then uniquely defined.  See
       ~ gsumval3 .

       4.  If ` A ` is an infinite set and ` G ` is a Hausdorff topological
       group, then there is a meaningful sum, but ` gsum ` cannot handle
       this case.  See ~ df-tsms .

       Remark: this definition is required here because the symbol ` gsum `
       is already used in ~ df-prds and ~ df-imas .  The related theorems
       are provided later, see ~ gsumvalx .  (Contributed by FL,
       5-Sep-2010.)  (Revised by FL, 17-Oct-2011.)  (Revised by Mario
       Carneiro, 7-Dec-2014.) $)
    df-gsum $a |- gsum = ( w e. _V , f e. _V |-> [_ { x e. ( Base ` w ) | A. y
      e.
  ( Base ` w ) ( ( x ( +g ` w ) y ) = y /\ ( y ( +g ` w ) x ) = y ) } / o ]_ if
  ( ran f C_ o , ( 0g ` w ) , if ( dom f e. ran ... , ( iota x E. m E. n e. (
  ZZ>= ` m ) ( dom f = ( m ... n ) /\ x = ( seq m ( ( +g ` w ) , f ) ` n ) ) )
  , ( iota x E. g [. ( `' f " ( _V \ o ) ) / y ]. ( g : ( 1 ... ( # ` y ) )
  -1-1-onto-> y /\ x = ( seq 1 ( ( +g ` w ) , ( f o. g ) ) ` ( # ` y ) ) ) ) )
  ) ) $.
  $}

  ${
    $d x y $.
    $( Define a function that converts a basis to its corresponding
       topology.  Equivalent to the definition of a topology generated by a
       basis in [Munkres] p. 78 (see ~ tgval2 ).  The first use of this
       definition is ~ tgval but the token is used in ~ df-pt .  See
       ~ tgval3 for an alternate expression for the value.  (Contributed by
       NM, 16-Jul-2006.) $)
    df-topgen $a |- topGen = ( x e. _V |-> { y | y C_ U. ( x i^i ~P y ) } ) $.
  $}

  ${
    $d f g $.  $d f x $.  $d f y $.  $d f z $.  $d g x $.  $d g y $.
    $d g z $.  $d x y $.  $d x z $.  $d y z $.
    $( Define the product topology on a collection of topologies.  For
       convenience, it is defined on arbitrary collections of sets,
       expressed as a function from some index set to the subbases of each
       factor space.  (Contributed by Mario Carneiro, 3-Feb-2015.) $)
    df-pt $a |- Xt_ = ( f e. _V |-> ( topGen ` { x | E. g ( ( g Fn dom f /\ A.
      y
  e. dom f ( g ` y ) e. ( f ` y ) /\ E. z e. Fin A. y e. ( dom f \ z ) ( g ` y
  ) = U. ( f ` y ) ) /\ x = X_ y e. dom f ( g ` y ) ) } ) ) $.
  $}

  ${
    $( The function constructing structure products. $)
    cprds $a class Xs_ $.
  $}

  ${
    $( The function constructing structure powers. $)
    cpws $a class ^s $.
  $}

  ${
    $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.  $d a h $.
    $d a r $.  $d a s $.  $d a v $.  $d a x $.  $d c d $.  $d c e $.
    $d c f $.  $d c g $.  $d c h $.  $d c r $.  $d c s $.  $d c v $.
    $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d h $.  $d d r $.
    $d d s $.  $d d v $.  $d d x $.  $d e f $.  $d e g $.  $d e h $.
    $d e r $.  $d e s $.  $d e v $.  $d e x $.  $d f g $.  $d f h $.
    $d f r $.  $d f s $.  $d f v $.  $d f x $.  $d g h $.  $d g r $.
    $d g s $.  $d g v $.  $d g x $.  $d h r $.  $d h s $.  $d h v $.
    $d h x $.  $d r s $.  $d r v $.  $d r x $.  $d s v $.  $d s x $.
    $d v x $.
    $( Define a structure product.  This can be a product of groups, rings,
       modules, or ordered topological fields; any unused components will
       have garbage in them but this is usually not relevant for the
       purpose of inheriting the structures present in the factors.
       (Contributed by Stefan O'Rear, 3-Jan-2015.)  (Revised by Thierry
       Arnoux, 15-Jun-2019.)  (Revised by Zhi Wang, 18-Aug-2024.) $)
    df-prds $a |- Xs_ = ( s e. _V , r e. _V |-> [_ X_ x e. dom r ( Base ` ( r `
      x
  ) ) / v ]_ [_ ( f e. v , g e. v |-> X_ x e. dom r ( ( f ` x ) ( Hom ` ( r ` x
  ) ) ( g ` x ) ) ) / h ]_ ( ( { <. ( Base ` ndx ) , v >. , <. ( +g ` ndx ) , (
  f e. v , g e. v |-> ( x e. dom r |-> ( ( f ` x ) ( +g ` ( r ` x ) ) ( g ` x )
  ) ) ) >. , <. ( .r ` ndx ) , ( f e. v , g e. v |-> ( x e. dom r |-> ( ( f ` x
  ) ( .r ` ( r ` x ) ) ( g ` x ) ) ) ) >. } u. { <. ( Scalar ` ndx ) , s >. ,
  <. ( .s ` ndx ) , ( f e. ( Base ` s ) , g e. v |-> ( x e. dom r |-> ( f ( .s
  ` ( r ` x ) ) ( g ` x ) ) ) ) >. , <. ( .i ` ndx ) , ( f e. v , g e. v |-> (
  s gsum ( x e. dom r |-> ( ( f ` x ) ( .i ` ( r ` x ) ) ( g ` x ) ) ) ) ) >. }
  ) u. ( { <. ( TopSet ` ndx ) , ( Xt_ ` ( TopOpen o. r ) ) >. , <. ( le ` ndx
  ) , { <. f , g >. | ( { f , g } C_ v /\ A. x e. dom r ( f ` x ) ( le ` ( r `
  x ) ) ( g ` x ) ) } >. , <. ( dist ` ndx ) , ( f e. v , g e. v |-> sup ( (
  ran ( x e. dom r |-> ( ( f ` x ) ( dist ` ( r ` x ) ) ( g ` x ) ) ) u. { 0 }
  ) , RR* , < ) ) >. } u. { <. ( Hom ` ndx ) , h >. , <. ( comp ` ndx ) , ( a
  e. ( v X. v ) , c e. v |-> ( d e. ( ( 2nd ` a ) h c ) , e e. ( h ` a ) |-> (
  x e. dom r |-> ( ( d ` x ) ( <. ( ( 1st ` a ) ` x ) , ( ( 2nd ` a ) ` x ) >.
  ( comp ` ( r ` x ) ) ( c ` x ) ) ( e ` x ) ) ) ) ) >. } ) ) ) $.
  $}

  ${
    $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.  $d a h $.
    $d a r $.  $d a s $.  $d a v $.  $d a x $.  $d c d $.  $d c e $.
    $d c f $.  $d c g $.  $d c h $.  $d c r $.  $d c s $.  $d c v $.
    $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d h $.  $d d r $.
    $d d s $.  $d d v $.  $d d x $.  $d e f $.  $d e g $.  $d e h $.
    $d e r $.  $d e s $.  $d e v $.  $d e x $.  $d f g $.  $d f h $.
    $d f r $.  $d f s $.  $d f v $.  $d f x $.  $d g h $.  $d g r $.
    $d g s $.  $d g v $.  $d g x $.  $d h r $.  $d h s $.  $d h v $.
    $d h x $.  $d r s $.  $d r v $.  $d r x $.  $d s v $.  $d s x $.
    $d v x $.
    $( The structure product is a well-behaved binary operator.
       (Contributed by Stefan O'Rear, 7-Jan-2015.)  (Revised by Thierry
       Arnoux, 15-Jun-2019.)  (Revised by Zhi Wang, 18-Aug-2024.) $)
    reldmprds $p |- Rel dom Xs_ $=
    ( v.vs vr vv vx.wal vh cbvex4vw.vf cbvex4vw.vg va vc vd ve cfv cbs cmpo
    cv co cnx cop cmpt cun cvv cdm cixp chom cplusg cmulr ctp csca cip cgsu
    cvsca cts ctopn ccom cpt cple cpr wss wbr wral wa copab cds crn cc0 csn
    cxr clt csup cco cxp c2nd c1st csb cprds df-prds reldmmpo ) AUAUABCDBOZ
    UBZDOZVRLZMLUCEFCOZWBGDVSVTFOZLZVTGOZLZWAUDLPUCNQMLWBRQUELFWBWBGDVSWDWF
    WAUELPSNRQUFLFWBWBGDVSWDWFWAUFLPSNRUGQUHLAOZRQUKLFWGMLWBGDVSWCWFWAUKLPS
    NRQUILFWBWBGWGDVSWDWFWAUILPSUJPNRUGTQULLUMVRUNUOLRQUPLWCWEUQWBURWDWFWAU
    PLUSDVSUTVAFGVBRQVCLFWBWBGDVSWDWFWAVCLPSVDVEVFTVGVHVINRUGQUDLEOZRQVJLHW
    BWBVKWBIJHOZVLLZIOZWHPWIWHLKDVSVTJOLVTKOLVTWIVMLLVTWJLRVTWKLWAVJLPPSNNR
    UQTTVNVNVODCFGAKEBHIJVPVQ $.
  $}

  ${
    $d i r $.
    $( Define a structure power, which is just a structure product where
       all the factors are the same.  (Contributed by Mario Carneiro,
       11-Jan-2015.) $)
    df-pws $a |- ^s = ( r e. _V , i e. _V |-> ( ( Scalar ` r ) Xs_ ( i X. { r }
      )
  ) ) $.
  $}

  ${
    $d R x $.
    prdsbasex.h1 $e |- B = X_ x e. dom R ( Base ` ( R ` x ) ) $.
    $( Lemma for structure products.  (Contributed by Mario Carneiro,
       3-Jan-2015.) $)
    prdsbasex $p |- B e. _V $=
    ( cdm cv cfv cbs cixp cvv wcel ixpexg fvexd mprg eqeltri ) BACEZAFZCGZH
    GZIZJDSJKTJKAPAPSJLQPKRHMNO $.
  $}

  ${
    imasvalstr.h1 $e |- U = ( ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) ,
      .+
  >. , <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s `
  ndx ) , .x. >. , <. ( .i ` ndx ) , ., >. } ) u. { <. ( TopSet ` ndx ) , O >.
  , <. ( le ` ndx ) , L >. , <. ( dist ` ndx ) , D >. } ) $.
    $( An image structure value is a structure.  (Contributed by Stefan
       O'Rear, 3-Jan-2015.)  (Revised by Mario Carneiro, 30-Apr-2015.)
       (Revised by Thierry Arnoux, 16-Jun-2019.) $)
    imasvalstr $p |- U Struct <. 1 , ; 1 2 >. $=
    ( cnx cfv cop ctp cun c1 c2 cdc c9 cbs cplusg cmulr csca cvsca cip cple
    cts cds cstr c8 eqid ipsstr cc0 9nn tsetndx 9lt10 10nn plendx 1nn0 0nn0
    2nn 2pos declt decnncl dsndx strle3 8lt9 strleun eqbrtri ) GLUAMANLUBMC
    NLUCMFNOLUDMDNLUEMENLUFMHNOPZLUHMZJNLUGMZINLUIMZBNOZPQQRSZNUJKQUKTVPVKV
    OVKACDEFHVKULUMVLVMVNTQUNSVPJIBUOUPUQURUSQUNRUTVAVBVCVDQRUTVBVEVFVGVHVI
    VJ $.
  $}

  ${
    $( Structure product value is a structure.  (Contributed by Stefan
       O'Rear, 3-Jan-2015.)  (Revised by Mario Carneiro, 30-Apr-2015.)
       (Revised by Thierry Arnoux, 16-Jun-2019.) $)
    prdsvalstr $p |- ( ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx ) , .+ >. ,
  <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s ` ndx )
  , .x. >. , <. ( .i ` ndx ) , ., >. } ) u. ( { <. ( TopSet ` ndx ) , O >. , <.
  ( le ` ndx ) , L >. , <. ( dist ` ndx ) , D >. } u. { <. ( Hom ` ndx ) , H >.
  , <. ( comp ` ndx ) , .xb >. } ) ) Struct <. 1 , ; 1 5 >. $=
    ( cnx cfv cop ctp cun c1 c5 c4 1nn0 cbs cplusg cmulr csca cvsca cip cts
    cple cds chom cco cpr cdc cstr unass eqid imasvalstr 4nn decnncl homndx
    c2 4nn0 5nn 4lt5 declt ccondx strle2 2nn0 2lt4 strleun eqbrtrri ) LUAMA
    NLUBMCNLUCMGNOLUDMDNLUEMFNLUFMINOPZLUGMKNLUHMJNLUIMBNOZPZLUJMZHNLUKMZEN
    ULZPVLVMVQPPQQRUMZNUNVLVMVQUOQQVAUMQSUMZVRVNVQABCDFGVNIJKVNUPUQVOVPVSVR
    HEQSTURUSUTQSRTVBVCVDVEQRTVCUSVFVGQVASTVHURVIVEVJVK $.
  $}

  ${
    prdsbaslem.h1 $e |- ( ph -> U = ( ( { <. ( Base ` ndx ) , B >. , <. ( +g `
  ndx ) , .+ >. , <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. ,
  <. ( .s ` ndx ) , .x. >. , <. ( .i ` ndx ) , ., >. } ) u. ( { <. ( TopSet `
  ndx ) , O >. , <. ( le ` ndx ) , L >. , <. ( dist ` ndx ) , D >. } u. { <. (
  Hom ` ndx ) , H >. , <. ( comp ` ndx ) , .xb >. } ) ) ) $.
    prdsbaslem.h2 $e |- A = ( E ` U ) $.
    prdsbaslem.h3 $e |- E = Slot ( E ` ndx ) $.
    prdsbaslem.h4 $e |- ( ph -> T e. V ) $.
    prdsbaslem.h5 $e |- { <. ( E ` ndx ) , T >. } C_ ( ( { <. ( Base ` ndx ) ,
      B
  >. , <. ( +g ` ndx ) , .+ >. , <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar `
  ndx ) , S >. , <. ( .s ` ndx ) , .x. >. , <. ( .i ` ndx ) , ., >. } ) u. ( {
  <. ( TopSet ` ndx ) , O >. , <. ( le ` ndx ) , L >. , <. ( dist ` ndx ) , D
  >. } u. { <. ( Hom ` ndx ) , H >. , <. ( comp ` ndx ) , .xb >. } ) ) $.
    $( Lemma for ~ prdsbas and similar theorems.  (Contributed by Mario
       Carneiro, 7-Jan-2017.)  (Revised by Thierry Arnoux, 16-Jun-2019.)
       (Revised by AV, 12-Jul-2024.) $)
    prdsbaslem $p |- ( ph -> A = T ) $=
    ( cnx cbs cfv cop cplusg cmulr ctp csca cvsca cip cun cts cple cds chom
    cco cpr c1 c5 cdc prdsvalstr strfv3 ) ABHUCUDUECUFUCUGUEEUFUCUHUEJUFUIU
    CUJUEFUFUCUKUEIUFUCULUENUFUIUMUCUNUEPUFUCUOUEOUFUCUPUEDUFUIUCUQUEMUFUCU
    RUEGUFUSUMUMKLQUTUTVAVBUFRCDEFGIJMNOPVCTUBUASVD $.
  $}

  ${
    $d f g $.  $d f r $.  $d f v $.  $d g r $.  $d g v $.  $d r x $.
    $( Lemma for ~ prdsval .  (Contributed by Stefan O'Rear, 3-Jan-2015.)
       Extracted from the former proof of ~ prdsval , dependency on
       ~ df-hom removed.  (Revised by AV, 13-Oct-2024.) $)
    prdsvallem $p |- ( f e. v , g e. v |-> X_ x e. dom r ( ( f ` x ) ( Hom ` (
      r
  ` x ) ) ( g ` x ) ) ) e. _V $=
    ( cv cfv chom co cixp crn cuni cmap vex wss rnss uniss mp2b rnex uniex
    cdm cpw ovex pwex wcel cvv wral ovssunirn homid strfvss fvssunirn sstri
    cnx rgenw ss2ixp ax-mp dmex ixpconst sseqtri elpwi2 rgen2w mpoexw ) CBF
    ZVCDAEFZUAZAFZCFGZVFDFGZVFVDGZHGZIZJZVDKZLZKZLZKZLZVEMIZUBZBNZWAVSVRVEM
    UCZUDVLVTUECVCVCDVLVSUFWBVLAVEVRJZVSVKVROZAVEUGVLWCOWDAVEVKVJKZLZVRVJVG
    VHUHVJVPOWEVQOWFVROVJVIKZLZVPVIHUMHGUIUJVIVNOWGVOOWHVPOVDVFUKVIVNPWGVOQ
    RULVJVPPWEVQQRULUNAVEVKVRUOUPAVEVRVDENZUQVQVPVOVNVMVDWISTSTSTURUSUTVAVB
    $.
  $}

  ${
    $d .+ h $.  $d .+ r $.  $d .+ s $.  $d .+ v $.  $d ., h $.  $d ., r $.
    $d ., s $.  $d ., v $.  $d .<_ h $.  $d .<_ r $.  $d .<_ s $.
    $d .<_ v $.  $d .X. h $.  $d .X. r $.  $d .X. s $.  $d .X. v $.
    $d .x. h $.  $d .x. r $.  $d .x. s $.  $d .x. v $.  $d .xb h $.
    $d .xb r $.  $d .xb s $.  $d .xb v $.  $d B a $.  $d B c $.  $d B d $.
    $d B e $.  $d B f $.  $d B g $.  $d B h $.  $d B r $.  $d B s $.
    $d B v $.  $d D h $.  $d D r $.  $d D s $.  $d D v $.  $d H a $.
    $d H c $.  $d H d $.  $d H e $.  $d H h $.  $d H r $.  $d H s $.
    $d H v $.  $d I x $.  $d O h $.  $d O r $.  $d O s $.  $d O v $.
    $d R a $.  $d R c $.  $d R d $.  $d R e $.  $d R f $.  $d R g $.
    $d R h $.  $d R r $.  $d R s $.  $d R v $.  $d R x $.  $d S a $.
    $d S c $.  $d S d $.  $d S e $.  $d S f $.  $d S g $.  $d S h $.
    $d S r $.  $d S s $.  $d S v $.  $d S x $.  $d a c $.  $d a d $.
    $d a e $.  $d a f $.  $d a g $.  $d a h $.  $d a ph $.  $d a r $.
    $d a s $.  $d a v $.  $d a x $.  $d c d $.  $d c e $.  $d c f $.
    $d c g $.  $d c h $.  $d c ph $.  $d c r $.  $d c s $.  $d c v $.
    $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d h $.  $d d ph $.
    $d d r $.  $d d s $.  $d d v $.  $d d x $.  $d e f $.  $d e g $.
    $d e h $.  $d e ph $.  $d e r $.  $d e s $.  $d e v $.  $d e x $.
    $d f g $.  $d f h $.  $d f ph $.  $d f r $.  $d f s $.  $d f v $.
    $d f x $.  $d g h $.  $d g ph $.  $d g r $.  $d g s $.  $d g v $.
    $d g x $.  $d h ph $.  $d h r $.  $d h s $.  $d h v $.  $d h x $.
    $d ph r $.  $d ph s $.  $d ph v $.  $d ph x $.  $d r s $.  $d r v $.
    $d r x $.  $d s v $.  $d s x $.  $d v x $.
    prdsval.h1 $e |- P = ( S Xs_ R ) $.
    prdsval.h2 $e |- K = ( Base ` S ) $.
    prdsval.h3 $e |- ( ph -> dom R = I ) $.
    prdsval.h4 $e |- ( ph -> B = X_ x e. I ( Base ` ( R ` x ) ) ) $.
    prdsval.h5 $e |- ( ph -> .+ = ( f e. B , g e. B |-> ( x e. I |-> ( ( f ` x
      )
  ( +g ` ( R ` x ) ) ( g ` x ) ) ) ) ) $.
    prdsval.h6 $e |- ( ph -> .X. = ( f e. B , g e. B |-> ( x e. I |-> ( ( f ` x
      )
  ( .r ` ( R ` x ) ) ( g ` x ) ) ) ) ) $.
    prdsval.h7 $e |- ( ph -> .x. = ( f e. K , g e. B |-> ( x e. I |-> ( f ( .s
      `
  ( R ` x ) ) ( g ` x ) ) ) ) ) $.
    prdsval.h8 $e |- ( ph -> ., = ( f e. B , g e. B |-> ( S gsum ( x e. I |-> (
      (
  f ` x ) ( .i ` ( R ` x ) ) ( g ` x ) ) ) ) ) ) $.
    prdsval.h9 $e |- ( ph -> O = ( Xt_ ` ( TopOpen o. R ) ) ) $.
    prdsval.h10 $e |- ( ph -> .<_ = { <. f , g >. | ( { f , g } C_ B /\ A. x e.
      I
  ( f ` x ) ( le ` ( R ` x ) ) ( g ` x ) ) } ) $.
    prdsval.h11 $e |- ( ph -> D = ( f e. B , g e. B |-> sup ( ( ran ( x e. I
      |->
  ( ( f ` x ) ( dist ` ( R ` x ) ) ( g ` x ) ) ) u. { 0 } ) , RR* , < ) ) ) $.
    prdsval.h12 $e |- ( ph -> H = ( f e. B , g e. B |-> X_ x e. I ( ( f ` x ) (
  Hom ` ( R ` x ) ) ( g ` x ) ) ) ) $.
    prdsval.h13 $e |- ( ph -> .xb = ( a e. ( B X. B ) , c e. B |-> ( d e. ( (
      2nd
  ` a ) H c ) , e e. ( H ` a ) |-> ( x e. I |-> ( ( d ` x ) ( <. ( ( 1st ` a )
  ` x ) , ( ( 2nd ` a ) ` x ) >. ( comp ` ( R ` x ) ) ( c ` x ) ) ( e ` x ) ) )
  ) ) ) $.
    prdsval.h14 $e |- ( ph -> S e. W ) $.
    prdsval.h15 $e |- ( ph -> R e. Z ) $.
    $( Value of the structure product.  (Contributed by Stefan O'Rear,
       3-Jan-2015.)  (Revised by Mario Carneiro, 7-Jan-2017.)  (Revised by
       Thierry Arnoux, 16-Jun-2019.)  (Revised by Zhi Wang,
       18-Aug-2024.) $)
    prdsval $p |- ( ph -> P = ( ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx )
      ,
  .+ >. , <. ( .r ` ndx ) , .X. >. } u. { <. ( Scalar ` ndx ) , S >. , <. ( .s
  ` ndx ) , .x. >. , <. ( .i ` ndx ) , ., >. } ) u. ( { <. ( TopSet ` ndx ) , O
  >. , <. ( le ` ndx ) , .<_ >. , <. ( dist ` ndx ) , D >. } u. { <. ( Hom `
  ndx ) , H >. , <. ( comp ` ndx ) , .xb >. } ) ) ) $=
    ( v.vs vr vv vh cprds co cnx cbs cfv cop cplusg cmulr ctp cvsca cip cun
    csca cts cple cds chom cco cpr cvv cv cdm cixp cmpo cmpt cgsu ctopn cpt
    ccom wss wbr wral copab crn cc0 csn cxr clt csup cxp c2nd c1st csb wceq
    wa df-prds a1i ciun cmap wcel cuni vex uniex baseid simpr fveq1d fveq2d
    rnex ixpeq2dv ad2antrr eqtrd ixpeq1d adantr mpoeq123dv eqtr4d mpteq12dv
    oveqd opeq2d ad4antr tpeq123d simpllr uneq12d csbied2 elexd tpex unex
    fvssunirn rnss uniss mp2b sstri rgenw iunss mpbir ssexi ixpssmap2g ovex
    strfvss ax-mp ssex mp1i dmeqd 3eqtr4d prdsvallem simplr simp-4r eqtr4di
    ad3antrrr oveq12d coeq2d sseq2d breqd raleqbidv anbi12d opabbidv uneq1d
    wb rneqd supeq1d sqxpeqd preq12d anasss prex ovmpod eqtrid ) AGJIVEVFVG
    VHVIZCVJZVGVKVIZHVJZVGVLVIZMVJZVMZVGVQVIZJVJZVGVNVIZLVJZVGVOVIZPVJZVMZV
    PZVGVRVIZTVJZVGVSVIZSVJZVGVTVIZFVJZVMZVGWAVIZOVJZVGWBVIZKVJZWCZVPZVPZUF
    AVAJIVBWDWDVCBVBWEZWFZBWEZUXIVIZVHVIZWGZVDDVCWEZUXOEBUXJUXKDWEZVIZUXKEW
    EZVIZUXLWAVIZVFZWGZWHZUVTUXOVJZUWBDUXOUXOEBUXJUXQUXSUXLVKVIZVFZWIZWHZVJ
    ZUWDDUXOUXOEBUXJUXQUXSUXLVLVIZVFZWIZWHZVJZVMZUWGVAWEZVJZUWIDUYPVHVIZUXO
    EBUXJUXPUXSUXLVNVIZVFZWIZWHZVJZUWKDUXOUXOEUYPBUXJUXQUXSUXLVOVIZVFZWIZWJ
    VFZWHZVJZVMZVPZUWOWKUXIWMZWLVIZVJZUWQUXPUXRWCZUXOWNZUXQUXSUXLVSVIZWOZBU
    XJWPZXIZDEWQZVJZUWSDUXOUXOEBUXJUXQUXSUXLVTVIZVFZWIZWRZWSWTZVPZXAXBXCZWH
    ZVJZVMZUXBVDWEZVJZUXDUCUXOUXOXDZUXOUDUEUCWEZXEVIZUDWEZVVMVFZVVPVVMVIZNB
    UXJUXKUEWEVIZUXKNWEVIZUXKVVPXFVIVIUXKVVQVIVJZUXKVVRVIZUXLWBVIZVFZVFZWIZ
    WHZWHZVJZWCZVPZVPZXGZXGZUXHVEWDVEVAWDWDVBVWPWHXHABVCDEVANVDVBUCUDUEXJXK
    AUYPJXHZUXIIXHZVWPUXHXHAVWQXIZVWRXIZVCUXNCVWOUXHWDUXNBUXJUXMXLZUXJXMVFZ
    WNZUXNWDXNVWTVXAWDXNVXCVXAUXIWRZXOZWRZXOZVXFVXEVXDUXIVBXPYBXQYBXQVXAVXG
    WNUXMVXGWNZBUXJWPVXHBUXJUXMUXLWRZXOZVXGUXLVHUVTXRUULUXLVXEWNVXIVXFWNVXJ
    VXGWNUXIUXKUUAUXLVXEUUBVXIVXFUUCUUDUUEUUFBUXJUXMVXGUUGUUHUUIBUXJUXMWDUU
    JUUMUXNVXBVXAUXJXMUUKUUNUUOVWTBQUXMWGBQUXKIVIZVHVIZWGZUXNCVWTBQUXMVXLVW
    TUXLVXKVHVWTUXKUXIIVWSVWRXSZXTZYAYCVWTBUXJQUXMVWTUXJIWFZQVWTUXIIVXNUUPA
    VXPQXHVWQVWRUHYDYEZYFACVXMXHVWQVWRUIYDUUQVWTUXOCXHZXIZVDUYCOVWNUXHWDUYC
    WDXNVXSBVCDEVBUURXKVXSUYCDCCEBQUXQUXSVXKWAVIZVFZWGZWHZOVXSDUXOUXOEUYBCC
    VYBVWTVXRXSZVYDVXSUYBBQUYAWGZVYBVXSBUXJQUYAVWTUXJQXHVXRVXQYGYFVWTVYEVYB
    XHVXRVWTBQUYAVYAVWTUXTVXTUXQUXSVWTUXLVXKWAVXOYAYKYCYGYEYHAOVYCXHVWQVWRV
    XRUQUVBYIVXSVVMOXHZXIZVUKUWNVWMUXGVYGUYOUWFVUJUWMVYGUYDUWAUYIUWCUYNUWEV
    YGUXOCUVTVWTVXRVYFUUSZYLVYGUYHHUWBVYGUYHDCCEBQUXQUXSVXKVKVIZVFZWIZWHZHV
    XSUYHVYLXHVYFVXSDUXOUXOEUYGCCVYKVYDVYDVWTUYGVYKXHVXRVWTBUXJUYFQVYJVXQVW
    TUYEVYIUXQUXSVWTUXLVXKVKVXOYAYKYJYGYHYGAHVYLXHVWQVWRVXRVYFUJYMYIYLVYGUY
    MMUWDVYGUYMDCCEBQUXQUXSVXKVLVIZVFZWIZWHZMVXSUYMVYPXHVYFVXSDUXOUXOEUYLCC
    VYOVYDVYDVWTUYLVYOXHVXRVWTBUXJUYKQVYNVXQVWTUYJVYMUXQUXSVWTUXLVXKVLVXOYA
    YKYJYGYHYGAMVYPXHVWQVWRVXRVYFUKYMYIYLYNVYGUYQUWHVUCUWJVUIUWLVYGUYPJUWGA
    VWQVWRVXRVYFUUTYLVYGVUBLUWIVYGVUBDRCEBQUXPUXSVXKVNVIZVFZWIZWHZLVXSVUBVY
    TXHVYFVXSDUYRUXOEVUARCVYSVXSUYRJVHVIRVXSUYPJVHAVWQVWRVXRYOZYAUGUVAVYDVW
    TVUAVYSXHVXRVWTBUXJUYTQVYRVXQVWTUYSVYQUXPUXSVWTUXLVXKVNVXOYAYKYJYGYHYGA
    LVYTXHVWQVWRVXRVYFULYMYIYLVYGVUHPUWKVYGVUHDCCEJBQUXQUXSVXKVOVIZVFZWIZWJ
    VFZWHZPVXSVUHWUFXHVYFVXSDUXOUXOEVUGCCWUEVYDVYDVXSUYPJVUFWUDWJWUAVWTVUFW
    UDXHVXRVWTBUXJVUEQWUCVXQVWTVUDWUBUXQUXSVWTUXLVXKVOVXOYAYKYJYGUVCYHYGAPW
    UFXHVWQVWRVXRVYFUMYMYIYLYNYPVYGVVLUXAVWLUXFVYGVUNUWPVVBUWRVVKUWTVYGVUMT
    UWOVYGVUMWKIWMZWLVIZTVYGVULWUGWLVYGUXIIWKVWSVWRVXRVYFYOUVDYAATWUHXHVWQV
    WRVXRVYFUNYMYIYLVYGVVASUWQVYGVVAVUOCWNZUXQUXSVXKVSVIZWOZBQWPZXIZDEWQZSV
    XSVVAWUNXHVYFVXSVUTWUMDEVXSVUPWUIVUSWULVXSUXOCVUOVYDUVEVWTVUSWULUVKVXRV
    WTVURWUKBUXJQVXQVWTVUQWUJUXQUXSVWTUXLVXKVSVXOYAUVFUVGYGUVHUVIYGASWUNXHV
    WQVWRVXRVYFUOYMYIYLVYGVVJFUWSVYGVVJDCCEBQUXQUXSVXKVTVIZVFZWIZWRZVVGVPZX
    AXBXCZWHZFVXSVVJWVAXHVYFVXSDUXOUXOEVVICCWUTVYDVYDVXSXAVVHWUSXBVXSVVFWUR
    VVGVXSVVEWUQVWTVVEWUQXHVXRVWTBUXJVVDQWUPVXQVWTVVCWUOUXQUXSVWTUXLVXKVTVX
    OYAYKYJYGUVLUVJUVMYHYGAFWVAXHVWQVWRVXRVYFUPYMYIYLYNVYGVVNUXCVWKUXEVYGVV
    MOUXBVXSVYFXSZYLVYGVWJKUXDVYGVWJUCCCXDZCUDUEVVQVVROVFZVVPOVIZNBQVWAVWBV
    WCVWDVXKWBVIZVFZVFZWIZWHZWHZKVYGUCVVOUXOUDVWIWVCCWVJVYGUXOCVYHUVNVYHVYG
    UEVVSVVTNVWHWVDWVEWVIVYGVVMOVVQVVRWVBYKVYGVVPVVMOWVBXTVWTVWHWVIXHVXRVYF
    VWTBUXJVWGQWVHVXQVWTVWFWVGVWAVWBVWTVWEWVFVWCVWDVWTUXLVXKWBVXOYAYKYKYJYD
    YHYHAKWVKXHVWQVWRVXRVYFURYMYIYLUVOYPYPYQYQUVPAJUAUSYRAIUBUTYRUXHWDXNAUW
    NUXGUWFUWMUWAUWCUWEYSUWHUWJUWLYSYTUXAUXFUWPUWRUWTYSUXCUXEUVQYTYTXKUVRUV
    S $.
  $}

  ${
    $d P f $.  $d P g $.  $d P x $.  $d R a $.  $d R c $.  $d R d $.
    $d R e $.  $d R f $.  $d R g $.  $d R x $.  $d S a $.  $d S c $.
    $d S d $.  $d S e $.  $d S f $.  $d S g $.  $d S x $.  $d a c $.
    $d a d $.  $d a e $.  $d a f $.  $d a g $.  $d a ph $.  $d a x $.
    $d c d $.  $d c e $.  $d c f $.  $d c g $.  $d c ph $.  $d c x $.
    $d d e $.  $d d f $.  $d d g $.  $d d ph $.  $d d x $.  $d e f $.
    $d e g $.  $d e ph $.  $d e x $.  $d f g $.  $d f ph $.  $d f x $.
    $d g ph $.  $d g x $.  $d ph x $.
    prdssca.h1 $e |- P = ( S Xs_ R ) $.
    prdssca.h2 $e |- ( ph -> S e. V ) $.
    prdssca.h3 $e |- ( ph -> R e. W ) $.
    $( Scalar ring of a structure product.  (Contributed by Stefan O'Rear,
       5-Jan-2015.)  (Revised by Mario Carneiro, 15-Aug-2015.)  (Revised by
       Thierry Arnoux, 16-Jun-2019.)  (Revised by Zhi Wang,
       18-Aug-2024.) $)
    prdssca $p |- ( ph -> S = ( Scalar ` P ) ) $=
    ( vx.wal cbvex4vw.vf cbvex4vw.vg cfv cv co cmpt cmpo cop eqidd cnx csca
    va vc vd cdm cbs cixp cds crn cc0 csn cun cxr clt csup cplusg c2nd chom
    ve cxp c1st cco cvsca cmulr cip cgsu cpr wss cple wral copab ctopn ccom
    wbr cpt eqid prdsval scaid ctp cts snsstp1 ssun2 sstri ssun1 prdsbaslem
    wa eqcomd ) ABUAMZDAWHJCUEZJNZCMZUFMUGZKWLWLLJWIWJKNZMZWJLNZMZWKUHMOPUI
    UJUKULUMUNUOQZKWLWLLJWIWNWPWKUPMOPQZDUBWLWLUTWLUCUDUBNZUQMZUCNZKWLWLLJW
    IWNWPWKURMOUGQZOWSXBMUSJWIWJUDNMWJUSNMWJWSVAMMWJWTMRWJXAMWKVBMOOPQQZDKD
    UFMZWLLJWIWMWPWKVCMOPQZKWLWLLJWIWNWPWKVDMOPQZBUAXBKWLWLLDJWIWNWPWKVEMOP
    VFOQZWMWOVGWLVHWNWPWKVIMVNJWIVJWFKLVKZVLCVMVOMZEAJWLKLWQBWRCDXCXEXFUSXB
    XGWIXDXHXIEFUBUCUDGXDVPAWISAWLSAWRSAXFSAXESAXGSAXISAXHSAWQSAXBSAXCSHIVQ
    WHVPVRHTUAMDRZUKZTUFMWLRTUPMWRRTVDMXFRVSZXJTVCMXERZTVEMXGRZVSZULZXPTVTM
    XIRTVIMXHRTUHMWQRVSTURMXBRTVBMXCRVGULZULXKXOXPXJXMXNWAXOXLWBWCXPXQWDWCW
    EWG $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d I a $.  $d I c $.  $d I d $.  $d I e $.  $d I f $.
    $d I g $.  $d I x $.  $d P f $.  $d P g $.  $d P x $.  $d R a $.
    $d R c $.  $d R d $.  $d R e $.  $d R f $.  $d R g $.  $d R x $.
    $d S a $.  $d S c $.  $d S d $.  $d S e $.  $d S f $.  $d S g $.
    $d S x $.  $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.
    $d a ph $.  $d a x $.  $d c d $.  $d c e $.  $d c f $.  $d c g $.
    $d c ph $.  $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d ph $.
    $d d x $.  $d e f $.  $d e g $.  $d e ph $.  $d e x $.  $d f g $.
    $d f ph $.  $d f x $.  $d g ph $.  $d g x $.  $d ph x $.
    prdsbas.h1 $e |- P = ( S Xs_ R ) $.
    prdsbas.h2 $e |- ( ph -> S e. V ) $.
    prdsbas.h3 $e |- ( ph -> R e. W ) $.
    prdsbas.h4 $e |- B = ( Base ` P ) $.
    prdsbas.h5 $e |- ( ph -> dom R = I ) $.
    $( Base set of a structure product.  (Contributed by Stefan O'Rear,
       3-Jan-2015.)  (Revised by Mario Carneiro, 15-Aug-2015.)  (Revised by
       Thierry Arnoux, 16-Jun-2019.)  (Revised by Zhi Wang,
       18-Aug-2024.) $)
    prdsbas $p |- ( ph -> B = X_ x e. I ( Base ` ( R ` x ) ) ) $=
    ( cfv co cop cvv eqidd cnx cbvex4vw.vf cbvex4vw.vg va vc vd ve cbs cixp
    cv cds cmpt crn cc0 csn cun cxr clt csup cmpo cplusg cxp c2nd chom c1st
    cco cvsca cmulr cip cgsu cpr wss cple wbr wral wa copab ctopn ccom eqid
    cpt prdsval ciun wcel cmap cuni strfvss fvssunirn rnss uniss mp2b sstri
    baseid rgenw iunss mpbir rnexg uniexg 3syl sylancr ixpssmap2g ovex ssex
    ssexg ctp csca cts snsstp1 ssun1 prdsbaslem ) ACBGBUIZEOZUGOZUHZUAXMXMU
    BBGXJUAUIZOZXJUBUIZOZXKUJOPUKULUMUNUOUPUQURUSZUAXMXMUBBGXOXQXKUTOPUKUSZ
    FUCXMXMVAXMUDUEUCUIZVBOZUDUIZUAXMXMUBBGXOXQXKVCOPUHUSZPXTYCOUFBGXJUEUIO
    XJUFUIOXJXTVDOOXJYAOQXJYBOXKVEOPPUKUSUSZXMUAFUGOZXMUBBGXNXQXKVFOPUKUSZU
    AXMXMUBBGXOXQXKVGOPUKUSZDUGYCUAXMXMUBFBGXOXQXKVHOPUKVIPUSZXNXPVJXMVKXOX
    QXKVLOVMBGVNVOUAUBVPZVQEVRVTOZRABXMUAUBXRDXSEFYDYFYGUFYCYHGYEYIYJHIUCUD
    UEJYEVSNAXMSAXSSAYGSAYFSAYHSAYJSAYISAXRSAYCSAYDSKLWAMWLABGXLWBZRWCZXMYK
    GWDPZVKXMRWCAYKEULZWEZULZWEZVKZYQRWCZYLYRXLYQVKZBGVNYTBGXLXKULZWEZYQXKU
    GTUGOZWLWFXKYOVKUUAYPVKUUBYQVKEXJWGXKYOWHUUAYPWIWJWKWMBGXLYQWNWOAYORWCZ
    YPRWCYSAEIWCYNRWCUUDLEIWPYNRWQWRYORWPYPRWQWRYKYQRXCWSBGXLRWTXMYMYKGWDXA
    XBWRUUCXMQZUNZUUETUTOXSQZTVGOYGQZXDZTXEOFQTVFOYFQTVHOYHQXDZUOZUUKTXFOYJ
    QTVLOYIQTUJOXRQXDTVCOYCQTVEOYDQVJUOZUOUUFUUIUUKUUEUUGUUHXGUUIUUJXHWKUUK
    UULXHWKXI $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d I a $.  $d I c $.  $d I d $.  $d I e $.  $d I f $.
    $d I g $.  $d I x $.  $d P f $.  $d P g $.  $d P x $.  $d R a $.
    $d R c $.  $d R d $.  $d R e $.  $d R f $.  $d R g $.  $d R x $.
    $d S a $.  $d S c $.  $d S d $.  $d S e $.  $d S f $.  $d S g $.
    $d S x $.  $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.
    $d a ph $.  $d a x $.  $d c d $.  $d c e $.  $d c f $.  $d c g $.
    $d c ph $.  $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d ph $.
    $d d x $.  $d e f $.  $d e g $.  $d e ph $.  $d e x $.  $d f g $.
    $d f ph $.  $d f x $.  $d g ph $.  $d g x $.  $d ph x $.
    prdsplusg.h1 $e |- P = ( S Xs_ R ) $.
    prdsplusg.h2 $e |- ( ph -> S e. V ) $.
    prdsplusg.h3 $e |- ( ph -> R e. W ) $.
    prdsplusg.h4 $e |- B = ( Base ` P ) $.
    prdsplusg.h5 $e |- ( ph -> dom R = I ) $.
    prdsplusg.h6 $e |- .+ = ( +g ` P ) $.
    $( Addition in a structure product.  (Contributed by Stefan O'Rear,
       3-Jan-2015.)  (Revised by Mario Carneiro, 15-Aug-2015.)  (Revised by
       Thierry Arnoux, 16-Jun-2019.)  (Revised by Zhi Wang,
       18-Aug-2024.) $)
    prdsplusg $p |- ( ph -> .+ = ( f e. B , g e. B |-> ( x e. I |-> ( ( f ` x )
      (
  +g ` ( R ` x ) ) ( g ` x ) ) ) ) ) $=
    ( cfv cvv va vc vd ve cds cmpt crn cc0 csn cun cxr clt csup cmpo cplusg
    cv co cxp c2nd chom cixp c1st cop cco cbs cvsca cmulr cip cgsu cpr cple
    wss wbr wral wa copab ctopn ccom cpt eqid prdsbas eqidd prdsval plusgid
    cuni cpw cmap wf wcel ovssunirn strfvss fvssunirn rnss uniss mp2b sstri
    cnx ovex elpw mpbir a1i fmpttd rnexg 3syl pwexg 4syl cdm dmexd eqeltrrd
    uniexg elmapd ralrimivw fmpo sylib fvexi xpex fex2 mp3an23 syl ctp csca
    mpbird cts snsstp2 ssun1 prdsbaslem ) AGCDCCEBJBUPZDUPZSZYGEUPZSZYGHSZU
    ESUQUFUGUHUIUJUKULUMUNZDCCEBJYIYKYLUOSZUQZUFZUNZIUACCURZCUBUCUAUPZUSSZU
    BUPZDCCEBJYIYKYLUTSUQVAUNZUQYSUUBSUDBJYGUCUPSYGUDUPSYGYSVBSSYGYTSVCYGUU
    ASYLVDSUQUQUFUNUNZYQDIVESZCEBJYHYKYLVFSUQUFUNZDCCEBJYIYKYLVGSUQUFUNZFUO
    UUBDCCEIBJYIYKYLVHSUQUFVIUQUNZYHYJVJCVLYIYKYLVKSVMBJVNVODEVPZVQHVRVSSZT
    ABCDEYMFYQHIUUCUUEUUFUDUUBUUGJUUDUUHUUIKLUAUBUCMUUDVTQABCFHIJKLMNOPQWAA
    YQWBAUUFWBAUUEWBAUUGWBAUUIWBAUUHWBAYMWBAUUBWBAUUCWBNOWCRWDAYRHUGZWEZUGZ
    WEZUGZWEZWFZJWGUQZYQWHZYQTWIZAYPUUQWIZECVNZDCVNUURAUVADCAUUTECAUUTJUUPY
    PWHABJYOUUPYOUUPWIZAYGJWIVOUVBYOUUOVLYOYNUGZWEZUUOYNYIYKWJYNUUMVLUVCUUN
    VLUVDUUOVLYNYLUGZWEZUUMYLUOWQUOSZWDWKYLUUKVLUVEUULVLUVFUUMVLHYGWLYLUUKW
    MUVEUULWNWOWPYNUUMWMUVCUUNWNWOWPYOUUOYIYKYNWRWSWTXAXBAUUPJYPTTAUUMTWIZU
    UNTWIUUOTWIUUPTWIAUUKTWIZUULTWIUVHAHLWIUUJTWIUVIOHLXCUUJTXJXDUUKTXCUULT
    XJXDUUMTXCUUNTXJUUOTXEXFAHXGJTQAHLOXHXIXKYBXLXLDCCEYPUUQYQYQVTXMXNUURYR
    TWIUUQTWIUUSCCCFVEPXOZUVJXPUUPJWGWRYRUUQYQTTXQXRXSUVGYQVCZUIZWQVESCVCZU
    VKWQVGSUUFVCZXTZWQYASIVCWQVFSUUEVCWQVHSUUGVCXTZUJZUVQWQYCSUUIVCWQVKSUUH
    VCWQUESYMVCXTWQUTSUUBVCWQVDSUUCVCVJUJZUJUVLUVOUVQUVMUVKUVNYDUVOUVPYEWPU
    VQUVRYEWPYF $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d I a $.  $d I c $.  $d I d $.  $d I e $.  $d I f $.
    $d I g $.  $d I x $.  $d P f $.  $d P g $.  $d P x $.  $d R a $.
    $d R c $.  $d R d $.  $d R e $.  $d R f $.  $d R g $.  $d R x $.
    $d S a $.  $d S c $.  $d S d $.  $d S e $.  $d S f $.  $d S g $.
    $d S x $.  $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.
    $d a ph $.  $d a x $.  $d c d $.  $d c e $.  $d c f $.  $d c g $.
    $d c ph $.  $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d ph $.
    $d d x $.  $d e f $.  $d e g $.  $d e ph $.  $d e x $.  $d f g $.
    $d f ph $.  $d f x $.  $d g ph $.  $d g x $.  $d ph x $.
    prdsmulr.h1 $e |- P = ( S Xs_ R ) $.
    prdsmulr.h2 $e |- ( ph -> S e. V ) $.
    prdsmulr.h3 $e |- ( ph -> R e. W ) $.
    prdsmulr.h4 $e |- B = ( Base ` P ) $.
    prdsmulr.h5 $e |- ( ph -> dom R = I ) $.
    prdsmulr.h6 $e |- .x. = ( .r ` P ) $.
    $( Multiplication in a structure product.  (Contributed by Mario
       Carneiro, 11-Jan-2015.)  (Revised by Mario Carneiro, 15-Aug-2015.)
       (Revised by Thierry Arnoux, 16-Jun-2019.)  (Revised by Zhi Wang,
       18-Aug-2024.) $)
    prdsmulr $p |- ( ph -> .x. = ( f e. B , g e. B |-> ( x e. I |-> ( ( f ` x )
      (
  .r ` ( R ` x ) ) ( g ` x ) ) ) ) ) $=
    ( cfv cvv va vc vd ve cds cmpt crn cc0 csn cun cxr clt csup cmpo cplusg
    cv co cxp c2nd chom cixp c1st cop cco cmulr cbs cvsca cip cgsu cpr cple
    wss wbr wral wa copab ctopn ccom eqid prdsbas prdsplusg prdsval mulridx
    cpt eqidd cuni cpw cmap wcel ovssunirn cnx strfvss fvssunirn rnss uniss
    mp2b sstri ovex elpw mpbir a1i fmpttd rnexg uniexg 3syl pwexd cdm dmexd
    eqeltrrd elmapd mpbird ralrimivw fmpo sylib fvexi xpex fex2 mp3an23 syl
    wf ctp csca cts snsstp3 ssun1 prdsbaslem ) AICDCCEBJBUPZDUPZSZYGEUPZSZY
    GGSZUESUQUFUGUHUIUJUKULUMUNZFUOSZHUACCURZCUBUCUAUPZUSSZUBUPZDCCEBJYIYKY
    LUTSUQVAUNZUQYPYSSUDBJYGUCUPSYGUDUPSYGYPVBSSYGYQSVCYGYRSYLVDSUQUQUFUNUN
    ZDCCEBJYIYKYLVESZUQZUFZUNZDHVFSZCEBJYHYKYLVGSUQUFUNZUUDFVEYSDCCEHBJYIYK
    YLVHSUQUFVIUQUNZYHYJVJCVLYIYKYLVKSVMBJVNVODEVPZVQGVRWDSZTABCDEYMFYNGHYT
    UUFUUDUDYSUUGJUUEUUHUUIKLUAUBUCMUUEVSQABCFGHJKLMNOPQVTABCDEFYNGHJKLMNOP
    QYNVSWAAUUDWEAUUFWEAUUGWEAUUIWEAUUHWEAYMWEAYSWEAYTWENOWBRWCAYOGUGZWFZUG
    ZWFZUGZWFZWGZJWHUQZUUDXTZUUDTWIZAUUCUUQWIZECVNZDCVNUURAUVADCAUUTECAUUTJ
    UUPUUCXTABJUUBUUPUUBUUPWIZAYGJWIVOUVBUUBUUOVLUUBUUAUGZWFZUUOUUAYIYKWJUU
    AUUMVLUVCUUNVLUVDUUOVLUUAYLUGZWFZUUMYLVEWKVESZWCWLYLUUKVLUVEUULVLUVFUUM
    VLGYGWMYLUUKWNUVEUULWOWPWQUUAUUMWNUVCUUNWOWPWQUUBUUOYIYKUUAWRWSWTXAXBAU
    UPJUUCTTAUUOTAUUMTWIZUUNTWIUUOTWIAUUKTWIZUULTWIUVHAGLWIUUJTWIUVIOGLXCUU
    JTXDXEUUKTXCUULTXDXEUUMTXCUUNTXDXEXFAGXGJTQAGLOXHXIXJXKXLXLDCCEUUCUUQUU
    DUUDVSXMXNUURYOTWIUUQTWIUUSCCCFVFPXOZUVJXPUUPJWHWRYOUUQUUDTTXQXRXSUVGUU
    DVCZUIZWKVFSCVCZWKUOSYNVCZUVKYAZWKYBSHVCWKVGSUUFVCWKVHSUUGVCYAZUJZUVQWK
    YCSUUIVCWKVKSUUHVCWKUESYMVCYAWKUTSYSVCWKVDSYTVCVJUJZUJUVLUVOUVQUVMUVNUV
    KYDUVOUVPYEWQUVQUVRYEWQYF $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d I a $.  $d I c $.  $d I d $.  $d I e $.  $d I f $.
    $d I g $.  $d I x $.  $d K f $.  $d K g $.  $d P f $.  $d P g $.
    $d P x $.  $d R a $.  $d R c $.  $d R d $.  $d R e $.  $d R f $.
    $d R g $.  $d R x $.  $d S a $.  $d S c $.  $d S d $.  $d S e $.
    $d S f $.  $d S g $.  $d S x $.  $d a c $.  $d a d $.  $d a e $.
    $d a f $.  $d a g $.  $d a ph $.  $d a x $.  $d c d $.  $d c e $.
    $d c f $.  $d c g $.  $d c ph $.  $d c x $.  $d d e $.  $d d f $.
    $d d g $.  $d d ph $.  $d d x $.  $d e f $.  $d e g $.  $d e ph $.
    $d e x $.  $d f g $.  $d f ph $.  $d f x $.  $d g ph $.  $d g x $.
    $d ph x $.
    prdsvsca.h1 $e |- P = ( S Xs_ R ) $.
    prdsvsca.h2 $e |- ( ph -> S e. V ) $.
    prdsvsca.h3 $e |- ( ph -> R e. W ) $.
    prdsvsca.h4 $e |- B = ( Base ` P ) $.
    prdsvsca.h5 $e |- ( ph -> dom R = I ) $.
    prdsvsca.h6 $e |- K = ( Base ` S ) $.
    prdsvsca.h7 $e |- .x. = ( .s ` P ) $.
    $( Scalar multiplication in a structure product.  (Contributed by
       Stefan O'Rear, 5-Jan-2015.)  (Revised by Mario Carneiro,
       15-Aug-2015.)  (Revised by Thierry Arnoux, 16-Jun-2019.)  (Revised
       by Zhi Wang, 18-Aug-2024.) $)
    prdsvsca $p |- ( ph -> .x. = ( f e. K , g e. B |-> ( x e. I |-> ( f ( .s `
      (
  R ` x ) ) ( g ` x ) ) ) ) ) $=
    ( va vc vd ve cfv cds cmpt crn cc0 csn cun cxr clt csup cmpo cplusg cxp
    cv co c2nd chom cixp c1st cop cco cvsca cmulr cip cgsu cpr wss cple wbr
    wral copab ctopn ccom cpt prdsbas eqid prdsplusg prdsmulr eqidd prdsval
    wa cvv vscaid cuni cpw cmap wcel ovssunirn strfvss fvssunirn rnss uniss
    wf cnx mp2b sstri ovex elpw mpbir a1i fmpttd rnexg uniexg 3syl 4syl cdm
    pwexg dmexd eqeltrrd elmapd mpbird ralrimivw fmpo sylib fvexi xpex fex2
    cbs mp3an23 syl ctp csca cts snsstp2 ssun2 ssun1 prdsbaslem ) AICDCCEBJ
    BURZDURZUEZYLEURZUEZYLGUEZUFUEUSUGUHUIUJUKULUMUNUOZFUPUEZHUACCUQCUBUCUA
    URZUTUEZUBURZDCCEBJYNYPYQVAUEUSVBUOZUSYTUUCUEUDBJYLUCURUEYLUDURUEYLYTVC
    UEUEYLUUAUEVDYLUUBUEYQVEUEUSUSUGUOUOZDKCEBJYMYPYQVFUEZUSZUGZUOZUUHFVGUE
    ZFVFUUCDCCEHBJYNYPYQVHUEUSUGVIUSUOZYMYOVJCVKYNYPYQVLUEVMBJVNWEDEVOZVPGV
    QVRUEZWFABCDEYRFYSGHUUDUUHUUIUDUUCUUJJKUUKUULLMUAUBUCNSRABCFGHJLMNOPQRV
    SABCDEFYSGHJLMNOPQRYSVTWAABCDEFGHUUIJLMNOPQRUUIVTWBAUUHWCAUUJWCAUULWCAU
    UKWCAYRWCAUUCWCAUUDWCOPWDTWGAKCUQZGUHZWHZUHZWHZUHZWHZWIZJWJUSZUUHWQZUUH
    WFWKZAUUGUVAWKZECVNZDKVNUVBAUVEDKAUVDECAUVDJUUTUUGWQABJUUFUUTUUFUUTWKZA
    YLJWKWEUVFUUFUUSVKUUFUUEUHZWHZUUSUUEYMYPWLUUEUUQVKUVGUURVKUVHUUSVKUUEYQ
    UHZWHZUUQYQVFWRVFUEZWGWMYQUUOVKUVIUUPVKUVJUUQVKGYLWNYQUUOWOUVIUUPWPWSWT
    UUEUUQWOUVGUURWPWSWTUUFUUSYMYPUUEXAXBXCXDXEAUUTJUUGWFWFAUUQWFWKZUURWFWK
    UUSWFWKUUTWFWKAUUOWFWKZUUPWFWKUVLAGMWKUUNWFWKUVMPGMXFUUNWFXGXHUUOWFXFUU
    PWFXGXHUUQWFXFUURWFXGUUSWFXKXIAGXJJWFRAGMPXLXMXNXOXPXPDKCEUUGUVAUUHUUHV
    TXQXRUVBUUMWFWKUVAWFWKUVCKCKHYBSXSCFYBQXSXTUUTJWJXAUUMUVAUUHWFWFYAYCYDU
    VKUUHVDZUJZWRYBUECVDWRUPUEYSVDWRVGUEUUIVDYEZWRYFUEHVDZUVNWRVHUEUUJVDZYE
    ZUKZUVTWRYGUEUULVDWRVLUEUUKVDWRUFUEYRVDYEWRVAUEUUCVDWRVEUEUUDVDVJUKZUKU
    VOUVSUVTUVQUVNUVRYHUVSUVPYIWTUVTUWAYJWTYK $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d I a $.  $d I c $.  $d I d $.  $d I e $.  $d I f $.
    $d I g $.  $d I x $.  $d P f $.  $d P g $.  $d P x $.  $d R a $.
    $d R c $.  $d R d $.  $d R e $.  $d R f $.  $d R g $.  $d R x $.
    $d S a $.  $d S c $.  $d S d $.  $d S e $.  $d S f $.  $d S g $.
    $d S x $.  $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.
    $d a ph $.  $d a x $.  $d c d $.  $d c e $.  $d c f $.  $d c g $.
    $d c ph $.  $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d ph $.
    $d d x $.  $d e f $.  $d e g $.  $d e ph $.  $d e x $.  $d f g $.
    $d f ph $.  $d f x $.  $d g ph $.  $d g x $.  $d ph x $.
    prdsip.h1 $e |- P = ( S Xs_ R ) $.
    prdsip.h2 $e |- ( ph -> S e. V ) $.
    prdsip.h3 $e |- ( ph -> R e. W ) $.
    prdsip.h4 $e |- B = ( Base ` P ) $.
    prdsip.h5 $e |- ( ph -> dom R = I ) $.
    prdsip.h6 $e |- ., = ( .i ` P ) $.
    $( Inner product in a structure product.  (Contributed by Thierry
       Arnoux, 16-Jun-2019.)  (Revised by Zhi Wang, 18-Aug-2024.) $)
    prdsip $p |- ( ph -> ., = ( f e. B , g e. B |-> ( S gsum ( x e. I |-> ( ( f
      `
  x ) ( .i ` ( R ` x ) ) ( g ` x ) ) ) ) ) ) $=
    ( cfv cop va vc vd ve cds cmpt crn cc0 csn cun cxr clt csup cmpo cplusg
    cv co cxp c2nd chom cixp c1st cco cip cgsu cbs cvsca cmulr cpr wss cple
    wbr wral copab ctopn ccom cpt eqid prdsbas prdsplusg eqidd prdsval ipid
    cvv wcel fvexi a1i mpoexga sylancl cnx ctp csca cts snsstp3 ssun2 sstri
    wa ssun1 prdsbaslem ) AICDCCEBJBUPZDUPZSZWTEUPZSZWTGSZUESUQUFUGUHUIUJUK
    ULUMUNZFUOSZHUACCURCUBUCUAUPZUSSZUBUPZDCCEBJXBXDXEUTSUQVAUNZUQXHXKSUDBJ
    WTUCUPSWTUDUPSWTXHVBSSWTXISTWTXJSXEVCSUQUQUFUNUNZDCCEHBJXBXDXEVDSUQUFVE
    UQZUNZDHVFSZCEBJXAXDXEVGSUQUFUNZDCCEBJXBXDXEVHSUQUFUNZFVDXKXNXAXCVICVJX
    BXDXEVKSVLBJVMWQDEVNZVOGVPVQSZWDABCDEXFFXGGHXLXPXQUDXKXNJXOXRXSKLUAUBUC
    MXOVRQABCFGHJKLMNOPQVSABCDEFXGGHJKLMNOPQXGVRVTAXQWAAXPWAAXNWAAXSWAAXRWA
    AXFWAAXKWAAXLWANOWBRWCACWDWEZXTXNWDWEXTACFVFPWFZWGYADCCEXMWDWDWHWIWJVDS
    XNTZUIZWJVFSCTWJUOSXGTWJVHSXQTWKZWJWLSHTZWJVGSXPTZYBWKZUJZYHWJWMSXSTWJV
    KSXRTWJUESXFTWKWJUTSXKTWJVCSXLTVIUJZUJYCYGYHYEYFYBWNYGYDWOWPYHYIWRWPWS
    $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d I a $.  $d I c $.  $d I d $.  $d I e $.  $d I f $.
    $d I g $.  $d I x $.  $d P f $.  $d P g $.  $d P x $.  $d R a $.
    $d R c $.  $d R d $.  $d R e $.  $d R f $.  $d R g $.  $d R x $.
    $d S a $.  $d S c $.  $d S d $.  $d S e $.  $d S f $.  $d S g $.
    $d S x $.  $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.
    $d a ph $.  $d a x $.  $d c d $.  $d c e $.  $d c f $.  $d c g $.
    $d c ph $.  $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d ph $.
    $d d x $.  $d e f $.  $d e g $.  $d e ph $.  $d e x $.  $d f g $.
    $d f ph $.  $d f x $.  $d g ph $.  $d g x $.  $d ph x $.
    prdsle.h1 $e |- P = ( S Xs_ R ) $.
    prdsle.h2 $e |- ( ph -> S e. V ) $.
    prdsle.h3 $e |- ( ph -> R e. W ) $.
    prdsle.h4 $e |- B = ( Base ` P ) $.
    prdsle.h5 $e |- ( ph -> dom R = I ) $.
    prdsle.h6 $e |- .<_ = ( le ` P ) $.
    $( Structure product weak ordering.  (Contributed by Mario Carneiro,
       15-Aug-2015.)  (Revised by Thierry Arnoux, 16-Jun-2019.)  (Revised
       by Zhi Wang, 18-Aug-2024.) $)
    prdsle $p |- ( ph -> .<_ = { <. f , g >. | ( { f , g } C_ B /\ A. x e. I (
      f
  ` x ) ( le ` ( R ` x ) ) ( g ` x ) ) } ) $=
    ( cfv cop va vc vd ve cds cmpt crn cc0 csn cun cxr clt csup cmpo cplusg
    cv co cxp c2nd chom cixp c1st cco cpr wss cple wbr wa copab cvsca cmulr
    wral cip cgsu ccom cpt cvv cbs eqid prdsbas prdsplusg prdsmulr prdsvsca
    ctopn eqidd prdsval pleid wcel fvexi xpex prss anbi1i opabssxp eqsstrri
    vex opabbii ssexi a1i cnx cts csca snsstp2 ssun1 sstri ssun2 prdsbaslem
    ctp ) AJCDCCEBIBUPZDUPZSZXHEUPZSZXHGSZUESUQUFUGUHUIUJUKULUMUNZFUOSZHUAC
    CURZCUBUCUAUPZUSSZUBUPZDCCEBIXJXLXMUTSUQVAUNZUQXQXTSUDBIXHUCUPSXHUDUPSX
    HXQVBSSXHXRSTXHXSSXMVCSUQUQUFUNUNZXIXKVDCVEZXJXLXMVFSVGBIVLZVHZDEVIZFVJ
    SZFVKSZFVFXTDCCEHBIXJXLXMVMSUQUFVNUQUNZYEWDGVOVPSZVQABCDEXNFXOGHYAYFYGU
    DXTYHIHVRSZYEYIKLUAUBUCMYJVSZQABCFGHIKLMNOPQVTABCDEFXOGHIKLMNOPQXOVSWAA
    BCDEFGHYGIKLMNOPQYGVSWBABCDEFGHYFIYJKLMNOPQYKYFVSWCAYHWEAYIWEAYEWEAXNWE
    AXTWEAYAWENOWFRWGYEVQWHAYEXPCCCFVRPWIZYLWJYEXICWHXKCWHVHZYCVHZDEVIXPYNY
    DDEYMYBYCXIXKCDWOEWOWKWLWPYCDCCEWMWNWQWRWSVFSYETZUIZWSWTSYITZYOWSUESXNT
    ZXGZWSUTSXTTWSVCSYATVDZUJZWSVRSCTWSUOSXOTWSVKSYGTXGWSXASHTWSVJSYFTWSVMS
    YHTXGUJZUUAUJYPYSUUAYQYOYRXBYSYTXCXDUUAUUBXEXDXF $.
  $}

  ${
    $d B f $.  $d B g $.  $d B x $.  $d I f $.  $d I g $.  $d I x $.
    $d P f $.  $d P g $.  $d P x $.  $d R f $.  $d R g $.  $d R x $.
    $d S f $.  $d S g $.  $d S x $.  $d f g $.  $d f ph $.  $d f x $.
    $d g ph $.  $d g x $.  $d ph x $.
    prdsless.h1 $e |- P = ( S Xs_ R ) $.
    prdsless.h2 $e |- ( ph -> S e. V ) $.
    prdsless.h3 $e |- ( ph -> R e. W ) $.
    prdsless.h4 $e |- B = ( Base ` P ) $.
    prdsless.h5 $e |- ( ph -> dom R = I ) $.
    prdsless.h6 $e |- .<_ = ( le ` P ) $.
    $( Closure of the order relation on a structure product.  (Contributed
       by Mario Carneiro, 16-Aug-2015.) $)
    prdsless $p |- ( ph -> .<_ C_ ( B X. B ) ) $=
    ( cbvex4vw.vf cbvex4vw.vg vx.wal cv cfv cpr wss cple wbr wral copab cxp
    wa prdsle wcel vex prss anbi1i opabbii opabssxp eqsstrri eqsstrdi ) AGP
    SZQSZUABUBZRSZURTVAUSTVADTUCTUDRFUEZUHZPQUFZBBUGZARBPQCDEFGHIJKLMNOUIVD
    URBUJUSBUJUHZVBUHZPQUFVEVGVCPQVFUTVBURUSBPUKQUKULUMUNVBPBBQUOUPUQ $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d I a $.  $d I c $.  $d I d $.  $d I e $.  $d I f $.
    $d I g $.  $d I w $.  $d I x $.  $d I y $.  $d I z $.  $d P f $.
    $d P g $.  $d P x $.  $d R a $.  $d R c $.  $d R d $.  $d R e $.
    $d R f $.  $d R g $.  $d R w $.  $d R x $.  $d R y $.  $d R z $.
    $d S a $.  $d S c $.  $d S d $.  $d S e $.  $d S f $.  $d S g $.
    $d S x $.  $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.
    $d a ph $.  $d a w $.  $d a x $.  $d a y $.  $d a z $.  $d c d $.
    $d c e $.  $d c f $.  $d c g $.  $d c ph $.  $d c w $.  $d c x $.
    $d c y $.  $d c z $.  $d d e $.  $d d f $.  $d d g $.  $d d ph $.
    $d d w $.  $d d x $.  $d d y $.  $d d z $.  $d e f $.  $d e g $.
    $d e ph $.  $d e w $.  $d e x $.  $d e y $.  $d e z $.  $d f g $.
    $d f ph $.  $d f w $.  $d f x $.  $d f y $.  $d f z $.  $d g ph $.
    $d g w $.  $d g x $.  $d g y $.  $d g z $.  $d ph x $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    prdsds.h1 $e |- P = ( S Xs_ R ) $.
    prdsds.h2 $e |- ( ph -> S e. V ) $.
    prdsds.h3 $e |- ( ph -> R e. W ) $.
    prdsds.h4 $e |- B = ( Base ` P ) $.
    prdsds.h5 $e |- ( ph -> dom R = I ) $.
    prdsds.h6 $e |- D = ( dist ` P ) $.
    $( Structure product distance function.  (Contributed by Mario
       Carneiro, 15-Aug-2015.)  (Revised by Thierry Arnoux, 16-Jun-2019.)
       (Revised by Zhi Wang, 18-Aug-2024.) $)
    prdsds $p |- ( ph -> D = ( f e. B , g e. B |-> sup ( ( ran ( x e. I |-> ( (
      f
  ` x ) ( dist ` ( R ` x ) ) ( g ` x ) ) ) u. { 0 } ) , RR* , < ) ) ) $=
    ( cfv cop va vc vd ve vy.tru vz vw cv cds cmpt crn cc0 csn cun cxr csup
    clt cmpo cplusg cxp c2nd chom cixp c1st cco cvsca cmulr cgsu cple ctopn
    co cip ccom cpt cvv cbs eqid prdsbas prdsplusg prdsmulr prdsvsca prdsle
    eqidd prdsval dsid wcel cuni cpw fvexi xrex uniex pwex wbr wn wral wrex
    wi wa df-sup ssrab2 unissi elpwi2 eqeltri rgen2w mpoexw a1i cnx cts ctp
    crab cpr csca snsstp3 ssun1 sstri ssun2 prdsbaslem ) AFCDCCEBJBUHZDUHSZ
    XREUHSZXRHSZUISVKUJUKULUMUNZUOUQUPZURZGUSSZIUACCUTCUBUCUAUHZVASZUBUHZDC
    CEBJXSXTYAVBSVKVCURZVKYFYISUDBJXRUCUHSXRUDUHSXRYFVDSSXRYGSTXRYHSYAVESVK
    VKUJURURZYDGVFSZGVGSZGUIYIDCCEIBJXSXTYAVLSVKUJVHVKURZGVISZVJHVMVNSZVOAB
    CDEYDGYEHIYJYKYLUDYIYMJIVPSZYNYOKLUAUBUCMYPVQZQABCGHIJKLMNOPQVRABCDEGYE
    HIJKLMNOPQYEVQVSABCDEGHIYLJKLMNOPQYLVQVTABCDEGHIYKJYPKLMNOPQYQYKVQWAAYM
    WCAYOWCABCDEGHIJYNKLMNOPQYNVQWBAYDWCAYIWCAYJWCNOWDRWEYDVOWFADCCEYCUOWGZ
    WHZCGVPPWIZYTYRUOWJWKZWLYCYSWFDCCEYCUEUHZUFUHZUQWMWNUFYBWOUUCUUBUQWMUUC
    UGUHUQWMUGYBWPWQUFUOWOWRZUEUOXJZWGZYSUEYBUOUFUGUQWSUUFYRVOUUAUUEUOUUDUE
    UOWTXAXBXCXDXEXFXGUISYDTZUMZXGXHSYOTZXGVISYNTZUUGXIZXGVBSYITXGVESYJTXKZ
    UNZXGVPSCTXGUSSYETXGVGSYLTXIXGXLSITXGVFSYKTXGVLSYMTXIUNZUUMUNUUHUUKUUMU
    UIUUJUUGXMUUKUULXNXOUUMUUNXPXOXQ $.
  $}

  ${
    $d B f $.  $d B g $.  $d B x $.  $d I f $.  $d I g $.  $d I x $.
    $d P f $.  $d P g $.  $d P x $.  $d R f $.  $d R g $.  $d R x $.
    $d S f $.  $d S g $.  $d S x $.  $d f g $.  $d f ph $.  $d f x $.
    $d g ph $.  $d g x $.  $d ph x $.
    prdsdsfn.h1 $e |- P = ( S Xs_ R ) $.
    prdsdsfn.h2 $e |- ( ph -> S e. V ) $.
    prdsdsfn.h3 $e |- ( ph -> R e. W ) $.
    prdsdsfn.h4 $e |- B = ( Base ` P ) $.
    prdsdsfn.h5 $e |- ( ph -> dom R = I ) $.
    prdsdsfn.h6 $e |- D = ( dist ` P ) $.
    $( Structure product distance function.  (Contributed by Mario
       Carneiro, 15-Sep-2015.) $)
    prdsdsfn $p |- ( ph -> D Fn ( B X. B ) ) $=
    ( cbvex4vw.vf cbvex4vw.vg vx.wal cv cfv cxp wfn cds co cmpt crn cc0 csn
    cun cxr clt csup cmpo eqid xrltso supex fnmpoi prdsds fneq1d mpbiri ) A
    CBBUAZUBPBBQRGRSZPSTVBQSTVBETUCTUDUEUFUGUHUIZUJUKULZUMZVAUBPBBQVDVEVEUN
    UJVCUKUOUPUQAVACVEARBPQCDEFGHIJKLMNOURUSUT $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d I a $.  $d I c $.  $d I d $.  $d I e $.  $d I f $.
    $d I g $.  $d I x $.  $d P f $.  $d P g $.  $d P x $.  $d R a $.
    $d R c $.  $d R d $.  $d R e $.  $d R f $.  $d R g $.  $d R x $.
    $d S a $.  $d S c $.  $d S d $.  $d S e $.  $d S f $.  $d S g $.
    $d S x $.  $d a c $.  $d a d $.  $d a e $.  $d a f $.  $d a g $.
    $d a ph $.  $d a x $.  $d c d $.  $d c e $.  $d c f $.  $d c g $.
    $d c ph $.  $d c x $.  $d d e $.  $d d f $.  $d d g $.  $d d ph $.
    $d d x $.  $d e f $.  $d e g $.  $d e ph $.  $d e x $.  $d f g $.
    $d f ph $.  $d f x $.  $d g ph $.  $d g x $.  $d ph x $.
    prdstset.h1 $e |- P = ( S Xs_ R ) $.
    prdstset.h2 $e |- ( ph -> S e. V ) $.
    prdstset.h3 $e |- ( ph -> R e. W ) $.
    prdstset.h4 $e |- B = ( Base ` P ) $.
    prdstset.h5 $e |- ( ph -> dom R = I ) $.
    prdstset.h6 $e |- O = ( TopSet ` P ) $.
    $( Structure product topology.  (Contributed by Mario Carneiro,
       15-Aug-2015.)  (Revised by Thierry Arnoux, 16-Jun-2019.)  (Revised
       by Zhi Wang, 18-Aug-2024.) $)
    prdstset $p |- ( ph -> O = ( Xt_ ` ( TopOpen o. R ) ) ) $=
    ( cbvex4vw.vf vx.wal cfv cop cnx va vc vd cbvex4vw.vg ve cds cplusg cxp
    cv c2nd chom cixp cmpo c1st cco cmpt ctopn ccom cpt cvsca cmulr cts cip
    cgsu cple cvv cbs eqid prdsbas prdsplusg prdsmulr prdsvsca eqidd prdsle
    co prdsds prdsval tsetid fvexd csn ctp cpr cun csca snsstp1 ssun1 sstri
    ssun2 prdsbaslem ) AGBCUFRZCUGRZEUABBUHBUBUCUAUIZUJRZUBUIZPBBUDQFQUIZPU
    IRZWOUDUIRZWODRZUKRVOULUMZVOWLWSRUEQFWOUCUIRWOUEUIRWOWLUNRRWOWMRSWOWNRW
    RUORVOVOUPUMUMZUQDURZUSRZCUTRZCVARZCVBWSPBBUDEQFWPWQWRVCRVOUPVDVOUMZCVE
    RZXBVFAQBPUDWJCWKDEWTXCXDUEWSXEFEVGRZXFXBHIUAUBUCJXGVHZNAQBCDEFHIJKLMNV
    IAQBPUDCWKDEFHIJKLMNWKVHVJAQBPUDCDEXDFHIJKLMNXDVHVKAQBPUDCDEXCFXGHIJKLM
    NXHXCVHVLAXEVMAXBVMAQBPUDCDEFXFHIJKLMNXFVHVNAQBPUDWJCDEFHIJKLMNWJVHVPAW
    SVMAWTVMKLVQOVRAXAUSVSTVBRXBSZVTZXITVERXFSZTUFRWJSZWAZTUKRWSSTUORWTSWBZ
    WCZTVGRBSTUGRWKSTVARXDSWATWDRESTUTRXCSTVCRXESWAWCZXOWCXJXMXOXIXKXLWEXMX
    NWFWGXOXPWHWGWI $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d H a $.  $d H c $.  $d H d $.  $d H e $.  $d I a $.
    $d I c $.  $d I d $.  $d I e $.  $d I f $.  $d I g $.  $d I x $.
    $d P f $.  $d P g $.  $d P x $.  $d R a $.  $d R c $.  $d R d $.
    $d R e $.  $d R f $.  $d R g $.  $d R x $.  $d S a $.  $d S c $.
    $d S d $.  $d S e $.  $d S f $.  $d S g $.  $d S x $.  $d a c $.
    $d a d $.  $d a e $.  $d a f $.  $d a g $.  $d a ph $.  $d a x $.
    $d c d $.  $d c e $.  $d c f $.  $d c g $.  $d c ph $.  $d c x $.
    $d d e $.  $d d f $.  $d d g $.  $d d ph $.  $d d x $.  $d e f $.
    $d e g $.  $d e ph $.  $d e x $.  $d f g $.  $d f ph $.  $d f x $.
    $d g ph $.  $d g x $.  $d ph x $.
    prdshom.h1 $e |- P = ( S Xs_ R ) $.
    prdshom.h2 $e |- ( ph -> S e. V ) $.
    prdshom.h3 $e |- ( ph -> R e. W ) $.
    prdshom.h4 $e |- B = ( Base ` P ) $.
    prdshom.h5 $e |- ( ph -> dom R = I ) $.
    prdshom.h6 $e |- H = ( Hom ` P ) $.
    $( Structure product hom-sets.  (Contributed by Mario Carneiro,
       7-Jan-2017.)  (Revised by Thierry Arnoux, 16-Jun-2019.)  (Revised by
       Zhi Wang, 18-Aug-2024.) $)
    prdshom $p |- ( ph -> H = ( f e. B , g e. B |-> X_ x e. I ( ( f ` x ) ( Hom
      `
  ( R ` x ) ) ( g ` x ) ) ) ) $=
    ( cfv cvv va vc vd ve cds cplusg cxp cv c2nd chom co cixp cmpo c1st cop
    cco cmpt cvsca cmulr cip cgsu cple cts eqid prdsplusg prdsmulr prdsvsca
    cbs prdsbas eqidd prdstset prdsle prdsds prdsval homid crn cuni cmap wf
    cpw wcel wral wss ovssunirn cnx strfvss fvssunirn rnss uniss mp2b sstri
    rgenw ss2ixp ax-mp wceq cdm dmexd eqeltrrd rnexg 3syl ixpconstg syl2anc
    uniexg sseqtrid ovex elpw2 sylibr ralrimivw fmpo sylib xpex a1i syl3anc
    fvexi pwex fex2 csn ctp cpr cun csca snsspr1 ssun2 prdsbaslem ) AICFUES
    ZFUFSZHUACCUGZCUBUCUAUHZUISZUBUHZDCCEBJBUHZDUHSZYKEUHSZYKGSZUJSZUKZULZU
    MZUKYHYRSUDBJYKUCUHSYKUDUHSYKYHUNSSYKYISUOYKYJSYNUPSUKUKUQUMUMZYRFURSZF
    USSZFUJYRDCCEHBJYLYMYNUTSUKUQVAUKUMZFVBSZFVCSZTABCDEYEFYFGHYSYTUUAUDYRU
    UBJHVHSZUUCUUDKLUAUBUCMUUEVDZQABCFGHJKLMNOPQVIABCDEFYFGHJKLMNOPQYFVDVEA
    BCDEFGHUUAJKLMNOPQUUAVDVFABCDEFGHYTJUUEKLMNOPQUUFYTVDVGAUUBVJACFGHJUUDK
    LMNOPQUUDVDVKABCDEFGHJUUCKLMNOPQUUCVDVLABCDEYEFGHJKLMNOPQYEVDVMAYRVJAYS
    VJNOVNRVOAYGGVPZVQZVPZVQZVPZVQZJVRUKZVTZYRVSZYGTWAZUUNTWAZYRTWAAYQUUNWA
    ZECWBZDCWBUUOAUUSDCAUURECAYQUUMWCUURABJUULULZYQUUMYPUULWCZBJWBYQUUTWCUV
    ABJYPYOVPZVQZUULYOYLYMWDYOUUJWCUVBUUKWCUVCUULWCYOYNVPZVQZUUJYNUJWEUJSZV
    OWFYNUUHWCUVDUUIWCUVEUUJWCGYKWGYNUUHWHUVDUUIWIWJWKYOUUJWHUVBUUKWIWJWKWL
    BJYPUULWMWNAJTWAUULTWAZUUTUUMWOAGWPJTQAGLOWQWRAUUJTWAZUUKTWAUVGAUUHTWAZ
    UUITWAUVHAGLWAUUGTWAUVIOGLWSUUGTXCWTUUHTWSUUITXCWTUUJTWSUUKTXCWTBJUULTT
    XAXBXDYQUUMUULJVRXEZXFXGXHXHDCCEYQUUNYRYRVDXIXJUUPACCCFVHPXNZUVKXKXLUUQ
    AUUMUVJXOXLYGUUNYRTTXPXMUVFYRUOZXQZWEVCSUUDUOWEVBSUUCUOWEUESYEUOXRZUVLW
    EUPSYSUOZXSZXTZWEVHSCUOWEUFSYFUOWEUSSUUAUOXRWEYASHUOWEURSYTUOWEUTSUUBUO
    XRXTZUVQXTUVMUVPUVQUVLUVOYBUVPUVNYCWKUVQUVRYCWKYD $.
  $}

  ${
    $d B a $.  $d B c $.  $d B d $.  $d B e $.  $d B f $.  $d B g $.
    $d B x $.  $d H a $.  $d H c $.  $d H d $.  $d H e $.  $d I a $.
    $d I c $.  $d I d $.  $d I e $.  $d I f $.  $d I g $.  $d I x $.
    $d P f $.  $d P g $.  $d P x $.  $d R a $.  $d R c $.  $d R d $.
    $d R e $.  $d R f $.  $d R g $.  $d R x $.  $d S a $.  $d S c $.
    $d S d $.  $d S e $.  $d S f $.  $d S g $.  $d S x $.  $d a c $.
    $d a d $.  $d a e $.  $d a f $.  $d a g $.  $d a ph $.  $d a x $.
    $d c d $.  $d c e $.  $d c f $.  $d c g $.  $d c ph $.  $d c x $.
    $d d e $.  $d d f $.  $d d g $.  $d d ph $.  $d d x $.  $d e f $.
    $d e g $.  $d e ph $.  $d e x $.  $d f g $.  $d f ph $.  $d f x $.
    $d g ph $.  $d g x $.  $d ph x $.
    prdsco.h1 $e |- P = ( S Xs_ R ) $.
    prdsco.h2 $e |- ( ph -> S e. V ) $.
    prdsco.h3 $e |- ( ph -> R e. W ) $.
    prdsco.h4 $e |- B = ( Base ` P ) $.
    prdsco.h5 $e |- ( ph -> dom R = I ) $.
    prdsco.h6 $e |- H = ( Hom ` P ) $.
    prdsco.h7 $e |- .xb = ( comp ` P ) $.
    $( Structure product composition operation.  (Contributed by Mario
       Carneiro, 7-Jan-2017.)  (Revised by Thierry Arnoux, 16-Jun-2019.)
       (Revised by Zhi Wang, 18-Aug-2024.) $)
    prdsco $p |- ( ph -> .xb = ( a e. ( B X. B ) , c e. B |-> ( d e. ( ( 2nd `
      a
  ) H c ) , e e. ( H ` a ) |-> ( x e. I |-> ( ( d ` x ) ( <. ( ( 1st ` a ) ` x
  ) , ( ( 2nd ` a ) ` x ) >. ( comp ` ( R ` x ) ) ( c ` x ) ) ( e ` x ) ) ) ) )
  ) $=
    ( cbvex4vw.vf cbvex4vw.vg cds cfv cplusg cxp cv c2nd c1st cop cmpt cmpo
    co cco cvsca cmulr cip cgsu cple cts cvv cbs prdsbas prdsplusg prdsmulr
    eqid prdsvsca eqidd prdsle prdsds prdshom prdsval ccoid wcel fvexi xpex
    prdstset mpoex a1i cnx csn ctp chom cpr cun csca ssun2 sstri prdsbaslem
    snsspr2 ) AGCDUEUFZDUGUFZFMCCUHZCNOMUIZUJUFZNUIZIUOWPIUFHBJBUIZOUIUFWSH
    UIUFWSWPUKUFUFWSWQUFULWSWRUFWSEUFZUPUFUOUOUMUNZUNZXBDUQUFZDURUFZDUPIUCC
    CUDFBJWSUCUIUFWSUDUIUFWTUSUFUOUMUTUOUNZDVAUFZDVBUFZVCABCUCUDWMDWNEFXBXC
    XDHIXEJFVDUFZXFXGKLMNOPXHVHZTABCDEFJKLPQRSTVEABCUCUDDWNEFJKLPQRSTWNVHVF
    ABCUCUDDEFXDJKLPQRSTXDVHVGABCUCUDDEFXCJXHKLPQRSTXIXCVHVIAXEVJACDEFJXGKL
    PQRSTXGVHVSABCUCUDDEFJXFKLPQRSTXFVHVKABCUCUDWMDEFJKLPQRSTWMVHVLABCUCUDD
    EFIJKLPQRSTUAVMAXBVJQRVNUBVOXBVCVPAMWOCNXACCCDVDSVQZXJVRXJVTWAWBUPUFXBU
    LZWCZWBVBUFXGULWBVAUFXFULWBUEUFWMULWDZWBWEUFIULZXKWFZWGZWBVDUFCULWBUGUF
    WNULWBURUFXDULWDWBWHUFFULWBUQUFXCULWBUSUFXEULWDWGZXPWGXLXOXPXNXKWLXOXMW
    IWJXPXQWIWJWK $.
  $}

  ${
    $d B x $.  $d I x $.  $d R x $.  $d S x $.  $d V x $.  $d W x $.
    $d Y x $.  $d ph x $.
    prdsbas2.h1 $e |- Y = ( S Xs_ R ) $.
    prdsbas2.h2 $e |- B = ( Base ` Y ) $.
    prdsbas2.h3 $e |- ( ph -> S e. V ) $.
    prdsbas2.h4 $e |- ( ph -> I e. W ) $.
    prdsbas2.h5 $e |- ( ph -> R Fn I ) $.
    $( The base set of a structure product is an indexed set product.
       (Contributed by Stefan O'Rear, 10-Jan-2015.)  (Revised by Mario
       Carneiro, 15-Aug-2015.) $)
    prdsbas2 $p |- ( ph -> B = X_ x e. I ( Base ` ( R ` x ) ) ) $=
    ( cvv wfn wcel fnex syl2anc fndmd prdsbas ) ABCIDEFGOJLADFPFHQDOQNMFHDR
    SKAFDNTUA $.
  $}

  ${
    $d B x $.  $d I x $.  $d R x $.  $d S x $.  $d V x $.  $d W x $.
    $d Y x $.  $d ph x $.
    prdsbasmpt.h1 $e |- Y = ( S Xs_ R ) $.
    prdsbasmpt.h2 $e |- B = ( Base ` Y ) $.
    prdsbasmpt.h3 $e |- ( ph -> S e. V ) $.
    prdsbasmpt.h4 $e |- ( ph -> I e. W ) $.
    prdsbasmpt.h5 $e |- ( ph -> R Fn I ) $.
    $( A constructed tuple is a point in a structure product iff each
       coordinate is in the proper base set.  (Contributed by Stefan
       O'Rear, 10-Jan-2015.) $)
    prdsbasmpt $p |- ( ph -> ( ( x e. I |-> U ) e. B <-> A. x e. I U e. ( Base
      `
  ( R ` x ) ) ) ) $=
    ( cmpt wcel cv cfv cbs cixp wral prdsbas2 eleq2d wb mptelixpg syl bitrd
    ) ABGFPZCQUIBGBRDSTSZUAZQZFUJQBGUBZACUKUIABCDEGHIJKLMNOUCUDAGIQULUMUENB
    GFUJIUFUGUH $.
  $}

  ${
    $d B x $.  $d I x $.  $d R x $.  $d S x $.  $d T x $.  $d V x $.
    $d W x $.  $d Y x $.  $d ph x $.
    prdsbasfn.h1 $e |- Y = ( S Xs_ R ) $.
    prdsbasfn.h2 $e |- B = ( Base ` Y ) $.
    prdsbasfn.h3 $e |- ( ph -> S e. V ) $.
    prdsbasfn.h4 $e |- ( ph -> I e. W ) $.
    prdsbasfn.h5 $e |- ( ph -> R Fn I ) $.
    prdsbasfn.h6 $e |- ( ph -> T e. B ) $.
    $( Points in the structure product are functions; use this with ~ dffn5
       to establish equalities.  (Contributed by Stefan O'Rear,
       10-Jan-2015.) $)
    prdsbasfn $p |- ( ph -> T Fn I ) $=
    ( vx.wal cv cfv cbs cixp wcel wfn prdsbas2 eleqtrd ixpfn syl ) AEPFPQCR
    SRZTZUAEFUBAEBUHOAPBCDFGHIJKLMNUCUDPFUGEUEUF $.
  $}

  ${
    $d B x $.  $d I x $.  $d J x $.  $d R x $.  $d S x $.  $d T x $.
    $d V x $.  $d W x $.  $d Y x $.  $d ph x $.
    prdsbasprj.h1 $e |- Y = ( S Xs_ R ) $.
    prdsbasprj.h2 $e |- B = ( Base ` Y ) $.
    prdsbasprj.h3 $e |- ( ph -> S e. V ) $.
    prdsbasprj.h4 $e |- ( ph -> I e. W ) $.
    prdsbasprj.h5 $e |- ( ph -> R Fn I ) $.
    prdsbasprj.h6 $e |- ( ph -> T e. B ) $.
    prdsbasprj.h7 $e |- ( ph -> J e. I ) $.
    $( Each point in a structure product restricts on each coordinate to
       the relevant base set.  (Contributed by Stefan O'Rear,
       10-Jan-2015.) $)
    prdsbasprj $p |- ( ph -> ( T ` J ) e. ( Base ` ( R ` J ) ) ) $=
    ( vx.wal cfv wcel cv cbs wceq 2fveq3 eleq12d cixp wral prdsbas2 eleqtrd
    fveq2 cvv wfn elixp2 simp3bi syl rspcdva ) ARUAZESZUQCSUBSZTZGESZGCSUBS
    ZTRFGUQGUCURVAUSVBUQGEUJUQGUBCUDUEAERFUSUFZTZUTRFUGZAEBVCPARBCDFHIJKLMN
    OUHUIVDEUKTEFULVERFUSEUMUNUOQUP $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d F x $.  $d F y $.  $d F z $.
    $d G x $.  $d G y $.  $d G z $.  $d I x $.  $d I y $.  $d I z $.
    $d R x $.  $d R y $.  $d R z $.  $d S x $.  $d S y $.  $d S z $.
    $d V x $.  $d W x $.  $d Y x $.  $d Y y $.  $d Y z $.  $d ph x $.
    $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    prdsplusgval.h1 $e |- Y = ( S Xs_ R ) $.
    prdsplusgval.h2 $e |- B = ( Base ` Y ) $.
    prdsplusgval.h3 $e |- ( ph -> S e. V ) $.
    prdsplusgval.h4 $e |- ( ph -> I e. W ) $.
    prdsplusgval.h5 $e |- ( ph -> R Fn I ) $.
    prdsplusgval.h6 $e |- ( ph -> F e. B ) $.
    prdsplusgval.h7 $e |- ( ph -> G e. B ) $.
    prdsplusgval.h8 $e |- .+ = ( +g ` Y ) $.
    $( Value of a componentwise sum in a structure product.  (Contributed
       by Stefan O'Rear, 10-Jan-2015.)  (Revised by Mario Carneiro,
       15-Aug-2015.) $)
    prdsplusgval $p |- ( ph -> ( F .+ G ) = ( x e. I |-> ( ( F ` x ) ( +g ` ( R
      `
  x ) ) ( G ` x ) ) ) ) $=
    ( vy.tru vz cv cfv cplusg co cmpt cvv wcel fnex syl2anc fndmd prdsplusg
    wfn wceq wa fveq1 oveqan12d adantl mpteq2dv mptexd ovmpod ) AUAGHUBCCBI
    BUCZUAUCZUDZVCUBUCZUDZVCEUDUEUDZUFZUGBIVCGUDZVCHUDZVHUFZUGDUHABCUAUBLDE
    FIJUHMOAEIUNIKUIEUHUIQPIKEUJUKNAIEQULTUMAVDGUOZVFHUOZUPZUPBIVIVLVOVIVLU
    OAVMVNVEVJVGVKVHVCVDGUQVCVFHUQURUSUTRSABIVLKPVAVB $.
  $}

  ${
    $d B x $.  $d F x $.  $d G x $.  $d I x $.  $d J x $.  $d R x $.
    $d S x $.  $d V x $.  $d W x $.  $d Y x $.  $d ph x $.
    prdsplusgfval.h1 $e |- Y = ( S Xs_ R ) $.
    prdsplusgfval.h2 $e |- B = ( Base ` Y ) $.
    prdsplusgfval.h3 $e |- ( ph -> S e. V ) $.
    prdsplusgfval.h4 $e |- ( ph -> I e. W ) $.
    prdsplusgfval.h5 $e |- ( ph -> R Fn I ) $.
    prdsplusgfval.h6 $e |- ( ph -> F e. B ) $.
    prdsplusgfval.h7 $e |- ( ph -> G e. B ) $.
    prdsplusgfval.h8 $e |- .+ = ( +g ` Y ) $.
    prdsplusgfval.h9 $e |- ( ph -> J e. I ) $.
    $( Value of a structure product sum at a single coordinate.
       (Contributed by Stefan O'Rear, 10-Jan-2015.) $)
    prdsplusgfval $p |- ( ph -> ( ( F .+ G ) ` J ) = ( ( F ` J ) ( +g ` ( R ` J
      )
  ) ( G ` J ) ) ) $=
    ( vx.wal co cfv cv cplusg cmpt prdsplusgval fveq1d wcel 2fveq3 oveq123d
    wceq fveq2 eqid ovex fvmpt syl eqtrd ) AIFGCUCZUDIUBHUBUEZFUDZVAGUDZVAD
    UDUFUDZUCZUGZUDZIFUDZIGUDZIDUDUFUDZUCZAIUTVFAUBBCDEFGHJKLMNOPQRSTUHUIAI
    HUJVGVKUMUAUBIVEVKHVFVAIUMVBVHVCVIVDVJVAIUFDUKVAIFUNVAIGUNULVFUOVHVIVJU
    PUQURUS $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d F x $.  $d F y $.  $d F z $.
    $d G x $.  $d G y $.  $d G z $.  $d I x $.  $d I y $.  $d I z $.
    $d R x $.  $d R y $.  $d R z $.  $d S x $.  $d S y $.  $d S z $.
    $d V x $.  $d W x $.  $d Y x $.  $d Y y $.  $d Y z $.  $d ph x $.
    $d ph y $.  $d ph z $.  $d x y $.  $d x z $.  $d y z $.
    prdsmulrval.h1 $e |- Y = ( S Xs_ R ) $.
    prdsmulrval.h2 $e |- B = ( Base ` Y ) $.
    prdsmulrval.h3 $e |- ( ph -> S e. V ) $.
    prdsmulrval.h4 $e |- ( ph -> I e. W ) $.
    prdsmulrval.h5 $e |- ( ph -> R Fn I ) $.
    prdsmulrval.h6 $e |- ( ph -> F e. B ) $.
    prdsmulrval.h7 $e |- ( ph -> G e. B ) $.
    prdsmulrval.h8 $e |- .x. = ( .r ` Y ) $.
    $( Value of a componentwise ring product in a structure product.
       (Contributed by Mario Carneiro, 11-Jan-2015.) $)
    prdsmulrval $p |- ( ph -> ( F .x. G ) = ( x e. I |-> ( ( F ` x ) ( .r ` ( R
      `
  x ) ) ( G ` x ) ) ) ) $=
    ( vy.tru vz cv cfv cmulr cmpt cvv wcel fnex syl2anc fndmd prdsmulr wceq
    co wfn wa fveq1 oveqan12d adantl mpteq2dv mptexd ovmpod ) AUAGHUBCCBIBU
    CZUAUCZUDZVCUBUCZUDZVCDUDUEUDZUNZUFBIVCGUDZVCHUDZVHUNZUFFUGABCUAUBLDEFI
    JUGMOADIUOIKUHDUGUHQPIKDUIUJNAIDQUKTULAVDGUMZVFHUMZUPZUPBIVIVLVOVIVLUMA
    VMVNVEVJVGVKVHVCVDGUQVCVFHUQURUSUTRSABIVLKPVAVB $.
  $}

  ${
    $d B x $.  $d F x $.  $d G x $.  $d I x $.  $d J x $.  $d R x $.
    $d S x $.  $d V x $.  $d W x $.  $d Y x $.  $d ph x $.
    prdsmulrfval.h1 $e |- Y = ( S Xs_ R ) $.
    prdsmulrfval.h2 $e |- B = ( Base ` Y ) $.
    prdsmulrfval.h3 $e |- ( ph -> S e. V ) $.
    prdsmulrfval.h4 $e |- ( ph -> I e. W ) $.
    prdsmulrfval.h5 $e |- ( ph -> R Fn I ) $.
    prdsmulrfval.h6 $e |- ( ph -> F e. B ) $.
    prdsmulrfval.h7 $e |- ( ph -> G e. B ) $.
    prdsmulrfval.h8 $e |- .x. = ( .r ` Y ) $.
    prdsmulrfval.h9 $e |- ( ph -> J e. I ) $.
    $( Value of a structure product's ring product at a single coordinate.
       (Contributed by Mario Carneiro, 11-Jan-2015.) $)
    prdsmulrfval $p |- ( ph -> ( ( F .x. G ) ` J ) = ( ( F ` J ) ( .r ` ( R ` J
      )
  ) ( G ` J ) ) ) $=
    ( vx.wal co cfv cv cmulr cmpt prdsmulrval fveq1d wcel wceq 2fveq3 fveq2
    oveq123d eqid ovex fvmpt syl eqtrd ) AIFGEUCZUDIUBHUBUEZFUDZVAGUDZVACUD
    UFUDZUCZUGZUDZIFUDZIGUDZICUDUFUDZUCZAIUTVFAUBBCDEFGHJKLMNOPQRSTUHUIAIHU
    JVGVKUKUAUBIVEVKHVFVAIUKVBVHVCVIVDVJVAIUFCULVAIFUMVAIGUMUNVFUOVHVIVJUPU
    QURUS $.
  $}

  ${
    $d B f $.  $d B g $.  $d B x $.  $d F f $.  $d F g $.  $d F x $.
    $d G f $.  $d G g $.  $d G x $.  $d I f $.  $d I g $.  $d I x $.
    $d R f $.  $d R g $.  $d R x $.  $d S f $.  $d S g $.  $d S x $.
    $d V x $.  $d W x $.  $d Y f $.  $d Y g $.  $d Y x $.  $d f g $.
    $d f ph $.  $d f x $.  $d g ph $.  $d g x $.  $d ph x $.
    prdsleval.h1 $e |- Y = ( S Xs_ R ) $.
    prdsleval.h2 $e |- B = ( Base ` Y ) $.
    prdsleval.h3 $e |- ( ph -> S e. V ) $.
    prdsleval.h4 $e |- ( ph -> I e. W ) $.
    prdsleval.h5 $e |- ( ph -> R Fn I ) $.
    prdsleval.h6 $e |- ( ph -> F e. B ) $.
    prdsleval.h7 $e |- ( ph -> G e. B ) $.
    prdsleval.h8 $e |- .<_ = ( le ` Y ) $.
    $( Value of the product ordering in a structure product.  (Contributed
       by Mario Carneiro, 15-Aug-2015.) $)
    prdsleval $p |- ( ph -> ( F .<_ G <-> A. x e. I ( F ` x ) ( le ` ( R ` x )
      )
  ( G ` x ) ) ) $=
    ( cbvex4vw.vf cbvex4vw.vg wbr cop cv wcel cfv cple wral copab df-br cpr
    wa wss cvv wfn fnex syl2anc fndmd prdsle vex prss anbi1i opabbii eleq2d
    eqtr4di bitrid wb wceq fveq1 breqan12d ralbidv opelopab2a bitrd ) AFGIU
    CZFGUDZUAUEZCUFUBUEZCUFUMZBUEZVQUGZVTVRUGZVTDUGUHUGZUCZBHUIZUMZUAUBUJZU
    FZVTFUGZVTGUGZWCUCZBHUIZVOVPIUFAWHFGIUKAIWGVPAIVQVRULCUNZWEUMZUAUBUJWGA
    BCUAUBLDEHIJUOMOADHUPHKUFDUOUFQPHKDUQURNAHDQUSTUTWFWNUAUBVSWMWEVQVRCUAV
    AUBVAVBVCVDVFVEVGAFCUFGCUFWHWLVHRSWEWLUAFGUBCCVQFVIZVRGVIZUMWDWKBHWOWPW
    AWIWBWJWCVTVQFVJVTVRGVJVKVLVMURVN $.
  $}

  ${
    $d B f $.  $d B g $.  $d B x $.  $d F f $.  $d F g $.  $d F x $.
    $d G f $.  $d G g $.  $d G x $.  $d I f $.  $d I g $.  $d I x $.
    $d R f $.  $d R g $.  $d R x $.  $d S f $.  $d S g $.  $d S x $.
    $d V x $.  $d W x $.  $d Y f $.  $d Y g $.  $d Y x $.  $d f g $.
    $d f ph $.  $d f x $.  $d g ph $.  $d g x $.  $d ph x $.
    prdsdsval.h1 $e |- Y = ( S Xs_ R ) $.
    prdsdsval.h2 $e |- B = ( Base ` Y ) $.
    prdsdsval.h3 $e |- ( ph -> S e. V ) $.
    prdsdsval.h4 $e |- ( ph -> I e. W ) $.
    prdsdsval.h5 $e |- ( ph -> R Fn I ) $.
    prdsdsval.h6 $e |- ( ph -> F e. B ) $.
    prdsdsval.h7 $e |- ( ph -> G e. B ) $.
    prdsdsval.h8 $e |- D = ( dist ` Y ) $.
    $( Value of the metric in a structure product.  (Contributed by Mario
       Carneiro, 20-Aug-2015.) $)
    prdsdsval $p |- ( ph -> ( F D G ) = sup ( ( ran ( x e. I |-> ( ( F ` x ) (
  dist ` ( R ` x ) ) ( G ` x ) ) ) u. { 0 } ) , RR* , < ) ) $=
    ( cbvex4vw.vf cbvex4vw.vg cfv cds cmpt crn cc0 csn cun cxr clt csup cvv
    cv co wfn wcel fnex syl2anc cdm wceq fndm syl prdsds wa fveq1 oveqan12d
    adantl mpteq2dv rneqd uneq1d supeq1d xrltso supex a1i ovmpod ) AUAGHUBC
    CBIBUNZUAUNZUCZVQUBUNZUCZVQEUCUDUCZUOZUEZUFZUGUHZUIZUJUKULBIVQGUCZVQHUC
    ZWBUOZUEZUFZWFUIZUJUKULZDUMABCUAUBDLEFIJUMMOAEIUPZIKUQEUMUQQPIKEURUSNAW
    OEUTIVAQIEVBVCTVDAVRGVAZVTHVAZVEZVEZUJWGWMUKWSWEWLWFWSWDWKWSBIWCWJWRWCW
    JVAAWPWQVSWHWAWIWBVQVRGVFVQVTHVFVGVHVIVJVKVLRSWNUMUQAUJWMUKVMVNVOVP $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d F x $.  $d F y $.  $d F z $.
    $d G x $.  $d G y $.  $d G z $.  $d I x $.  $d I y $.  $d I z $.
    $d K y $.  $d K z $.  $d R x $.  $d R y $.  $d R z $.  $d S x $.
    $d S y $.  $d S z $.  $d V x $.  $d W x $.  $d Y x $.  $d Y y $.
    $d Y z $.  $d ph x $.  $d ph y $.  $d ph z $.  $d x y $.  $d x z $.
    $d y z $.
    prdsvscaval.h1 $e |- Y = ( S Xs_ R ) $.
    prdsvscaval.h2 $e |- B = ( Base ` Y ) $.
    prdsvscaval.h3 $e |- .x. = ( .s ` Y ) $.
    prdsvscaval.h4 $e |- K = ( Base ` S ) $.
    prdsvscaval.h5 $e |- ( ph -> S e. V ) $.
    prdsvscaval.h6 $e |- ( ph -> I e. W ) $.
    prdsvscaval.h7 $e |- ( ph -> R Fn I ) $.
    prdsvscaval.h8 $e |- ( ph -> F e. K ) $.
    prdsvscaval.h9 $e |- ( ph -> G e. B ) $.
    $( Scalar multiplication in a structure product is pointwise.
       (Contributed by Stefan O'Rear, 10-Jan-2015.) $)
    prdsvscaval $p |- ( ph -> ( F .x. G ) = ( x e. I |-> ( F ( .s ` ( R ` x ) )
      (
  G ` x ) ) ) ) $=
    ( vy.tru vz cv cfv cvsca cmpt cvv wcel fnex syl2anc fndmd prdsvsca wceq
    co wfn wa id fveq1 oveqan12d adantl mpteq2dv mptexd ovmpod ) AUCGHUDJCB
    IUCUEZBUEZUDUEZUFZVGDUFUGUFZUPZUHBIGVGHUFZVJUPZUHFUIABCUCUDMDEFIJKUINRA
    DIUQILUJDUIUJTSILDUKULOAIDTUMQPUNAVFGUOZVHHUOZURZURBIVKVMVPVKVMUOAVNVOV
    FGVIVLVJVNUSVGVHHUTVAVBVCUAUBABIVMLSVDVE $.
  $}

  ${
    $d B x $.  $d F x $.  $d G x $.  $d I x $.  $d J x $.  $d R x $.
    $d S x $.  $d V x $.  $d W x $.  $d Y x $.  $d ph x $.
    prdsvscafval.h1 $e |- Y = ( S Xs_ R ) $.
    prdsvscafval.h2 $e |- B = ( Base ` Y ) $.
    prdsvscafval.h3 $e |- .x. = ( .s ` Y ) $.
    prdsvscafval.h4 $e |- K = ( Base ` S ) $.
    prdsvscafval.h5 $e |- ( ph -> S e. V ) $.
    prdsvscafval.h6 $e |- ( ph -> I e. W ) $.
    prdsvscafval.h7 $e |- ( ph -> R Fn I ) $.
    prdsvscafval.h8 $e |- ( ph -> F e. K ) $.
    prdsvscafval.h9 $e |- ( ph -> G e. B ) $.
    prdsvscafval.h10 $e |- ( ph -> J e. I ) $.
    $( Scalar multiplication of a single coordinate in a structure product.
       (Contributed by Stefan O'Rear, 10-Jan-2015.) $)
    prdsvscafval $p |- ( ph -> ( ( F .x. G ) ` J ) = ( F ( .s ` ( R ` J ) ) ( G
      `
  J ) ) ) $=
    ( vx.wal cv cfv cvsca co cvv prdsvscaval wceq 2fveq3 eqidd fveq2 adantl
    oveq123d ovexd fvmptd ) AUDIFUDUEZGUFZUSCUFUGUFZUHZFIGUFZICUFUGUFZUHZHF
    GEUHUIAUDBCDEFGHJKLMNOPQRSTUAUBUJUSIUKZVBVEUKAVFFFUTVCVAVDUSIUGCULVFFUM
    USIGUNUPUOUCAFVCVDUQUR $.
  $}

  ${
    $d B y $.  $d I x $.  $d I y $.  $d R y $.  $d S y $.  $d V y $.
    $d W y $.  $d Y y $.  $d ph y $.  $d x y $.
    prdsbas3.h1 $e |- Y = ( S Xs_ ( x e. I |-> R ) ) $.
    prdsbas3.h2 $e |- B = ( Base ` Y ) $.
    prdsbas3.h3 $e |- ( ph -> S e. V ) $.
    prdsbas3.h4 $e |- ( ph -> I e. W ) $.
    prdsbas3.h5 $e |- ( ph -> A. x e. I R e. X ) $.
    prdsbas3.h6 $e |- K = ( Base ` R ) $.
    $( The base set of an indexed structure product.  (Contributed by Mario
       Carneiro, 13-Sep-2015.) $)
    prdsbas3 $p |- ( ph -> B = X_ x e. I K ) $=
    ( vy.tru cfv cbs cv cmpt cixp wcel wral wfn fnmpt syl prdsbas2 nffvmpt1
    eqid nfcv nffv 2fveq3 cbvixp eqtrdi wceq fvmpt2 fveq2d eqtr4di ralimiaa
    wa ixpeq2 3syl eqtrd ) ACBFBUAZBFDUBZSZTSZUCZBFGUCZACRFRUAZVGSZTSZUCVJA
    RCVGEFHIKLMNOADJUDZBFUEZVGFUFPBFDVGJVGUKZUGUHUIRFVNBVIBVMTBTULBFDVLUJUM
    RVIULVLVFTVGUNUOUPAVPVIGUQZBFUEVJVKUQPVOVRBFVFFUDVOVBZVIDTSGVSVHDTBFDJV
    GVQURUSQUTVABFVIGVCVDVE $.
  $}

  ${
    $d I x $.
    prdsbasmpt2.h1 $e |- Y = ( S Xs_ ( x e. I |-> R ) ) $.
    prdsbasmpt2.h2 $e |- B = ( Base ` Y ) $.
    prdsbasmpt2.h3 $e |- ( ph -> S e. V ) $.
    prdsbasmpt2.h4 $e |- ( ph -> I e. W ) $.
    prdsbasmpt2.h5 $e |- ( ph -> A. x e. I R e. X ) $.
    prdsbasmpt2.h6 $e |- K = ( Base ` R ) $.
    $( A constructed tuple is a point in a structure product iff each
       coordinate is in the proper base set.  (Contributed by Mario
       Carneiro, 3-Jul-2015.)  (Revised by Mario Carneiro, 13-Sep-2015.) $)
    prdsbasmpt2 $p |- ( ph -> ( ( x e. I |-> U ) e. B <-> A. x e. I U e. K ) )
      $=
    ( cmpt wcel cixp wral prdsbas3 eleq2d wb mptelixpg syl bitrd ) ABGFSZCT
    UIBGHUAZTZFHTBGUBZACUJUIABCDEGHIJKLMNOPQRUCUDAGJTUKULUEPBGFHJUFUGUH $.
  $}

  ${
    $d F x $.  $d I x $.
    prdsbascl.h1 $e |- Y = ( S Xs_ ( x e. I |-> R ) ) $.
    prdsbascl.h2 $e |- B = ( Base ` Y ) $.
    prdsbascl.h3 $e |- ( ph -> S e. V ) $.
    prdsbascl.h4 $e |- ( ph -> I e. W ) $.
    prdsbascl.h5 $e |- ( ph -> A. x e. I R e. X ) $.
    prdsbascl.h6 $e |- K = ( Base ` R ) $.
    prdsbascl.h7 $e |- ( ph -> F e. B ) $.
    $( An element of the base has projections closed in the factors.
       (Contributed by Mario Carneiro, 27-Aug-2015.) $)
    prdsbascl $p |- ( ph -> A. x e. I ( F ` x ) e. K ) $=
    ( wcel cfv cmpt wral wfn wceq eqid fnmpt prdsbasfn dffn5 sylib eqeltrrd
    cv syl prdsbasmpt2 mpbid ) ABGBULFUAZUBZCTUPHTBGUCAFUQCAFGUDFUQUEACBGDU
    BZEFGIJLMNOPADKTBGUCURGUDQBGDURKURUFUGUMSUHBGFUIUJSUKABCDEUPGHIJKLMNOPQ
    RUNUO $.
  $}

  ${
    $d B y $.  $d F x $.  $d F y $.  $d G x $.  $d G y $.  $d I x $.
    $d I y $.  $d R y $.  $d S y $.  $d V y $.  $d W y $.  $d Y y $.
    $d ph y $.  $d x y $.
    prdsdsval2.h1 $e |- Y = ( S Xs_ ( x e. I |-> R ) ) $.
    prdsdsval2.h2 $e |- B = ( Base ` Y ) $.
    prdsdsval2.h3 $e |- ( ph -> S e. V ) $.
    prdsdsval2.h4 $e |- ( ph -> I e. W ) $.
    prdsdsval2.h5 $e |- ( ph -> A. x e. I R e. X ) $.
    prdsdsval2.h6 $e |- ( ph -> F e. B ) $.
    prdsdsval2.h7 $e |- ( ph -> G e. B ) $.
    prdsdsval2.h8 $e |- E = ( dist ` R ) $.
    prdsdsval2.h9 $e |- D = ( dist ` Y ) $.
    $( Value of the metric in a structure product.  (Contributed by Mario
       Carneiro, 20-Aug-2015.) $)
    prdsdsval2 $p |- ( ph -> ( F D G ) = sup ( ( ran ( x e. I |-> ( ( F ` x ) E
      (
  G ` x ) ) ) u. { 0 } ) , RR* , < ) ) $=
    ( vy.tru co cv cfv cmpt cds crn cc0 csn cun cxr clt csup wcel wral eqid
    wfn fnmpt prdsdsval nfcv nffvmpt1 nffv nfov wceq 2fveq3 oveq123d cbvmpt
    syl fveq2 eqidd wa fvmpt2 fveq2d eqtr4di oveqd ralimiaa mpteq12 syl2anc
    eqtrid rneqd uneq1d supeq1d eqtrd ) AHIDUEUDJUDUFZHUGZWGIUGZWGBJEUHZUGZ
    UIUGZUEZUHZUJZUKULZUMZUNUOUPBJBUFZHUGZWRIUGZGUEZUHZUJZWPUMZUNUOUPAUDCDW
    JFHIJKLNOPQRAEMUQZBJURZWJJUTSBJEWJMWJUSZVAVKTUAUCVBAUNWQXDUOAWOXCWPAWNX
    BAWNBJWSWTWRWJUGZUIUGZUEZUHZXBUDJWMBXJBWHWIWLBWHVCBWKUIBUIVCBJEWGVDVEBW
    IVCVFUDXJVCWGWRVGWHWSWIWTWLXIWGWRUIWJVHWGWRHVLWGWRIVLVIVJAJJVGXJXAVGZBJ
    URZXKXBVGAJVMAXFXMSXEXLBJWRJUQXEVNZXIGWSWTXNXIEUIUGGXNXHEUIBJEMWJXGVOVP
    UBVQVRVSVKBJXJJXAVTWAWBWCWDWEWF $.
  $}

  ${
    $d F x $.  $d G x $.  $d I x $.
    prdsdsval3.h1 $e |- Y = ( S Xs_ ( x e. I |-> R ) ) $.
    prdsdsval3.h2 $e |- B = ( Base ` Y ) $.
    prdsdsval3.h3 $e |- ( ph -> S e. V ) $.
    prdsdsval3.h4 $e |- ( ph -> I e. W ) $.
    prdsdsval3.h5 $e |- ( ph -> A. x e. I R e. X ) $.
    prdsdsval3.h6 $e |- ( ph -> F e. B ) $.
    prdsdsval3.h7 $e |- ( ph -> G e. B ) $.
    prdsdsval3.h8 $e |- K = ( Base ` R ) $.
    prdsdsval3.h9 $e |- E = ( ( dist ` R ) |` ( K X. K ) ) $.
    prdsdsval3.h10 $e |- D = ( dist ` Y ) $.
    $( Value of the metric in a structure product.  (Contributed by Mario
       Carneiro, 27-Aug-2015.) $)
    prdsdsval3 $p |- ( ph -> ( F D G ) = sup ( ( ran ( x e. I |-> ( ( F ` x ) E
      (
  G ` x ) ) ) u. { 0 } ) , RR* , < ) ) $=
    ( co cv cfv cds cmpt crn cc0 csn cun cxr csup eqid prdsdsval2 wceq wral
    clt eqidd wcel prdsbascl wa cxp cres oveqi ovres eqtrid ex ral2imi sylc
    mpteq12 syl2anc rneqd uneq1d supeq1d eqtr4d ) AHIDUFBJBUGZHUHZVTIUHZEUI
    UHZUFZUJZUKZULUMZUNZUOVAUPBJWAWBGUFZUJZUKZWGUNZUOVAUPABCDEFWCHIJLMNOPQR
    STUAUBWCUQUEURAUOWLWHVAAWKWFWGAWJWEAJJUSWIWDUSZBJUTZWJWEUSAJVBAWAKVCZBJ
    UTWBKVCZBJUTWNABCEFHJKLMNOPQRSTUCUAVDABCEFIJKLMNOPQRSTUCUBVDWOWPWMBJWOW
    PWMWOWPVEWIWAWBWCKKVFVGZUFWDGWQWAWBUDVHWAWBKKWCVIVJVKVLVMBJWIJWDVNVOVPV
    QVRVS $.
  $}

  ${
    $d F i $.  $d F r $.  $d I i $.  $d I r $.  $d R i $.  $d R r $.
    $d i r $.
    pwsval.h1 $e |- Y = ( R ^s I ) $.
    pwsval.h2 $e |- F = ( Scalar ` R ) $.
    $( Value of a structure power.  (Contributed by Mario Carneiro,
       11-Jan-2015.) $)
    pwsval $p |- ( ( R e. V /\ I e. W ) -> Y = ( F Xs_ ( I X. { R } ) ) ) $=
    ( vr vi wcel wa cpws co csn cxp cprds cvv wceq csca cv cfv simpl fveq2d
    elex eqtr4di id sneq xpeq12 syl2anr oveq12d df-pws ovmpoa syl2an eqtrid
    ovex ) ADKZCEKZLFACMNZBCAOZPZQNZGUQARKCRKUSVBSURADUECEUEIACJRRIUAZTUBZJ
    UAZVCOZPZQNVBMVCASZVECSZLZVDBVGVAQVJVDATUBBVJVCATVHVIUCUDHUFVIVIVFUTSVG
    VASVHVIUGVCAUHVECVFUTUIUJUKJIULBVAQUPUMUNUO $.
  $}

  ${
    $d I x $.  $d R x $.  $d V x $.  $d W x $.
    pwsbas.h1 $e |- Y = ( R ^s I ) $.
    pwsbas.h2 $e |- B = ( Base ` R ) $.
    $( Base set of a structure power.  (Contributed by Mario Carneiro,
       11-Jan-2015.) $)
    pwsbas $p |- ( ( R e. V /\ I e. W ) -> ( B ^m I ) = ( Base ` Y ) ) $=
    ( vx.wal wcel wa cbs cfv csca co cixp cmap eqid cvv wceq csn cxp pwsval
    cprds fveq2d cv fvexd simpr snex xpexg sylancl c0 wne snnzg adantr dmxp
    cdm prdsbas wral fvconst2g ralrimiva ixpeq2 eqtrd fvex ixpconstg oveq1i
    syl eqtr4di 3eqtrrd ) BDJZCEJZKZFLMBNMZCBUAZUBZUDOZLMZICBLMZPZACQOZVLFV
    PLBVMCDEFGVMRUCUEVLVQICIUFZVOMZLMZPZVSVLIVQVPVOVMCSSVPRVLBNUGVLVKVNSJVO
    SJVJVKUHZBUICVNESUJUKVQRVLVNULUMZVOUQCTVJWFVKBDUNUOCVNUPVGURVLWCVRTZICU
    SZWDVSTVJWHVKVJWGICVJWACJKWBBLCBWADUTUEVAUOICWCVRVBVGVCVLVSVRCQOZVTVLVK
    VRSJVSWITWEBLVDICVRESVEUKAVRCQHVFVHVI $.
  $}

  ${
    pwselbasb.h1 $e |- Y = ( R ^s I ) $.
    pwselbasb.h2 $e |- B = ( Base ` R ) $.
    pwselbasb.h3 $e |- V = ( Base ` Y ) $.
    $( Membership in the base set of a structure power.  (Contributed by
       Stefan O'Rear, 24-Jan-2015.) $)
    pwselbasb $p |- ( ( R e. W /\ I e. Z ) -> ( X e. V <-> X : I --> B ) ) $=
    ( wcel wa cmap co wf cbs cfv pwsbas cvv eqtr4di eleq2d wb elmapg adantl
    fvexi mpan bitr3d ) BELZCHLZMZFACNOZLZFDLCAFPZUKULDFUKULGQRDABCEHGIJSKU
    AUBUJUMUNUCZUIATLUJUOABQJUFACFTHUDUGUEUH $.
  $}

  ${
    pwselbas.h1 $e |- Y = ( R ^s I ) $.
    pwselbas.h2 $e |- B = ( Base ` R ) $.
    pwselbas.h3 $e |- V = ( Base ` Y ) $.
    pwselbas.h4 $e |- ( ph -> R e. W ) $.
    pwselbas.h5 $e |- ( ph -> I e. Z ) $.
    pwselbas.h6 $e |- ( ph -> X e. V ) $.
    $( An element of a structure power is a function from the index set to
       the base set of the structure.  (Contributed by Mario Carneiro,
       11-Jan-2015.)  (Revised by Mario Carneiro, 5-Jun-2015.) $)
    pwselbas $p |- ( ph -> X : I --> B ) $=
    ( wcel wf wb pwselbasb syl2anc mpbid ) AGEPZDBGQZOACFPDIPUBUCRMNBCDEFGH
    IJKLSTUA $.
  $}

  ${
    pwselbasr.h1 $e |- Y = ( R ^s I ) $.
    pwselbasr.h2 $e |- B = ( Base ` R ) $.
    pwselbasr.h3 $e |- V = ( Base ` Y ) $.
    pwselbasr.h4 $e |- ( ph -> R e. W ) $.
    pwselbasr.h5 $e |- ( ph -> I e. Z ) $.
    pwselbasr.h6 $e |- ( ph -> X : I --> B ) $.
    $( The reverse direction of ~ pwselbasb : a function between the index
       and base set of a structure is an element of the structure power.
       (Contributed by SN, 29-Jul-2024.) $)
    pwselbasr $p |- ( ph -> X e. V ) $=
    ( wcel wf wb pwselbasb syl2anc mpbird ) AGEPZDBGQZOACFPDIPUBUCRMNBCDEFG
    HIJKLSTUA $.
  $}

  ${
    $d .+ x $.  $d F x $.  $d G x $.  $d I x $.  $d R x $.  $d W x $.
    $d ph x $.
    pwsplusgval.h1 $e |- Y = ( R ^s I ) $.
    pwsplusgval.h2 $e |- B = ( Base ` Y ) $.
    pwsplusgval.h3 $e |- ( ph -> R e. V ) $.
    pwsplusgval.h4 $e |- ( ph -> I e. W ) $.
    pwsplusgval.h5 $e |- ( ph -> F e. B ) $.
    pwsplusgval.h6 $e |- ( ph -> G e. B ) $.
    pwsplusgval.h7 $e |- .+ = ( +g ` R ) $.
    pwsplusgval.h8 $e |- .+b = ( +g ` Y ) $.
    $( Value of addition in a structure power.  (Contributed by Mario
       Carneiro, 11-Jan-2015.) $)
    pwsplusgval $p |- ( ph -> ( F .+b G ) = ( F oF .+ G ) ) $=
    ( cfv vx.wal csca csn cxp cprds co cplusg cv cmpt cof cbs cvv eqid wcel
    wfn fnconstg syl wceq pwsval syl2anc fveq2d eqtrid eleqtrd prdsplusgval
    fvexd wa fvconst2g sylan eqtr4di oveqd mpteq2dva eqtrd pwselbas feqmptd
    offval2 3eqtr4d ) AFGEUBTZHEUCUDZUEUFZUGTZUFZUAHUAUHZFTZWBGTZCUFZUIZFGD
    UFFGCUJUFAWAUAHWCWDWBVRTZUGTZUFZUIWFAUAVSUKTZVTVRVQFGHULJVSVSUMWJUMAEUB
    VEOAEIUNZVRHUONHEIUPUQAFBWJPABKUKTWJMAKVSUKAWKHJUNKVSURNOEVQHIJKLVQUMUS
    UTZVAVBZVCAGBWJQWMVCVTUMVDAUAHWIWEAWBHUNZVFZWHCWCWDWOWHEUGTCWOWGEUGAWKW
    NWGEURNHEWBIVGVHVARVIVJVKVLADVTFGADKUGTVTSAKVSUGWLVAVBVJAUAHWCWDCFGJULU
    LOWOWBFVEWOWBGVEAUAHEUKTZFAWPEHBIFKJLWPUMZMNOPVMVNAUAHWPGAWPEHBIGKJLWQM
    NOQVMVNVOVP $.
  $}

  ${
    $d .x. x $.  $d F x $.  $d G x $.  $d I x $.  $d R x $.  $d W x $.
    $d ph x $.
    pwsmulrval.h1 $e |- Y = ( R ^s I ) $.
    pwsmulrval.h2 $e |- B = ( Base ` Y ) $.
    pwsmulrval.h3 $e |- ( ph -> R e. V ) $.
    pwsmulrval.h4 $e |- ( ph -> I e. W ) $.
    pwsmulrval.h5 $e |- ( ph -> F e. B ) $.
    pwsmulrval.h6 $e |- ( ph -> G e. B ) $.
    pwsmulrval.h7 $e |- .x. = ( .r ` R ) $.
    pwsmulrval.h8 $e |- .xb = ( .r ` Y ) $.
    $( Value of multiplication in a structure power.  (Contributed by Mario
       Carneiro, 11-Jan-2015.) $)
    pwsmulrval $p |- ( ph -> ( F .xb G ) = ( F oF .x. G ) ) $=
    ( cfv vx.wal csca csn cxp cprds co cmulr cv cmpt cof cbs cvv eqid fvexd
    wcel wfn fnconstg wceq pwsval syl2anc fveq2d eqtrid eleqtrd prdsmulrval
    syl wa fvconst2g sylan eqtr4di oveqd mpteq2dva pwselbas feqmptd offval2
    eqtrd 3eqtr4d ) AFGCUBTZHCUCUDZUEUFZUGTZUFZUAHUAUHZFTZWBGTZEUFZUIZFGDUF
    FGEUJUFAWAUAHWCWDWBVRTZUGTZUFZUIWFAUAVSUKTZVRVQVTFGHULJVSVSUMWJUMACUBUN
    OACIUOZVRHUPNHCIUQVEAFBWJPABKUKTWJMAKVSUKAWKHJUOKVSURNOCVQHIJKLVQUMUSUT
    ZVAVBZVCAGBWJQWMVCVTUMVDAUAHWIWEAWBHUOZVFZWHEWCWDWOWHCUGTEWOWGCUGAWKWNW
    GCURNHCWBIVGVHVARVIVJVKVOADVTFGADKUGTVTSAKVSUGWLVAVBVJAUAHWCWDEFGJULULO
    WOWBFUNWOWBGUNAUAHCUKTZFAWPCHBIFKJLWPUMZMNOPVLVMAUAHWPGAWPCHBIGKJLWQMNO
    QVLVMVNVP $.
  $}

  ${
    $d B f $.  $d B g $.  $d B x $.  $d I f $.  $d I g $.  $d I x $.
    $d O f $.  $d O g $.  $d O x $.  $d R f $.  $d R g $.  $d R x $.
    $d V f $.  $d V g $.  $d V x $.  $d W f $.  $d W g $.  $d W x $.
    $d f g $.  $d f x $.  $d g x $.
    pwsle.h1 $e |- Y = ( R ^s I ) $.
    pwsle.h2 $e |- B = ( Base ` Y ) $.
    pwsle.h3 $e |- O = ( le ` R ) $.
    pwsle.h4 $e |- .<_ = ( le ` Y ) $.
    $( Ordering in a structure power.  (Contributed by Mario Carneiro,
       16-Aug-2015.) $)
    pwsle $p |- ( ( R e. V /\ I e. W ) -> .<_ = ( oR O i^i ( B X. B ) ) ) $=
    ( cbvex4vw.vf cbvex4vw.vg vx.wal wcel wa cfv cple eqid cpr csca csn cxp
    cv cprds co cbs wss wbr wral copab cofr cin pwsval fveq2d eqtrid sseq2d
    vex prss bitrid anbi1d fvconst2g ad4ant14 eqtr4di breqd ralbidva simpll
    wceq simplr simprl pwselbas simprr inidm eqidd ofrfvalg bitr4d pm5.32da
    ffnd brinxp2 bitr4di bitr3d opabbidv cvv fvexd simpr snex xpexg sylancl
    c0 wne cdm snnzg adantr dmxp syl prdsle eqtrd relinxp a1i dfrel4v sylib
    wrel 3eqtr4d ) BFPZCGPZQZMUEZNUEZUAZBUBRZCBUCZUDZUFUGZUHRZUIZOUEZXHRZXQ
    XIRZXQXMRZSRZUJZOCUKZQZMNULZXHXIEUMZAAUDUNZUJZMNULZDYGXGYDYHMNXGXHAPZXI
    APZQZYCQZYDYHXGYLXPYCYLXJAUIXGXPXHXIAMUSNUSUTXGAXOXJXGAHUHRXOJXGHXNUHBX
    KCFGHIXKTUOZUPUQURVAVBXGYMYLXHXIYFUJZQYHXGYLYCYOXGYLQZYCXRXSEUJZOCUKYOY
    PYBYQOCYPXQCPZQZYAEXRXSYSYABSREYSXTBSXEYRXTBVIXFYLCBXQFVCVDUPKVEVFVGYPO
    CCXRXSECXHXIAAYPCBUHRZXHYPYTBCAFXHHGIYTTZJXEXFYLVHZXEXFYLVJZXGYJYKVKZVL
    VSYPCYTXIYPYTBCAFXIHGIUUAJUUBUUCXGYJYKVMZVLVSUUDUUECVNYSXRVOYSXSVOVPVQV
    RAAXHXIYFVTWAWBWCXGDXNSRZYEXGDHSRUUFLXGHXNSYNUPUQXGOXOMNXNXMXKCUUFWDWDX
    NTXGBUBWEXGXFXLWDPXMWDPXEXFWFBWGCXLGWDWHWIXOTXGXLWJWKZXMWLCVIXEUUGXFBFW
    MWNCXLWOWPUUFTWQWRXGYGXCZYGYIVIUUHXGAAYFWSWTMNYGXAXBXD $.
  $}

  ${
    $d B x $.  $d F x $.  $d G x $.  $d I x $.  $d O x $.  $d R x $.
    $d V x $.  $d W x $.  $d ph x $.
    pwsleval.h1 $e |- Y = ( R ^s I ) $.
    pwsleval.h2 $e |- B = ( Base ` Y ) $.
    pwsleval.h3 $e |- O = ( le ` R ) $.
    pwsleval.h4 $e |- .<_ = ( le ` Y ) $.
    pwsleval.h5 $e |- ( ph -> R e. V ) $.
    pwsleval.h6 $e |- ( ph -> I e. W ) $.
    pwsleval.h7 $e |- ( ph -> F e. B ) $.
    pwsleval.h8 $e |- ( ph -> G e. B ) $.
    $( Ordering in a structure power.  (Contributed by Mario Carneiro,
       16-Aug-2015.) $)
    pwsleval $p |- ( ph -> ( F .<_ G <-> A. x e. I ( F ` x ) O ( G ` x ) ) ) $=
    ( wbr cofr cxp cin cv cfv wral wcel wceq pwsle syl2anc breqd brinxp cbs
    wb eqid pwselbas ffnd inidm wa eqidd ofrfvalg 3bitr2d ) AEFHUAEFIUBZCCU
    CUDZUAZEFVDUAZBUEZEUFZVHFUFZIUABGUGAHVEEFADJUHGKUHHVEUIQRCDGHIJKLMNOPUJ
    UKULAECUHFCUHVGVFUOSTEFCCVDUMUKABGGVIVJIGEFCCAGDUNUFZEAVKDGCJELKMVKUPZN
    QRSUQURAGVKFAVKDGCJFLKMVLNQRTUQURSTGUSAVHGUHUTZVIVAVMVJVAVBVC $.
  $}

  ${
    $d .x. x $.  $d A x $.  $d F x $.  $d I x $.  $d K x $.  $d R x $.
    $d W x $.  $d X x $.  $d ph x $.
    pwsvscafval.h1 $e |- Y = ( R ^s I ) $.
    pwsvscafval.h2 $e |- B = ( Base ` Y ) $.
    pwsvscafval.h3 $e |- .x. = ( .s ` R ) $.
    pwsvscafval.h4 $e |- .xb = ( .s ` Y ) $.
    pwsvscafval.h5 $e |- F = ( Scalar ` R ) $.
    pwsvscafval.h6 $e |- K = ( Base ` F ) $.
    pwsvscafval.h7 $e |- ( ph -> R e. V ) $.
    pwsvscafval.h8 $e |- ( ph -> I e. W ) $.
    pwsvscafval.h9 $e |- ( ph -> A e. K ) $.
    pwsvscafval.h10 $e |- ( ph -> X e. B ) $.
    $( Scalar multiplication in a structure power is pointwise.
       (Contributed by Mario Carneiro, 11-Jan-2015.) $)
    pwsvscafval $p |- ( ph -> ( A .xb X ) = ( ( I X. { A } ) oF .x. X ) ) $=
    ( vx.wal co csn cxp cprds cvsca cfv cv cmpt cof wcel wceq pwsval fveq2d
    syl2anc eqtrid oveqd cbs cvv eqid csca a1i wfn fnconstg syl prdsvscaval
    fvexi eleqtrd fvconst2g sylan mpteq2dva adantr fvexd fconstmpt pwselbas
    wa eqtr4di feqmptd offval2 eqtr4d 3eqtrd ) ABLEUEBLGHDUFUGZUHUEZUIUJZUE
    UDHBUDUKZLUJZWHWEUJZUIUJZUEZULZHBUFUGZLFUMUEZAEWGBLAEMUIUJWGQAMWFUIADJU
    NZHKUNMWFUOTUADGHJKMNRUPURZUQUSUTAUDWFVAUJZWEGWGBLHIVBKWFWFVCWRVCWGVCSG
    VBUNAGDVDRVJVEUAAWPWEHVFTHDJVGVHUBALCWRUCACMVAUJWROAMWFVAWQUQUSVKVIAWMU
    DHBWIFUEZULWOAUDHWLWSAWHHUNZVSZWKFBWIXAWKDUIUJFXAWJDUIAWPWTWJDUOTHDWHJV
    LVMUQPVTUTVNAUDHBWIFWNLKIVBUAABIUNWTUBVOXAWHLVPWNUDHBULUOAUDHBVQVEAUDHD
    VAUJZLAXBDHCJLMKNXBVCOTUAUCVRWAWBWCWD $.
  $}

  ${
    pwsvscaval.h1 $e |- Y = ( R ^s I ) $.
    pwsvscaval.h2 $e |- B = ( Base ` Y ) $.
    pwsvscaval.h3 $e |- .x. = ( .s ` R ) $.
    pwsvscaval.h4 $e |- .xb = ( .s ` Y ) $.
    pwsvscaval.h5 $e |- F = ( Scalar ` R ) $.
    pwsvscaval.h6 $e |- K = ( Base ` F ) $.
    pwsvscaval.h7 $e |- ( ph -> R e. V ) $.
    pwsvscaval.h8 $e |- ( ph -> I e. W ) $.
    pwsvscaval.h9 $e |- ( ph -> A e. K ) $.
    pwsvscaval.h10 $e |- ( ph -> X e. B ) $.
    pwsvscaval.h11 $e |- ( ph -> J e. I ) $.
    $( Scalar multiplication of a single coordinate in a structure power.
       (Contributed by Mario Carneiro, 11-Jan-2015.) $)
    pwsvscaval $p |- ( ph -> ( ( A .xb X ) ` J ) = ( A .x. ( X ` J ) ) ) $=
    ( co cfv csn cxp cof pwsvscafval fveq1d wcel wceq eqid pwselbas ffnd wa
    cbs eqidd ofc1 mpdan eqtrd ) AIBMEUFZUGIHBUHUIMFUJUFZUGZBIMUGZFUFZAIVDV
    EABCDEFGHJKLMNOPQRSTUAUBUCUDUKULAIHUMZVFVHUNUEAHBVGFMLJIUBUCAHDUSUGZMAV
    JDHCKMNLOVJUOPUAUBUDUPUQAVIURVGUTVAVBVC $.
  $}

  ${
    pwssca.h1 $e |- Y = ( R ^s I ) $.
    pwssca.h2 $e |- S = ( Scalar ` R ) $.
    $( The ring of scalars of a structure power.  (Contributed by Stefan
       O'Rear, 24-Jan-2015.) $)
    pwssca $p |- ( ( R e. V /\ I e. W ) -> S = ( Scalar ` Y ) ) $=
    ( wcel wa csn cxp cprds co csca cfv cvv eqid fvexi a1i simpr snex xpexg
    sylancl prdssca pwsval fveq2d eqtr4d ) ADIZCEIZJZBBCAKZLZMNZOPFOPUKUNUM
    BQQUNRBQIUKBAOHSTUKUJULQIUMQIUIUJUAAUBCULEQUCUDUEUKFUNOABCDEFGHUFUGUH
    $.
  $}

  ${
    pwsdiagel.h1 $e |- Y = ( R ^s I ) $.
    pwsdiagel.h2 $e |- B = ( Base ` R ) $.
    pwsdiagel.h3 $e |- C = ( Base ` Y ) $.
    $( Membership of diagonal elements in the structure power base set.
       (Contributed by Stefan O'Rear, 24-Jan-2015.) $)
    pwsdiagel $p |- ( ( ( R e. V /\ I e. W ) /\ A e. B ) -> ( I X. { A } ) e. C
      )
  $=
    ( wcel wa csn cxp wf fconst6g adantl wb pwselbasb adantr mpbird ) DFLEG
    LMZABLZMEANOZCLZEBUEPZUDUGUCEABQRUCUFUGSUDBDECFUEHGIJKTUAUB $.
  $}

  ${
    $d B x $.  $d C x $.  $d I x $.  $d R x $.  $d W x $.  $d Y x $.
    pwssnf1o.h1 $e |- Y = ( R ^s { I } ) $.
    pwssnf1o.h2 $e |- B = ( Base ` R ) $.
    pwssnf1o.h3 $e |- F = ( x e. B |-> ( { I } X. { x } ) ) $.
    pwssnf1o.h4 $e |- C = ( Base ` Y ) $.
    $( Triviality of singleton powers: set equipollence.  (Contributed by
       Stefan O'Rear, 24-Jan-2015.) $)
    pwssnf1o $p |- ( ( R e. V /\ I e. W ) -> F : B -1-1-onto-> C ) $=
    ( wcel wa wf1o csn cmap cvv cbs co fvexi mapsnf1o sylancr cfv wceq snex
    simpr pwsbas mpan2 adantr eqtr4id f1oeq3d mpbird ) DGNZFHNZOZBCEPBBFQZR
    UAZEPZUQBSNUPUTBDTKUBUOUPUHABEFSHLUCUDUQCUSBEUQCITUEZUSMUOUSVAUFZUPUOUR
    SNVBFUGBDURGSIJKUIUJUKULUMUN $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Definition of the structure quotient
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend class notation with the order topology. $)
    cordt $a class ordTop $.
  $}

  ${
    $( Extend class notation with the extended real number structure. $)
    cxrs $a class RR*s $.
  $}

  ${
    $d r x $.  $d r y $.  $d x y $.
    $( Define the order topology, given an order ` <_ ` , written as ` r `
       below.  A closed subbasis for the order topology is given by the
       closed rays ` [ y , +oo ) = { z e. X | y <_ z } ` and
       ` ( -oo , y ] = { z e. X | z <_ y } ` , along with
       ` ( -oo , +oo ) = X ` itself.  (Contributed by Mario Carneiro,
       3-Sep-2015.) $)
    df-ordt $a |- ordTop = ( r e. _V |-> ( topGen ` ( fi ` ( { dom r } u. ran (
      (
  x e. dom r |-> { y e. dom r | -. y r x } ) u. ( x e. dom r |-> { y e. dom r |
  -. x r y } ) ) ) ) ) ) $.
  $}

  ${
    $d x y $.
    $( The extended real number structure.  Unlike ~ df-cnfld , the
       extended real numbers do not have good algebraic properties, so this
       is not actually a group or anything higher, even though it has just
       as many operations as ~ df-cnfld .  The main interest in this
       structure is in its ordering, which is complete and compact.  The
       metric described here is an extension of the absolute value metric,
       but it is not itself a metric because ` +oo ` is infinitely far from
       all other points.  The topology is based on the order and not the
       extended metric (which would make ` +oo ` an isolated point since
       there is nothing else in the ` 1 ` -ball around it).  All components
       of this structure agree with ` CCfld ` when restricted to ` RR ` .
       (Contributed by Mario Carneiro, 20-Aug-2015.) $)
    df-xrs $a |- RR*s = ( { <. ( Base ` ndx ) , RR* >. , <. ( +g ` ndx ) , +e
      >.
  , <. ( .r ` ndx ) , *e >. } u. { <. ( TopSet ` ndx ) , ( ordTop ` <_ ) >. ,
  <. ( le ` ndx ) , <_ >. , <. ( dist ` ndx ) , ( x e. RR* , y e. RR* |-> if (
  x <_ y , ( y +e -e x ) , ( x +e -e y ) ) ) >. } ) $.
  $}

  ${
$( Image structure $)
$( Quotient structure $)
$( Quotient topology $)
$( Binary structure $)
    $( Extend class notation with the quotient topology function. $)
    cqtop $a class qTop $.
  $}

  ${
    $( Image structure function. $)
    cimas $a class "s $.
  $}

  ${
    $( Quotient structure function. $)
    cqus $a class /s $.
  $}

  ${
    $( Binary product structure function. $)
    cxps $a class Xs. $.
  $}

  ${
    $d f j $.  $d f s $.  $d j s $.
    $( Define the quotient topology given a function ` f ` and topology
       ` j ` on the domain of ` f ` .  (Contributed by Mario Carneiro,
       23-Mar-2015.) $)
    df-qtop $a |- qTop = ( j e. _V , f e. _V |-> { s e. ~P ( f " U. j ) | ( (
      `'
  f " s ) i^i U. j ) e. j } ) $.
  $}

  ${
    $d f g $.  $d f h $.  $d f i $.  $d f n $.  $d f p $.  $d f q $.
    $d f r $.  $d f v $.  $d f x $.  $d f y $.  $d g h $.  $d g i $.
    $d g n $.  $d g p $.  $d g q $.  $d g r $.  $d g v $.  $d g x $.
    $d g y $.  $d h i $.  $d h n $.  $d h p $.  $d h q $.  $d h r $.
    $d h v $.  $d h x $.  $d h y $.  $d i n $.  $d i p $.  $d i q $.
    $d i r $.  $d i v $.  $d i x $.  $d i y $.  $d n p $.  $d n q $.
    $d n r $.  $d n v $.  $d n x $.  $d n y $.  $d p q $.  $d p r $.
    $d p v $.  $d p x $.  $d p y $.  $d q r $.  $d q v $.  $d q x $.
    $d q y $.  $d r v $.  $d r x $.  $d r y $.  $d v x $.  $d v y $.
    $d x y $.
    $( Define an image structure, which takes a structure and a function on
       the base set, and maps all the operations via the function.  For
       this to work properly ` f ` must either be injective or satisfy the
       well-definedness condition
       ` f ( a ) = f ( c ) /\ f ( b ) = f ( d ) -> `
       ` f ( a + b ) = f ( c + d ) ` for each relevant operation.

       Note that although we call this an "image" by association to
       ~ df-ima , in order to keep the definition simple we consider only
       the case when the domain of ` F ` is equal to the base set of
       ` R ` .  Other cases can be achieved by restricting ` F ` (with
       ~ df-res ) and/or ` R ` ( with ~ df-ress ) to their common domain.
       (Contributed by Mario Carneiro, 23-Feb-2015.)  (Revised by AV,
       6-Oct-2020.) $)
    df-imas $a |- "s = ( f e. _V , r e. _V |-> [_ ( Base ` r ) / v ]_ ( ( { <.
      (
  Base ` ndx ) , ran f >. , <. ( +g ` ndx ) , U_ p e. v U_ q e. v { <. <. ( f `
  p ) , ( f ` q ) >. , ( f ` ( p ( +g ` r ) q ) ) >. } >. , <. ( .r ` ndx ) ,
  U_ p e. v U_ q e. v { <. <. ( f ` p ) , ( f ` q ) >. , ( f ` ( p ( .r ` r ) q
  ) ) >. } >. } u. { <. ( Scalar ` ndx ) , ( Scalar ` r ) >. , <. ( .s ` ndx )
  , U_ q e. v ( p e. ( Base ` ( Scalar ` r ) ) , x e. { ( f ` q ) } |-> ( f ` (
  p ( .s ` r ) q ) ) ) >. , <. ( .i ` ndx ) , U_ p e. v U_ q e. v { <. <. ( f `
  p ) , ( f ` q ) >. , ( p ( .i ` r ) q ) >. } >. } ) u. { <. ( TopSet ` ndx )
  , ( ( TopOpen ` r ) qTop f ) >. , <. ( le ` ndx ) , ( ( f o. ( le ` r ) ) o.
  `' f ) >. , <. ( dist ` ndx ) , ( x e. ran f , y e. ran f |-> inf ( U_ n e.
  NN ran ( g e. { h e. ( ( v X. v ) ^m ( 1 ... n ) ) | ( ( f ` ( 1st ` ( h ` 1
  ) ) ) = x /\ ( f ` ( 2nd ` ( h ` n ) ) ) = y /\ A. i e. ( 1 ... ( n - 1 ) ) (
  f ` ( 2nd ` ( h ` i ) ) ) = ( f ` ( 1st ` ( h ` ( i + 1 ) ) ) ) ) } |-> (
  RR*s gsum ( ( dist ` r ) o. g ) ) ) , RR* , < ) ) >. } ) ) $.
  $}

  ${
    $d e r $.  $d e x $.  $d r x $.
    $( Define a quotient ring (or quotient group), which is a special case
       of an image structure ~ df-imas where the image function is
       ` x |-> [ x ] e ` .  (Contributed by Mario Carneiro,
       23-Feb-2015.) $)
    df-qus $a |- /s = ( r e. _V , e e. _V |-> ( ( x e. ( Base ` r ) |-> [ x ] e
      )
  "s r ) ) $.
  $}

  ${
    $d r s $.  $d r x $.  $d r y $.  $d s x $.  $d s y $.  $d x y $.
    $( Define a binary product on structures.  (Contributed by Mario
       Carneiro, 14-Aug-2015.)  (Revised by Jim Kingdon, 25-Sep-2023.) $)
    df-xps $a |- Xs. = ( r e. _V , s e. _V |-> ( `' ( x e. ( Base ` r ) , y e.
      (
  Base ` s ) |-> { <. (/) , x >. , <. 1o , y >. } ) "s ( ( Scalar ` r ) Xs_ {
  <. (/) , r >. , <. 1o , s >. } ) ) ) $.
  $}

  ${
    $d .(x) f $.  $d .(x) r $.  $d .(x) v $.  $d .+b f $.  $d .+b r $.
    $d .+b v $.  $d .<_ f $.  $d .<_ r $.  $d .<_ v $.  $d .xb f $.
    $d .xb r $.  $d .xb v $.  $d B f $.  $d B r $.  $d B v $.  $d D f $.
    $d D r $.  $d D v $.  $d F f $.  $d F g $.  $d F h $.  $d F i $.
    $d F n $.  $d F p $.  $d F q $.  $d F r $.  $d F v $.  $d F x $.
    $d F y $.  $d G f $.  $d G r $.  $d G v $.  $d I f $.  $d I r $.
    $d I v $.  $d O f $.  $d O r $.  $d O v $.  $d R f $.  $d R g $.
    $d R h $.  $d R i $.  $d R n $.  $d R p $.  $d R q $.  $d R r $.
    $d R v $.  $d R x $.  $d R y $.  $d V h $.  $d V p $.  $d V q $.
    $d f g $.  $d f h $.  $d f i $.  $d f n $.  $d f p $.  $d f ph $.
    $d f q $.  $d f r $.  $d f v $.  $d f x $.  $d f y $.  $d g h $.
    $d g i $.  $d g n $.  $d g p $.  $d g ph $.  $d g q $.  $d g r $.
    $d g v $.  $d g x $.  $d g y $.  $d h i $.  $d h n $.  $d h p $.
    $d h ph $.  $d h q $.  $d h r $.  $d h v $.  $d h x $.  $d h y $.
    $d i n $.  $d i p $.  $d i ph $.  $d i q $.  $d i r $.  $d i v $.
    $d i x $.  $d i y $.  $d n p $.  $d n ph $.  $d n q $.  $d n r $.
    $d n v $.  $d n x $.  $d n y $.  $d p ph $.  $d p q $.  $d p r $.
    $d p v $.  $d p x $.  $d p y $.  $d ph q $.  $d ph r $.  $d ph v $.
    $d ph x $.  $d ph y $.  $d q r $.  $d q v $.  $d q x $.  $d q y $.
    $d r v $.  $d r x $.  $d r y $.  $d v x $.  $d v y $.  $d x y $.
    imasval.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasval.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasval.h3 $e |- .+ = ( +g ` R ) $.
    imasval.h4 $e |- .X. = ( .r ` R ) $.
    imasval.h5 $e |- G = ( Scalar ` R ) $.
    imasval.h6 $e |- K = ( Base ` G ) $.
    imasval.h7 $e |- .x. = ( .s ` R ) $.
    imasval.h8 $e |- ., = ( .i ` R ) $.
    imasval.h9 $e |- J = ( TopOpen ` R ) $.
    imasval.h10 $e |- E = ( dist ` R ) $.
    imasval.h11 $e |- N = ( le ` R ) $.
    imasval.h12 $e |- ( ph -> .+b = U_ p e. V U_ q e. V { <. <. ( F ` p ) , ( F
      `
  q ) >. , ( F ` ( p .+ q ) ) >. } ) $.
    imasval.h13 $e |- ( ph -> .xb = U_ p e. V U_ q e. V { <. <. ( F ` p ) , ( F
      `
  q ) >. , ( F ` ( p .X. q ) ) >. } ) $.
    imasval.h14 $e |- ( ph -> .(x) = U_ q e. V ( p e. K , x e. { ( F ` q ) }
      |->
  ( F ` ( p .x. q ) ) ) ) $.
    imasval.h15 $e |- ( ph -> I = U_ p e. V U_ q e. V { <. <. ( F ` p ) , ( F `
      q
  ) >. , ( p ., q ) >. } ) $.
    imasval.h16 $e |- ( ph -> O = ( J qTop F ) ) $.
    imasval.h17 $e |- ( ph -> D = ( x e. B , y e. B |-> inf ( U_ n e. NN ran (
      g
  e. { h e. ( ( V X. V ) ^m ( 1 ... n ) ) | ( ( F ` ( 1st ` ( h ` 1 ) ) ) = x
  /\ ( F ` ( 2nd ` ( h ` n ) ) ) = y /\ A. i e. ( 1 ... ( n - 1 ) ) ( F ` ( 2nd
  ` ( h ` i ) ) ) = ( F ` ( 1st ` ( h ` ( i + 1 ) ) ) ) ) } |-> ( RR*s gsum ( E
  o. g ) ) ) , RR* , < ) ) ) $.
    imasval.h18 $e |- ( ph -> .<_ = ( ( F o. N ) o. `' F ) ) $.
    imasval.h19 $e |- ( ph -> F : V -onto-> B ) $.
    imasval.h20 $e |- ( ph -> R e. Z ) $.
    $( Value of an image structure.  (Contributed by Mario Carneiro,
       23-Feb-2015.)  (Revised by Mario Carneiro, 11-Jul-2015.)  (Revised
       by Thierry Arnoux, 16-Jun-2019.)  (Revised by AV, 6-Oct-2020.) $)
    imasval $p |- ( ph -> U = ( ( { <. ( Base ` ndx ) , B >. , <. ( +g ` ndx )
      ,
  .+b >. , <. ( .r ` ndx ) , .xb >. } u. { <. ( Scalar ` ndx ) , G >. , <. ( .s
  ` ndx ) , .(x) >. , <. ( .i ` ndx ) , I >. } ) u. { <. ( TopSet ` ndx ) , O
  >. , <. ( le ` ndx ) , .<_ >. , <. ( dist ` ndx ) , D >. } ) ) $=
    ( cbvex4vw.vf vr vv cimas co cnx cbs cfv cop cplusg cmulr ctp cvsca cip
    csca cun cple cds cvv cv crn ciun cmpo ctopn cqtop ccom ccnv cn c1 c1st
    csn wceq c2nd cfz wral w3a cxp cmap crab cxrs cgsu cmpt cxr clt cinf wa
    a1i rneqd syl ad2antrr eqtrd opeq2d fveq2d 3eqtr4d fveq1d opeq12d oveqd
    eqtr4di fveq12d sneqd iuneq12d eqtr4d mpoeq123dv iuneq2d uneq12d eqeq1d
    tpeq123d coeq12d tpex cts caddc cmin csb df-imas fvexd simplrl wfo forn
    simplrr iuneq1d oveq12d cnveqd sqxpeqd oveq1d eqeq12d ralbidv 3anbi123d
    simpr rabeqbidv coeq1d oveq2d mpteq12dv infeq1d csbied wf fvex eqeltrdi
    fof fexd elexd wcel unex ovmpod ) ANSIVOVPVQVRVSZCVTZVQWAVSZHVTZVQWBVSZ
    JVTZWCZVQWFVSZTVTZVQWDVSZMVTZVQWEVSZUBVTZWCZWGZVQUUAVSZUGVTZVQWHVSZUEVT
    ZVQWIVSZFVTZWCZWGZULAVLSIVMWJWJVNVMWKZVRVSZUVOVLWKZWLZVTZUVQUKVNWKZUJUX
    CUKWKZUWTVSZUJWKZUWTVSZVTZUXDUXFUWRWAVSZVPZUWTVSZVTZXBZWMZWMZVTZUVSUKUX
    CUJUXCUXHUXDUXFUWRWBVSZVPZUWTVSZVTZXBZWMZWMZVTZWCZUWBUWRWFVSZVTZUWDUJUX
    CUKUYFVRVSZUXGXBZBUXDUXFUWRWDVSZVPZUWTVSZWNZWMZVTZUWFUKUXCUJUXCUXHUXDUX
    FUWRWEVSZVPZVTZXBZWMZWMZVTZWCZWGZUWJUWRWOVSZUWTWPVPZVTZUWLUWTUWRWHVSZWQ
    ZUWTWRZWQZVTZUWNBUXAUXADQWSEWTOWKZVSXAVSZUWTVSZBWKZXCZQWKZVUMVSXDVSZUWT
    VSZDWKZXCZPWKZVUMVSXDVSZUWTVSZVVCWTUUBVPVUMVSXAVSZUWTVSZXCZPWTVURWTUUCV
    PXEVPZXFZXGZOUXCUXCXHZWTVURXEVPZXIVPZXJZXKUWRWIVSZEWKZWQZXLVPZXMZWLZWMZ
    XNXOXPZWNZVTZWCZWGZUUDZUWQVOWJVOVLWJWJVMVWHWNXCABDVNVLEOPQVMUJUKUUEXRAU
    WTSXCZUWRIXCZXQZXQZVNUWSVWGUWQWJVWLUWRVRUUFVWLUXCUWSXCZXQZVUDUWIVWFUWPV
    WNUYEUWAVUCUWHVWNUXBUVPUXPUVRUYDUVTVWNUXACUVOVWNUXASWLZCVWNUWTSAVWIVWJV
    WMUUGZXSAVWOCXCZVWKVWMAUHCSUUHZVWQVJUHCSUUIXTYAYBZYCVWNUXOHUVQVWNUXOUKU
    HUJUHUXDSVSZUXFSVSZVTZUXDUXFGVPZSVSZVTZXBZWMZWMZHVWNUKUXCUHUXNVXGVWNUWS
    IVRVSZUXCUHVWNUWRIVRAVWIVWJVWMUUJZYDVWLVWMUUSAUHVXIXCVWKVWMUMYAYEZVWNUJ
    UXCUHUXMVXFVXKVWNUXLVXEVWNUXHVXBUXKVXDVWNUXEVWTUXGVXAVWNUXDUWTSVWPYFVWN
    UXFUWTSVWPYFZYGZVWNUXJVXCUWTSVWPVWNUXIGUXDUXFVWNUXIIWAVSGVWNUWRIWAVXJYD
    UNYIYHYJYGYKYLYLAHVXHXCVWKVWMVCYAYMYCVWNUYCJUVSVWNUYCUKUHUJUHVXBUXDUXFL
    VPZSVSZVTZXBZWMZWMZJVWNUKUXCUHUYBVXRVXKVWNUJUXCUHUYAVXQVXKVWNUXTVXPVWNU
    XHVXBUXSVXOVXMVWNUXRVXNUWTSVWPVWNUXQLUXDUXFVWNUXQIWBVSLVWNUWRIWBVXJYDUO
    YIYHYJYGYKYLYLAJVXSXCVWKVWMVDYAYMYCYRVWNUYGUWCUYOUWEVUBUWGVWNUYFTUWBVWN
    UYFIWFVSTVWNUWRIWFVXJYDUPYIZYCVWNUYNMUWDVWNUJUHUYMWMUJUHUKUDVXAXBZBUXDU
    XFKVPZSVSZWNZWMZUYNMVWNUJUHUYMVYDVWNUKUYHUYIBUYLUDVYAVYCVWNUYHTVRVSUDVW
    NUYFTVRVXTYDUQYIVWNUXGVXAVXLYKVWNUYKVYBUWTSVWPVWNUYJKUXDUXFVWNUYJIWDVSK
    VWNUWRIWDVXJYDURYIYHYJYNYOVWNUJUXCUHUYMVXKUUKAMVYEXCVWKVWMVEYAYEYCVWNVU
    AUBUWFVWNVUAUKUHUJUHVXBUXDUXFUAVPZVTZXBZWMZWMZUBVWNUKUXCUHUYTVYIVXKVWNU
    JUXCUHUYSVYHVXKVWNUYRVYGVWNUXHVXBUYQVYFVXMVWNUYPUAUXDUXFVWNUYPIWEVSUAVW
    NUWRIWEVXJYDUSYIYHYGYKYLYLAUBVYJXCVWKVWMVFYAYMYCYRYPVWNVUGUWKVULUWMVWEU
    WOVWNVUFUGUWJVWNVUFUCSWPVPZUGVWNVUEUCUWTSWPVWNVUEIWOVSUCVWNUWRIWOVXJYDU
    TYIVWPUULAUGVYKXCVWKVWMVGYAYMYCVWNVUKUEUWLVWNVUKSUFWQZSWRZWQZUEVWNVUIVY
    LVUJVYMVWNUWTSVUHUFVWPVWNVUHIWHVSUFVWNUWRIWHVXJYDVBYIYSVWNUWTSVWPUUMYSA
    UEVYNXCVWKVWMVIYAYMYCVWNVWDFUWNVWNVWDBCCDQWSEVUNSVSZVUPXCZVUSSVSZVVAXCZ
    VVDSVSZVVFSVSZXCZPVVIXFZXGZOUHUHXHZVVMXIVPZXJZXKRVVQWQZXLVPZXMZWLZWMZXN
    XOXPZWNZFVWNBUXAUXADVWCCCWULVWSVWSVWNXNVWBWUKXOVWNQWSVWAWUJVWNVVTWUIVWN
    EVVOVVSWUFWUHVWNVVKWUCOVVNWUEVWNVVLWUDVVMXIVWNUXCUHVXKUUNUUOVWNVUQVYPVV
    BVYRVVJWUBVWNVUOVYOVUPVWNVUNUWTSVWPYFYQVWNVUTVYQVVAVWNVUSUWTSVWPYFYQVWN
    VVHWUAPVVIVWNVVEVYSVVGVYTVWNVVDUWTSVWPYFVWNVVFUWTSVWPYFUUPUUQUURUUTVWNV
    VRWUGXKXLVWNVVPRVVQVWNVVPIWIVSRVWNUWRIWIVXJYDVAYIUVAUVBUVCXSYOUVDYNAFWU
    MXCVWKVWMVHYAYMYCYRYPUVEAUHCWJSAVWRUHCSUVFVJUHCSUVIXTAUHVXIWJUMIVRUVGUV
    HUVJAIUIVKUVKUWQWJUVLAUWIUWPUWAUWHUVPUVRUVTYTUWCUWEUWGYTUVMUWKUWMUWOYTU
    VMXRUVNYB $.
  $}

  ${
    $d B x $.  $d B y $.  $d F g $.  $d F h $.  $d F i $.  $d F n $.
    $d F p $.  $d F q $.  $d F x $.  $d F y $.  $d R g $.  $d R h $.
    $d R i $.  $d R n $.  $d R p $.  $d R q $.  $d R x $.  $d R y $.
    $d U x $.  $d V g $.  $d V h $.  $d V p $.  $d V q $.  $d g h $.
    $d g i $.  $d g n $.  $d g p $.  $d g ph $.  $d g q $.  $d g x $.
    $d g y $.  $d h i $.  $d h n $.  $d h p $.  $d h ph $.  $d h q $.
    $d h x $.  $d h y $.  $d i n $.  $d i p $.  $d i ph $.  $d i q $.
    $d i x $.  $d i y $.  $d n p $.  $d n ph $.  $d n q $.  $d n x $.
    $d n y $.  $d p ph $.  $d p q $.  $d p x $.  $d p y $.  $d ph q $.
    $d ph x $.  $d ph y $.  $d q x $.  $d q y $.  $d x y $.
    imasbas.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasbas.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasbas.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasbas.h4 $e |- ( ph -> R e. Z ) $.
    $( The base set of an image structure.  (Contributed by Mario Carneiro,
       23-Feb-2015.)  (Revised by Mario Carneiro, 11-Jul-2015.)  (Revised
       by Thierry Arnoux, 16-Jun-2019.)  (Revised by AV, 6-Oct-2020.) $)
    imasbas $p |- ( ph -> B = ( Base ` U ) ) $=
    ( cfv cnx cop cv co ciun c1 eqid eqidd vp vx.wal vy.tru cbvex4vw.vg cbs
    vq vn vh vi cplusg csn cmulr ctp csca cvsca cmpo cip cun cts ctopn cple
    cqtop ccom ccnv cds cn c1st wceq c2nd caddc cmin cfz wral w3a cmap crab
    cxp cxrs cgsu cmpt crn cxr clt cvv c2 imasval imasvalstr baseid snsstp1
    cinf cdc ssun1 sstri wcel wfo fvex eqeltrdi focdmex sylc strfv3 eqcomd
    ) ADUELZBAXBBMUELBNZMUJLUAFUFFUAOZELUFOZELZNZXDXECUJLZPELNUKQQZNZMULLUA
    FUFFXGXDXECULLZPELNUKQQZNZUMZMUNLCUNLZNMUOLUFFUAXOUELZXFUKUBXDXECUOLZPE
    LUPQZNMUQLUAFUFFXGXDXECUQLZPNUKQQZNUMZURZMUSLCUTLZEVBPZNMVALECVALZVCEVD
    VCZNMVELUBBBUCUGVFUDRUHOZLVGLELUBOVHUGOZYGLVILELUCOVHUIOZYGLVILELYIRVJP
    YGLVGLELVHUIRYHRVKPVLPVMVNUHFFVQRYHVLPVOPVPVRCVELZUDOVCVSPVTWAQWBWCWJUP
    ZNUMZURZDUEWDRRWEWKNAUBBUCUDYKXHXICXLXQXKXRDUHUIUGYJEXOXSXTYCXPYFYEYDFG
    UFUAHIXHSXKSXOSXPSXQSXSSYCSYJSYESAXITAXLTAXRTAXTTAYDTAYKTAYFTJKWFBYKXIX
    OXRXLYMXTYFYDYMSWGWHXCUKZYBYMYNXNYBXCXJXMWIXNYAWLWMYBYLWLWMAFWDWNFBEWOB
    WDWNAFCUELWDICUEWPWQJFBWDEWRWSXBSWTXA $.
  $}

  ${
    $d B x $.  $d B y $.  $d E x $.  $d E y $.  $d F g $.  $d F h $.
    $d F i $.  $d F n $.  $d F p $.  $d F q $.  $d F x $.  $d F y $.
    $d R g $.  $d R h $.  $d R i $.  $d R n $.  $d R p $.  $d R q $.
    $d R x $.  $d R y $.  $d U x $.  $d V g $.  $d V h $.  $d V p $.
    $d V q $.  $d g h $.  $d g i $.  $d g n $.  $d g p $.  $d g ph $.
    $d g q $.  $d g x $.  $d g y $.  $d h i $.  $d h n $.  $d h p $.
    $d h ph $.  $d h q $.  $d h x $.  $d h y $.  $d i n $.  $d i p $.
    $d i ph $.  $d i q $.  $d i x $.  $d i y $.  $d n p $.  $d n ph $.
    $d n q $.  $d n x $.  $d n y $.  $d p ph $.  $d p q $.  $d p x $.
    $d p y $.  $d ph q $.  $d ph x $.  $d ph y $.  $d q x $.  $d q y $.
    $d x y $.
    imasds.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasds.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasds.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasds.h4 $e |- ( ph -> R e. Z ) $.
    imasds.h5 $e |- E = ( dist ` R ) $.
    imasds.h6 $e |- D = ( dist ` U ) $.
    $( The distance function of an image structure.  (Contributed by Mario
       Carneiro, 23-Feb-2015.)  (Revised by Mario Carneiro, 11-Jul-2015.)
       (Revised by Thierry Arnoux, 16-Jun-2019.)  (Revised by AV,
       6-Oct-2020.) $)
    imasds $p |- ( ph -> D = ( x e. B , y e. B |-> inf ( U_ n e. NN ran ( g e.
      {
  h e. ( ( V X. V ) ^m ( 1 ... n ) ) | ( ( F ` ( 1st ` ( h ` 1 ) ) ) = x /\ ( F
  ` ( 2nd ` ( h ` n ) ) ) = y /\ A. i e. ( 1 ... ( n - 1 ) ) ( F ` ( 2nd ` ( h
  ` i ) ) ) = ( F ` ( 1st ` ( h ` ( i + 1 ) ) ) ) ) } |-> ( RR*s gsum ( E o. g
  ) ) ) , RR* , < ) ) ) $=
    ( vp vq cn c1 cv cfv c1st wceq c2nd caddc co cmin cfz wral w3a cxp cmap
    crab cxrs ccom cgsu cmpt crn ciun cxr clt cinf cnx cbs cop cplusg cmulr
    cmpo csn ctp csca cvsca cip cun cts ctopn cple ccnv cds cvv c2 cdc eqid
    cqtop eqidd imasval imasvalstr dsid snsstp3 ssun2 wcel wfo fvex focdmex
    sstri eqeltrdi sylc mpoexga syl2anc strfv3 ) AFBCCDKUDEUEIUFZUGUHUGMUGB
    UFUIKUFZXGUGUJUGMUGDUFUIJUFZXGUGUJUGMUGXIUEUKULXGUGUHUGMUGUIJUEXHUEUMUL
    UNULUOUPINNUQUEXHUNULURULUSUTLEUFVAVBULVCVDVEVFVGVHZVNZVIVJUGCVKVIVLUGU
    BNUCNUBUFZMUGUCUFZMUGZVKZXLXMGVLUGZULMUGVKVOVEVEZVKVIVMUGUBNUCNXOXLXMGV
    MUGZULMUGVKVOVEVEZVKVPVIVQUGGVQUGZVKVIVRUGUCNUBXTVJUGZXNVOBXLXMGVRUGZUL
    MUGVNVEZVKVIVSUGUBNUCNXOXLXMGVSUGZULVKVOVEVEZVKVPVTZVIWAUGGWBUGZMWJULZV
    KZVIWCUGMGWCUGZVAMWDVAZVKZVIWEUGXKVKZVPZVTZHWEWFUEUEWGWHVKABCDEXKXPXQGX
    SYBXRYCHIJKLMXTYDYEYGYAYKYJYHNOUCUBPQXPWIXRWIXTWIYAWIYBWIYDWIYGWITYJWIA
    XQWKAXSWKAYCWKAYEWKAYHWKAXKWKAYKWKRSWLCXKXQXTYCXSYOYEYKYHYOWIWMWNYMVOYN
    YOYIYLYMWOYNYFWPXAACWFWQZYPXKWFWQANWFWQNCMWRYPANGVJUGWFQGVJWSXBRNCWFMWT
    XCZYQBCCDXJWFWFXDXEUAXF $.
  $}

  ${
    $d B x $.  $d B y $.  $d E x $.  $d E y $.  $d F g $.  $d F h $.
    $d F i $.  $d F n $.  $d F x $.  $d F y $.  $d R g $.  $d R h $.
    $d R i $.  $d R n $.  $d R x $.  $d R y $.  $d U x $.  $d V g $.
    $d V h $.  $d g h $.  $d g i $.  $d g n $.  $d g ph $.  $d g x $.
    $d g y $.  $d h i $.  $d h n $.  $d h ph $.  $d h x $.  $d h y $.
    $d i n $.  $d i ph $.  $d i x $.  $d i y $.  $d n ph $.  $d n x $.
    $d n y $.  $d ph x $.  $d ph y $.  $d x y $.
    imasdsfn.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasdsfn.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasdsfn.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasdsfn.h4 $e |- ( ph -> R e. Z ) $.
    imasdsfn.h5 $e |- E = ( dist ` R ) $.
    imasdsfn.h6 $e |- D = ( dist ` U ) $.
    $( The distance function is a function on the base set.  (Contributed
       by Mario Carneiro, 20-Aug-2015.)  (Proof shortened by AV,
       6-Oct-2020.) $)
    imasdsfn $p |- ( ph -> D Fn ( B X. B ) ) $=
    ( vx.wal c1 cv cfv co vy.tru vn cbvex4vw.vg vh vi cxp cn c1st wceq c2nd
    wfn caddc cmin cfz wral w3a cmap crab cxrs ccom cgsu cmpt crn ciun cinf
    cxr clt cmpo eqid xrltso infex fnmpoi imasds fneq1d mpbiri ) ACBBUFZUKP
    BBUAUBUGUCQUDRZSUHSGSPRUIUBRZVQSUJSGSUARUIUERZVQSUJSGSVSQULTVQSUHSGSUIU
    EQVRQUMTUNTUOUPUDHHUFQVRUNTUQTURUSFUCRUTVATVBVCVDZVFVGVEZVHZVPUKPBBUAWA
    WBWBVIVFVTVGVJVKVLAVPCWBAPBUAUCCDEUDUEUBFGHIJKLMNOVMVNVO $.
  $}

  ${
    $d B x $.  $d B y $.  $d E x $.  $d E y $.  $d F g $.  $d F h $.
    $d F i $.  $d F n $.  $d F x $.  $d F y $.  $d R g $.  $d R h $.
    $d R i $.  $d R n $.  $d R x $.  $d R y $.  $d S g $.  $d S x $.
    $d S y $.  $d U x $.  $d V g $.  $d V h $.  $d X h $.  $d X n $.
    $d X x $.  $d X y $.  $d Y h $.  $d Y n $.  $d Y x $.  $d Y y $.
    $d g h $.  $d g i $.  $d g n $.  $d g ph $.  $d g x $.  $d g y $.
    $d h i $.  $d h n $.  $d h ph $.  $d h x $.  $d h y $.  $d i n $.
    $d i ph $.  $d i x $.  $d i y $.  $d n ph $.  $d n x $.  $d n y $.
    $d ph x $.  $d ph y $.  $d x y $.
    imasdsval.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasdsval.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasdsval.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasdsval.h4 $e |- ( ph -> R e. Z ) $.
    imasdsval.h5 $e |- E = ( dist ` R ) $.
    imasdsval.h6 $e |- D = ( dist ` U ) $.
    imasdsval.h7 $e |- ( ph -> X e. B ) $.
    imasdsval.h8 $e |- ( ph -> Y e. B ) $.
    imasdsval.h9 $e |- S = { h e. ( ( V X. V ) ^m ( 1 ... n ) ) | ( ( F ` ( 1st
      `
  ( h ` 1 ) ) ) = X /\ ( F ` ( 2nd ` ( h ` n ) ) ) = Y /\ A. i e. ( 1 ... ( n -
  1 ) ) ( F ` ( 2nd ` ( h ` i ) ) ) = ( F ` ( 1st ` ( h ` ( i + 1 ) ) ) ) ) }
  $.
    $( The distance function of an image structure.  (Contributed by Mario
       Carneiro, 20-Aug-2015.)  (Revised by AV, 6-Oct-2020.) $)
    imasdsval $p |- ( ph -> ( X D Y ) = inf ( U_ n e. NN ran ( g e. S |-> (
      RR*s
  gsum ( E o. g ) ) ) , RR* , < ) ) $=
    ( vx.wal vy.tru cn c1 cv cfv c1st wceq c2nd caddc cmin cfz wral w3a cxp
    co cmap crab cxrs ccom cgsu cmpt crn ciun cxr clt cvv imasds wa simplrl
    cinf wcel eqeq2d simplrr 3anbi12d rabbidv eqtr4di mpteq1d rneqd infeq1d
    iuneq2dv xrltso infex a1i ovmpod ) AUFNOUGBBJUHCUIHUJZUKULUKLUKZUFUJZUM
    ZJUJZWKUKUNUKLUKZUGUJZUMZIUJZWKUKUNUKLUKWSUIUOVAWKUKULUKLUKUMIUIWOUIUPV
    AUQVAURZUSZHMMUTUIWOUQVAVBVAZVCZVDKCUJVEVFVAZVGZVHZVIZVJVKVPJUHCFXDVGZV
    HZVIZVJVKVPZDVLAUFBUGCDEGHIJKLMPQRSTUAUBVMAWMNUMZWQOUMZVNVNZVJXGXJVKXNJ
    UHXFXIXNWOUHVQZVNZXEXHXPCXCFXDXPXCWLNUMZWPOUMZWTUSZHXBVCFXPXAXSHXBXPWNX
    QWRXRWTXPWMNWLAXLXMXOVOVRXPWQOWPAXLXMXOVSVRVTWAUEWBWCWDWFWEUCUDXKVLVQAV
    JXJVKWGWHWIWJ $.
  $}

  ${
    $d F g $.  $d F h $.  $d F i $.  $d F n $.  $d R g $.  $d R h $.
    $d R i $.  $d R n $.  $d S g $.  $d V g $.  $d V h $.  $d X h $.
    $d X n $.  $d Y h $.  $d Y n $.  $d g h $.  $d g i $.  $d g n $.
    $d g ph $.  $d h i $.  $d h n $.  $d h ph $.  $d i n $.  $d i ph $.
    $d n ph $.
    imasdsval2.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasdsval2.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasdsval2.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasdsval2.h4 $e |- ( ph -> R e. Z ) $.
    imasdsval2.h5 $e |- E = ( dist ` R ) $.
    imasdsval2.h6 $e |- D = ( dist ` U ) $.
    imasdsval2.h7 $e |- ( ph -> X e. B ) $.
    imasdsval2.h8 $e |- ( ph -> Y e. B ) $.
    imasdsval2.h9 $e |- S = { h e. ( ( V X. V ) ^m ( 1 ... n ) ) | ( ( F ` (
      1st
  ` ( h ` 1 ) ) ) = X /\ ( F ` ( 2nd ` ( h ` n ) ) ) = Y /\ A. i e. ( 1 ... ( n
  - 1 ) ) ( F ` ( 2nd ` ( h ` i ) ) ) = ( F ` ( 1st ` ( h ` ( i + 1 ) ) ) ) ) }
  $.
    imasdsval2.h10 $e |- T = ( E |` ( V X. V ) ) $.
    $( The distance function of an image structure.  (Contributed by Mario
       Carneiro, 20-Aug-2015.)  (Revised by AV, 6-Oct-2020.) $)
    imasdsval2 $p |- ( ph -> ( X D Y ) = inf ( U_ n e. NN ran ( g e. S |-> (
      RR*s
  gsum ( T o. g ) ) ) , RR* , < ) ) $=
    ( co cn cxrs cv ccom cgsu cmpt crn ciun cxr clt cinf imasdsval wceq cxp
    wcel cres coeq1i c1 cfz cmap wf wss cfv c1st c2nd caddc cmin w3a ssrab3
    wral sseli elmapi frn cores 4syl eqtrid oveq2d mpteq2ia iuneq2i infeq1i
    rneqi a1i eqtr4di ) AOPDUHKUICFUJLCUKZULZUMUHZUNZUOZUPZUQURUSKUICFUJGWL
    ULZUMUHZUNZUOZUPZUQURUSABCDEFHIJKLMNOPQRSTUAUBUCUDUEUFUTUQXBWQURKUIXAWP
    XAWPVAKUKZUIVCWTWOCFWSWNWLFVCZWRWMUJUMXDWRLNNVBZVDZWLULZWMGXFWLUGVEXDWL
    XEVFXCVGUHZVHUHZVCXHXEWLVIWLUOXEVJXGWMVAFXIWLVFIUKZVKVLVKMVKOVAXCXJVKVM
    VKMVKPVAJUKZXJVKVMVKMVKXKVFVNUHXJVKVLVKMVKVAJVFXCVFVOUHVGUHVRVPIXIFUFVQ
    VSWLXEXHVTXHXEWLWALWLXEWBWCWDWEWFWIWJWGWHWK $.
  $}

  ${
    $d B x $.  $d B y $.  $d F g $.  $d F h $.  $d F i $.  $d F n $.
    $d F p $.  $d F q $.  $d F x $.  $d F y $.  $d R g $.  $d R h $.
    $d R i $.  $d R n $.  $d R p $.  $d R q $.  $d R x $.  $d R y $.
    $d U x $.  $d V g $.  $d V h $.  $d V p $.  $d V q $.  $d g h $.
    $d g i $.  $d g n $.  $d g p $.  $d g ph $.  $d g q $.  $d g x $.
    $d g y $.  $d h i $.  $d h n $.  $d h p $.  $d h ph $.  $d h q $.
    $d h x $.  $d h y $.  $d i n $.  $d i p $.  $d i ph $.  $d i q $.
    $d i x $.  $d i y $.  $d n p $.  $d n ph $.  $d n q $.  $d n x $.
    $d n y $.  $d p ph $.  $d p q $.  $d p x $.  $d p y $.  $d ph q $.
    $d ph x $.  $d ph y $.  $d q x $.  $d q y $.  $d x y $.
    imasplusg.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasplusg.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasplusg.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasplusg.h4 $e |- ( ph -> R e. Z ) $.
    imasplusg.h5 $e |- .+ = ( +g ` R ) $.
    imasplusg.h6 $e |- .+b = ( +g ` U ) $.
    $( The group operation in an image structure.  (Contributed by Mario
       Carneiro, 23-Feb-2015.)  (Revised by Mario Carneiro, 11-Jul-2015.)
       (Revised by Thierry Arnoux, 16-Jun-2019.) $)
    imasplusg $p |- ( ph -> .+b = U_ p e. V U_ q e. V { <. <. ( F ` p ) , ( F `
      q
  ) >. , ( F ` ( p .+ q ) ) >. } ) $=
    ( cfv cop cvv vx.wal vy.tru cbvex4vw.vg vh vi vn cv co csn ciun cnx cbs
    cplusg cmulr ctp csca cvsca cmpo cip cun cts ctopn cqtop cple ccom ccnv
    cds c1 c2 cdc eqid eqidd imasval imasvalstr plusgid snsstp2 ssun1 sstri
    imasds wcel wral fvex eqeltrdi snex rgenw iunexg sylancl syl2anc strfv3
    ralrimivw ) ADKHJHKUGZGRJUGZGRZSZWKWLCUHGRSZUIZUJZUJZUKULRBSZUKUMRWRSZU
    KUNRKHJHWNWKWLEUNRZUHGRSUIUJUJZSZUOZUKUPREUPRZSUKUQRJHKXEULRZWMUIUAWKWL
    EUQRZUHGRURUJZSUKUSRKHJHWNWKWLEUSRZUHSUIUJUJZSUOZUTZUKVAREVBRZGVCUHZSUK
    VDRGEVDRZVEGVFVEZSUKVGRFVGRZSUOZUTZFUMTVHVHVIVJSAUABUBUCXQCWREXBXGXAXHF
    UDUEUFEVGRZGXEXIXJXMXFXPXOXNHIJKLMPXAVKXEVKXFVKXGVKXIVKXMVKXTVKZXOVKAWR
    VLAXBVLAXHVLAXJVLAXNVLAUABUBUCXQEFUDUEUFXTGHILMNOYAXQVKVSAXPVLNOVMBXQWR
    XEXHXBXSXJXPXNXSVKVNVOWTUIZXLXSYBXDXLWSWTXCVPXDXKVQVRXLXRVQVRAHTVTZWQTV
    TZKHWAWRTVTAHEULRTMEULWBWCZAYDKHAYCWPTVTZJHWAYDYEYFJHWOWDWEJHWPTTWFWGWJ
    KHWQTTWFWHQWI $.
  $}

  ${
    $d B x $.  $d B y $.  $d F g $.  $d F h $.  $d F i $.  $d F n $.
    $d F p $.  $d F q $.  $d F x $.  $d F y $.  $d R g $.  $d R h $.
    $d R i $.  $d R n $.  $d R p $.  $d R q $.  $d R x $.  $d R y $.
    $d U x $.  $d V g $.  $d V h $.  $d V p $.  $d V q $.  $d g h $.
    $d g i $.  $d g n $.  $d g p $.  $d g ph $.  $d g q $.  $d g x $.
    $d g y $.  $d h i $.  $d h n $.  $d h p $.  $d h ph $.  $d h q $.
    $d h x $.  $d h y $.  $d i n $.  $d i p $.  $d i ph $.  $d i q $.
    $d i x $.  $d i y $.  $d n p $.  $d n ph $.  $d n q $.  $d n x $.
    $d n y $.  $d p ph $.  $d p q $.  $d p x $.  $d p y $.  $d ph q $.
    $d ph x $.  $d ph y $.  $d q x $.  $d q y $.  $d x y $.
    imasmulr.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasmulr.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasmulr.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasmulr.h4 $e |- ( ph -> R e. Z ) $.
    imasmulr.h5 $e |- .x. = ( .r ` R ) $.
    imasmulr.h6 $e |- .xb = ( .r ` U ) $.
    $( The ring multiplication in an image structure.  (Contributed by
       Mario Carneiro, 23-Feb-2015.)  (Revised by Mario Carneiro,
       11-Jul-2015.)  (Revised by Thierry Arnoux, 16-Jun-2019.) $)
    imasmulr $p |- ( ph -> .xb = U_ p e. V U_ q e. V { <. <. ( F ` p ) , ( F `
      q
  ) >. , ( F ` ( p .x. q ) ) >. } ) $=
    ( cfv cop eqid vx.wal vy.tru cbvex4vw.vg vh vi vn cv co csn ciun cplusg
    cnx cbs cmulr ctp csca cvsca cmpo cip cun cts ctopn cqtop cple ccom cds
    cvv c1 c2 cdc imasplusg eqidd imasds imasval imasvalstr mulridx snsstp3
    ccnv ssun1 sstri wcel wral fvex eqeltrdi rgenw iunexg sylancl ralrimivw
    snex syl2anc strfv3 ) ADKHJHKUGZGRJUGZGRZSZWLWMEUHGRSZUIZUJZUJZULUMRBSZ
    ULUKRFUKRZSZULUNRWSSZUOZULUPRCUPRZSULUQRJHKXEUMRZWNUIUAWLWMCUQRZUHGRURU
    JZSULUSRKHJHWOWLWMCUSRZUHSUIUJUJZSUOZUTZULVARCVBRZGVCUHZSULVDRGCVDRZVEG
    VRVEZSULVFRFVFRZSUOZUTZFUNVGVHVHVIVJSAUABUBUCXQCUKRZXACWSXGEXHFUDUEUFCV
    FRZGXEXIXJXMXFXPXOXNHIJKLMXTTZPXETXFTXGTXITXMTYATZXOTABXTXACFGHIJKLMNOY
    BXATVKAWSVLAXHVLAXJVLAXNVLAUABUBUCXQCFUDUEUFYAGHILMNOYCXQTVMAXPVLNOVNBX
    QXAXEXHWSXSXJXPXNXSTVOVPXCUIZXLXSYDXDXLWTXBXCVQXDXKVSVTXLXRVSVTAHVGWAZW
    RVGWAZKHWBWSVGWAAHCUMRVGMCUMWCWDZAYFKHAYEWQVGWAZJHWBYFYGYHJHWPWIWEJHWQV
    GVGWFWGWHKHWRVGVGWFWJQWK $.
  $}

  ${
    $d B x $.  $d B y $.  $d F g $.  $d F h $.  $d F i $.  $d F n $.
    $d F p $.  $d F q $.  $d F x $.  $d F y $.  $d R g $.  $d R h $.
    $d R i $.  $d R n $.  $d R p $.  $d R q $.  $d R x $.  $d R y $.
    $d U x $.  $d V g $.  $d V h $.  $d V p $.  $d V q $.  $d g h $.
    $d g i $.  $d g n $.  $d g p $.  $d g ph $.  $d g q $.  $d g x $.
    $d g y $.  $d h i $.  $d h n $.  $d h p $.  $d h ph $.  $d h q $.
    $d h x $.  $d h y $.  $d i n $.  $d i p $.  $d i ph $.  $d i q $.
    $d i x $.  $d i y $.  $d n p $.  $d n ph $.  $d n q $.  $d n x $.
    $d n y $.  $d p ph $.  $d p q $.  $d p x $.  $d p y $.  $d ph q $.
    $d ph x $.  $d ph y $.  $d q x $.  $d q y $.  $d x y $.
    imassca.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imassca.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imassca.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imassca.h4 $e |- ( ph -> R e. Z ) $.
    imassca.h5 $e |- G = ( Scalar ` R ) $.
    $( The scalar field of an image structure.  (Contributed by Mario
       Carneiro, 23-Feb-2015.)  (Revised by Thierry Arnoux,
       16-Jun-2019.) $)
    imassca $p |- ( ph -> G = ( Scalar ` U ) ) $=
    ( vq vp cnx cfv cop csca eqid vx.wal vy.tru cbvex4vw.vg vh vi vn cplusg
    cbs cmulr ctp cvsca cv csn cmpo ciun cip cun ctopn cqtop cple ccom ccnv
    co cts cds cvv wcel wceq fvexi c1 c2 cdc imasvalstr scaid snsstp1 ssun2
    sstri ssun1 strfv ax-mp imasplusg imasmulr eqidd imasds imasval eqtr4id
    fveq2d ) AFPUHQBRPUGQDUGQZRPUIQDUIQZRUJZPSQFRZPUKQNGOFUHQZNULZEQZUMUAOU
    LZWMCUKQZVCEQUNUOZRZPUPQOGNGWOEQWNRWOWMCUPQZVCRUMUOUOZRZUJZUQZPVDQCURQZ
    EUSVCZRPUTQECUTQZVAEVBVAZRPVEQDVEQZRUJZUQZSQZDSQFVFVGFXKVHFCSMVIFXJSVFV
    JVJVKVLRBXHWHFWQWIXJWTXGXEXJTVMVNWKUMZXCXJXLXBXCWKWRXAVOXBWJVPVQXCXIVRV
    QVSVTADXJSAUABUBUCXHCUGQZWHCWIWPCUIQZWQDUDUEUFCVEQZEFWSWTXDWLXGXFXEGHNO
    IJXMTZXNTZMWLTWPTWSTXDTXOTZXFTABXMWHCDEGHNOIJKLXPWHTWAABCWIXNDEGHNOIJKL
    XQWITWBAWQWCAWTWCAXEWCAUABUBUCXHCDUDUEUFXOEGHIJKLXRXHTWDAXGWCKLWEWGWF
    $.
  $}

  ${
    $d B x $.  $d B y $.  $d F p $.  $d F q $.  $d F u $.  $d F v $.
    $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d K p $.  $d K x $.
    $d R p $.  $d R q $.  $d R u $.  $d R v $.  $d R w $.  $d R x $.
    $d R y $.  $d R z $.  $d U x $.  $d V p $.  $d V q $.  $d V w $.
    $d V z $.  $d p ph $.  $d p q $.  $d p u $.  $d p v $.  $d p w $.
    $d p x $.  $d p y $.  $d p z $.  $d ph q $.  $d ph u $.  $d ph v $.
    $d ph w $.  $d ph x $.  $d ph y $.  $d ph z $.  $d q u $.  $d q v $.
    $d q w $.  $d q x $.  $d q y $.  $d q z $.  $d u v $.  $d u w $.
    $d u x $.  $d u y $.  $d u z $.  $d v w $.  $d v x $.  $d v y $.
    $d v z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.
    $d y z $.
    imasvsca.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasvsca.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasvsca.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasvsca.h4 $e |- ( ph -> R e. Z ) $.
    imasvsca.h5 $e |- G = ( Scalar ` R ) $.
    imasvsca.h6 $e |- K = ( Base ` G ) $.
    imasvsca.h7 $e |- .x. = ( .s ` R ) $.
    imasvsca.h8 $e |- .xb = ( .s ` U ) $.
    $( The scalar multiplication operation of an image structure.
       (Contributed by Mario Carneiro, 23-Feb-2015.)  (Revised by Thierry
       Arnoux, 16-Jun-2019.) $)
    imasvsca $p |- ( ph -> .xb = U_ q e. V ( p e. K , x e. { ( F ` q ) } |-> (
      F
  ` ( p .x. q ) ) ) ) $=
    ( vy.tru vz vw vv vu cv cfv csn cmpo ciun cnx cbs cop cplusg cmulr csca
    co ctp cvsca cip cun cts ctopn cqtop cple ccom ccnv cds cvv c1 cdc eqid
    fveq2i eqtri imasplusg imasmulr eqidd imasds imasval imasvalstr snsstp2
    vscaid ssun2 ssun1 sstri wcel wral fvex eqeltrdi fvexi snex mpoex rgenw
    c2 iunexg sylancl strfv3 ) AEMKNJMUHZHUIZUJZBNUHZWTFUSHUIZUKZULZUMUNUIC
    UOUMUPUIGUPUIZUOUMUQUIGUQUIZUOUTZUMURUIDURUIZUOZUMVAUIXFUOZUMVBUINKMKXC
    HUIXAUOXCWTDVBUIZUSUOUJULULZUOZUTZVCZUMVDUIDVEUIZHVFUSZUOUMVGUIHDVGUIZV
    HHVIVHZUOUMVJUIGVJUIZUOUTZVCZGVAVKVLVLWPVMUOABCUCUDYBDUPUIZXGDXHFDUQUIZ
    XFGUEUFUGDVJUIZHXJXMXNXRJYAXTXSKLMNOPYEVNZYFVNZXJVNJIUNUIXJUNUITIXJUNSV
    OVPUAXMVNXRVNYGVNZXTVNACYEXGDGHKLMNOPQRYHXGVNVQACDXHYFGHKLMNOPQRYIXHVNV
    RAXFVSAXNVSAXSVSABCUCUDYBDGUEUFUGYGHKLOPQRYJYBVNVTAYAVSQRWACYBXGXJXFXHY
    DXNYAXSYDVNWBWDXLUJXPYDXKXLXOWCXPXQYDXPXIWEXQYCWFWGWGAKVKWHXEVKWHZMKWIX
    FVKWHAKDUNUIVKPDUNWJWKYKMKNJXBBXDJIUNTWLXAWMWNWOMKXEVKVKWQWRUBWS $.
  $}

  ${
    $d B x $.  $d B y $.  $d F p $.  $d F q $.  $d F u $.  $d F v $.
    $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d R p $.  $d R q $.
    $d R u $.  $d R v $.  $d R w $.  $d R x $.  $d R y $.  $d R z $.
    $d U x $.  $d V p $.  $d V q $.  $d V w $.  $d V z $.  $d p ph $.
    $d p q $.  $d p u $.  $d p v $.  $d p w $.  $d p x $.  $d p y $.
    $d p z $.  $d ph q $.  $d ph u $.  $d ph v $.  $d ph w $.  $d ph x $.
    $d ph y $.  $d ph z $.  $d q u $.  $d q v $.  $d q w $.  $d q x $.
    $d q y $.  $d q z $.  $d u v $.  $d u w $.  $d u x $.  $d u y $.
    $d u z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    imasip.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasip.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasip.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasip.h4 $e |- ( ph -> R e. Z ) $.
    imasip.h5 $e |- ., = ( .i ` R ) $.
    imasip.h6 $e |- I = ( .i ` U ) $.
    $( The inner product of an image structure.  (Contributed by Thierry
       Arnoux, 16-Jun-2019.) $)
    imasip $p |- ( ph -> I = U_ p e. V U_ q e. V { <. <. ( F ` p ) , ( F ` q )
      >.
  , ( p ., q ) >. } ) $=
    ( cfv cop eqid vx.wal vy.tru vz vw vv vu cv co csn cnx cbs cplusg cmulr
    ciun ctp csca cvsca cip cun cts ctopn cqtop cple ccom cds cvv c1 c2 cdc
    ccnv imasplusg imasmulr imasvsca imasds imasval imasvalstr ipid snsstp3
    eqidd ssun2 sstri ssun1 wcel wral fvex eqeltrdi rgenw sylancl ralrimivw
    snex iunexg syl2anc strfv3 ) AGKHJHKUGZERJUGZERSWNWOFUHSZUIZUNZUNZUJUKR
    BSUJULRDULRZSUJUMRDUMRZSUOZUJUPRCUPRZSZUJUQRDUQRZSZUJURRWSSZUOZUSZUJUTR
    CVARZEVBUHZSUJVCRECVCRZVDEVJVDZSUJVERDVERZSUOZUSZDURVFVGVGVHVISAUABUBUC
    XNCULRZWTCXACUQRZCUMRZXEDUDUEUFCVERZEXCFWSXJXCUKRZXMXLXKHIJKLMXQTZXSTZX
    CTZYATZXRTZPXJTXTTZXLTABXQWTCDEHIJKLMNOYBWTTVKABCXAXSDEHIJKLMNOYCXATVLA
    UABCXEXRDEXCYAHIJKLMNOYDYEYFXETVMAWSVSAXKVSAUABUBUCXNCDUDUEUFXTEHILMNOY
    GXNTVNAXMVSNOVOBXNWTXCXEXAXPWSXMXKXPTVPVQXGUIZXIXPYHXHXIXDXFXGVRXHXBVTW
    AXIXOWBWAAHVFWCZWRVFWCZKHWDWSVFWCAHCUKRVFMCUKWEWFZAYJKHAYIWQVFWCZJHWDYJ
    YKYLJHWPWJWGJHWQVFVFWKWHWIKHWRVFVFWKWLQWM $.
  $}

  ${
    $d B x $.  $d B y $.  $d F p $.  $d F q $.  $d F u $.  $d F v $.
    $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d R p $.  $d R q $.
    $d R u $.  $d R v $.  $d R w $.  $d R x $.  $d R y $.  $d R z $.
    $d U x $.  $d V p $.  $d V q $.  $d V w $.  $d V z $.  $d p ph $.
    $d p q $.  $d p u $.  $d p v $.  $d p w $.  $d p x $.  $d p y $.
    $d p z $.  $d ph q $.  $d ph u $.  $d ph v $.  $d ph w $.  $d ph x $.
    $d ph y $.  $d ph z $.  $d q u $.  $d q v $.  $d q w $.  $d q x $.
    $d q y $.  $d q z $.  $d u v $.  $d u w $.  $d u x $.  $d u y $.
    $d u z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    imastset.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imastset.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imastset.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imastset.h4 $e |- ( ph -> R e. Z ) $.
    imastset.h5 $e |- J = ( TopOpen ` R ) $.
    imastset.h6 $e |- O = ( TopSet ` U ) $.
    $( The topology of an image structure.  (Contributed by Mario Carneiro,
       23-Feb-2015.) $)
    imastset $p |- ( ph -> O = ( J qTop F ) ) $=
    ( vp cfv cnx cop eqid vq vx.wal vy.tru vz vw vv vu cts cbs cplusg cmulr
    ctp csca cvsca cip cv co csn ciun cun cqtop cple ccom ccnv cds imasmulr
    imasplusg imasvsca eqidd imasds imasval fveq2d cvv wcel wceq ovex c1 c2
    cdc imasvalstr tsetid snsstp1 ssun2 sstri strfv ax-mp 3eqtr4g ) ADUHQRU
    IQBSRUJQDUJQZSRUKQDUKQZSULRUMQCUMQZSRUNQDUNQZSRUOQPHUAHPUPZEQUAUPZEQSWL
    WMCUOQZUQSURUSUSZSULUTZRUHQFEVAUQZSZRVBQECVBQZVCEVDVCZSZRVEQDVEQZSZULZU
    TZUHQZGWQADXEUHAUBBUCUDXBCUJQZWHCWICUNQZCUKQZWKDUEUFUGCVEQZEWJWNWOFWJUI
    QZWTWSWQHIUAPJKXGTZXITZWJTZXKTZXHTZWNTNXJTZWSTABXGWHCDEHIUAPJKLMXLWHTVG
    ABCWIXIDEHIUAPJKLMXMWITVFAUBBCWKXHDEWJXKHIUAPJKLMXNXOXPWKTVHAWOVIAWQVIA
    UBBUCUDXBCDUEUFUGXJEHIJKLMXQXBTVJAWTVILMVKVLOWQVMVNWQXFVOFEVAVPWQXEUHVM
    VQVQVRVSSBXBWHWJWKWIXEWOWTWQXETVTWAWRURXDXEWRXAXCWBXDWPWCWDWEWFWG $.
  $}

  ${
    $d B x $.  $d B y $.  $d F p $.  $d F q $.  $d F u $.  $d F v $.
    $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d R p $.  $d R q $.
    $d R u $.  $d R v $.  $d R w $.  $d R x $.  $d R y $.  $d R z $.
    $d U x $.  $d V p $.  $d V q $.  $d V w $.  $d V z $.  $d p ph $.
    $d p q $.  $d p u $.  $d p v $.  $d p w $.  $d p x $.  $d p y $.
    $d p z $.  $d ph q $.  $d ph u $.  $d ph v $.  $d ph w $.  $d ph x $.
    $d ph y $.  $d ph z $.  $d q u $.  $d q v $.  $d q w $.  $d q x $.
    $d q y $.  $d q z $.  $d u v $.  $d u w $.  $d u x $.  $d u y $.
    $d u z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    imasle.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasle.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasle.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasle.h4 $e |- ( ph -> R e. Z ) $.
    imasle.h5 $e |- N = ( le ` R ) $.
    imasle.h6 $e |- .<_ = ( le ` U ) $.
    $( The ordering of an image structure.  (Contributed by Mario Carneiro,
       23-Feb-2015.) $)
    imasle $p |- ( ph -> .<_ = ( ( F o. N ) o. `' F ) ) $=
    ( cnx cfv cop cvv eqid vp vq vx.wal vy.tru vz vw vv vu ccom ccnv cplusg
    cbs cmulr ctp csca cvsca cip cv co csn ciun cun cts cds c1 c2 cdc ctopn
    cple imasplusg imasmulr imasvsca eqidd imastset imasds imasvalstr pleid
    imasval snsstp2 ssun2 sstri wcel wfo fof fvex eqeltrdi fexd fvexi coexg
    wf syl sylancl cnvexg syl2anc strfv3 ) AFEGUIZEUJZUIZPULQBRPUKQDUKQZRPU
    MQDUMQZRUNPUOQCUOQZRPUPQDUPQZRPUQQUAHUBHUAURZEQUBURZEQRXCXDCUQQZUSRUTVA
    VAZRUNVBZPVCQDVCQZRZPVIQWRRZPVDQDVDQZRZUNZVBZDVISVEVEVFVGRAUCBUDUEXKCUK
    QZWSCWTCUPQZCUMQZXBDUFUGUHCVDQZEXAXEXFCVHQZXAULQZWRGXHHIUBUAJKXOTZXQTZX
    ATZXTTZXPTZXETXSTZXRTZNABXOWSCDEHIUBUAJKLMYAWSTVJABCWTXQDEHIUBUAJKLMYBW
    TTVKAUCBCXBXPDEXAXTHIUBUAJKLMYCYDYEXBTVLAXFVMABCDEXSXHHIJKLMYFXHTVNAUCB
    UDUEXKCDUFUGUHXREHIJKLMYGXKTVOAWRVMLMVRBXKWSXAXBWTXNXFWRXHXNTVPVQXJUTXM
    XNXIXJXLVSXMXGVTWAAWPSWBZWQSWBZWRSWBAESWBZGSWBYHAHBSEAHBEWCHBEWJLHBEWDW
    KAHCULQSKCULWEWFWGZGCVINWHEGSSWIWLAYJYIYKESWMWKWPWQSSWIWNOWO $.
  $}

  ${
    f1ocpbllem.h1 $e |- ( ph -> F : V -1-1-onto-> X ) $.
    $( Lemma for ~ f1ocpbl .  (Contributed by Mario Carneiro,
       24-Feb-2015.) $)
    f1ocpbllem $p |- ( ( ph /\ ( A e. V /\ B e. V ) /\ ( C e. V /\ D e. V ) )
      ->
  ( ( ( F ` A ) = ( F ` C ) /\ ( F ` B ) = ( F ` D ) ) <-> ( A = C /\ B = D ) )
  ) $=
    ( wcel wa w3a cfv wceq wf1 wb wf1o f1of1 f1fveq syl12anc simp2l anbi12d
    syl 3ad2ant1 simp3l simp2r simp3r ) ABGJZCGJZKZDGJZEGJZKZLZBFMDFMNZBDNZ
    CFMEFMNZCENZUNGHFOZUHUKUOUPPAUJUSUMAGHFQUSIGHFRUCUDZAUHUIUMUAAUJUKULUEG
    HBDFSTUNUSUIULUQURPUTAUHUIUMUFAUJUKULUGGHCEFSTUB $.
  $}

  ${
    f1ocpbl.h1 $e |- ( ph -> F : V -1-1-onto-> X ) $.
    $( An injection is compatible with any operations on the base set.
       (Contributed by Mario Carneiro, 24-Feb-2015.) $)
    f1ocpbl $p |- ( ( ph /\ ( A e. V /\ B e. V ) /\ ( C e. V /\ D e. V ) ) -> (
      (
  ( F ` A ) = ( F ` C ) /\ ( F ` B ) = ( F ` D ) ) -> ( F ` ( A .+ B ) ) = ( F
  ` ( C .+ D ) ) ) ) $=
    ( wcel wa w3a cfv wceq co f1ocpbllem oveq12 fveq2d biimtrdi ) ABHKCHKLD
    HKEHKLMBGNDGNOCGNEGNOLBDOCEOLZBCFPZGNDEFPZGNOABCDEGHIJQUAUBUCGBDCEFRST
    $.
  $}

  ${
    f1ovscpbl.h1 $e |- ( ph -> F : V -1-1-onto-> X ) $.
    $( An injection is compatible with any operations on the base set.
       (Contributed by Mario Carneiro, 15-Aug-2015.) $)
    f1ovscpbl $p |- ( ( ph /\ ( A e. K /\ B e. V /\ C e. V ) ) -> ( ( F ` B ) =
      (
  F ` C ) -> ( F ` ( A .+ B ) ) = ( F ` ( A .+ C ) ) ) ) $=
    ( wcel w3a wa cfv wceq co wf1 wb wf1o f1of1 adantr simpr2 simpr3 f1fveq
    syl syl12anc oveq2 fveq2d biimtrdi ) ABGKZCHKZDHKZLZMZCFNDFNOZCDOZBCEPZ
    FNBDEPZFNOUNHIFQZUKULUOUPRAUSUMAHIFSUSJHIFTUEUAAUJUKULUBAUJUKULUCHICDFU
    DUFUPUQURFCDBEUGUHUI $.
  $}

  ${
    f1olecpbl.h1 $e |- ( ph -> F : V -1-1-onto-> X ) $.
    $( An injection is compatible with any relations on the base set.
       (Contributed by Mario Carneiro, 24-Feb-2015.) $)
    f1olecpbl $p |- ( ( ph /\ ( A e. V /\ B e. V ) /\ ( C e. V /\ D e. V ) ) ->
      (
  ( ( F ` A ) = ( F ` C ) /\ ( F ` B ) = ( F ` D ) ) -> ( A N B <-> C N D ) ) )
  $=
    ( wcel wa w3a cfv wceq wbr wb f1ocpbllem breq12 biimtrdi ) ABHKCHKLDHKE
    HKLMBFNDFNOCFNEFNOLBDOCEOLBCGPDEGPQABCDEFHIJRBDCEGST $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. w $.  $d .xb a $.  $d .xb b $.
    $d .xb p $.  $d .xb q $.  $d .xb w $.  $d .xb x $.  $d .xb y $.
    $d .xb z $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.  $d V a $.
    $d V b $.  $d V p $.  $d V q $.  $d V w $.  $d V y $.  $d V z $.
    $d a b $.  $d a p $.  $d a ph $.  $d a q $.  $d a w $.  $d a x $.
    $d a y $.  $d a z $.  $d b p $.  $d b ph $.  $d b q $.  $d b w $.
    $d b x $.  $d b y $.  $d b z $.  $d p ph $.  $d p q $.  $d p w $.
    $d p x $.  $d p y $.  $d p z $.  $d ph q $.  $d ph w $.  $d q w $.
    $d q x $.  $d q y $.  $d q z $.  $d w x $.  $d w y $.  $d w z $.
    $d x y $.  $d x z $.  $d y z $.
    imasaddfnlem.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasaddfnlem.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V
      )
  ) -> ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b
  ) ) = ( F ` ( p .x. q ) ) ) ) $.
    imasaddfnlem.h3 $e |- ( ph -> .xb = U_ p e. V U_ q e. V { <. <. ( F ` p ) ,
      (
  F ` q ) >. , ( F ` ( p .x. q ) ) >. } ) $.
    $( The image structure operation is a function if the original
       operation is compatible with the function.  (Contributed by Mario
       Carneiro, 23-Feb-2015.) $)
    imasaddfnlem $p |- ( ph -> .xb Fn ( B X. B ) ) $=
    ( vx.wal vw vz wceq wral wcel syl wfun cdm cxp wfn wrel wbr wmo cfv cop
    vy.tru cv co csn ciun opex relsnop rgenw reliun mpbir releqd mpbiri crn
    fvex wss cvv wa wf wfo ffvelcdm anim12dan sylan opelxpi sylancl anassrs
    fof snssd iunssd eqsstrd dmss wne vn0 dmxp ax-mp sseqtrdi forn sseqtrrd
    c0 sqxpeqd wi wal wrex wb eleq2d adantr df-br rexbii bitr2i 3bitr4g w3a
    eliun elsn vex opth biimtrid eqeq2 biimprd syl6 3expa rexlimdvva sylbid
    impd alrimiv mo2icl ralrimivva opeq2 breq1d mobidv ralrn ralbidv mpbird
    fofn opeq1 breq1 ralxp sylibr ssralv sylc dffun7 sylanbrc eqimss2 iunss
    sylib snss opeldm sylbir ralimi sylbi eleq1d eleq1 dfss3 eqsstrrd eqssd
    df-fn ) ACUAZCUBZBBUCZQCUUFUDACUEZNUKZOUKZCUFZOUGZNUUERZUUDAUUGHFGFHUKZ
    EUHZGUKZEUHZUIZUUMUUODULZEUHZUIZUMZUNZUNZUEZUVDUVBUEZHFRUVEHFUVEUVAUEZG
    FRUVFGFUUQUUSUUNUUPUOZUUREVCZUPUQGFUVAURUSUQHFUVBURUSACUVCMUTVAAUUEEVBZ
    UVIUCZVDUUKNUVJRZUULAUUEUUFUVJAUUEUUFVEUCZUBZUUFACUVLVDUUEUVMVDACUVCUVL
    MAHFUVBUVLAUUMFSZVFGFUVAUVLAUVNUUOFSZUVAUVLVDAUVNUVOVFZVFZUUTUVLUVQUUQU
    UFSZUUSVESUUTUVLSUVQUUNBSZUUPBSZVFZUVRAFBEVGZUVPUWAAFBEVHZUWBKFBEVOTUWB
    UVNUVSUVOUVTFBUUMEVIFBUUOEVIVJVKUUNUUPBBVLTUVHUUQUUSUUFVEVLVMVPVNVQVQVR
    CUVLVSTVEWGVTUVMUUFQWAUUFVEWBWCWDZAUVIBAUWCUVIBQKFBEWETWHZWFAUJUKZPUKZU
    IZUUICUFZOUGZPUVIRZUJUVIRZUVKAUWLIUKZEUHZUWGUIZUUICUFZOUGZPUVIRZIFRZAUW
    SUWNJUKZEUHZUIZUUICUFZOUGZJFRZIFRAUXDIFFJAUWMFSUWTFSVFZVFZUXCUUIUWMUWTD
    ULEUHZQZWIZOWJUXDUXGUXJOUXGUXCUXBUUIUIZUVASZGFWKZHFWKZUXIUXGUXKCSZUXKUV
    CSZUXCUXNAUXOUXPWLUXFACUVCUXKMWMWNUXBUUICWOUXPUXKUVBSZHFWKUXNHUXKFUVBWT
    UXQUXMHFGUXKFUVAWTWPWQWRUXGUXLUXIHFFGAUXFUVPUXLUXIWIUXLUXKUUTQZAUXFUVPW
    SZUXIUXKUUTUXBUUIUOXAUXRUXBUUQQZUUIUUSQZVFUXSUXIUXBUUIUUQUUSUWNUXAUOOXB
    XCUXSUXTUYAUXIUXSUXTUXHUUSQZUYAUXIWIUXTUWNUUNQUXAUUPQVFUXSUYBUWNUXAUUNU
    UPUWMEVCUWTEVCXCLXDUYBUXIUYAUXHUUSUUIXEXFXGXKXDXDXHXIXJXLUXCOUXHXMTXNAU
    WRUXEIFAEFUDZUWRUXEWLAUWCUYCKFBEYATZUWQUXDPFJEUWGUXAQZUWPUXCOUYEUWOUXBU
    UICUWGUXAUWNXOXPXQXRTXSXTAUYCUWLUWSWLUYDUWKUWRUJFIEUWFUWNQZUWJUWQPUVIUY
    FUWIUWPOUYFUWHUWOUUICUWFUWNUWGYBXPXQXSXRTXTUUKUWJNUVIUVIUJPUUHUWHQUUJUW
    IOUUHUWHUUICYCXQYDYEUUKNUUEUVJYFYGNCOYHYIAUUEUUFUWDAUUFUVJUUEUWEAUUHUUE
    SZNUVJRZUVJUUEVDAUWHUUESZPUVIRZUJUVIRZUYHAUYKUUNUWGUIZUUESZPUVIRZHFRZAU
    YOUUQUUESZGFRZHFRZAUVBCVDZHFRZUYRAUVCCVDZUYTACUVCQVUAMUVCCYJTHFUVBCYKYL
    UYSUYQHFUYSUVACVDZGFRUYQGFUVACYKVUBUYPGFVUBUUTCSUYPUUTCUUQUUSUOYMUUQUUS
    CUVGUVHYNYOYPYQYPTAUYNUYQHFAUYCUYNUYQWLUYDUYMUYPPFGEUWGUUPQUYLUUQUUEUWG
    UUPUUNXOYRXRTXSXTAUYCUYKUYOWLUYDUYJUYNUJFHEUWFUUNQZUYIUYMPUVIVUCUWHUYLU
    UEUWFUUNUWGYBYRXSXRTXTUYGUYINUVIUVIUJPUUHUWHUUEYSYDYENUVJUUEYTYEUUAUUBC
    UUFUUCYI $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .xb a $.  $d .xb b $.  $d .xb p $.
    $d .xb q $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d V a $.  $d V b $.  $d V p $.  $d V q $.  $d X p $.
    $d Y p $.  $d Y q $.  $d a b $.  $d a p $.  $d a ph $.  $d a q $.
    $d b p $.  $d b ph $.  $d b q $.  $d p ph $.  $d p q $.  $d ph q $.
    imasaddvallem.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasaddvallem.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V
      )
  ) -> ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b
  ) ) = ( F ` ( p .x. q ) ) ) ) $.
    imasaddvallem.h3 $e |- ( ph -> .xb = U_ p e. V U_ q e. V { <. <. ( F ` p )
      ,
  ( F ` q ) >. , ( F ` ( p .x. q ) ) >. } ) $.
    $( The operation of an image structure is defined to distribute over
       the mapping function.  (Contributed by Mario Carneiro,
       23-Feb-2015.) $)
    imasaddvallem $p |- ( ( ph /\ X e. V /\ Y e. V ) -> ( ( F ` X ) .xb ( F ` Y
      )
  ) = ( F ` ( X .x. Y ) ) ) $=
    ( cfv co cop wceq wss wcel w3a df-ov wfun cxp wfn imasaddfnlem 3ad2ant1
    fnfun syl csn cv ciun fveq2 fvoveq1 opeq12d sneqd ssiun2s 3ad2ant2 wral
    opeq1d opeq2d oveq2 fveq2d ralrimivw ss2iun 3ad2ant3 sseqtrrd opex snss
    sstrd sylibr funopfv sylc eqtrid ) AGFUAZHFUAZUBZGEPZHEPZCQVSVTRZCPZGHD
    QEPZVSVTCUCVRCUDZWAWCRZCUAZWBWCSAVPWDVQACBBUEZUFWDABCDEFIJKLMNOUGWGCUIU
    JUHVRWEUKZCTWFVRWHJFIFJULZEPZIULZEPZRZWIWKDQZEPZRZUKZUMZUMZCVRWHJFWJVTR
    ZWIHDQZEPZRZUKZUMZWSVPAWHXETVQJFXDGWHWIGSZXCWEXFWTWAXBWCXFWJVSVTWIGEUNV
    AWIGHEDUOUPUQURUSVQAXEWSTZVPVQXDWRTZJFUTXGVQXHJFIFWQHXDWKHSZWPXCXIWMWTW
    OXBXIWLVTWJWKHEUNVBXIWNXAEWKHWIDVCVDUPUQURVEJFXDWRVFUJVGVKAVPCWSSVQOUHV
    HWECWAWCVIVJVLWAWCCVMVNVO $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .xb a $.  $d .xb b $.  $d .xb p $.
    $d .xb q $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d V a $.  $d V b $.  $d V p $.  $d V q $.  $d a b $.
    $d a p $.  $d a ph $.  $d a q $.  $d b p $.  $d b ph $.  $d b q $.
    $d p ph $.  $d p q $.  $d ph q $.
    imasaddflem.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasaddflem.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V )
      )
  -> ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b )
  ) = ( F ` ( p .x. q ) ) ) ) $.
    imasaddflem.h3 $e |- ( ph -> .xb = U_ p e. V U_ q e. V { <. <. ( F ` p ) ,
      (
  F ` q ) >. , ( F ` ( p .x. q ) ) >. } ) $.
    imasaddflem.h4 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V )
  $.
    $( The image set operations are closed if the original operation is.
       (Contributed by Mario Carneiro, 23-Feb-2015.) $)
    imasaddflem $p |- ( ph -> .xb : ( B X. B ) --> B ) $=
    ( cxp wss cfv wcel wa ffvelcdm wfn wf imasaddfnlem cop csn ciun wfo fof
    cv co syl anim12dan opelxpi sylan syl2an2r opelxpd snssd anassrs iunssd
    eqsstrd dff2 sylanbrc ) ACBBOZUACVCBOZPVCBCUBABCDEFGHIJKLMUCACHFGFHUIZE
    QZGUIZEQZUDZVEVGDUJZEQZUDZUEZUFZUFVDMAHFVNVDAVEFRZSGFVMVDAVOVGFRZVMVDPA
    VOVPSZSZVLVDVRVIVKVCBAFBEUBZVQVIVCRZAFBEUGVSKFBEUHUKZVSVQSVFBRZVHBRZSVT
    VSVOWBVPWCFBVEETFBVGETULVFVHBBUMUKUNAVSVQVJFRVKBRWANFBVJETUOUPUQURUSUSU
    TVCBCVAVB $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .xb a $.  $d .xb b $.  $d .xb p $.
    $d .xb q $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d R p $.  $d R q $.  $d V a $.  $d V b $.  $d V p $.
    $d V q $.  $d a b $.  $d a p $.  $d a ph $.  $d a q $.  $d b p $.
    $d b ph $.  $d b q $.  $d p ph $.  $d p q $.  $d ph q $.
    imasaddfn.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasaddfn.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V ) )
  -> ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b )
  ) = ( F ` ( p .x. q ) ) ) ) $.
    imasaddfn.h3 $e |- ( ph -> U = ( F "s R ) ) $.
    imasaddfn.h4 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasaddfn.h5 $e |- ( ph -> R e. Z ) $.
    imasaddfn.h6 $e |- .x. = ( +g ` R ) $.
    imasaddfn.h7 $e |- .xb = ( +g ` U ) $.
    $( The image structure's group operation is a function.  (Contributed
       by Mario Carneiro, 23-Feb-2015.)  (Revised by Mario Carneiro,
       10-Jul-2015.) $)
    imasaddfn $p |- ( ph -> .xb Fn ( B X. B ) ) $=
    ( imasplusg imasaddfnlem ) ABDEGHJKLMNOABEDCFGHIJKPQNRSTUAUB $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .xb a $.  $d .xb b $.  $d .xb p $.
    $d .xb q $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d R p $.  $d R q $.  $d V a $.  $d V b $.  $d V p $.
    $d V q $.  $d X p $.  $d Y p $.  $d Y q $.  $d a b $.  $d a p $.
    $d a ph $.  $d a q $.  $d b p $.  $d b ph $.  $d b q $.  $d p ph $.
    $d p q $.  $d ph q $.
    imasaddval.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasaddval.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V )
      )
  -> ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b )
  ) = ( F ` ( p .x. q ) ) ) ) $.
    imasaddval.h3 $e |- ( ph -> U = ( F "s R ) ) $.
    imasaddval.h4 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasaddval.h5 $e |- ( ph -> R e. Z ) $.
    imasaddval.h6 $e |- .x. = ( +g ` R ) $.
    imasaddval.h7 $e |- .xb = ( +g ` U ) $.
    $( The value of an image structure's group operation.  (Contributed by
       Mario Carneiro, 23-Feb-2015.) $)
    imasaddval $p |- ( ( ph /\ X e. V /\ Y e. V ) -> ( ( F ` X ) .xb ( F ` Y )
      )
  = ( F ` ( X .x. Y ) ) ) $=
    ( imasplusg imasaddvallem ) ABDEGHIJLMNOPQABEDCFGHKLMRSPTUAUBUCUD $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .xb a $.  $d .xb b $.  $d .xb p $.
    $d .xb q $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d R p $.  $d R q $.  $d V a $.  $d V b $.  $d V p $.
    $d V q $.  $d a b $.  $d a p $.  $d a ph $.  $d a q $.  $d b p $.
    $d b ph $.  $d b q $.  $d p ph $.  $d p q $.  $d ph q $.
    imasaddf.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasaddf.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V ) )
      ->
  ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b ) ) =
  ( F ` ( p .x. q ) ) ) ) $.
    imasaddf.h3 $e |- ( ph -> U = ( F "s R ) ) $.
    imasaddf.h4 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasaddf.h5 $e |- ( ph -> R e. Z ) $.
    imasaddf.h6 $e |- .x. = ( +g ` R ) $.
    imasaddf.h7 $e |- .xb = ( +g ` U ) $.
    imasaddf.h8 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V ) $.
    $( The image structure's group operation is closed in the base set.
       (Contributed by Mario Carneiro, 23-Feb-2015.) $)
    imasaddf $p |- ( ph -> .xb : ( B X. B ) --> B ) $=
    ( imasplusg imasaddflem ) ABDEGHJKLMNOABEDCFGHIJKPQNRSTUBUAUC $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .xb a $.  $d .xb b $.  $d .xb p $.
    $d .xb q $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d R p $.  $d R q $.  $d V a $.  $d V b $.  $d V p $.
    $d V q $.  $d a b $.  $d a p $.  $d a ph $.  $d a q $.  $d b p $.
    $d b ph $.  $d b q $.  $d p ph $.  $d p q $.  $d ph q $.
    imasmulfn.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasmulfn.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V ) )
  -> ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b )
  ) = ( F ` ( p .x. q ) ) ) ) $.
    imasmulfn.h3 $e |- ( ph -> U = ( F "s R ) ) $.
    imasmulfn.h4 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasmulfn.h5 $e |- ( ph -> R e. Z ) $.
    imasmulfn.h6 $e |- .x. = ( .r ` R ) $.
    imasmulfn.h7 $e |- .xb = ( .r ` U ) $.
    $( The image structure's ring multiplication is a function.
       (Contributed by Mario Carneiro, 23-Feb-2015.) $)
    imasmulfn $p |- ( ph -> .xb Fn ( B X. B ) ) $=
    ( imasmulr imasaddfnlem ) ABDEGHJKLMNOABCDEFGHIJKPQNRSTUAUB $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .xb a $.  $d .xb b $.  $d .xb p $.
    $d .xb q $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d R p $.  $d R q $.  $d V a $.  $d V b $.  $d V p $.
    $d V q $.  $d X p $.  $d Y p $.  $d Y q $.  $d a b $.  $d a p $.
    $d a ph $.  $d a q $.  $d b p $.  $d b ph $.  $d b q $.  $d p ph $.
    $d p q $.  $d ph q $.
    imasmulval.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasmulval.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V )
      )
  -> ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b )
  ) = ( F ` ( p .x. q ) ) ) ) $.
    imasmulval.h3 $e |- ( ph -> U = ( F "s R ) ) $.
    imasmulval.h4 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasmulval.h5 $e |- ( ph -> R e. Z ) $.
    imasmulval.h6 $e |- .x. = ( .r ` R ) $.
    imasmulval.h7 $e |- .xb = ( .r ` U ) $.
    $( The value of an image structure's ring multiplication.  (Contributed
       by Mario Carneiro, 23-Feb-2015.) $)
    imasmulval $p |- ( ( ph /\ X e. V /\ Y e. V ) -> ( ( F ` X ) .xb ( F ` Y )
      )
  = ( F ` ( X .x. Y ) ) ) $=
    ( imasmulr imasaddvallem ) ABDEGHIJLMNOPQABCDEFGHKLMRSPTUAUBUCUD $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .xb a $.  $d .xb b $.  $d .xb p $.
    $d .xb q $.  $d B p $.  $d B q $.  $d F a $.  $d F b $.  $d F p $.
    $d F q $.  $d R p $.  $d R q $.  $d V a $.  $d V b $.  $d V p $.
    $d V q $.  $d a b $.  $d a p $.  $d a ph $.  $d a q $.  $d b p $.
    $d b ph $.  $d b q $.  $d p ph $.  $d p q $.  $d ph q $.
    imasmulf.h1 $e |- ( ph -> F : V -onto-> B ) $.
    imasmulf.h2 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( p e. V /\ q e. V ) )
      ->
  ( ( ( F ` a ) = ( F ` p ) /\ ( F ` b ) = ( F ` q ) ) -> ( F ` ( a .x. b ) ) =
  ( F ` ( p .x. q ) ) ) ) $.
    imasmulf.h3 $e |- ( ph -> U = ( F "s R ) ) $.
    imasmulf.h4 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasmulf.h5 $e |- ( ph -> R e. Z ) $.
    imasmulf.h6 $e |- .x. = ( .r ` R ) $.
    imasmulf.h7 $e |- .xb = ( .r ` U ) $.
    imasmulf.h8 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V ) $.
    $( The image structure's ring multiplication is closed in the base set.
       (Contributed by Mario Carneiro, 23-Feb-2015.) $)
    imasmulf $p |- ( ph -> .xb : ( B X. B ) --> B ) $=
    ( imasmulr imasaddflem ) ABDEGHJKLMNOABCDEFGHIJKPQNRSTUBUAUC $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. w $.  $d .x. x $.  $d .x. y $.
    $d .x. z $.  $d .xb a $.  $d .xb p $.  $d .xb q $.  $d .xb w $.
    $d .xb x $.  $d .xb y $.  $d B p $.  $d B q $.  $d B x $.  $d F a $.
    $d F p $.  $d F q $.  $d F w $.  $d F x $.  $d F y $.  $d F z $.
    $d K a $.  $d K p $.  $d K q $.  $d K w $.  $d K x $.  $d K y $.
    $d K z $.  $d R p $.  $d R q $.  $d R x $.  $d U x $.  $d V a $.
    $d V p $.  $d V q $.  $d V w $.  $d V x $.  $d V y $.  $d a p $.
    $d a ph $.  $d a q $.  $d a w $.  $d a x $.  $d a y $.  $d a z $.
    $d p ph $.  $d p q $.  $d p w $.  $d p x $.  $d p y $.  $d p z $.
    $d ph q $.  $d ph w $.  $d ph x $.  $d q w $.  $d q x $.  $d q y $.
    $d q z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.  $d x z $.
    $d y z $.
    imasvscafn.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasvscafn.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasvscafn.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasvscafn.h4 $e |- ( ph -> R e. Z ) $.
    imasvscafn.h5 $e |- G = ( Scalar ` R ) $.
    imasvscafn.h6 $e |- K = ( Base ` G ) $.
    imasvscafn.h7 $e |- .x. = ( .s ` R ) $.
    imasvscafn.h8 $e |- .xb = ( .s ` U ) $.
    imasvscafn.h9 $e |- ( ( ph /\ ( p e. K /\ a e. V /\ q e. V ) ) -> ( ( F ` a
      )
  = ( F ` q ) -> ( F ` ( p .x. a ) ) = ( F ` ( p .x. q ) ) ) ) $.
    $( The image structure's scalar multiplication is a function.
       (Contributed by Mario Carneiro, 24-Feb-2015.) $)
    imasvscafn $p |- ( ph -> .xb Fn ( K X. B ) ) $=
    ( vx.wal vw vy.tru vz wfun cdm cxp wceq wfn wrel cv wbr wmo wral cfv co
    csn cmpo ciun eqid fvex fnmpoi fnrel ax-mp rgenw reliun imasvsca releqd
    mpbir mpbiri crn wss cvv wcel wa wf dffn2 mpbi fssxp wfo fof ffvelcdmda
    syl snssd xpss2 xpss1 3syl sstrid ralrimiva iunss sylibr eqsstrd c0 wne
    dmss vn0 dmxp sseqtrdi forn xpeq2d sseqtrrd cop wal df-br eleq2d adantr
    wi wb wrex eliun df-3an mpofun funopfv df-ov opex opeldm dmmpo eleqtrdi
    w3a vex opelxp sylib fvoveq1 eqidd weq cbvmpov ovmpo eqtr3id ralrimivva
    biimtrid opeq2 mobidv ralrn ralbidv mpbird ralxp sylanbrc eqtr3d adantl
    elsni simpl2im impel eqtr4d ex sylan2br anassrs rexlimdva sylbid mo2icl
    alrimiv fofn breq1d breq1 ssralv sylc dffun7 eqimss2 r19.21bi eqsstrrid
    adantrl simprl opelxpi sylancl sseldd eleq1d eleq1 dfss3 eqsstrrd eqssd
    snid df-fn ) ADUHZDUIZIBUJZUKDUVQULADUMZUDUNZUEUNZDUOZUEUPZUDUVPUQZUVOA
    UVRLJMILUNZGURZUTZUDMUNZUWDEUSZGURZVAZVBZUMZUWLUWJUMZLJUQUWMLJUWJIUWFUJ
    ZULZUWMMIUWFUDUWIUWJUWJVCZUWHGVDZVEZUWNUWJVFVGVHLJUWJVIVLADUWKAUDBCDEFG
    HIJKLMOPQRSTUAUBVJZVKVMAUVPIGVNZUJZVOUWBUDUXAUQZUWCAUVPUVQUXAAUVPUVQVPU
    JZUIZUVQADUXCVOUVPUXDVOADUWKUXCUWSAUWJUXCVOZLJUQUWKUXCVOAUXELJAUWDJVQZV
    RZUWJUWNVPUJZUXCUWNVPUWJVSZUWJUXHVOUWOUXIUWRUWNUWJVTWAUWNVPUWJWBVGUXGUW
    FBVOUWNUVQVOUXHUXCVOUXGUWEBAJBUWDGAJBGWCZJBGVSQJBGWDWFWEWGUWFBIWHUWNUVQ
    VPWIWJWKWLLJUWJUXCWMWNWODUXCWRWFVPWPWQUXDUVQUKWSUVQVPWTVGXAZAUWTBIAUXJU
    WTBUKQJBGXBWFXCZXDAUWGUFUNZXEZUVTDUOZUEUPZUFUWTUQZMIUQZUXBAUXRUWGNUNZGU
    RZXEZUVTDUOZUEUPZNJUQZMIUQAUYCMIJNAUWGIVQZUXSJVQZVRZVRZUYBUVTUWGUXSEUSG
    URZUKZXJZUEXFUYCUYHUYKUEUYBUYAUVTXEZDVQZUYHUYJUYAUVTDXGUYHUYMUYLUWKVQZU
    YJAUYMUYNXKUYGADUWKUYLUWSXHXIUYNUYLUWJVQZLJXLUYHUYJLUYLJUWJXMUYHUYOUYJL
    JAUYGUXFUYOUYJXJZUYGUXFVRAUYEUYFUXFYBZUYPUYEUYFUXFXNAUYQVRZUYOUYJUYRUYO
    VRUVTUWIUYIUYOUVTUWIUKUYRUYOUYAUWJURZUVTUWIUWJUHUYOUYSUVTUKXJMIUWFUDUWI
    UWJUWPXOUYAUVTUWJXPVGUYOUYSUWGUXTUWJUSZUWIUWGUXTUWJXQUYOUYEUXTUWFVQZVRZ
    UYTUWIUKUYOUYAUWNVQVUBUYOUYAUWJUIZUWNUYAUVTUWJUWGUXTXRUEYCXSMIUWFUDUWIU
    WJUWPUWQXTZYAUWGUXTIUWFYDYEZUGUWGUXTUFIUWFUGUNZUWDEUSGURZUWIUWJUWIVUFUW
    GUWDGEYFUXMUXTUKZUWIYGMIUWFUDUGUFUWIVUGVUGUWGVUFUWDGEYFUDUFYHVUGYGYIUWQ
    YJWFYKUUAUUBUYRUXTUWEUKZUYIUWIUKUYOUCUYOUYEVUAVUIVUEUXTUWEUUCUUDUUEUUFU
    UGUUHUUIUUJYMUUKYMUUMUYBUEUYIUULWFYLAUXQUYDMIAUXJGJULZUXQUYDXKQJBGUUNZU
    XPUYCUFJNGVUHUXOUYBUEVUHUXNUYAUVTDUXMUXTUWGYNUUOYOYPWJYQYRUWBUXPUDIUWTM
    UFUVSUXNUKUWAUXOUEUVSUXNUVTDUUPYOYSWNUWBUDUVPUXAUUQUURUDDUEUUSYTAUVPUVQ
    UXKAUVQUXAUVPUXLAUVSUVPVQZUDUXAUQZUXAUVPVOAUXNUVPVQZUFUWTUQZMIUQZVUMAVU
    PUWGUWEXEZUVPVQZLJUQZMIUQAVURMIJLAUYEUXFVRVRZUWNUVPVUQVUTUWNVUCUVPVUDVU
    TUWJDVOZVUCUVPVOAUXFVVAUYEAVVALJAUWKDVOZVVALJUQADUWKUKVVBUWSUWKDUUTWFLJ
    UWJDWMYEUVAUVCUWJDWRWFUVBVUTUYEUWEUWFVQVUQUWNVQAUYEUXFUVDUWEUWDGVDUVMUW
    GUWEIUWFUVEUVFUVGYLAVUOVUSMIAUXJVUJVUOVUSXKQVUKVUNVURUFJLGUXMUWEUKUXNVU
    QUVPUXMUWEUWGYNUVHYPWJYQYRVULVUNUDIUWTMUFUVSUXNUVPUVIYSWNUDUXAUVPUVJWNU
    VKUVLDUVQUVNYT $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. x $.  $d .xb a $.  $d .xb p $.
    $d .xb q $.  $d .xb x $.  $d B p $.  $d B q $.  $d B x $.  $d F a $.
    $d F p $.  $d F q $.  $d F x $.  $d K a $.  $d K p $.  $d K q $.
    $d K x $.  $d R p $.  $d R q $.  $d R x $.  $d U x $.  $d V a $.
    $d V p $.  $d V q $.  $d V x $.  $d X p $.  $d X x $.  $d Y p $.
    $d Y q $.  $d Y x $.  $d a p $.  $d a ph $.  $d a q $.  $d a x $.
    $d p ph $.  $d p q $.  $d p x $.  $d ph q $.  $d ph x $.  $d q x $.
    imasvscaval.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasvscaval.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasvscaval.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasvscaval.h4 $e |- ( ph -> R e. Z ) $.
    imasvscaval.h5 $e |- G = ( Scalar ` R ) $.
    imasvscaval.h6 $e |- K = ( Base ` G ) $.
    imasvscaval.h7 $e |- .x. = ( .s ` R ) $.
    imasvscaval.h8 $e |- .xb = ( .s ` U ) $.
    imasvscaval.h9 $e |- ( ( ph /\ ( p e. K /\ a e. V /\ q e. V ) ) -> ( ( F `
      a
  ) = ( F ` q ) -> ( F ` ( p .x. a ) ) = ( F ` ( p .x. q ) ) ) ) $.
    $( The value of an image structure's scalar multiplication.
       (Contributed by Mario Carneiro, 24-Feb-2015.) $)
    imasvscaval $p |- ( ( ph /\ X e. K /\ Y e. V ) -> ( X .xb ( F ` Y ) ) = ( F
      `
  ( X .x. Y ) ) ) $=
    ( vx.wal wcel w3a cfv csn cmpo cop wfun wss cdm wceq cxp wfn imasvscafn
    co cv fnfun syl 3ad2ant1 ciun eqidd fveq2 sneqd oveq2 fveq2d mpoeq123dv
    ssiun2s 3ad2ant3 imasvsca sseqtrrd simp2 fvex snid opelxpi sylancl eqid
    dmmpo eleqtrrdi funssfv syl3anc df-ov 3eqtr4g fvoveq1 ovmpo eqtrd ) AKI
    UGZLJUGZUHZKLGUIZDUTZKWNOIWNUJZUFOVAZLEUTZGUIZUKZUTZKLEUTZGUIZWMKWNULZD
    UIZXDWTUIZWOXAWMDUMZWTDUNXDWTUOZUGXEXFUPAWKXGWLADIBUQZURXGABCDEFGHIJMNO
    PQRSTUAUBUCUDUEUSXIDVBVCVDWMWTNJOINVAZGUIZUJZUFWQXJEUTZGUIZUKZVEZDWLAWT
    XPUNWKNJXOLWTXJLUPZOIXLUFXNIWPWSXQIVFXQXKWNXJLGVGVHXQXMWRGXJLWQEVIVJVKV
    LVMAWKDXPUPWLAUFBCDEFGHIJMNOQRSTUAUBUCUDVNVDVOWMXDIWPUQZXHWMWKWNWPUGZXD
    XRUGAWKWLVPZWNLGVQVRZKWNIWPVSVTOIWPUFWSWTWTWAZWRGVQWBWCXDDWTWDWEKWNDWFK
    WNWTWFWGWMWKXSXAXCUPXTYAOKWNUFIWPWSXCWTXCWQKLGEWHUFVAWNUPXCVFYBXBGVQWIV
    TWJ $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. x $.  $d .xb a $.  $d .xb p $.
    $d .xb q $.  $d .xb x $.  $d B p $.  $d B q $.  $d B x $.  $d F a $.
    $d F p $.  $d F q $.  $d F x $.  $d K a $.  $d K p $.  $d K q $.
    $d K x $.  $d R p $.  $d R q $.  $d R x $.  $d U x $.  $d V a $.
    $d V p $.  $d V q $.  $d V x $.  $d a p $.  $d a ph $.  $d a q $.
    $d a x $.  $d p ph $.  $d p q $.  $d p x $.  $d ph q $.  $d ph x $.
    $d q x $.
    imasvscaf.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasvscaf.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasvscaf.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasvscaf.h4 $e |- ( ph -> R e. Z ) $.
    imasvscaf.h5 $e |- G = ( Scalar ` R ) $.
    imasvscaf.h6 $e |- K = ( Base ` G ) $.
    imasvscaf.h7 $e |- .x. = ( .s ` R ) $.
    imasvscaf.h8 $e |- .xb = ( .s ` U ) $.
    imasvscaf.h9 $e |- ( ( ph /\ ( p e. K /\ a e. V /\ q e. V ) ) -> ( ( F ` a
      )
  = ( F ` q ) -> ( F ` ( p .x. a ) ) = ( F ` ( p .x. q ) ) ) ) $.
    imasvscaf.h10 $e |- ( ( ph /\ ( p e. K /\ q e. V ) ) -> ( p .x. q ) e. V )
      $.
    $( The image structure's scalar multiplication is closed in the base
       set.  (Contributed by Mario Carneiro, 24-Feb-2015.) $)
    imasvscaf $p |- ( ph -> .xb : ( K X. B ) --> B ) $=
    ( vx.wal cxp wfn wss wf imasvscafn cfv csn cmpo ciun imasvsca wral wcel
    cv wfo fof syl ffvelcdmda syldan ralrimivw anass1rs ralrimiva eqid fmpo
    co wa sylib fssxp snssd xpss2 xpss1 sstrd iunss sylibr eqsstrd sylanbrc
    3syl dff2 ) ADIBUFZUGDWCBUFZUHWCBDUIABCDEFGHIJKLMNOPQRSTUAUBUCUJADLJMIL
    URZGUKZULZUEMURZWEEVIZGUKZUMZUNZWDAUEBCDEFGHIJKLMOPQRSTUAUBUOAWKWDUHZLJ
    UPWLWDUHAWMLJAWEJUQZVJZWKIWGUFZBUFZWDWOWPBWKUIZWKWQUHWOWJBUQZUEWGUPZMIU
    PWRWOWTMIAWHIUQZWNWTAXAWNVJZVJWSUEWGAXBWIJUQWSUDAJBWIGAJBGUSJBGUIQJBGUT
    VAZVBVCVDVEVFMIWGUEWJBWKWKVGVHVKWPBWKVLVAWOWGBUHWPWCUHWQWDUHWOWFBAJBWEG
    XCVBVMWGBIVNWPWCBVOWAVPVFLJWKWDVQVRVSWCBDWBVT $.
  $}

  ${
    imasless.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasless.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasless.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasless.h4 $e |- ( ph -> R e. Z ) $.
    imasless.h5 $e |- .<_ = ( le ` U ) $.
    $( The order relation defined on an image set is a subset of the base
       set.  (Contributed by Mario Carneiro, 24-Feb-2015.) $)
    imasless $p |- ( ph -> .<_ C_ ( B X. B ) ) $=
    ( ccom ccnv cxp cdm crn wss cima cple eqid imasle relco relssdmrn ax-mp
    cfv wrel dmco wceq wfo wf fof frel 3syl dfrel2 imaeq1d imassrn forn syl
    sylib sseqtrid eqsstrd eqsstrid rncoss rnco2 sstrid xpss12 syl2anc ) AF
    ECUAUGZNZEOZNZBBPZABCDEFVJGHIJKLVJUBMUCAVMVMQZVMRZPZVNVMUHVMVQSVKVLUDVM
    UEUFAVOBSVPBSVQVNSAVOVLOZVKQZTZBVKVLUIAVTEVSTZBAVREVSAEUHZVREUJAGBEUKZG
    BEULWBKGBEUMGBEUNUOEUPVAUQAERZWABEVSURAWCWDBUJKGBEUSUTZVBVCVDAVPVKRZBVK
    VLVEAWFEVJRZTZBEVJVFAWDWHBEWGURWEVBVDVGVOBVPBVHVIVGVC $.
  $}

  ${
    $d .<_ c $.  $d .<_ d $.  $d F a $.  $d F b $.  $d F c $.  $d F d $.
    $d N a $.  $d N b $.  $d N c $.  $d N d $.  $d V a $.  $d V b $.
    $d V c $.  $d V d $.  $d X c $.  $d X d $.  $d Y d $.  $d a b $.
    $d a c $.  $d a d $.  $d a ph $.  $d b c $.  $d b d $.  $d b ph $.
    $d c d $.  $d c ph $.  $d d ph $.
    imasleval.h1 $e |- ( ph -> U = ( F "s R ) ) $.
    imasleval.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    imasleval.h3 $e |- ( ph -> F : V -onto-> B ) $.
    imasleval.h4 $e |- ( ph -> R e. Z ) $.
    imasleval.h5 $e |- .<_ = ( le ` U ) $.
    imasleval.h6 $e |- N = ( le ` R ) $.
    imasleval.h7 $e |- ( ( ph /\ ( a e. V /\ b e. V ) /\ ( c e. V /\ d e. V ) )
  -> ( ( ( F ` a ) = ( F ` c ) /\ ( F ` b ) = ( F ` d ) ) -> ( a N b <-> c N d
  ) ) ) $.
    $( The value of the image structure's ordering when the order is
       compatible with the mapping function.  (Contributed by Mario
       Carneiro, 24-Feb-2015.) $)
    imasleval $p |- ( ( ph /\ X e. V /\ Y e. V ) -> ( ( F ` X ) .<_ ( F ` Y )
      <->
  X N Y ) ) $=
    ( wcel cfv wbr wb wa cv wi wceq fveq2 breq1d breq1 bibi12d imbi2d breq2
    breq2d ccom ccnv wrex cdm wfn wfo fofn syl adantr fndmd rexeqdv fnbrfvb
    sylan anbi1d wex ancom vex fvex breldm pm4.71ri bitri exbii brco df-rex
    3bitr4i ad2antrr 3expa an32s anassrs impl pm5.32da bitr3d bitrdi simprr
    rexbidva r19.41v eqid fveqeq2 rspcev sylancl 3bitr4d bitrid bitrd brcnv
    biantrurd anbi1i 3bitr4ri 3bitr3g imasle simprl expcom vtocl2ga 3impib
    breqd com12 ) AIHUCZJHUCZIEUDZJEUDZFUEZIJGUEZUFZXMXNUGAXSANUHZEUDZOUHZE
    UDZFUEZXTYBGUEZUFZUIAXOYCFUEZIYBGUEZUFZUIAXSUINIJOHHXTIUJZYFYIAYJYDYGYE
    YHYJYAXOYCFXTIEUKULXTIYBGUMUNUOYBJUJZYIXSAYKYGXQYHXRYKYCXPXOFYBJEUKUQYB
    JIGUPUNUOAXTHUCZYBHUCZUGZYFAYNUGZYAYCEGURZEUSZURZUEZLUHZEUDYAUJZLHUTZYE
    UGZYDYEYOYTYAEUEZYTYCYPUEZUGZLEVAZUTZUUAYEUGZLHUTZYSUUCYOUUHUUFLHUTUUJY
    OUUFLUUGHYOHEAEHVBZYNAHBEVCUUKRHBEVDVEVFZVGZVHYOUUFUUILHYOYTHUCZUGZUUAU
    UEUGUUFUUIUUOUUAUUDUUEYOUUKUUNUUAUUDUFUULHYTYAEVIVJVKUUOUUAUUEYEUUEMUHZ
    YCEUEZYTUUPGUEZUGZMUUGUTZUUOUUAUGZYEUURUUQUGZMVLUUPUUGUCZUUSUGZMVLUUEUU
    TUVBUVDMUVBUUSUVDUURUUQVMUUSUVCUUQUVCUURUUPYCEMVNYBEVOZVPVFVQVRVSMYTYCE
    GLVNZUVEVTUUSMUUGWAWBUVAUUSMHUTZUUPEUDYCUJZMHUTZYEUGZUUTYEUVAUVGUVHYEUG
    ZMHUTUVJUVAUUSUVKMHUVAUUPHUCZUGZUVHUURUGZUUSUVKUVMUVHUUQUURUVAUUKUVLUVH
    UUQUFYOUUKUUNUUAUULWCHUUPYCEVIVJVKUUOUVLUUAUVNUVKUFUUOUVLUGZUUAUGUVHUUR
    YEUVOUUAUVHUURYEUFZYOUUNUVLUUAUVHUGUVPUIZAUUNUVLUGZYNUVQAUVRYNUVQUBWDWE
    WFWGWHWEWIWLUVHYEMHWMWJYOUUTUVGUFUUNUUAYOUUSMUUGHUUMVHWCYOYEUVJUFUUNUUA
    YOUVIYEYOYMYCYCUJZUVIAYLYMWKYCWNUVHUVSMYBHUUPYBYCEWOWPWQXBWCWRWSWHWIWLW
    TYAYTYQUEZUUEUGZLVLYTUUGUCZUUFUGZLVLYSUUHUWAUWCLUWAUUFUWCUVTUUDUUEYAYTE
    XTEVOZUVFXAXCUUFUWBUUDUWBUUEYTYAEUVFUWDVPVFVQVRVSLYAYCYPYQUWDUVEVTUUFLU
    UGWAXDUUAYELHWMXEYOFYRYAYCAFYRUJYNABCDEFGHKPQRSUATXFVFXKYOUUBYEYOYLYAYA
    UJZUUBAYLYMXGYAWNUUAUWELXTHYTXTYAEWOWPWQXBWRXHXIXLXJ $.
  $}

  ${
    $d .~ e $.  $d .~ r $.  $d .~ x $.  $d F e $.  $d F r $.  $d R e $.
    $d R r $.  $d R x $.  $d V x $.  $d e ph $.  $d e r $.  $d e x $.
    $d ph r $.  $d ph x $.  $d r x $.
    qusval.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusval.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusval.h3 $e |- F = ( x e. V |-> [ x ] .~ ) $.
    qusval.h4 $e |- ( ph -> .~ e. W ) $.
    qusval.h5 $e |- ( ph -> R e. Z ) $.
    $( Value of a quotient structure.  (Contributed by Mario Carneiro,
       23-Feb-2015.) $)
    qusval $p |- ( ph -> U = ( F "s R ) ) $=
    ( vr ve cqus cimas cvv wceq co cv cbs cfv cec cmpt df-qus a1i wa simprl
    cmpo fveq2d adantr eceq2 ad2antll mpteq12dv eqtr4di oveq12d elexd ovexd
    eqtr4d ovmpod eqtrd ) AEDCQUAFDRUAZJAODCPSSBOUBZUCUDZBUBZPUBZUEZUFZVERU
    AZVDQSQOSSPVKUKTABPOUGUHAVEDTZVHCTZUIZUIZVJFVEDRVOVJBGVGCUEZUFFVOBVFVIG
    VPVOVFDUCUDZGVOVEDUCAVLVMUJZULAGVQTVNKUMVAVMVIVPTAVLVHCVGUNUOUPLUQVRURA
    DINUSACHMUSAFDRUTVBVC $.
  $}

  ${
    $d .~ x $.  $d .~ y $.  $d R x $.  $d V x $.  $d V y $.  $d ph x $.
    $d x y $.
    quslem.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    quslem.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    quslem.h3 $e |- F = ( x e. V |-> [ x ] .~ ) $.
    quslem.h4 $e |- ( ph -> .~ e. W ) $.
    quslem.h5 $e |- ( ph -> R e. Z ) $.
    $( The function in ~ qusval is a surjection onto a quotient set.
       (Contributed by Mario Carneiro, 23-Feb-2015.) $)
    quslem $p |- ( ph -> F : V -onto-> ( V /. .~ ) ) $=
    ( vy.tru wfo cv cvv wcel syl crn cqs wfn cec wral ecexg ralrimivw fnmpt
    dffn4 sylib wceq wb wrex cab rnmpt df-qs eqtr4i foeq3 ax-mp ) AGFUAZFPZ
    GGCUBZFPZAFGUCZVAABQZCUDZRSZBGUEVDAVGBGACHSVGMVEHCUFTUGBGVFFRLUHTGFUIUJ
    UTVBUKVAVCULUTOQVFUKBGUMOUNVBBGVFOFLUOBGOCUPUQUTVBGFURUSUJ $.
  $}

  ${
    $d .~ x $.  $d R x $.  $d V x $.  $d ph x $.
    qusin.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusin.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusin.h3 $e |- ( ph -> .~ e. W ) $.
    qusin.h4 $e |- ( ph -> R e. Z ) $.
    qusin.h5 $e |- ( ph -> ( .~ " V ) C_ V ) $.
    $( Restrict the equivalence relation in a quotient structure to the
       base set.  (Contributed by Mario Carneiro, 23-Feb-2015.) $)
    qusin $p |- ( ph -> U = ( R /s ( .~ i^i ( V X. V ) ) ) ) $=
    ( vx.wal cec cmpt cimas co wcel eqid qusval cv cxp cin cqus cima ecinxp
    wss wceq sylan mpteq2dva oveq1d cvv eqidd inex1g syl 3eqtr4d ) AMEMUAZB
    NZOZCPQMEUQBEEUBZUCZNZOZCPQDCVAUDQZAUSVCCPAMEURVBABEUEEUGUQERURVBUHLEUQ
    BUFUIUJUKAMBCDUSEFGHIUSSJKTAMVACVDVCEULGAVDUMIVCSABFRVAULRJBUTFUNUOKTUP
    $.
  $}

  ${
    $d .~ x $.  $d R x $.  $d V x $.  $d ph x $.
    qusbas.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusbas.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusbas.h3 $e |- ( ph -> .~ e. W ) $.
    qusbas.h4 $e |- ( ph -> R e. Z ) $.
    $( Base set of a quotient structure.  (Contributed by Mario Carneiro,
       23-Feb-2015.) $)
    qusbas $p |- ( ph -> ( V /. .~ ) = ( Base ` U ) ) $=
    ( vx.wal cqs cv cec cmpt eqid qusval quslem imasbas ) AEBMCDLELNBOPZEGA
    LBCDUAEFGHIUAQZJKRIALBCDUAEFGHIUBJKSKT $.
  $}

  ${
    $d .~ x $.  $d R x $.  $d V x $.  $d ph x $.
    quss.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    quss.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    quss.h3 $e |- ( ph -> .~ e. W ) $.
    quss.h4 $e |- ( ph -> R e. Z ) $.
    quss.h5 $e |- K = ( Scalar ` R ) $.
    $( The scalar field of a quotient structure.  (Contributed by Mario
       Carneiro, 24-Feb-2015.) $)
    quss $p |- ( ph -> K = ( Scalar ` U ) ) $=
    ( vx.wal cqs cv cec cmpt eqid qusval quslem imassca ) AFBOCDNFNPBQRZEFH
    ANBCDUCFGHIJUCSZKLTJANBCDUCFGHIJUDKLUALMUB $.
  $}

  ${
    $d .~ x $.  $d A x $.  $d V x $.  $d ph x $.
    divsfval.h1 $e |- ( ph -> .~ Er V ) $.
    divsfval.h2 $e |- ( ph -> V e. W ) $.
    divsfval.h3 $e |- F = ( x e. V |-> [ x ] .~ ) $.
    $( Value of the function in ~ qusval .  (Contributed by Mario Carneiro,
       24-Feb-2015.)  (Revised by Mario Carneiro, 12-Aug-2015.)  (Revised
       by AV, 12-Jul-2024.) $)
    divsfval $p |- ( ph -> ( F ` A ) = [ A ] .~ ) $=
    ( wcel cec wceq cvv ecss ssexd wn c0 cdm syl cfv cv eceq1 fvmptg sylan2
    expcom cmpt dmeqi ralrimivw dmmptg eqtrid eleq2d notbid ndmfv biimtrrdi
    wa wral wne ecdmn0 wer erdm biimpd biimtrrid necon1bd jcad syl6 pm2.61d
    eqtr3 ) ACFKZCEUAZCDLZMZVIAVLAVIVKNKVLAVKFGIACDFHOPBCBUBZDLZVKFNEVMCDUC
    JUDUEUFAVIQZVJRMZVKRMZUPVLAVOVPVQAVOCESZKZQVPAVSVIAVRFCAVRBFVNUGZSZFEVT
    JUHAVNNKZBFUQWAFMAWBBFAVNFGIAVMDFHOPUIBFVNNUJTUKULUMCEUNUOAVIVKRVKRURCD
    SZKZAVICDUSAWDVIAWCFCAFDUTWCFMHFDVATULVBVCVDVEVJVKRVHVFVG $.
  $}

  ${
    $d .~ x $.  $d A x $.  $d B x $.  $d V x $.  $d ph x $.
    ercpbllem.h1 $e |- ( ph -> .~ Er V ) $.
    ercpbllem.h2 $e |- ( ph -> V e. W ) $.
    ercpbllem.h3 $e |- F = ( x e. V |-> [ x ] .~ ) $.
    ercpbllem.h4 $e |- ( ph -> A e. V ) $.
    $( Lemma for ~ ercpbl .  (Contributed by Mario Carneiro, 24-Feb-2015.)
       (Revised by AV, 12-Jul-2024.) $)
    ercpbllem $p |- ( ph -> ( ( F ` A ) = ( F ` B ) <-> A .~ B ) ) $=
    ( cfv wceq cec wbr divsfval eqeq12d erth bitr4d ) ACFMZDFMZNCEOZDEOZNCD
    EPAUAUCUBUDABCEFGHIJKQABDEFGHIJKQRACDEGILST $.
  $}

  ${
    $d .+ a $.  $d .+ b $.  $d .+ x $.  $d .~ x $.  $d A a $.  $d A b $.
    $d A x $.  $d B b $.  $d B x $.  $d C x $.  $d D x $.  $d V a $.
    $d V b $.  $d V x $.  $d a b $.  $d a ph $.  $d a x $.  $d b ph $.
    $d b x $.  $d ph x $.
    ercpbl.h1 $e |- ( ph -> .~ Er V ) $.
    ercpbl.h2 $e |- ( ph -> V e. W ) $.
    ercpbl.h3 $e |- F = ( x e. V |-> [ x ] .~ ) $.
    ercpbl.h4 $e |- ( ( ph /\ ( a e. V /\ b e. V ) ) -> ( a .+ b ) e. V ) $.
    ercpbl.h5 $e |- ( ph -> ( ( A .~ C /\ B .~ D ) -> ( A .+ B ) .~ ( C .+ D )
      )
  ) $.
    $( Translate the function compatibility relation to a quotient set.
       (Contributed by Mario Carneiro, 24-Feb-2015.)  (Revised by Mario
       Carneiro, 12-Aug-2015.)  (Revised by AV, 12-Jul-2024.) $)
    ercpbl $p |- ( ( ph /\ ( A e. V /\ B e. V ) /\ ( C e. V /\ D e. V ) ) -> (
      (
  ( F ` A ) = ( F ` C ) /\ ( F ` B ) = ( F ` D ) ) -> ( F ` ( A .+ B ) ) = ( F
  ` ( C .+ D ) ) ) ) $=
    ( wcel cfv wa w3a wbr wceq 3ad2ant1 wer simp2l ercpbllem simp2r anbi12d
    co wi caovclg 3adant3 3imtr4d ) ACJSZDJSZUAZEJSFJSUAZUBZCEHUCZDFHUCZUAZ
    CDGUKZEFGUKZHUCZCITEITUDZDITFITUDZUAVDITVEITUDAURVCVFULUSRUEUTVGVAVHVBU
    TBCEHIJKAURJHUFUSNUEZAURJKSUSOUEZPAUPUQUSUGUHUTBDFHIJKVIVJPAUPUQUSUIUHU
    JUTBVDVEHIJKVIVJPAURVDJSUSALCDMJJJGQUMUNUHUO $.
  $}

  ${
    $d .~ x $.  $d A x $.  $d B x $.  $d C x $.  $d D x $.  $d V x $.
    $d ph x $.
    erlecpbl.h1 $e |- ( ph -> .~ Er V ) $.
    erlecpbl.h2 $e |- ( ph -> V e. W ) $.
    erlecpbl.h3 $e |- F = ( x e. V |-> [ x ] .~ ) $.
    erlecpbl.h4 $e |- ( ph -> ( ( A .~ C /\ B .~ D ) -> ( A N B <-> C N D ) ) )
  $.
    $( Translate the relation compatibility relation to a quotient set.
       (Contributed by Mario Carneiro, 24-Feb-2015.)  (Revised by Mario
       Carneiro, 12-Aug-2015.)  (Revised by AV, 12-Jul-2024.) $)
    erlecpbl $p |- ( ( ph /\ ( A e. V /\ B e. V ) /\ ( C e. V /\ D e. V ) ) ->
      (
  ( ( F ` A ) = ( F ` C ) /\ ( F ` B ) = ( F ` D ) ) -> ( A N B <-> C N D ) ) )
  $=
    ( wcel wa cfv wbr 3ad2ant1 w3a wceq wer simp2l ercpbllem simp2r anbi12d
    wb wi sylbid ) ACJPZDJPZQZEJPFJPQZUAZCHREHRUBZDHRFHRUBZQCEGSZDFGSZQZCDI
    SEFISUHZUOUPURUQUSUOBCEGHJKAUMJGUCUNLTZAUMJKPUNMTZNAUKULUNUDUEUOBDFGHJK
    VBVCNAUKULUNUFUEUGAUMUTVAUIUNOTUJ $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. x $.  $d .xb a $.  $d .xb b $.
    $d .xb p $.  $d .xb q $.  $d .~ a $.  $d .~ b $.  $d .~ p $.
    $d .~ q $.  $d .~ x $.  $d F a $.  $d F b $.  $d F p $.  $d F q $.
    $d R p $.  $d R q $.  $d R x $.  $d V a $.  $d V b $.  $d V p $.
    $d V q $.  $d V x $.  $d X p $.  $d X q $.  $d X x $.  $d Y p $.
    $d Y q $.  $d Y x $.  $d a b $.  $d a p $.  $d a ph $.  $d a q $.
    $d a x $.  $d b p $.  $d b ph $.  $d b q $.  $d b x $.  $d p ph $.
    $d p q $.  $d p x $.  $d ph q $.  $d ph x $.  $d q x $.
    qusaddvallem.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusaddvallem.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusaddvallem.h3 $e |- ( ph -> .~ Er V ) $.
    qusaddvallem.h4 $e |- ( ph -> R e. Z ) $.
    qusaddvallem.h5 $e |- ( ph -> ( ( a .~ p /\ b .~ q ) -> ( a .x. b ) .~ ( p
  .x. q ) ) ) $.
    qusaddvallem.h6 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V
      )
  $.
    qusaddvallem.h7 $e |- F = ( x e. V |-> [ x ] .~ ) $.
    qusaddvallem.h8 $e |- ( ph -> .xb = U_ p e. V U_ q e. V { <. <. ( F ` p ) ,
      (
  F ` q ) >. , ( F ` ( p .x. q ) ) >. } ) $.
    $( Value of an operation defined on a quotient structure.  (Contributed
       by Mario Carneiro, 24-Feb-2015.) $)
    qusaddvallem $p |- ( ( ph /\ X e. V /\ Y e. V ) -> ( [ X ] .~ .xb [ Y ] .~
      )
  = [ ( X .x. Y ) ] .~ ) $=
    ( wcel w3a cfv co cec cqs cvv wer cbs fvex eqeltrdi erex sylc quslem cv
    ercpbl imasaddvallem 3ad2ant1 divsfval oveq12d 3eqtr3d ) AJIUEZKIUEZUFZ
    JHUGZKHUGZEUHJKFUHZHUGJCUIZKCUIZEUHVKCUIAICUJEFHIJKMNOPABCDGHIUKLQRUCAI
    CULZIUKUEZCUKUESAIDUMUGUKRDUMUNUOZICUKUPUQTURABOUSPUSNUSMUSFCHIUKNMSVPU
    CUBUAUTUDVAVHVIVLVJVMEVHBJCHIUKAVFVNVGSVBZAVFVOVGVPVBZUCVCVHBKCHIUKVQVR
    UCVCVDVHBVKCHIUKVQVRUCVCVE $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. x $.  $d .xb a $.  $d .xb b $.
    $d .xb p $.  $d .xb q $.  $d .~ a $.  $d .~ b $.  $d .~ p $.
    $d .~ q $.  $d .~ x $.  $d F a $.  $d F b $.  $d F p $.  $d F q $.
    $d R p $.  $d R q $.  $d R x $.  $d V a $.  $d V b $.  $d V p $.
    $d V q $.  $d V x $.  $d a b $.  $d a p $.  $d a ph $.  $d a q $.
    $d a x $.  $d b p $.  $d b ph $.  $d b q $.  $d b x $.  $d p ph $.
    $d p q $.  $d p x $.  $d ph q $.  $d ph x $.  $d q x $.
    qusaddflem.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusaddflem.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusaddflem.h3 $e |- ( ph -> .~ Er V ) $.
    qusaddflem.h4 $e |- ( ph -> R e. Z ) $.
    qusaddflem.h5 $e |- ( ph -> ( ( a .~ p /\ b .~ q ) -> ( a .x. b ) .~ ( p
      .x.
  q ) ) ) $.
    qusaddflem.h6 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V )
      $.
    qusaddflem.h7 $e |- F = ( x e. V |-> [ x ] .~ ) $.
    qusaddflem.h8 $e |- ( ph -> .xb = U_ p e. V U_ q e. V { <. <. ( F ` p ) , (
      F
  ` q ) >. , ( F ` ( p .x. q ) ) >. } ) $.
    $( The operation of a quotient structure is a function.  (Contributed
       by Mario Carneiro, 24-Feb-2015.) $)
    qusaddflem $p |- ( ph -> .xb : ( ( V /. .~ ) X. ( V /. .~ ) ) --> ( V /. .~
      )
  ) $=
    ( cqs cvv wer wcel cbs cfv fvex eqeltrdi erex quslem ercpbl imasaddflem
    sylc cv ) AICUCEFHIKLMNABCDGHIUDJOPUAAICUEIUDUFCUDUFQAIDUGUHUDPDUGUIUJZ
    ICUDUKUORULABMUPNUPLUPKUPFCHIUDLKQUQUATSUMUBTUN $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. x $.  $d .xb a $.  $d .xb b $.
    $d .xb p $.  $d .xb q $.  $d .~ a $.  $d .~ b $.  $d .~ p $.
    $d .~ q $.  $d .~ x $.  $d R p $.  $d R q $.  $d R x $.  $d V a $.
    $d V b $.  $d V p $.  $d V q $.  $d V x $.  $d X p $.  $d X q $.
    $d X x $.  $d Y p $.  $d Y q $.  $d Y x $.  $d a b $.  $d a p $.
    $d a ph $.  $d a q $.  $d a x $.  $d b p $.  $d b ph $.  $d b q $.
    $d b x $.  $d p ph $.  $d p q $.  $d p x $.  $d ph q $.  $d ph x $.
    $d q x $.
    qusaddval.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusaddval.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusaddval.h3 $e |- ( ph -> .~ Er V ) $.
    qusaddval.h4 $e |- ( ph -> R e. Z ) $.
    qusaddval.h5 $e |- ( ph -> ( ( a .~ p /\ b .~ q ) -> ( a .x. b ) .~ ( p .x.
      q
  ) ) ) $.
    qusaddval.h6 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V )
      $.
    qusaddval.h7 $e |- .x. = ( +g ` R ) $.
    qusaddval.h8 $e |- .xb = ( +g ` U ) $.
    $( The addition in a quotient structure.  (Contributed by Mario
       Carneiro, 24-Feb-2015.) $)
    qusaddval $p |- ( ( ph /\ X e. V /\ Y e. V ) -> ( [ X ] .~ .xb [ Y ] .~ ) =
      [
  ( X .x. Y ) ] .~ ) $=
    ( vx.wal cec cmpt eqid cqs cvv wer wcel cbs cfv fvex eqeltrdi erex sylc
    cv qusval quslem imasplusg qusaddvallem ) AUCBCDEFUCGUCUQBUDUEZGHIJKLMN
    OPQRSTVBUFZAGBUGEDCFVBGJKLAUCBCFVBGUHJOPVCAGBUIGUHUJBUHUJQAGCUKULUHPCUK
    UMUNGBUHUOUPZRURPAUCBCFVBGUHJOPVCVDRUSRUAUBUTVA $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. x $.  $d .xb a $.  $d .xb b $.
    $d .xb p $.  $d .xb q $.  $d .~ a $.  $d .~ b $.  $d .~ p $.
    $d .~ q $.  $d .~ x $.  $d R p $.  $d R q $.  $d R x $.  $d V a $.
    $d V b $.  $d V p $.  $d V q $.  $d V x $.  $d a b $.  $d a p $.
    $d a ph $.  $d a q $.  $d a x $.  $d b p $.  $d b ph $.  $d b q $.
    $d b x $.  $d p ph $.  $d p q $.  $d p x $.  $d ph q $.  $d ph x $.
    $d q x $.
    qusaddf.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusaddf.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusaddf.h3 $e |- ( ph -> .~ Er V ) $.
    qusaddf.h4 $e |- ( ph -> R e. Z ) $.
    qusaddf.h5 $e |- ( ph -> ( ( a .~ p /\ b .~ q ) -> ( a .x. b ) .~ ( p .x. q
      )
  ) ) $.
    qusaddf.h6 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V ) $.
    qusaddf.h7 $e |- .x. = ( +g ` R ) $.
    qusaddf.h8 $e |- .xb = ( +g ` U ) $.
    $( The addition in a quotient structure as a function.  (Contributed by
       Mario Carneiro, 24-Feb-2015.) $)
    qusaddf $p |- ( ph -> .xb : ( ( V /. .~ ) X. ( V /. .~ ) ) --> ( V /. .~ )
      )
  $=
    ( vx.wal cec cmpt eqid cqs cvv wer wcel cbs cfv fvex eqeltrdi erex sylc
    cv qusval quslem imasplusg qusaddflem ) AUABCDEFUAGUAUOBUBUCZGHIJKLMNOP
    QRUTUDZAGBUEEDCFUTGHIJAUABCFUTGUFHMNVAAGBUGGUFUHBUFUHOAGCUIUJUFNCUIUKUL
    GBUFUMUNZPUPNAUABCFUTGUFHMNVAVBPUQPSTURUS $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. x $.  $d .xb a $.  $d .xb b $.
    $d .xb p $.  $d .xb q $.  $d .~ a $.  $d .~ b $.  $d .~ p $.
    $d .~ q $.  $d .~ x $.  $d R p $.  $d R q $.  $d R x $.  $d V a $.
    $d V b $.  $d V p $.  $d V q $.  $d V x $.  $d X p $.  $d X q $.
    $d X x $.  $d Y p $.  $d Y q $.  $d Y x $.  $d a b $.  $d a p $.
    $d a ph $.  $d a q $.  $d a x $.  $d b p $.  $d b ph $.  $d b q $.
    $d b x $.  $d p ph $.  $d p q $.  $d p x $.  $d ph q $.  $d ph x $.
    $d q x $.
    qusmulval.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusmulval.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusmulval.h3 $e |- ( ph -> .~ Er V ) $.
    qusmulval.h4 $e |- ( ph -> R e. Z ) $.
    qusmulval.h5 $e |- ( ph -> ( ( a .~ p /\ b .~ q ) -> ( a .x. b ) .~ ( p .x.
      q
  ) ) ) $.
    qusmulval.h6 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V )
      $.
    qusmulval.h7 $e |- .x. = ( .r ` R ) $.
    qusmulval.h8 $e |- .xb = ( .r ` U ) $.
    $( The multiplication in a quotient structure.  (Contributed by Mario
       Carneiro, 24-Feb-2015.) $)
    qusmulval $p |- ( ( ph /\ X e. V /\ Y e. V ) -> ( [ X ] .~ .xb [ Y ] .~ ) =
      [
  ( X .x. Y ) ] .~ ) $=
    ( vx.wal cec cmpt eqid cqs cvv wer wcel cbs cfv fvex eqeltrdi erex sylc
    cv qusval quslem imasmulr qusaddvallem ) AUCBCDEFUCGUCUQBUDUEZGHIJKLMNO
    PQRSTVBUFZAGBUGCDEFVBGJKLAUCBCFVBGUHJOPVCAGBUIGUHUJBUHUJQAGCUKULUHPCUKU
    MUNGBUHUOUPZRURPAUCBCFVBGUHJOPVCVDRUSRUAUBUTVA $.
  $}

  ${
    $d .x. p $.  $d .x. q $.  $d .x. x $.  $d .xb a $.  $d .xb b $.
    $d .xb p $.  $d .xb q $.  $d .~ a $.  $d .~ b $.  $d .~ p $.
    $d .~ q $.  $d .~ x $.  $d R p $.  $d R q $.  $d R x $.  $d V a $.
    $d V b $.  $d V p $.  $d V q $.  $d V x $.  $d a b $.  $d a p $.
    $d a ph $.  $d a q $.  $d a x $.  $d b p $.  $d b ph $.  $d b q $.
    $d b x $.  $d p ph $.  $d p q $.  $d p x $.  $d ph q $.  $d ph x $.
    $d q x $.
    qusmulf.h1 $e |- ( ph -> U = ( R /s .~ ) ) $.
    qusmulf.h2 $e |- ( ph -> V = ( Base ` R ) ) $.
    qusmulf.h3 $e |- ( ph -> .~ Er V ) $.
    qusmulf.h4 $e |- ( ph -> R e. Z ) $.
    qusmulf.h5 $e |- ( ph -> ( ( a .~ p /\ b .~ q ) -> ( a .x. b ) .~ ( p .x. q
      )
  ) ) $.
    qusmulf.h6 $e |- ( ( ph /\ ( p e. V /\ q e. V ) ) -> ( p .x. q ) e. V ) $.
    qusmulf.h7 $e |- .x. = ( .r ` R ) $.
    qusmulf.h8 $e |- .xb = ( .r ` U ) $.
    $( The multiplication in a quotient structure as a function.
       (Contributed by Mario Carneiro, 24-Feb-2015.) $)
    qusmulf $p |- ( ph -> .xb : ( ( V /. .~ ) X. ( V /. .~ ) ) --> ( V /. .~ )
      )
  $=
    ( vx.wal cec cmpt eqid cqs cvv wer wcel cbs cfv fvex eqeltrdi erex sylc
    cv qusval quslem imasmulr qusaddflem ) AUABCDEFUAGUAUOBUBUCZGHIJKLMNOPQ
    RUTUDZAGBUECDEFUTGHIJAUABCFUTGUFHMNVAAGBUGGUFUHBUFUHOAGCUIUJUFNCUIUKULG
    BUFUMUNZPUPNAUABCFUTGUFHMNVAVBPUQPSTURUS $.
  $}

  ${
    $( Function with a domain of ` 2o ` .  (Contributed by Jim Kingdon,
       25-Sep-2023.) $)
    fnpr2o $p |- ( ( A e. V /\ B e. W ) -> { <. (/) , A >. , <. 1o , B >. } Fn
      2o
  ) $=
    ( wcel wa cop c1o cpr wfn c2o com wne peano1 a1i 1onn simpl simpr 1n0
    c0 necomi fnprg syl221anc df2o3 fneq2i sylibr ) ACEZBDEZFZTAGHBGIZTHIZJ
    ZUJKJUITLEZHLEZUGUHTHMZULUMUINOUNUIPOUGUHQUGUHRUOUIHTSUAOTHABLLCDUBUCKU
    KUJUDUEUF $.
  $}

  ${
    $d A k $.  $d B k $.
    $( Biconditional version of ~ fnpr2o .  (Contributed by Jim Kingdon,
       27-Sep-2023.) $)
    fnpr2ob $p |- ( ( A e. _V /\ B e. _V ) <-> { <. (/) , A >. , <. 1o , B >. }
  Fn 2o ) $=
    ( vk cvv wcel wa cop c1o cpr c2o wex 0ex df2o3 eleqtrri eleqtrrid eldm2
    c0 sylib wceq 1oex wfn fnpr2o cv cdm prid1 fndm wn 1n0 nesymi vex opth1
    wo mto elpri orel2 mpsyl opth simprd eximi isset sylibr syl 1oelpr neii
    orcomd jca impbii ) ADEZBDEZFQAGZHBGZIZJUAZABDDUBVMVHVIVMQCUCZGZVLEZCKZ
    VHVMQVLUDZEVQVMQJVRQQHIZJQHLUEMNJVLUFZOQVLCLPRVQVNASZCKVHVPWACVPQQSZWAV
    PVOVJSZWBWAFVOVKSZUGVPWCWDULWCWDQHSHQUHUIQVNHBLCUJZUKUMVOVJVKUNWDWCUOUP
    QVNQALWEUQRURUSCAUTVAVBVMHVNGZVLEZCKZVIVMHVREWHVMHJVRHVSJVCMNVTOHVLCTPR
    WHVNBSZCKVIWGWICWGHHSZWIWGWFVKSZWJWIFWFVJSZUGWGWKWLULWKWLHQSHQUHVDHVNQA
    TWEUKUMWGWLWKWFVJVKUNVEWLWKUOUPHVNHBTWEUQRURUSCBUTVAVBVFVG $.
  $}

  ${
    $( The value of a function with a domain of (at most) two elements.
       (Contributed by Jim Kingdon, 25-Sep-2023.) $)
    fvpr0o $p |- ( A e. V -> ( { <. (/) , A >. , <. 1o , B >. } ` (/) ) = A )
      $=
    ( c0 com wcel c1o wne cop cpr cfv wceq peano1 1n0 necomi fvpr1g mp3an13
    ) DEFACFDGHDDAIGBIJKALMGDNODGABECPQ $.
  $}

  ${
    $( The value of a function with a domain of (at most) two elements.
       (Contributed by Jim Kingdon, 25-Sep-2023.) $)
    fvpr1o $p |- ( B e. V -> ( { <. (/) , A >. , <. 1o , B >. } ` 1o ) = B ) $=
    ( c1o com wcel c0 wne cop cpr cfv wceq 1onn 1n0 necomi fvpr2g mp3an13 )
    DEFBCFGDHDGAIDBIJKBLMDGNOGDABECPQ $.
  $}

  ${
    $( The value of the pair function at an element of ` 2o ` .
       (Contributed by Mario Carneiro, 14-Aug-2015.) $)
    fvprif $p |- ( ( A e. V /\ B e. W /\ C e. 2o ) -> ( { <. (/) , A >. , <. 1o
      ,
  B >. } ` C ) = if ( C = (/) , A , B ) ) $=
    ( wcel c2o w3a c0 wceq cop c1o cpr cfv cif adantr simpr fveq2d 3eqtr4d
    wa fvpr0o 3ad2ant1 iftrued fvpr1o 3ad2ant2 1n0 neii eqeq1d mtbiri elpri
    iffalsed wo df2o3 eleq2s 3ad2ant3 mpjaodan ) ADFZBEFZCGFZHZCIJZCIAKLBKM
    ZNZVAABOZJCLJZUTVATZIVBNZAVCVDUTVGAJZVAUQURVHUSABDUAUBPVFCIVBUTVAQZRVFV
    AABVIUCSUTVETZLVBNZBVCVDUTVKBJZVEURUQVLUSABEUDUEPVJCLVBUTVEQZRVJVAABVJV
    ALIJLIUFUGVJCLIVMUHUIUKSUSUQVAVEULZURVNCILMGCILUJUMUNUOUP $.
  $}

  ${
    $d A k $.  $d B k $.  $d G k $.
    $( Elementhood in the target space of the function ` F ` appearing in
       ~ xpsval .  (Contributed by Mario Carneiro, 14-Aug-2015.) $)
    xpsfrnel $p |- ( G e. X_ k e. 2o if ( k = (/) , A , B ) <-> ( G Fn 2o /\ (
      G
  ` (/) ) e. A /\ ( G ` 1o ) e. B ) ) $=
    ( c2o cv c0 wceq wcel cfv w3a c1o wa cfn fveq2 eleq12d wne bitri 3anass
    wral cif cixp cvv wfn elixp2 3ancoma com 2onn nnfi ax-mp fnfi biantrurd
    mpan2 elexd cpr df2o3 raleqi 0ex 1oex iftrue 1n0 neeq1 mpbiri ifnefalse
    syl ralpr bitr3di pm5.32i 3bitr4i ) DCECFZGHZABUAZUBIDUCIZDEUDZVJDJZVLI
    ZCETZKZVNGDJZAIZLDJZBIZKZCEVLDUEVRVNVMVQKZWCVMVNVQUFVNVMVQMZMVNVTWBMZMW
    DWCVNWEWFVNVQWEWFVNVMVQVNDNVNENIZDNIEUGIWGUHEUIUJEDUKUMUNULVQVPCGLUOZTW
    FVPCEWHUPUQVPVTWBCGLURUSVKVOVSVLAVJGDOVKABUTPVJLHZVOWAVLBVJLDOWIVJGQZVL
    BHWIWJLGQVAVJLGVBVCVJGABVDVEPVFRVGVHVNVMVQSVNVTWBSVIRR $.
  $}

  ${
    $d G k $.
    $( A function on ` 2o ` is determined by its values at zero and one.
       (Contributed by Mario Carneiro, 27-Aug-2015.) $)
    xpsfeq $p |- ( G Fn 2o -> { <. (/) , ( G ` (/) ) >. , <. 1o , ( G ` 1o ) >.
      }
  = G ) $=
    ( vk c2o wfn c0 cfv cop c1o cpr cvv wcel fvex fnpr2o mp2an a1i id ax-mp
    wceq fveq2 3eqtr4a cv elpri df2o3 eleq2s fvpr0o fvpr1o jaoi syl eqfnfvd
    wo adantl ) ACDZBCEEAFZGHHAFZGIZAUOCDZULUMJKZUNJKZUPEALZHALZUMUNJJMNOUL
    PBUAZCKZVAUOFZVAAFZRZULVBVAERZVAHRZUJZVEVHVAEHICVAEHUBUCUDVFVEVGVFEUOFZ
    UMVCVDUQVIUMRUSUMUNJUEQVAEUOSVAEASTVGHUOFZUNVCVDURVJUNRUTUMUNJUFQVAHUOS
    VAHASTUGUHUKUI $.
  $}

  ${
    $d A k $.  $d B k $.  $d X k $.  $d Y k $.
    $( Elementhood in the target space of the function ` F ` appearing in
       ~ xpsval .  (Contributed by Mario Carneiro, 15-Aug-2015.) $)
    xpsfrnel2 $p |- ( { <. (/) , X >. , <. 1o , Y >. } e. X_ k e. 2o if ( k =
      (/)
  , A , B ) <-> ( X e. A /\ Y e. B ) ) $=
    ( c0 cop c1o cpr c2o cv wceq cif cixp wcel cfv wa cvv elex eleq1d bitri
    wfn w3a xpsfrnel fnpr2ob biimpri anim12i 3anass fnpr2o biantrurd fvpr0o
    3ad2ant1 fvpr1o bi2anan9 bitr3d bitrid pm5.21nii ) FDGHEGIZCJCKFLABMNOU
    RJUBZFURPZAOZHURPZBOZUCZDAOZEBOZQZABCURUDVDDROZEROZQZVGUSVAVJVCVJUSDEUE
    UFULVEVHVFVIDASEBSUGVDUSVAVCQZQZVJVGUSVAVCUHVJVKVLVGVJUSVKDERRUIUJVHVAV
    EVIVCVFVHUTDADERUKTVIVBEBDERUMTUNUOUPUQUA $.
  $}

  ${
    $d A k $.  $d X k $.  $d Y k $.
    $( Equivalent condition for the pair function to be a proper function
       on ` A ` .  (Contributed by Mario Carneiro, 20-Aug-2015.) $)
    xpscf $p |- ( { <. (/) , X >. , <. 1o , Y >. } : 2o --> A <-> ( X e. A /\ Y
  e. A ) ) $=
    ( vk c2o c0 cop c1o cpr wf cv wceq cif cixp wcel wfn wral com 3bitr4i
    wa cfv ifid eleq2i ralbii anbi2i df-3an elixp2 2onn fnex mpan2 pm4.71ri
    cvv w3a anbi1i ffnfv xpsfrnel2 bitr3i ) EAFBGHCGIZJZURDEDKZFLZAAMZNOZBA
    OCAOTUREPZUTURUAZVBOZDEQZTZVDVEAOZDEQZTVCUSVGVJVDVFVIDEVBAVEVAAUBUCUDUE
    URULOZVDVGUMVKVDTZVGTVCVHVKVDVGUFDEVBURUGVDVLVGVDVKVDEROVKUHERURUIUJUKU
    NSDEAURUOSAADBCUPUQ $.
  $}

  ${
    $d A x $.  $d A y $.  $d B x $.  $d B y $.  $d X x $.  $d X y $.
    $d Y x $.  $d Y y $.  $d x y $.
    xpsfval.h1 $e |- F = ( x e. A , y e. B |-> { <. (/) , x >. , <. 1o , y >. }
      )
  $.
    $( The value of the function appearing in ~ xpsval .  (Contributed by
       Mario Carneiro, 15-Aug-2015.) $)
    xpsfval $p |- ( ( X e. A /\ Y e. B ) -> ( X F Y ) = { <. (/) , X >. , <. 1o
      ,
  Y >. } ) $=
    ( c0 cv cop c1o cpr wceq wa simpl opeq2d simpr preq12d prex ovmpoa ) AF
    GDBCIAJZKZLDJZKZMIFKZLGKZMEUBFNZUDGNZOZUCUFUEUGUJUBFIUHUIPQUJUDGLUHUIRQ
    SHUFUGTUA $.
  $}

  ${
    $d A a $.  $d A b $.  $d A k $.  $d A w $.  $d A x $.  $d A y $.
    $d A z $.  $d B a $.  $d B b $.  $d B k $.  $d B w $.  $d B x $.
    $d B y $.  $d B z $.  $d F a $.  $d F b $.  $d F w $.  $d F z $.
    $d a b $.  $d a k $.  $d a w $.  $d a x $.  $d a y $.  $d a z $.
    $d b k $.  $d b w $.  $d b x $.  $d b y $.  $d b z $.  $d k w $.
    $d k x $.  $d k y $.  $d k z $.  $d w x $.  $d w y $.  $d w z $.
    $d x y $.  $d x z $.  $d y z $.
    xpsff1o.h1 $e |- F = ( x e. A , y e. B |-> { <. (/) , x >. , <. 1o , y >. }
      )
  $.
    $( The function appearing in ~ xpsval is a bijection from the cartesian
       product to the indexed cartesian product indexed on the pair
       ` 2o = { (/) , 1o } ` .  (Contributed by Mario Carneiro,
       15-Aug-2015.) $)
    xpsff1o $p |- F : ( A X. B ) -1-1-onto-> X_ k e. 2o if ( k = (/) , A , B )
      $=
    ( vz vw va vb cv c0 wceq cfv wral cop c1o wcel cvv cxp c2o cif cixp wf1
    wf1o wfo wf wi wa xpsfrnel2 biimpri rgen2 fmpo mpbi c1st 1st2nd2 fveq2d
    c2nd co df-ov xp1st xp2nd xpsfval syl2anc eqtr3id eqtrd eqeqan12d fveq1
    cpr fvpr0o ax-mp 3eqtr3g fvpr1o opeq12d imbitrrid sylbid dff13 mpbir2an
    fvex wrex wfn xpsfrnel simp2bi simp3bi ixpfn xpsfeq syl rspceov syl3anc
    eqtr2d rgen foov df-f1o ) BCUAZEUBELMNBCUCZUDZFUFWOWQFUEZWOWQFUGZWRWOWQ
    FUHZHLZFOZILZFOZNZXAXCNZUIZIWOPHWOPMALZQRDLZQVJZWQSZDCPABPWTXKABCDXKXHB
    SXICSUJBCEXHXIUKULUMABCDXJWQFGUNUOZXGHWOWOIXAWOSZXCWOSZUJZXEMXAUPOZQRXA
    USOZQVJZMXCUPOZQRXCUSOZQVJZNZXFXMXNXBXRXDYAXMXBXPXQQZFOZXRXMXAYCFXABCUQ
    ZURXMYDXPXQFUTZXRXPXQFVAXMXPBSXQCSYFXRNXABCVBXABCVCABCDFXPXQGVDVEVFVGXN
    XDXSXTQZFOZYAXNXCYGFXCBCUQZURXNYHXSXTFUTZYAXSXTFVAXNXSBSXTCSYJYANXCBCVB
    XCBCVCABCDFXSXTGVDVEVFVGVHYBXFXOYCYGNYBXPXSXQXTYBMXROZMYAOZXPXSMXRYAVIX
    PTSYKXPNXAUPVTXPXQTVKVLXSTSYLXSNXCUPVTXSXTTVKVLVMYBRXROZRYAOZXQXTRXRYAV
    IXQTSYMXQNXAUSVTXPXQTVNVLXTTSYNXTNXCUSVTXSXTTVNVLVMVOXMXNXAYCXCYGYEYIVH
    VPVQUMHWOWQIFVRVSWSWTXAJLKLFUTNKCWAJBWAZHWQPXLYOHWQXAWQSZMXAOZBSZRXAOZC
    SZXAYQYSFUTZNYOYPXAUBWBZYRYTBCEXAWCZWDZYPUUBYRYTUUCWEZYPUUAMYQQRYSQVJZX
    AYPYRYTUUAUUFNUUDUUEABCDFYQYSGVDVEYPUUBUUFXANEUBWPXAWFXAWGWHWKJBCKYQYSX
    AFWIWJWLJBCKHWQFWMVSWOWQFWNVS $.
  $}

  ${
    $d A k $.  $d A x $.  $d A y $.  $d B k $.  $d B x $.  $d B y $.
    $d k x $.  $d k y $.  $d x y $.
    xpsfrn.h1 $e |- F = ( x e. A , y e. B |-> { <. (/) , x >. , <. 1o , y >. }
      )
  $.
    $( A short expression for the indexed cartesian product on two indices.
       (Contributed by Mario Carneiro, 15-Aug-2015.) $)
    xpsfrn $p |- ran F = X_ k e. 2o if ( k = (/) , A , B ) $=
    ( cxp c2o cv c0 wceq cif cixp wf1o wfo crn xpsff1o f1ofo forn mp2b ) BC
    HZEIEJKLBCMNZFOUBUCFPFQUCLABCDEFGRUBUCFSUBUCFTUA $.
  $}

  ${
    $d A k $.  $d A x $.  $d A y $.  $d B k $.  $d B x $.  $d B y $.
    $d k x $.  $d k y $.  $d x y $.
    xpsff1o2.h1 $e |- F = ( x e. A , y e. B |-> { <. (/) , x >. , <. 1o , y >.
      }
  ) $.
    $( The function appearing in ~ xpsval is a bijection from the cartesian
       product to the indexed cartesian product indexed on the pair
       ` 2o = { (/) , 1o } ` .  (Contributed by Mario Carneiro,
       24-Jan-2015.) $)
    xpsff1o2 $p |- F : ( A X. B ) -1-1-onto-> ran F $=
    ( vk cxp c2o cv c0 wceq cif cixp wf1o wf1 crn xpsff1o f1of1 f1f1orn
    mp2b ) BCHZGIGJKLBCMNZEOUBUCEPUBEQEOABCDGEFRUBUCESUBUCETUA $.
  $}

  ${
    $d F r $.  $d F s $.  $d R r $.  $d R s $.  $d R x $.  $d S r $.
    $d S s $.  $d U r $.  $d U s $.  $d W x $.  $d X x $.  $d X y $.
    $d Y x $.  $d Y y $.  $d r s $.  $d r x $.  $d r y $.  $d s x $.
    $d s y $.  $d x y $.
    xpsval.h1 $e |- T = ( R Xs. S ) $.
    xpsval.h2 $e |- X = ( Base ` R ) $.
    xpsval.h3 $e |- Y = ( Base ` S ) $.
    xpsval.h4 $e |- ( ph -> R e. V ) $.
    xpsval.h5 $e |- ( ph -> S e. W ) $.
    xpsval.h6 $e |- F = ( x e. X , y e. Y |-> { <. (/) , x >. , <. 1o , y >. }
      )
  $.
    xpsval.h7 $e |- G = ( Scalar ` R ) $.
    xpsval.h8 $e |- U = ( G Xs_ { <. (/) , R >. , <. 1o , S >. } ) $.
    $( Value of the binary structure product function.  (Contributed by
       Mario Carneiro, 14-Aug-2015.)  (Revised by Jim Kingdon,
       25-Sep-2023.) $)
    xpsval $p |- ( ph -> T = ( `' F "s U ) ) $=
    ( vr v.vs cxps co ccnv cimas cvv wcel wceq elexd cv cbs cfv cop c1o cpr
    c0 cmpo csca cprds wa fveq2 eqtr4di mpoeq12 syl2an cnveqd adantr opeq2d
    simpl simpr preq12d oveq12d df-xps ovex ovmpoa syl2anc eqtrid ) AFDEUDU
    EZHUFZGUGUEZNADUHUIEUHUIVSWAUJADJQUKAEKRUKUBDEUCUHUHBUBULZUMUNZUCULZUMU
    NZCURBULUOUPCULUOUQZUSZUFZWBUTUNZURWBUOZUPWDUOZUQZVAUEZUGUEWAUDWBDUJZWD
    EUJZVBZWHVTWMGUGWPWGHWPWGBLMCWFUSZHWNWCLUJWEMUJWGWQUJWOWNWCDUMUNLWBDUMV
    COVDWOWEEUMUNMWDEUMVCPVDBWCWECLMWFVEVFSVDVGWPWMIURDUOZUPEUOZUQZVAUEGWPW
    IIWLWTVAWPWIDUTUNZIWNWIXAUJWOWBDUTVCVHTVDWPWJWRWKWSWPWBDURWNWOVJVIWPWDE
    UPWNWOVKVIVLVMUAVDVMBCUCUBVNVTGUGVOVPVQVR $.
  $}

  ${
    $d G k $.  $d R k $.  $d R x $.  $d S k $.  $d U k $.  $d W x $.
    $d X k $.  $d X x $.  $d X y $.  $d Y k $.  $d Y x $.  $d Y y $.
    $d k ph $.  $d k x $.  $d k y $.  $d x y $.
    xpsrnbas.h1 $e |- T = ( R Xs. S ) $.
    xpsrnbas.h2 $e |- X = ( Base ` R ) $.
    xpsrnbas.h3 $e |- Y = ( Base ` S ) $.
    xpsrnbas.h4 $e |- ( ph -> R e. V ) $.
    xpsrnbas.h5 $e |- ( ph -> S e. W ) $.
    xpsrnbas.h6 $e |- F = ( x e. X , y e. Y |-> { <. (/) , x >. , <. 1o , y >.
      }
  ) $.
    xpsrnbas.h7 $e |- G = ( Scalar ` R ) $.
    xpsrnbas.h8 $e |- U = ( G Xs_ { <. (/) , R >. , <. 1o , S >. } ) $.
    $( The indexed structure product that appears in ~ xpsval has the same
       base as the target of the function ` F ` .  (Contributed by Mario
       Carneiro, 15-Aug-2015.)  (Revised by Jim Kingdon, 25-Sep-2023.) $)
    xpsrnbas $p |- ( ph -> ran F = ( Base ` U ) ) $=
    ( vk cbs cfv c2o cv c0 cop c1o cpr cixp crn cvv con0 eqid wcel csca a1i
    fvexi 2on wfn fnpr2o syl2anc prdsbas2 wceq cif fvprif 3expia imp fveq2d
    wa wi ifeq12 mp2an fvif eqtr4i eqtr4di ixpeq2dva xpsfrn eqtr2d ) AGUCUD
    ZUBUEUBUFZUGDUHUIEUHUJZUDZUCUDZUKZHULZAUBWAWCIUEUMUNGUAWAUOIUMUPAIDUQTU
    SURUEUNUPAUTURADJUPZEKUPZWCUEVAQRDEJKVBVCVDAWFUBUEWBUGVEZLMVFZUKWGAUBUE
    WEWKAWBUEUPZVKZWEWJDEVFZUCUDZWKWMWDWNUCAWLWDWNVEZAWHWIWLWPVLQRWHWIWLWPD
    EWBJKVGVHVCVIVJWKWJDUCUDZEUCUDZVFZWOLWQVEMWRVEWKWSVEOPWJLWQMWRVMVNWJDEU
    CVOVPVQVRBLMCUBHSVSVQVT $.
  $}

  ${
    $d R x $.  $d W x $.  $d X x $.  $d X y $.  $d Y x $.  $d Y y $.
    $d x y $.
    xpsbas.h1 $e |- T = ( R Xs. S ) $.
    xpsbas.h2 $e |- X = ( Base ` R ) $.
    xpsbas.h3 $e |- Y = ( Base ` S ) $.
    xpsbas.h4 $e |- ( ph -> R e. V ) $.
    xpsbas.h5 $e |- ( ph -> S e. W ) $.
    $( The base set of the binary structure product.  (Contributed by Mario
       Carneiro, 15-Aug-2015.) $)
    xpsbas $p |- ( ph -> ( X X. Y ) = ( Base ` T ) ) $=
    ( vx.wal vy.tru c0 cop c1o cpr eqid cxp csca cfv cprds co cmpo ccnv crn
    cv cvv xpsval xpsrnbas wf1o wfo xpsff1o2 ax-mp f1ofo mp1i ovexd imasbas
    f1ocnv ) AGHUAZBUBUCZPBQRCQSZUDUEZDNGHOPNUIQROUIQSUFZUGZVFUHZUJANOBCDVE
    VFVCEFGHIJKLMVFTZVCTZVETZUKANOBCDVEVFVCEFGHIJKLMVIVJVKULVHVBVGUMZVHVBVG
    UNAVBVHVFUMVLNGHOVFVIUOVBVHVFVAUPVHVBVGUQURAVCVDUDUSUT $.
  $}

  ${
    $d .X. k $.  $d .X. x $.  $d .X. y $.  $d .x. k $.  $d .x. x $.
    $d .x. y $.  $d A k $.  $d A x $.  $d A y $.  $d B k $.  $d B x $.
    $d B y $.  $d C k $.  $d C x $.  $d C y $.  $d D k $.  $d D x $.
    $d D y $.  $d R k $.  $d R x $.  $d S k $.  $d U k $.  $d W x $.
    $d X k $.  $d X x $.  $d X y $.  $d Y k $.  $d Y x $.  $d Y y $.
    $d k ph $.  $d k x $.  $d k y $.  $d x y $.
    xpsaddlem.h1 $e |- T = ( R Xs. S ) $.
    xpsaddlem.h2 $e |- X = ( Base ` R ) $.
    xpsaddlem.h3 $e |- Y = ( Base ` S ) $.
    xpsaddlem.h4 $e |- ( ph -> R e. V ) $.
    xpsaddlem.h5 $e |- ( ph -> S e. W ) $.
    xpsaddlem.h6 $e |- ( ph -> A e. X ) $.
    xpsaddlem.h7 $e |- ( ph -> B e. Y ) $.
    xpsaddlem.h8 $e |- ( ph -> C e. X ) $.
    xpsaddlem.h9 $e |- ( ph -> D e. Y ) $.
    xpsaddlem.h10 $e |- ( ph -> ( A .x. C ) e. X ) $.
    xpsaddlem.h11 $e |- ( ph -> ( B .X. D ) e. Y ) $.
    xpsaddlem.h12 $e |- .x. = ( E ` R ) $.
    xpsaddlem.h13 $e |- .X. = ( E ` S ) $.
    xpsaddlem.h14 $e |- .xb = ( E ` T ) $.
    xpsaddlem.h15 $e |- F = ( x e. X , y e. Y |-> { <. (/) , x >. , <. 1o , y
      >.
  } ) $.
    xpsaddlem.h16 $e |- U = ( ( Scalar ` R ) Xs_ { <. (/) , R >. , <. 1o , S >.
      }
  ) $.
    xpsaddlem.h17 $e |- ( ( ph /\ { <. (/) , A >. , <. 1o , B >. } e. ran F /\
      {
  <. (/) , C >. , <. 1o , D >. } e. ran F ) -> ( ( `' F ` { <. (/) , A >. , <.
  1o , B >. } ) .xb ( `' F ` { <. (/) , C >. , <. 1o , D >. } ) ) = ( `' F ` (
  { <. (/) , A >. , <. 1o , B >. } ( E ` U ) { <. (/) , C >. , <. 1o , D >. } )
  ) ) $.
    xpsaddlem.h18 $e |- ( ( { <. (/) , R >. , <. 1o , S >. } Fn 2o /\ { <. (/)
      ,
  A >. , <. 1o , B >. } e. ( Base ` U ) /\ { <. (/) , C >. , <. 1o , D >. } e.
  ( Base ` U ) ) -> ( { <. (/) , A >. , <. 1o , B >. } ( E ` U ) { <. (/) , C
  >. , <. 1o , D >. } ) = ( k e. 2o |-> ( ( { <. (/) , A >. , <. 1o , B >. } `
  k ) ( E ` ( { <. (/) , R >. , <. 1o , S >. } ` k ) ) ( { <. (/) , C >. , <.
  1o , D >. } ` k ) ) ) ) $.
    $( Lemma for ~ xpsadd and ~ xpsmul .  (Contributed by Mario Carneiro,
       15-Aug-2015.) $)
    xpsaddlem $p |- ( ph -> ( <. A , B >. .xb <. C , D >. ) = <. ( A .x. C ) ,
      (
  B .X. D ) >. ) $=
    ( c0 cop c1o cpr ccnv cfv co crn wcel df-ov xpsfval syl2anc eqtr3id cxp
    wceq opelxpd wf1o wf xpsff1o2 f1of ax-mp ffvelcdmi eqeltrrd mpd3an23 wi
    syl f1ocnvfv sylancr mpd oveq12d c2o cv cmpt cif iftrue fveq2d oveq123d
    wa eqtr4di eqtr4d iffalse pm2.61i adantr simpr fvprif syl3anc mpteq2dva
    wn 3eqtr4a wfn cbs csca eqid xpsrnbas eleqtrd dffn5 sylib 3eqtr4d eqtrd
    fnpr2o 3eqtr3d ) AUTCVAVBDVAVCZQVDZVEZUTFVAVBGVAVCZYBVEZJVFZYAYDNPVEVFZ
    YBVEZCDVAZFGVAZJVFCFLVFZDGMVFZVAZAYAQVGZVHYDYNVHYFYHVNAYIQVEZYAYNAYOCDQ
    VFZYACDQVIACTVHZDUAVHZYPYAVNUGUHBTUAEQCDUPVJVKVLZAYITUAVMZVHZYOYNVHACDT
    UAUGUHVOZYTYNYIQYTYNQVPZYTYNQVQBTUAEQUPVRZYTYNQVSVTZWAWEWBZAYJQVEZYDYNA
    UUGFGQVFZYDFGQVIAFTVHZGUAVHZUUHYDVNUIUJBTUAEQFGUPVJVKVLZAYJYTVHZUUGYNVH
    AFGTUAUIUJVOZYTYNYJQUUEWAWEWBZURWCAYCYIYEYJJAYOYAVNZYCYIVNZYSAUUCUUAUUO
    UUPWDUUDUUBYTYNYIYAQWFWGWHAUUGYDVNZYEYJVNZUUKAUUCUULUUQUURWDUUDUUMYTYNY
    JYDQWFWGWHWIAYHUTYKVAVBYLVAVCZYBVEZYMAYGUUSYBAOWJOWKZYAVEZUVAYDVEZUVAUT
    HVAVBIVAVCZVEZPVEZVFZWLZOWJUVAUUSVEZWLZYGUUSAOWJUVGUVIAUVAWJVHZWQZUVAUT
    VNZCDWMZUVMFGWMZUVMHIWMZPVEZVFZUVMYKYLWMZUVGUVIUVMUVRUVSVNUVMUVRYKUVSUV
    MUVNCUVOFUVQLUVMUVQHPVELUVMUVPHPUVMHIWNWOUMWRUVMCDWNUVMFGWNWPUVMYKYLWNW
    SUVMXGZUVRYLUVSUVTUVNDUVOGUVQMUVTUVQIPVEMUVTUVPIPUVMHIWTWOUNWRUVMCDWTUV
    MFGWTWPUVMYKYLWTWSXAUVLUVBUVNUVCUVOUVFUVQUVLUVEUVPPUVLHRVHZISVHZUVKUVEU
    VPVNAUWAUVKUEXBAUWBUVKUFXBAUVKXCZHIUVARSXDXEWOUVLYQYRUVKUVBUVNVNAYQUVKU
    GXBAYRUVKUHXBUWCCDUVATUAXDXEUVLUUIUUJUVKUVCUVOVNAUUIUVKUIXBAUUJUVKUJXBU
    WCFGUVATUAXDXEWPUVLYKTVHZYLUAVHZUVKUVIUVSVNAUWDUVKUKXBAUWEUVKULXBUWCYKY
    LUVATUAXDXEXHXFAUVDWJXIZYANXJVEZVHYDUWGVHYGUVHVNAUWAUWBUWFUEUFHIRSXSVKA
    YAYNUWGUUFABEHIKNQHXKVEZRSTUAUBUCUDUEUFUPUWHXLUQXMZXNAYDYNUWGUUNUWIXNUS
    XEAUUSWJXIZUUSUVJVNAUWDUWEUWJUKULYKYLTUAXSVKOWJUUSXOXPXQWOAYMQVEZUUSVNZ
    UUTYMVNZAUWKYKYLQVFZUUSYKYLQVIAUWDUWEUWNUUSVNUKULBTUAEQYKYLUPVJVKVLAUUC
    YMYTVHUWLUWMWDUUDAYKYLTUAUKULVOYTYNYMUUSQWFWGWHXRXT $.
  $}

  ${
    $d .X. k $.  $d .X. x $.  $d .X. y $.  $d .x. k $.  $d .x. x $.
    $d .x. y $.  $d .xb a $.  $d .xb b $.  $d .xb c $.  $d .xb d $.
    $d A c $.  $d A k $.  $d A x $.  $d A y $.  $d B c $.  $d B k $.
    $d B x $.  $d B y $.  $d C c $.  $d C d $.  $d C k $.  $d C x $.
    $d C y $.  $d D c $.  $d D d $.  $d D k $.  $d D x $.  $d D y $.
    $d R c $.  $d R d $.  $d R k $.  $d R x $.  $d S c $.  $d S d $.
    $d S k $.  $d W x $.  $d X a $.  $d X b $.  $d X c $.  $d X d $.
    $d X k $.  $d X x $.  $d X y $.  $d Y a $.  $d Y b $.  $d Y c $.
    $d Y d $.  $d Y k $.  $d Y x $.  $d Y y $.  $d a b $.  $d a c $.
    $d a d $.  $d a k $.  $d a ph $.  $d a x $.  $d a y $.  $d b c $.
    $d b d $.  $d b k $.  $d b ph $.  $d b x $.  $d b y $.  $d c d $.
    $d c k $.  $d c ph $.  $d c x $.  $d c y $.  $d d k $.  $d d ph $.
    $d d x $.  $d d y $.  $d k ph $.  $d k x $.  $d k y $.  $d x y $.
    xpsadd.h1 $e |- T = ( R Xs. S ) $.
    xpsadd.h2 $e |- X = ( Base ` R ) $.
    xpsadd.h3 $e |- Y = ( Base ` S ) $.
    xpsadd.h4 $e |- ( ph -> R e. V ) $.
    xpsadd.h5 $e |- ( ph -> S e. W ) $.
    xpsadd.h6 $e |- ( ph -> A e. X ) $.
    xpsadd.h7 $e |- ( ph -> B e. Y ) $.
    xpsadd.h8 $e |- ( ph -> C e. X ) $.
    xpsadd.h9 $e |- ( ph -> D e. Y ) $.
    xpsadd.h10 $e |- ( ph -> ( A .x. C ) e. X ) $.
    xpsadd.h11 $e |- ( ph -> ( B .X. D ) e. Y ) $.
    xpsadd.h12 $e |- .x. = ( +g ` R ) $.
    xpsadd.h13 $e |- .X. = ( +g ` S ) $.
    xpsadd.h14 $e |- .xb = ( +g ` T ) $.
    $( Value of the addition operation in a binary structure product.
       (Contributed by Mario Carneiro, 15-Aug-2015.) $)
    xpsadd $p |- ( ph -> ( <. A , B >. .xb <. C , D >. ) = <. ( A .x. C ) , ( B
  .X. D ) >. ) $=
    ( vx.wal vy.tru vk vd vc va vb csca cfv c0 cop c1o cprds co cplusg cmpo
    cpr cv eqid cxp ccnv crn cvv wf1o wfo xpsff1o2 f1ocnv f1ofo syl f1ocpbl
    mp1i xpsval xpsrnbas ovexd imasaddval c2o wfn cbs wcel w3a con0 2on a1i
    fvexd simp1 simp2 simp3 prdsplusgval xpsaddlem ) AUJBCUKDEFGHIJKFUQURZU
    SFUTVAGUTVFZVBVCZULVDUJNOUKUSUJVGUTVAUKVGUTVFVEZLMNOPQRSTUAUBUCUDUEUFUG
    UHUIXBVHZXAVHZANOVIZXAHXAVDURZIXBVJZXBVKZUSBUTVACUTVFZUSDUTVAEUTVFZVLUM
    UNUOUPAXHXEXGVMZXHXEXGVNXEXHXBVMXKAUJNOUKXBXCVOXEXHXBVPVTZXHXEXGVQVRAUO
    VGUPVGUNVGUMVGXFXGXHXEXLVSAUJUKFGIXAXBWSLMNOPQRSTXCWSVHZXDWAAUJUKFGIXAX
    BWSLMNOPQRSTXCXMXDWBAWSWTVBWCXFVHZUIWDWTWEWFZXIXAWGURZWHZXJXPWHZWIZULXP
    XFWTWSXIXJWEVLWJXAXDXPVHXSFUQWMWEWJWHXSWKWLXOXQXRWNXOXQXRWOXOXQXRWPXNWQ
    WR $.
  $}

  ${
    $d .X. k $.  $d .X. x $.  $d .X. y $.  $d .x. k $.  $d .x. x $.
    $d .x. y $.  $d .xb a $.  $d .xb b $.  $d .xb c $.  $d .xb d $.
    $d A c $.  $d A k $.  $d A x $.  $d A y $.  $d B c $.  $d B k $.
    $d B x $.  $d B y $.  $d C c $.  $d C d $.  $d C k $.  $d C x $.
    $d C y $.  $d D c $.  $d D d $.  $d D k $.  $d D x $.  $d D y $.
    $d R c $.  $d R d $.  $d R k $.  $d R x $.  $d S c $.  $d S d $.
    $d S k $.  $d W x $.  $d X a $.  $d X b $.  $d X c $.  $d X d $.
    $d X k $.  $d X x $.  $d X y $.  $d Y a $.  $d Y b $.  $d Y c $.
    $d Y d $.  $d Y k $.  $d Y x $.  $d Y y $.  $d a b $.  $d a c $.
    $d a d $.  $d a k $.  $d a ph $.  $d a x $.  $d a y $.  $d b c $.
    $d b d $.  $d b k $.  $d b ph $.  $d b x $.  $d b y $.  $d c d $.
    $d c k $.  $d c ph $.  $d c x $.  $d c y $.  $d d k $.  $d d ph $.
    $d d x $.  $d d y $.  $d k ph $.  $d k x $.  $d k y $.  $d x y $.
    xpsmul.h1 $e |- T = ( R Xs. S ) $.
    xpsmul.h2 $e |- X = ( Base ` R ) $.
    xpsmul.h3 $e |- Y = ( Base ` S ) $.
    xpsmul.h4 $e |- ( ph -> R e. V ) $.
    xpsmul.h5 $e |- ( ph -> S e. W ) $.
    xpsmul.h6 $e |- ( ph -> A e. X ) $.
    xpsmul.h7 $e |- ( ph -> B e. Y ) $.
    xpsmul.h8 $e |- ( ph -> C e. X ) $.
    xpsmul.h9 $e |- ( ph -> D e. Y ) $.
    xpsmul.h10 $e |- ( ph -> ( A .x. C ) e. X ) $.
    xpsmul.h11 $e |- ( ph -> ( B .X. D ) e. Y ) $.
    xpsmul.h12 $e |- .x. = ( .r ` R ) $.
    xpsmul.h13 $e |- .X. = ( .r ` S ) $.
    xpsmul.h14 $e |- .xb = ( .r ` T ) $.
    $( Value of the multiplication operation in a binary structure product.
       (Contributed by Mario Carneiro, 15-Aug-2015.) $)
    xpsmul $p |- ( ph -> ( <. A , B >. .xb <. C , D >. ) = <. ( A .x. C ) , ( B
  .X. D ) >. ) $=
    ( vx.wal vy.tru vk vd vc va vb csca cfv c0 cop c1o cpr cprds cmulr cmpo
    co cv eqid cxp ccnv crn cvv wf1o wfo xpsff1o2 f1ocnv mp1i f1ofo f1ocpbl
    syl xpsval xpsrnbas ovexd imasmulval c2o wfn cbs wcel w3a fvexd 2on a1i
    con0 simp1 simp2 simp3 prdsmulrval xpsaddlem ) AUJBCUKDEFGHIJKFUQURZUSF
    UTVAGUTVBZVCVFZULVDUJNOUKUSUJVGUTVAUKVGUTVBVEZLMNOPQRSTUAUBUCUDUEUFUGUH
    UIXBVHZXAVHZANOVIZXAHXAVDURZIXBVJZXBVKZUSBUTVACUTVBZUSDUTVAEUTVBZVLUMUN
    UOUPAXHXEXGVMZXHXEXGVNXEXHXBVMXKAUJNOUKXBXCVOXEXHXBVPVQZXHXEXGVRVTAUOVG
    UPVGUNVGUMVGXFXGXHXEXLVSAUJUKFGIXAXBWSLMNOPQRSTXCWSVHZXDWAAUJUKFGIXAXBW
    SLMNOPQRSTXCXMXDWBAWSWTVCWCXFVHZUIWDWTWEWFZXIXAWGURZWHZXJXPWHZWIZULXPWT
    WSXFXIXJWEVLWMXAXDXPVHXSFUQWJWEWMWHXSWKWLXOXQXRWNXOXQXRWOXOXQXRWPXNWQWR
    $.
  $}

  ${
    $d R x $.  $d R y $.  $d S x $.  $d S y $.  $d W x $.  $d x y $.
    xpssca.h1 $e |- T = ( R Xs. S ) $.
    xpssca.h2 $e |- G = ( Scalar ` R ) $.
    xpssca.h3 $e |- ( ph -> R e. V ) $.
    xpssca.h4 $e |- ( ph -> S e. W ) $.
    $( Value of the scalar field of a binary structure product.  For
       concreteness, we choose the scalar field to match the left argument,
       but in most cases where this slot is meaningful both factors will
       have the same scalar field, so that it doesn't matter which factor
       is chosen.  (Contributed by Mario Carneiro, 15-Aug-2015.) $)
    xpssca $p |- ( ph -> G = ( Scalar ` T ) ) $=
    ( vx.wal vy.tru c0 cop c1o csca cfv cvv eqid cpr cprds co wcel a1i prex
    fvexi prdssca cbs cxp cv cmpo ccnv xpsval xpsrnbas wf1o xpsff1o2 f1ocnv
    crn wfo mp1i f1ofo syl ovexd imassca eqtrd ) AEENBOZPCOZUAZUBUCZQRZDQRA
    VJVIESSVJTZESUDAEBQIUGUEVISUDAVGVHUFUEUHABUIRZCUIRZUJZVJDLVMVNMNLUKOPMU
    KOUAULZUMZVKVPUSZSALMBCDVJVPEFGVMVNHVMTZVNTZJKVPTZIVLUNALMBCDVJVPEFGVMV
    NHVSVTJKWAIVLUOAVRVOVQUPZVRVOVQUTVOVRVPUPWBALVMVNMVPWAUQVOVRVPURVAVRVOV
    QVBVCAEVIUBVDVKTVEVF $.
  $}

  ${
    $d .X. k $.  $d .X. x $.  $d .X. y $.  $d .x. k $.  $d .x. x $.
    $d .x. y $.  $d .xb a $.  $d .xb b $.  $d .xb c $.  $d A a $.
    $d A k $.  $d A x $.  $d A y $.  $d B a $.  $d B c $.  $d B k $.
    $d B x $.  $d B y $.  $d C a $.  $d C c $.  $d C k $.  $d C x $.
    $d C y $.  $d G a $.  $d G c $.  $d G k $.  $d K a $.  $d K b $.
    $d K c $.  $d R a $.  $d R c $.  $d R k $.  $d R x $.  $d R y $.
    $d S a $.  $d S c $.  $d S k $.  $d S x $.  $d S y $.  $d W x $.
    $d X a $.  $d X b $.  $d X c $.  $d X x $.  $d X y $.  $d Y a $.
    $d Y b $.  $d Y c $.  $d Y x $.  $d Y y $.  $d a b $.  $d a c $.
    $d a k $.  $d a ph $.  $d a x $.  $d a y $.  $d b c $.  $d b k $.
    $d b ph $.  $d b x $.  $d b y $.  $d c k $.  $d c ph $.  $d c x $.
    $d c y $.  $d k ph $.  $d k x $.  $d k y $.  $d x y $.
    xpsvsca.h1 $e |- T = ( R Xs. S ) $.
    xpsvsca.h2 $e |- G = ( Scalar ` R ) $.
    xpsvsca.h3 $e |- ( ph -> R e. V ) $.
    xpsvsca.h4 $e |- ( ph -> S e. W ) $.
    xpsvsca.h5 $e |- X = ( Base ` R ) $.
    xpsvsca.h6 $e |- Y = ( Base ` S ) $.
    xpsvsca.h7 $e |- K = ( Base ` G ) $.
    xpsvsca.h8 $e |- .x. = ( .s ` R ) $.
    xpsvsca.h9 $e |- .X. = ( .s ` S ) $.
    xpsvsca.h10 $e |- .xb = ( .s ` T ) $.
    xpsvsca.h11 $e |- ( ph -> A e. K ) $.
    xpsvsca.h12 $e |- ( ph -> B e. X ) $.
    xpsvsca.h13 $e |- ( ph -> C e. Y ) $.
    xpsvsca.h14 $e |- ( ph -> ( A .x. B ) e. X ) $.
    xpsvsca.h15 $e |- ( ph -> ( A .X. C ) e. Y ) $.
    $( Value of the scalar multiplication function in a binary structure
       product.  (Contributed by Mario Carneiro, 15-Aug-2015.) $)
    xpsvsca $p |- ( ph -> ( A .xb <. B , C >. ) = <. ( A .x. B ) , ( A .X. C )
      >.
  ) $=
    ( vx.wal vy.tru vc va vb vk c0 cop c1o cpr cv cmpo ccnv cfv cprds cvsca
    co wcel crn wceq df-ov eqid xpsfval syl2anc eqtr3id cxp opelxpd wf1o wf
    xpsff1o2 f1of ax-mp ffvelcdmi syl eqeltrrd cvv xpsval xpsrnbas wfo mp1i
    f1ocnv f1ofo ovexd csca wtru fvexi a1i prex mptru f1ovscpbl imasvscaval
    prdssca mpd3an23 f1ocnvfv sylancr mpd oveq2d c2o cmpt cif iftrue fveq2d
    wi wa eqtr4di eqidd oveq123d eqtr4d iffalse pm2.61i adantr simpr fvprif
    wn syl3anc 3eqtr4a mpteq2dva cbs con0 2on wfn eleqtrd prdsvscaval dffn5
    fnpr2o sylib 3eqtr4d eqtrd 3eqtr3d ) ABURCUSUTDUSVAZULOPUMURULVBUSUTUMV
    BUSVAVCZVDZVEZGVHZBUUAKUREUSZUTFUSZVAZVFVHZVGVEZVHZUUCVEZBCDUSZGVHBCIVH
    ZBDJVHZUSZABLVIUUAUUBVJZVIUUEUULVKUGAUUMUUBVEZUUAUUQAUURCDUUBVHZUUACDUU
    BVLACOVIZDPVIZUUSUUAVKUHUIULOPUMUUBCDUUBVMZVNVOVPZAUUMOPVQZVIZUURUUQVIA
    CDOPUHUIVRZUVDUUQUUMUUBUVDUUQUUBVSZUVDUUQUUBVTULOPUMUUBUVBWAZUVDUUQUUBW
    BWCWDWEWFZAUVDUUIGUUJHUUCKLUUQBUUAWGUNUOUPAULUMEFHUUIUUBKMNOPQUAUBSTUVB
    RUUIVMZWHAULUMEFHUUIUUBKMNOPQUAUBSTUVBRUVJWIZAUUQUVDUUCVSZUUQUVDUUCWJUV
    GUVLAUVHUVDUUQUUBWLWKZUUQUVDUUCWMWEAKUUHVFWNKUUIWOVEVKWPUUIUUHKWGWGUVJK
    WGVIZWPKEWORWQZWRUUHWGVIWPUUFUUGWSWRXCWTUCUUJVMZUFAUOVBUPVBUNVBUUJUUCLU
    UQUVDUVMXAXBXDAUUDUUMBGAUURUUAVKZUUDUUMVKZUVCAUVGUVEUVQUVRXNUVHUVFUVDUU
    QUUMUUAUUBXEXFXGXHAUULURUUNUSUTUUOUSVAZUUCVEZUUPAUUKUVSUUCAUQXIBUQVBZUU
    AVEZUWAUUHVEZVGVEZVHZXJUQXIUWAUVSVEZXJZUUKUVSAUQXIUWEUWFAUWAXIVIZXOZBUW
    AURVKZCDXKZUWJEFXKZVGVEZVHZUWJUUNUUOXKZUWEUWFUWJUWNUWOVKUWJUWNUUNUWOUWJ
    BBUWKCUWMIUWJUWMEVGVEIUWJUWLEVGUWJEFXLXMUDXPUWJBXQUWJCDXLXRUWJUUNUUOXLX
    SUWJYEZUWNUUOUWOUWPBBUWKDUWMJUWPUWMFVGVEJUWPUWLFVGUWJEFXTXMUEXPUWPBXQUW
    JCDXTXRUWJUUNUUOXTXSYAUWIBBUWBUWKUWDUWMUWIUWCUWLVGUWIEMVIZFNVIZUWHUWCUW
    LVKAUWQUWHSYBAUWRUWHTYBAUWHYCZEFUWAMNYDYFXMUWIBXQUWIUUTUVAUWHUWBUWKVKAU
    UTUWHUHYBAUVAUWHUIYBUWSCDUWAOPYDYFXRUWIUUNOVIZUUOPVIZUWHUWFUWOVKAUWTUWH
    UJYBAUXAUWHUKYBUWSUUNUUOUWAOPYDYFYGYHAUQUUIYIVEZUUHKUUJBUUAXILWGYJUUIUV
    JUXBVMUVPUCUVNAUVOWRXIYJVIAYKWRAUWQUWRUUHXIYLSTEFMNYPVOUGAUUAUUQUXBUVIU
    VKYMYNAUVSXIYLZUVSUWGVKAUWTUXAUXCUJUKUUNUUOOPYPVOUQXIUVSYOYQYRXMAUUPUUB
    VEZUVSVKZUVTUUPVKZAUXDUUNUUOUUBVHZUVSUUNUUOUUBVLAUWTUXAUXGUVSVKUJUKULOP
    UMUUBUUNUUOUVBVNVOVPAUVGUUPUVDVIUXEUXFXNUVHAUUNUUOOPUJUKVRUVDUUQUUPUVSU
    UBXEXFXGYSYT $.
  $}

  ${
    $d R x $.  $d W x $.  $d X x $.  $d X y $.  $d Y x $.  $d Y y $.
    $d x y $.
    xpsless.h1 $e |- T = ( R Xs. S ) $.
    xpsless.h2 $e |- X = ( Base ` R ) $.
    xpsless.h3 $e |- Y = ( Base ` S ) $.
    xpsless.h4 $e |- ( ph -> R e. V ) $.
    xpsless.h5 $e |- ( ph -> S e. W ) $.
    xpsless.h6 $e |- .<_ = ( le ` T ) $.
    $( Closure of the ordering in a binary structure product.  (Contributed
       by Mario Carneiro, 15-Aug-2015.) $)
    xpsless $p |- ( ph -> .<_ C_ ( ( X X. Y ) X. ( X X. Y ) ) ) $=
    ( vx.wal vy.tru c0 cop eqid cxp csca cfv c1o cpr cprds co cmpo ccnv crn
    cv cvv xpsval xpsrnbas wf1o wfo xpsff1o2 f1ocnv mp1i f1ofo syl imasless
    ovexd ) AHIUAZBUBUCZRBSUDCSUEZUFUGZDPHIQRPUKSUDQUKSUEUHZUIZEVHUJZULAPQB
    CDVGVHVEFGHIJKLMNVHTZVETZVGTZUMAPQBCDVGVHVEFGHIJKLMNVKVLVMUNAVJVDVIUOZV
    JVDVIUPVDVJVHUOVNAPHIQVHVKUQVDVJVHURUSVJVDVIUTVAAVEVFUFVCOVB $.
  $}

  ${
    $d .<_ c $.  $d .<_ d $.  $d A c $.  $d A d $.  $d A k $.  $d A x $.
    $d A y $.  $d B c $.  $d B d $.  $d B k $.  $d B x $.  $d B y $.
    $d C d $.  $d C k $.  $d C x $.  $d C y $.  $d D d $.  $d D k $.
    $d D x $.  $d D y $.  $d R a $.  $d R b $.  $d R c $.  $d R d $.
    $d R k $.  $d R x $.  $d S a $.  $d S b $.  $d S c $.  $d S d $.
    $d S k $.  $d W x $.  $d X a $.  $d X b $.  $d X c $.  $d X d $.
    $d X x $.  $d X y $.  $d Y a $.  $d Y b $.  $d Y c $.  $d Y d $.
    $d Y x $.  $d Y y $.  $d a b $.  $d a c $.  $d a d $.  $d a k $.
    $d a ph $.  $d a x $.  $d a y $.  $d b c $.  $d b d $.  $d b k $.
    $d b ph $.  $d b x $.  $d b y $.  $d c d $.  $d c k $.  $d c ph $.
    $d c x $.  $d c y $.  $d d k $.  $d d ph $.  $d d x $.  $d d y $.
    $d k ph $.  $d k x $.  $d k y $.  $d x y $.
    xpsle.h1 $e |- T = ( R Xs. S ) $.
    xpsle.h2 $e |- X = ( Base ` R ) $.
    xpsle.h3 $e |- Y = ( Base ` S ) $.
    xpsle.h4 $e |- ( ph -> R e. V ) $.
    xpsle.h5 $e |- ( ph -> S e. W ) $.
    xpsle.h6 $e |- .<_ = ( le ` T ) $.
    xpsle.h7 $e |- M = ( le ` R ) $.
    xpsle.h8 $e |- N = ( le ` S ) $.
    xpsle.h9 $e |- ( ph -> A e. X ) $.
    xpsle.h10 $e |- ( ph -> B e. Y ) $.
    xpsle.h11 $e |- ( ph -> C e. X ) $.
    xpsle.h12 $e |- ( ph -> D e. Y ) $.
    $( Value of the ordering in a binary structure product.  (Contributed
       by Mario Carneiro, 20-Aug-2015.) $)
    xpsle $p |- ( ph -> ( <. A , B >. .<_ <. C , D >. <-> ( A M C /\ B N D ) )
      )
  $=
    ( vx.wal vy.tru va vb vc vd vk c0 cop c1o cpr cv cmpo ccnv cfv wbr csca
    cprds co cple wa crn wcel wb df-ov wceq xpsfval syl2anc eqtr3id opelxpd
    eqid cxp wf1o wf xpsff1o2 f1of ax-mp ffvelcdmi eqeltrrd xpsval xpsrnbas
    syl cvv wfo f1ocnv f1ofo ovexd f1olecpbl imasleval mpd3an23 wi f1ocnvfv
    mp1i sylancr mpd breq12d c2o wral cbs con0 fvexd 2on a1i fnpr2o eleqtrd
    wfn prdsleval df2o3 raleqi 0ex fveq2 2fveq3 breq123d ralpr bitri fvpr0o
    1oex fveq2d eqtr4di fvpr1o anbi12d bitrid bitrd 3bitr3d ) AUOBUPUQCUPUR
    ZUHNOUIUOUHUSUPUQUIUSUPURUTZVAZVBZUODUPUQEUPURZYNVBZIVCZYLYPFVDVBZUOFUP
    UQGUPURZVEVFZVGVBZVCZBCUPZDEUPZIVCBDJVCZCEKVCZVHZAYLYMVIZVJYPUUIVJYRUUC
    VKAUUDYMVBZYLUUIAUUJBCYMVFZYLBCYMVLABNVJZCOVJZUUKYLVMUDUEUHNOUIYMBCYMVR
    ZVNVOVPZAUUDNOVSZVJZUUJUUIVJABCNOUDUEVQZUUPUUIUUDYMUUPUUIYMVTZUUPUUIYMW
    AUHNOUIYMUUNWBZUUPUUIYMWCWDZWEWIWFZAUUEYMVBZYPUUIAUVCDEYMVFZYPDEYMVLADN
    VJZEOVJZUVDYPVMUFUGUHNOUIYMDEUUNVNVOVPZAUUEUUPVJZUVCUUIVJADENOUFUGVQZUU
    PUUIUUEYMUVAWEWIWFZAUUPUUAHYNIUUBUUIYLYPWJUJUKULUMAUHUIFGHUUAYMYSLMNOPQ
    RSTUUNYSVRZUUAVRZWGAUHUIFGHUUAYMYSLMNOPQRSTUUNUVKUVLWHZAUUIUUPYNVTZUUIU
    UPYNWKUUSUVNAUUTUUPUUIYMWLWTZUUIUUPYNWMWIAYSYTVEWNUAUUBVRZAUJUSUKUSULUS
    UMUSYNUUBUUIUUPUVOWOWPWQAYOUUDYQUUEIAUUJYLVMZYOUUDVMZUUOAUUSUUQUVQUVRWR
    UUTUURUUPUUIUUDYLYMWSXAXBAUVCYPVMZYQUUEVMZUVGAUUSUVHUVSUVTWRUUTUVIUUPUU
    IUUEYPYMWSXAXBXCAUUCUNUSZYLVBZUWAYPVBZUWAYTVBVGVBZVCZUNXDXEZUUHAUNUUAXF
    VBZYTYSYLYPXDUUBWJXGUUAUVLUWGVRAFVDXHXDXGVJAXIXJAFLVJZGMVJZYTXDXMSTFGLM
    XKVOAYLUUIUWGUVBUVMXLAYPUUIUWGUVJUVMXLUVPXNUWFUOYLVBZUOYPVBZUOYTVBZVGVB
    ZVCZUQYLVBZUQYPVBZUQYTVBZVGVBZVCZVHZAUUHUWFUWEUNUOUQURZXEUWTUWEUNXDUXAX
    OXPUWEUWNUWSUNUOUQXQYDUWAUOVMUWBUWJUWCUWKUWDUWMUWAUOYLXRUWAUOVGYTXSUWAU
    OYPXRXTUWAUQVMUWBUWOUWCUWPUWDUWRUWAUQYLXRUWAUQVGYTXSUWAUQYPXRXTYAYBAUWN
    UUFUWSUUGAUWJBUWKDUWMJAUULUWJBVMUDBCNYCWIAUWMFVGVBJAUWLFVGAUWHUWLFVMSFG
    LYCWIYEUBYFAUVEUWKDVMUFDENYCWIXTAUWOCUWPEUWRKAUUMUWOCVMUEBCOYGWIAUWRGVG
    VBKAUWQGVGAUWIUWQGVMTFGMYGWIYEUCYFAUVFUWPEVMUGDEOYGWIXTYHYIYJYK $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Hereditarily finite structures
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend class notation with the set of structures whose components
       are hereditarily finite. $)
    chfstruct $a class HFStruct $.
  $}

  ${
    $( Extend class notation to include ordering on structures whose range
       is hereditarily finite. $)
    clthfstruct $a class <HFStruct $.
  $}

  ${
    $( Define the class of extensible structures whose components are all
       hereditarily finite.  We will call these "HFStructs".  Ideally, an
       HFStruct would itself be a hereditarily finite set, but this is not
       possible because the domain of a structure is, in the current
       formulation, a subset of ` NN ` .  To get around this, we adjust the
       domain to be a subset of ` _om ` , obtaining the "converted form"
       ` ( F o. ( # |`` _om ) ) ` of an HFStruct ` F ` .  This is indeed
       hereditarily finite by ~ hfstructhf .  Also, unlike general
       extensible structures, we do not allow ` (/) ` to be a member of an
       HFStruct.  This restriction gives us the property that two HFStructs
       are equal if and only if their converted forms are equal
       ( ~ hfstructcan ).  The motivation for introducing this concept is
       to provide a general way of choosing a canonical representative of a
       class of finite structures.  See df-finfld for an example of this
       idea.  (Contributed by Eric Schmidt, 29-Sep-2026.) $)
    df-hfstruct $a |- HFStruct = ( dom Struct i^i ~P ( _V X. HF ) ) $.
  $}

  ${
    $d f g $.  $d f h $.  $d g h $.
    $( Define a well ordering on HFStructs.  The exact definition is not
       important.  Any explicit definition of a well ordering would do.
       The definition we have chosen makes proving ~ hfstructwe easier.
       (Contributed by Eric Schmidt, 24-Oct-2026.) $)
    df-lthfstruct $a |- <HFStruct = { <. f , g >. | ( ( h e. HFStruct |-> (
  ackBij ` ( h o. ( # |` _om ) ) ) ) ` f ) _E ( ( h e. HFStruct |-> ( ackBij `
  ( h o. ( # |` _om ) ) ) ) ` g ) } $.
  $}

  ${
    $d F x $.
    $( An HFStruct is an extensible structure.  (Contributed by Eric
       Schmidt, 29-Sep-2026.) $)
    hfstructstruct $p |- ( F e. HFStruct -> E. x F Struct x ) $=
    ( chfstruct wcel cdm cv wbr wex cvv chf cxp cpw cin elinel1 df-hfstruct
    cstr eleq2s eldmg ibi syl ) BCDBPEZDZBAFPGAHZUBBUAIJKLZMCBUAUDNOQUBUCBP
    AUARST $.
  $}

  ${
    $d F x $.
    $( An HFStruct is a function.  (Contributed by Eric Schmidt,
       29-Sep-2026.) $)
    hfstructfun $p |- ( F e. HFStruct -> Fun F ) $=
    ( vx.wal chfstruct wcel ccnv wfun cv cstr wbr hfstructstruct structfung
    wex exlimiv syl wrel wb cvv chf cxp wss cdm cpw cin elinel2 df-hfstruct
    elpwid eleq2s relxp relss mpisyl wceq dfrel2 biimpi funeqd mpbid ) ACDZ
    AEEZFZAFZUPABGZHIZBLURBAJVAURBAUTKMNUPAOZURUSPUPAQRSZTZVCOVBVDAHUAZVCUB
    ZUCZCAVGDAVCAVEVFUDUFUEUGQRUHAVCUIUJVBUQAVBUQAUKAULUMUNNUO $.
  $}

  ${
    $d F x $.  $d G x $.
    $( Two HFStructs are equal if and only if their converted forms are
       equal.  (Contributed by Eric Schmidt, 29-Sep-2026.) $)
    hfstructcan $p |- ( ( F e. HFStruct /\ G e. HFStruct ) -> ( ( F o. ( # |`
      _om
  ) ) = ( G o. ( # |` _om ) ) <-> F = G ) ) $=
    ( vx.wal chfstruct wcel wa com wfun hashomf1o hfstructfun funrel adantr
    cn0 wrel syl cdm wss cstr wbr wex chash cres wf1o f1ofun hfstructstruct
    mp1i crn cv cn dmstructnn nnssnn0 sstrdi wf1 wceq dff1o5 mpbi sseqtrrdi
    simpri exlimiv adantl cocan2g ) ADEZBDEZFZUAGUBZABGMVEUCZVEHVDIGMVEUDUF
    VBANZVCVBAHVGAJAKOLVBAPZVEUGZQZVCVBACUHZRSZCTVJCAUEVLVJCVLVHMVIVLVHUIMA
    VKUJUKULGMVEUMZVIMUNZVFVMVNFIGMVEUOUPURZUQUSOLVCBNZVBVCBHVPBJBKOUTVCBPZ
    VIQZVBVCBVKRSZCTVRCBUEVSVRCVSVQMVIVSVQUIMBVKUJUKULVOUQUSOUTVA $.
  $}

  ${
    $( Conditions that imply that ` F ` is an HFStruct.  (Contributed by
       Eric Schmidt, 29-Sep-2026.) $)
    ishfstruct $p |- ( ( F Struct X /\ Rel F /\ ran F C_ HF ) -> F e. HFStruct
      )
  $=
    ( cstr wbr wrel crn chf wss w3a cdm cvv cxp cpw chfstruct wcel brstruct
    cin releldmi 3ad2ant1 structex relssdmrn 3ad2ant2 ssv xpss12 mpan sstrd
    3ad2ant3 elpwd elind df-hfstruct eleqtrrdi ) ABCDZAEZAFZGHZIZACJZKGLZMZ
    QNUPUQUSAULUMAUQOUOABCPRSUPAURKULUMAKOUOABTSUPAAJZUNLZURUMULAVAHUOAUAUB
    UOULVAURHZUMUTKHUOVBUTUCUTKUNGUDUEUGUFUHUIUJUK $.
  $}

  ${
    $( The range of an HFStruct consists of hereditarily finite sets.
       (Contributed by Eric Schmidt, 29-Sep-2026.) $)
    rnhfstructsshf $p |- ( F e. HFStruct -> ran F C_ HF ) $=
    ( chfstruct wcel crn cvv chf cxp wss cdm cpw elinel2 elpwid df-hfstruct
    cstr cin eleq2s rnss syl rnxpss sstrdi ) ABCZADZEFGZDZFUAAUCHZUBUDHUEAN
    IZUCJZOZBAUHCAUCAUFUGKLMPAUCQREFST $.
  $}

  ${
    $d F x $.
    $( The range of an HFStruct is a hereditarily finite set.  (Contributed
       by Eric Schmidt, 29-Sep-2026.) $)
    rnhfstructhf $p |- ( F e. HFStruct -> ran F e. HF ) $=
    ( vx.wal chfstruct crn cfn chf wss cv wbr wex hfstructstruct rnstructfi
    wcel cstr exlimiv syl rnhfstructsshf elhf3 sylanbrc ) ACMZADZEMZUAFGUAF
    MTABHZNIZBJUBBAKUDUBBAUCLOPAQUARS $.
  $}

  ${
    $d F x $.
    $( A converted HFStruct is a hereditarily finite set.  (Contributed by
       Eric Schmidt, 29-Sep-2026.) $)
    hfstructhf $p |- ( F e. HFStruct -> ( F o. ( # |` _om ) ) e. HF ) $=
    ( chfstruct wcel chash com cres ccom cdm chf crn cfn wss ccnv cima dmco
    vx.wal wfun cn0 wa sylancr wfo wf1o hashomf1o dff1o3 mpbi simpri cv wbr
    cstr wex hfstructstruct dmstructfi exlimiv syl imafi eqeltrid dmhashres
    dmcoss sseqtri omsshf sstri elhf3 sylanblrc rncoss rnhfstructhf wrel wb
    hfsshf relco hfrel ax-mp sylanbrc ) ABCZADEFZGZHZICZVOJZICZVOICZVMVPKCV
    PILVQVMVPVNMZAHZNZKAVNOVMWAQZWBKCZWCKCERVNUAZWDERVNUBWFWDSUCERVNUDUEUFV
    MAPUGZUIUHZPUJWEPAUKWHWEPAWGULUMUNWAWBUOTUPVPEIVPVNHEAVNUREUQUSUTVAVPVB
    VCVMVRAJZLWIICVSAVNVDAVEVRWIVHTVOVFVTVQVSSVGAVNVIVOVJVKVL $.
  $}

  ${
    $d f g $.  $d f h $.  $d g h $.
    $( The relation ` <HFStruct ` is a well ordering of the class of
       HFStructs.  (Contributed by Eric Schmidt, 24-Oct-2026.) $)
    hfstructwe $p |- <HFStruct We HFStruct $=
    ( vh cbvex4vw.vf cbvex4vw.vg chfstruct com ccom cackbij cfv wf1 cep wwe
    cv clthfstruct wcel wral wceq wi chf hfstructhf ax-mp chash cres weq wf
    cmpt wf1o ackbij3 f1of ffvelcdmi syl rgen wa f1of1 f1veqaeq mpan syl2an
    hfstructcan sylibd rgen2 eqid coeq1 fveq2d f1mpt mpbir2an df-lthfstruct
    word ordom ordwe f1we mp2 ) DEADALZUAEUBZFZGHZUEZIZEJKZDMKVPVNENZADOVNB
    LZVLFZGHZPZABUCZQZBDOADOVRADVKDNZVMRNZVRVKSZREVMGREGUFZREGUDUGREGUHTUIU
    JUKWDADDBWEVSDNZULWBVMVTPZWCWEWFVTRNZWBWJQZWIWGVSSREGIZWFWKULWLWHWMUGRE
    GUMTREVMVTGUNUOUPVKVSUQURUSADEBVNWAVOVOUTWCVMVTGVKVSVLVAVBVCVDEVFVQVGEV
    HTBDECMJVOBCAVEVIVJ $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Moore spaces
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    $( The class of Moore systems. $)
    cmre $a class Moore $.
  $}

  ${
    $( The class function generating Moore closures. $)
    cmrc $a class mrCls $.
  $}

  ${
    $( ` mrInd ` is a class function which takes a Moore system to its set
       of independent sets. $)
    cmri $a class mrInd $.
  $}

  ${
    $( The class of algebraic closure (Moore) systems. $)
    cacs $a class ACS $.
  $}

  ${
    $d c s $.  $d c x $.  $d s x $.
    $( Define a _Moore collection_, which is a family of subsets of a base
       set which preserve arbitrary intersection.  Elements of a Moore
       collection are termed _closed_; Moore collections generalize the
       notion of closedness from topologies ( ~ cldmre ) and vector spaces
       ( ~ lssmre ) to the most general setting in which such concepts make
       sense.  Definition of Moore collection of sets in [Schechter] p. 78.
       A Moore collection may also be called a _closure system_ (Section
       0.6 in [Gratzer] p. 23.)  The name _Moore collection_ is after
       Eliakim Hastings Moore, who discussed these systems in Part I of
       [Moore] p. 53 to 76.

       See ~ ismre , ~ mresspw , ~ mre1cl and ~ mreintcl for the major
       properties of a Moore collection.  Note that a Moore collection
       uniquely determines its base set ( ~ mreuni ); as such the disjoint
       union of all Moore collections is sometimes considered as
       ` U. ran Moore ` , justified by ~ mreunirn .  (Contributed by Stefan
       O'Rear, 30-Jan-2015.)  (Revised by David Moews, 1-May-2017.) $)
    df-mre $a |- Moore = ( x e. _V |-> { c e. ~P ~P x | ( x e. c /\ A. s e. ~P
      c
  ( s =/= (/) -> |^| s e. c ) ) } ) $.
  $}

  ${
    $d c s $.  $d c x $.  $d s x $.
    $( Define the _Moore closure_ of a generating set, which is the
       smallest closed set containing all generating elements.  Definition
       of Moore closure in [Schechter] p. 79.  This generalizes topological
       closure ( ~ mrccls ) and linear span ( ~ mrclsp ).

       A Moore closure operation ` N ` is (1) extensive, i.e.,
       ` x C_ ( N `` x ) ` for all subsets ` x ` of the base set
       ( ~ mrcssid ), (2) isotone, i.e., ` x C_ y ` implies that
       ` ( N `` x ) C_ ( N `` y ) ` for all subsets ` x ` and ` y ` of the
       base set ( ~ mrcss ), and (3) idempotent, i.e.,
       ` ( N `` ( N `` x ) ) = ( N `` x ) ` for all subsets ` x ` of the
       base set ( ~ mrcidm .)  Operators satisfying these three properties
       are in bijective correspondence with Moore collections, so these
       properties may be used to give an alternate characterization of a
       Moore collection by providing a closure operation ` N ` on the set
       of subsets of a given base set which satisfies (1), (2), and (3);
       the closed sets can be recovered as those sets which equal their
       closures (Section 4.5 in [Schechter] p. 82.)  (Contributed by Stefan
       O'Rear, 31-Jan-2015.)  (Revised by David Moews, 1-May-2017.) $)
    df-mrc $a |- mrCls = ( c e. U. ran Moore |-> ( x e. ~P U. c |-> |^| { s e.
      c
  | x C_ s } ) ) $.
  $}

  ${
    $d c s $.  $d c x $.  $d s x $.
    $( In a Moore system, a set is _independent_ if no element of the set
       is in the closure of the set with the element removed (Section 0.6
       in [Gratzer] p. 27; Definition 4.1.1 in [FaureFrolicher] p. 83.)
       ` mrInd ` is a class function which takes a Moore system to its set
       of independent sets.  (Contributed by David Moews, 1-May-2017.) $)
    df-mri $a |- mrInd = ( c e. U. ran Moore |-> { s e. ~P U. c | A. x e. s -.
      x
  e. ( ( mrCls ` c ) ` ( s \ { x } ) ) } ) $.
  $}

  ${
    $d c f $.  $d c s $.  $d c x $.  $d f s $.  $d f x $.  $d s x $.
    $( An important subclass of Moore systems are those which can be
       interpreted as closure under some collection of operators of finite
       arity (the collection itself is not required to be finite).  These
       are termed _algebraic closure systems_; similar to definition (A) of
       an algebraic closure system in [Schechter] p. 84, but to avoid the
       complexity of an arbitrary mixed collection of functions of various
       arities (especially if the axiom of infinity ~ omex is to be
       avoided), we consider a single function defined on finite sets
       instead.  (Contributed by Stefan O'Rear, 2-Apr-2015.) $)
    df-acs $a |- ACS = ( x e. _V |-> { c e. ( Moore ` x ) | E. f ( f : ~P x -->
  ~P x /\ A. s e. ~P x ( s e. c <-> U. ( f " ( ~P s i^i Fin ) ) C_ s ) ) } ) $.
  $}

  ${
    $d C c $.  $d C s $.  $d C x $.  $d X c $.  $d X s $.  $d X x $.
    $d c s $.  $d c x $.  $d s x $.
    $( Property of being a Moore collection on some base set.  (Contributed
       by Stefan O'Rear, 30-Jan-2015.) $)
    ismre $p |- ( C e. ( Moore ` X ) <-> ( C C_ ~P X /\ X e. C /\ A. s e. ~P C
      (
  s =/= (/) -> |^| s e. C ) ) ) $=
    ( vc vx.wal cmre cfv wcel cvv cv wi wral wa crab wceq pweq anbi1d eleq2
    cpw wb wss wne cint w3a elfvex elex 3ad2ant2 wel pweqd rabeqbidv df-mre
    c0 eleq1 vpwex pwex rabex fvmpt3i eleq2d imbi2d raleqbidv anbi12d elrab
    a1i pwexg elpw2g syl 3anass bitr4di 3bitrd pm5.21nii ) BCFGZHZCIHZBCSZU
    AZCBHZAJZULUBZVQUCZBHZKZABSZLZUDZBCFUEVPVOVMWCCBUFUGVMVLBCDJZHZVRVSWEHZ
    KZAWESZLZMZDVNSZNZHZBWLHZVPWCMZMZWDVMVKWMBECEDUHZWJMZDEJZSZSZNWMIFWTCOZ
    WSWKDXBWLXCXAVNWTCPUIXCWRWFWJWTCWEUMQUJEADUKWSDXBXAEUNUOUPUQURWNWQTVMWK
    WPDBWLWEBOZWFVPWJWCWEBCRXDWHWAAWIWBWEBPXDWGVTVRWEBVSRUSUTVAVBVCVMWQVOWP
    MWDVMWOVOWPVMVNIHWOVOTCIVDBVNIVEVFQVOVPWCVGVHVIVJ $.
  $}

  ${
    $d c s $.  $d c x $.  $d s x $.
    $( The Moore collection generator is a well-behaved function.  Analogue
       for Moore collections of ~ fntopon for topologies.  (Contributed by
       Stefan O'Rear, 30-Jan-2015.) $)
    fnmre $p |- Moore Fn _V $=
    ( vx.wal vc v.vs cvv wel cv c0 wne cint wcel wi wral wa crab cmre vpwex
    cpw pwex rabex df-mre fnmpti ) ADABECFZGHUBIBFZJKCUCQLMZBAFQZQZNOUDBUFU
    EAPRSACBTUA $.
  $}

  ${
    $d C s $.  $d X s $.
    $( A Moore collection is a subset of the power of the base set; each
       closed subset of the system is actually a subset of the base.
       (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    mresspw $p |- ( C e. ( Moore ` X ) -> C C_ ~P X ) $=
    ( v.vs cmre cfv wcel cpw wss cv c0 wne cint wi wral ismre simp1bi ) ABD
    EFABGHBAFCIZJKQLAFMCAGNCABOP $.
  $}

  ${
    $( A Moore-closed subset is a subset.  (Contributed by Stefan O'Rear,
       31-Jan-2015.) $)
    mress $p |- ( ( C e. ( Moore ` X ) /\ S e. C ) -> S C_ X ) $=
    ( cmre cfv wcel wa cpw mresspw sselda elpwid ) ACDEFZBAFGBCLACHBACIJK
    $.
  $}

  ${
    $d C s $.  $d X s $.
    $( In any Moore collection the base set is closed.  (Contributed by
       Stefan O'Rear, 30-Jan-2015.) $)
    mre1cl $p |- ( C e. ( Moore ` X ) -> X e. C ) $=
    ( v.vs cmre cfv wcel cpw wss cv c0 wne cint wi wral ismre simp2bi ) ABD
    EFABGHBAFCIZJKQLAFMCAGNCABOP $.
  $}

  ${
    $d C s $.  $d S s $.  $d X s $.
    $( A nonempty collection of closed sets has a closed intersection.
       (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    mreintcl $p |- ( ( C e. ( Moore ` X ) /\ S C_ C /\ S =/= (/) ) -> |^| S e.
      C
  ) $=
    ( v.vs cmre cfv wcel wss c0 wne w3a cpw cv cint wi wral biimpar 3adant3
    elpw2g ismre simp3bi 3ad2ant1 simp3 neeq1 eleq1d imbi12d rspcva syl3anc
    wceq inteq 3impia ) ACEFZGZBAHZBIJZKBALZGZDMZIJZURNZAGZOZDUPPZUOBNZAGZU
    MUNUQUOUMUQUNBAULSQRUMUNVCUOUMACLHCAGVCDACTUAUBUMUNUOUCUQVCUOVEVBUOVEOD
    BUPURBUIZUSUOVAVEURBIUDVFUTVDAURBUJUEUFUGUKUH $.
  $}

  ${
    $d C s $.  $d C y $.  $d I s $.  $d I y $.  $d S s $.  $d X s $.
    $d X y $.  $d s y $.
    $( A nonempty indexed intersection of closed sets is closed.
       (Contributed by Stefan O'Rear, 1-Feb-2015.) $)
    mreiincl $p |- ( ( C e. ( Moore ` X ) /\ I =/= (/) /\ A. y e. I S e. C ) ->
  |^|_ y e. I S e. C ) $=
    ( v.vs cmre cfv wcel c0 wne wral w3a ciin cv wceq wrex cab 3ad2ant3 wex
    cint dfiin2g wss simp1 uniiunlem ibi wi nfra1 nfre1 nfab nfcv nfne nfim
    rsp com12 elisset rspe syl5 rexcom4 imbitrdi syld abn0 imbitrrdi exlimi
    n0 ex sylbi imp 3adant1 mreintcl syl3anc eqeltrd ) BEGHIZDJKZCBIZADLZMZ
    ADCNZFOCPZADQZFRZUAZBVPVMVRWBPVNADCFBUBSVQVMWABUCZWAJKZWBBIVMVNVPUDVPVM
    WCVNVPWCADCFBBUEUFSVNVPWDVMVNVPWDVNAODIZATVPWDUGZADVEWEWFAVPWDAVOADUHAW
    AJVTAFVSADUIUJAJUKULUMWEVPVTFTZWDWEVPVOWGVPWEVOVOADUNUOWEVOVSFTZADQZWGV
    OWHWEWIFCBUPWEWHWIWHADUQVFURVSADFUSUTVAVTFVBVCVDVGVHVIBWAEVJVKVL $.
  $}

  ${
    $( The relative intersection of a set of closed sets is closed.
       (Contributed by Stefan O'Rear, 3-Apr-2015.) $)
    mrerintcl $p |- ( ( C e. ( Moore ` X ) /\ S C_ C ) -> ( X i^i |^| S ) e. C
      )
  $=
    ( cmre cfv wcel wss wa cint cin c0 rint0 adantl mre1cl ad2antrr eqeltrd
    wceq wne w3a cpw simp2 mresspw 3ad2ant1 sstrd rintn0 syl2anc pm2.61dane
    simp3 mreintcl 3expa ) ACDEFZBAGZHZCBIZJZAFZBKUMBKQZHUOCAUQUOCQUMCBLMUK
    CAFULUQACNOPUKULBKRZUPUKULURSZUOUNAUSBCTZGURUOUNQUSBAUTUKULURUAUKULAUTG
    URACUBUCUDUKULURUHCBUEUFABCUIPUJUG $.
  $}

  ${
    $d C y $.  $d I y $.  $d X y $.
    $( The relative intersection of a family of closed sets is closed.
       (Contributed by Stefan O'Rear, 3-Apr-2015.) $)
    mreriincl $p |- ( ( C e. ( Moore ` X ) /\ A. y e. I S e. C ) -> ( X i^i
      |^|_
  y e. I S ) e. C ) $=
    ( cmre cfv wcel wral wa ciin cin c0 wceq adantl mre1cl ad2antrr eqeltrd
    riin0 wne wss mress ex ralimdv riinn0 sylan simpll simpr simplr syl3anc
    imp mreiincl pm2.61dane ) BEFGHZCBHZADIZJZEADCKZLZBHDMUQDMNZJUSEBUTUSEN
    UQAECDSOUNEBHUPUTBEPQRUQDMTZJZUSURBUQCEUAZADIZVAUSURNUNUPVDUNUOVCADUNUO
    VCBCEUBUCUDUKAECDUEUFVBUNVAUPURBHUNUPVAUGUQVAUHUNUPVAUIABCDEULUJRUM $.
  $}

  ${
    $( Two closed sets have a closed intersection.  (Contributed by Stefan
       O'Rear, 30-Jan-2015.) $)
    mreincl $p |- ( ( C e. ( Moore ` X ) /\ A e. C /\ B e. C ) -> ( A i^i B )
      e.
  C ) $=
    ( cmre cfv wcel w3a cpr cint cin wceq intprg 3adant1 wss c0 simp1 prssi
    wne prnzg 3ad2ant2 mreintcl syl3anc eqeltrrd ) CDEFGZACGZBCGZHZABIZJZAB
    KZCUFUGUJUKLUEABCCMNUHUEUICOZUIPSZUJCGUEUFUGQUFUGULUEABCRNUFUEUMUGABCTU
    ACUIDUBUCUD $.
  $}

  ${
    $( Since the entire base set of a Moore collection is the greatest
       element of it, the base set can be recovered from a Moore collection
       by set union.  (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    mreuni $p |- ( C e. ( Moore ` X ) -> U. C = X ) $=
    ( cmre cfv wcel cpw wss cuni wceq mre1cl mresspw elpwuni biimpa syl2anc
    ) ABCDEBAEZABFGZAHBIZABJABKOPQABLMN $.
  $}

  ${
    $d C x $.
    $( Two ways to express the notion of being a Moore collection on an
       unspecified base.  (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    mreunirn $p |- ( C e. U. ran Moore <-> C e. ( Moore ` U. C ) ) $=
    ( vx.wal cmre crn cuni wcel cfv cv cvv wrex wfn wb fnmre fnunirn mreuni
    ax-mp fveq2d eleq2d ibir rexlimivw sylbi fvssunirn sseli impbii ) ACDEZ
    FZAAEZCGZFZUFABHZCGZFZBIJZUICIKUFUMLMBACINPULUIBIULUIULUHUKAULUGUJCAUJO
    QRSTUAUHUEACUGUBUCUD $.
  $}

  ${
    $d C s $.  $d X s $.  $d ph s $.
    ismred.h1 $e |- ( ph -> C C_ ~P X ) $.
    ismred.h2 $e |- ( ph -> X e. C ) $.
    ismred.h3 $e |- ( ( ph /\ s C_ C /\ s =/= (/) ) -> |^| s e. C ) $.
    $( Properties that determine a Moore collection.  (Contributed by
       Stefan O'Rear, 30-Jan-2015.) $)
    ismred $p |- ( ph -> C e. ( Moore ` X ) ) $=
    ( cpw wss wcel cv c0 wne cint wi wral cmre cfv velpw 3expia ralrimiva
    sylan2b ismre syl3anbrc ) ACDHIDCJBKZLMZUENCJZOZBCHZPCDQRJEFAUHBUIUEUIJ
    AUECIZUHBCSAUJUFUGGTUBUABCDUCUD $.
  $}

  ${
    $d C s $.  $d X s $.  $d ph s $.
    ismred2.h1 $e |- ( ph -> C C_ ~P X ) $.
    ismred2.h2 $e |- ( ( ph /\ s C_ C ) -> ( X i^i |^| s ) e. C ) $.
    $( Properties that determine a Moore collection, using restricted
       intersection.  (Contributed by Stefan O'Rear, 3-Apr-2015.) $)
    ismred2 $p |- ( ph -> C e. ( Moore ` X ) ) $=
    ( c0 cint cin wceq eqid rint0 ax-mp wss wcel 0ss cv wa wi 0ex eqeltrrid
    sseq1 anbi2d inteq ineq2d eleq1d imbi12d vtocl mpan2 wne simp2 3ad2ant1
    w3a cpw sstrd simp3 rintn0 syl2anc 3adant3 eqeltrrd ismred ) ABCDEADDGH
    ZIZCGGJVCDJGKDGLMAGCNZVCCOZCPABQZCNZRZDVFHZIZCOZSAVDRZVESBGTVFGJZVHVLVK
    VEVMVGVDAVFGCUBUCVMVJVCCVMVIVBDVFGUDUEUFUGFUHUIUAAVGVFGUJZUMZVJVICVOVFD
    UNZNVNVJVIJVOVFCVPAVGVNUKAVGCVPNVNEULUOAVGVNUPDVFUQURAVGVKVNFUSUTVA $.
  $}

  ${
    $d V a $.  $d V b $.  $d V c $.  $d X a $.  $d X b $.  $d X c $.
    $d a b $.  $d a c $.  $d b c $.
    $( The Moore collections of subsets of a space, viewed as a kind of
       subset of the power set, form a Moore collection in their own right
       on the power set.  (Contributed by Stefan O'Rear, 30-Jan-2015.) $)
    mremre $p |- ( X e. V -> ( Moore ` X ) e. ( Moore ` ~P X ) ) $=
    ( va vb vc wcel cpw wss cv mresspw c0 wne w3a wb 3ad2ant1 mpbird ismred
    cint wa sselda cmre cfv velpw sylibr ssriv a1i ssidd pwidg cuni 3adant1
    intssuni2 unipw sseqtrdi elpw2g wel wex n0 intss1 adantl simpr sstrd ex
    syl exlimdv biimtrid 3impia simp2 mre1cl ralrimiva elintg simp12 simpl2
    wral simpl3 mreintcl syl3anc cvv intex sylbi 3ad2ant3 ) BAFZCBUAUBZBGZW
    BWCGZHWACWBWDCIZWBFWEWCHZWEWDFWEBJCWCUCUDUEUFWACWCBWAWCUGBAUHWAWFWEKLZM
    ZWERZWCFZWIBHZWHWIWCUIZBWFWGWIWLHWAWEWCUKUJBULUMWAWFWJWKNWGWIBAUNOPQWAW
    EWBHZWGMZDWIBWAWMWGWIWCHZWGDCUOZDUPWAWMSZWODWEUQWQWPWODWQWPWOWQWPSZWIDI
    ZWCWPWIWSHWQWSWEURUSWRWSWBFZWSWCHWQWEWBWSWAWMUTTWSBJVCVAVBVDVEVFWNBWIFZ
    BWSFZDWEVMZWNXBDWEWNWPSWTXBWNWEWBWSWAWMWGVGTWSBVHVCVIWAWMXAXCNWGDBWEAVJ
    OPWNWSWIHZWSKLZMZWSRZWIFZXGEIZFZEWEVMZXFXJEWEXFECUOZSZXIWBFWSXIHXEXJXFW
    EWBXIWAWMWGXDXEVKTXMWSWIXIWNXDXEXLVLXLWIXIHXFXIWEURUSVAWNXDXEXLVNXIWSBV
    OVPVIXEWNXHXKNZXDXEXGVQFXNWSVREXGWEVQVJVSVTPQQ $.
  $}

  ${
    $d A x $.  $d C x $.  $d X x $.
    $( The subcollection of a closed set system below a given closed set is
       itself a closed set system.  (Contributed by Stefan O'Rear,
       9-Mar-2015.) $)
    submre $p |- ( ( C e. ( Moore ` X ) /\ A e. C ) -> ( C i^i ~P A ) e. (
      Moore
  ` A ) ) $=
    ( vx.wal cmre cfv wcel wa cpw cin wss inss2 a1i simpr pwidg adantl sstr
    elind mpan2 3ad2ant2 cv c0 wne cint simp1l inss1 simp3 mreintcl syl3anc
    w3a cuni intssuni2 syl2anc unipw sseqtrdi elpw2g 3ad2ant1 mpbird ismred
    wb ) BCEFGZABGZHZDBAIZJZAVEVDKZVCBVDLZMVCBVDAVAVBNVBAVDGVAABOPRVCDUAZVE
    KZVHUBUCZUJZBVDVHUDZVKVAVHBKZVJVLBGVAVBVIVJUEVIVCVMVJVIVEBKVMBVDUFVHVEB
    QSTVCVIVJUGZBVHCUHUIVKVLVDGZVLAKZVKVLVDUKZAVKVHVDKZVJVLVQKVIVCVRVJVIVFV
    RVGVHVEVDQSTVNVHVDULUMAUNUOVCVIVOVPUTZVJVBVSVAVLABUPPUQURRUS $.
  $}

  ${
    $d x y $.
    $( The ordering of the extended real number structure.  (Contributed by
       Mario Carneiro, 21-Aug-2015.) $)
    xrsle $p |- <_ = ( le ` RR*s ) $=
    ( vx.wal vy.tru cle cvv wcel cxrs cple cfv wceq cxr cxp xrex xpex ssexi
    lerelxr cv wbr cxne cxad co cif cmpo cxmu cordt df-xrs odrngle ax-mp )
    CDECFGHICJJKJJLLMONJAJJBAPZBPZCQUIUHRSTUHUIRSTUAUBSUCCUDHCDFABUEUFUG $.
  $}

  ${
    $( The "less than or equal to" relation in the extended real numbers.
       (Contributed by Thierry Arnoux, 14-Mar-2018.) $)
    xrge0le $p |- <_ = ( le ` ( RR*s |`s ( 0 [,] +oo ) ) ) $=
    ( cc0 cpnf cicc cvv wcel cle cxrs cress cple cfv wceq ovex xrsle ressle
    co eqid ax-mp ) ABCOZDEFGRHOZIJKABCLRGFDSSPMNQ $.
  $}

  ${
    $d x y $.
    $( The base set of the extended real number structure.  (Contributed by
       Mario Carneiro, 21-Aug-2015.) $)
    xrsbas $p |- RR* = ( Base ` RR*s ) $=
    ( vx.wal vy.tru cxr cvv wcel cxrs cbs cfv wceq xrex cv cle cxne cxad co
    wbr cif cmpo cxmu cordt df-xrs odrngbas ax-mp ) CDECFGHIJCACCBAKZBKZLPU
    EUDMNOUDUEMNOQRNSLTHLDFABUAUBUC $.
  $}

  ${
    $( The base of the extended nonnegative real numbers.  (Contributed by
       Thierry Arnoux, 30-Jan-2017.) $)
    xrge0base $p |- ( 0 [,] +oo ) = ( Base ` ( RR*s |`s ( 0 [,] +oo ) ) ) $=
    ( cc0 cpnf cicc co cxr cin cxrs cress cbs cfv wss wceq iccssxr mpbi cvv
    dfss2 wcel ovex eqid xrsbas ressbas ax-mp eqtr3i ) ABCDZEFZUDGUDHDZIJZU
    DEKUEUDLABMUDEPNUDOQUEUGLABCRUDEUFOGUFSTUAUBUC $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Moore closures
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( The union of a collection of closed sets is a subset.  (Contributed
       by Zhi Wang, 29-Sep-2024.) $)
    mreuniss $p |- ( ( C e. ( Moore ` X ) /\ S C_ C ) -> U. S C_ X ) $=
    ( cmre cfv wcel wss wa cuni uniss adantl wceq mreuni adantr sseqtrd ) A
    CDEFZBAGZHBIZAIZCQRSGPBAJKPSCLQACMNO $.
  $}

  ${
    $d C s $.  $d C x $.  $d X s $.  $d X x $.  $d s x $.
    $( The domain and codomain of the function expression for Moore
       closures.  (Contributed by Stefan O'Rear, 31-Jan-2015.) $)
    mrcflem $p |- ( C e. ( Moore ` X ) -> ( x e. ~P X |-> |^| { s e. C | x C_ s
      }
  ) : ~P X --> C ) $=
    ( cmre cfv wcel cpw cv wss crab wa c0 wne simpl ssrab2 a1i sseq2 mre1cl
    cint adantr elpwi adantl elrabd ne0d mreintcl syl3anc fmpttd ) CDEFGZAD
    HZAIZBIZJZBCKZTZCUIUKUJGZLZUIUNCJZUNMNUOCGUIUPOURUQUMBCPQUQUNDUQUMUKDJZ
    BDCULDUKRUIDCGUPCDSUAUPUSUIUKDUBUCUDUECUNDUFUGUH $.
  $}

  ${
    $d c s $.  $d c x $.  $d s x $.
    $( Moore-closure is a well-behaved function.  (Contributed by Stefan
       O'Rear, 1-Feb-2015.) $)
    fnmrc $p |- mrCls Fn U. ran Moore $=
    ( vx.wal vc v.vs cuni cpw wss crab cint cmpt cvv wcel cmrc cmre crn wfn
    cv df-mrc fnmpt cfv mreunirn cxp mrcflem fssxp syl vuniex pwex vex xpex
    wf ssexg sylancl sylbi mprg ) ABPZDZEZAPCPFCUNGHIZJKZLMNDZOBUSBUSUQLJAC
    BQRUNUSKUNUOMSKZURUNTUTUQUPUNUAZFZVAJKURUTUPUNUQUIVBACUNUOUBUPUNUQUCUDU
    PUNUOBUEUFBUGUHUQVAJUJUKULUM $.
  $}

  ${
    $d C c $.  $d C s $.  $d C x $.  $d F c $.  $d F s $.  $d F x $.
    $d X c $.  $d X s $.  $d X x $.  $d c s $.  $d c x $.  $d s x $.
    mrcfval.h1 $e |- F = ( mrCls ` C ) $.
    $( Value of the function expression for the Moore closure.
       (Contributed by Stefan O'Rear, 31-Jan-2015.) $)
    mrcfval $p |- ( C e. ( Moore ` X ) -> F = ( x e. ~P X |-> |^| { s e. C | x
      C_
  s } ) ) $=
    ( vc cmre cfv wcel cmrc cpw cv wss crab cint cmpt cuni wceq cvv crn cxp
    fvssunirn sseli unieq pweqd inteqd mpteq12dv df-mrc wf mreunirn mrcflem
    rabeq sylbi fssxp syl vuniex pwex vex xpex ssexg sylancl fvmpt3 mpteq1d
    mreuni eqtrd eqtrid ) CEHIZJZDCKIZAELZAMBMNZBCOZPZQZFVIVJACRZLZVNQZVOVI
    CHUARZJVJVRSVHVSCHEUCUDGCAGMZRZLZVLBVTOZPZQZVRVSKTVTCSZAWBWDVQVNWFWAVPV
    TCUEUFWFWCVMVLBVTCUMUGUHABGUIVTVSJZWEWBVTUBZNZWHTJWETJWGWBVTWEUJZWIWGVT
    WAHIJWJVTUKABVTWAULUNWBVTWEUOUPWBVTWAGUQURGUSUTWEWHTVAVBVCUPVIAVQVKVNVI
    VPECEVEUFVDVFVG $.
  $}

  ${
    $d C s $.  $d C x $.  $d F s $.  $d F x $.  $d X s $.  $d X x $.
    $d s x $.
    mrcf.h1 $e |- F = ( mrCls ` C ) $.
    $( The Moore closure is a function mapping arbitrary subsets to closed
       sets.  (Contributed by Stefan O'Rear, 31-Jan-2015.) $)
    mrcf $p |- ( C e. ( Moore ` X ) -> F : ~P X --> C ) $=
    ( vx.wal v.vs cmre cfv wcel cpw wf crab cint cmpt mrcflem mrcfval feq1d
    cv wss mpbird ) ACGHIZCJZABKUBAEUBERFRSFALMNZKEFACOUAUBABUCEFABCDPQT $.
  $}

  ${
    $d C s $.  $d C x $.  $d F s $.  $d F x $.  $d U s $.  $d U x $.
    $d X s $.  $d X x $.  $d s x $.
    mrcval.h1 $e |- F = ( mrCls ` C ) $.
    $( Evaluation of the Moore closure of a set.  (Contributed by Stefan
       O'Rear, 31-Jan-2015.)  (Proof shortened by Fan Zheng,
       6-Jun-2016.) $)
    mrcval $p |- ( ( C e. ( Moore ` X ) /\ U C_ X ) -> ( F ` U ) = |^| { s e. C
      |
  U C_ s } ) $=
    ( vx.wal cmre cfv wcel wss wa cv crab cint cpw cvv cmpt wceq adantr syl
    mrcfval sseq1 rabbidv inteqd adantl wb mre1cl elpw2g c0 wne sseq2 simpr
    biimpar elrabd ne0d intex sylib fvmptd ) BEHIJZCEKZLZGCGMZAMZKZABNZOZCV
    DKZABNZOZEPZDQUTDGVKVGRSVAGABDEFUBTVCCSZVGVJSVBVLVFVIVLVEVHABVCCVDUCUDU
    EUFUTCVKJZVAUTEBJZVMVAUGBEUHZCEBUIUAUNVBVIUJUKVJQJVBVIEVBVHVAAEBVDECULU
    TVNVAVOTUTVAUMUOUPVIUQURUS $.
  $}

  ${
    mrccl.h1 $e |- F = ( mrCls ` C ) $.
    $( The Moore closure of a set is a closed set.  (Contributed by Stefan
       O'Rear, 31-Jan-2015.) $)
    mrccl $p |- ( ( C e. ( Moore ` X ) /\ U C_ X ) -> ( F ` U ) e. C ) $=
    ( cmre cfv wcel wss wa cpw wf adantr wb mre1cl elpw2g biimpar ffvelcdmd
    mrcf syl ) ADFGHZBDIZJDKZABCUAUCACLUBACDESMUABUCHZUBUADAHUDUBNADOBDAPTQ
    R $.
  $}

  ${
    mrcsncl.h1 $e |- F = ( mrCls ` C ) $.
    $( The Moore closure of a singleton is a closed set.  (Contributed by
       Stefan O'Rear, 31-Jan-2015.) $)
    mrcsncl $p |- ( ( C e. ( Moore ` X ) /\ U e. X ) -> ( F ` { U } ) e. C ) $=
    ( wcel cmre cfv csn wss snssi mrccl sylan2 ) BDFADGHFBIZDJNCHAFBDKANCDE
    LM $.
  $}

  ${
    $d C s $.  $d F s $.  $d U s $.  $d X s $.
    mrcid.h1 $e |- F = ( mrCls ` C ) $.
    $( The closure of a closed set is itself.  (Contributed by Stefan
       O'Rear, 31-Jan-2015.) $)
    mrcid $p |- ( ( C e. ( Moore ` X ) /\ U e. C ) -> ( F ` U ) = U ) $=
    ( v.vs cmre cfv wcel wa wss crab cint mress mrcval syldan intmin adantl
    cv wceq eqtrd ) ADGHIZBAIZJBCHZBFSKFALMZBUBUCBDKUDUETABDNFABCDEOPUCUEBT
    UBFBAQRUA $.
  $}

  ${
    mrcssv.h1 $e |- F = ( mrCls ` C ) $.
    $( The closure of a set is a subset of the base.  (Contributed by
       Stefan O'Rear, 31-Jan-2015.) $)
    mrcssv $p |- ( C e. ( Moore ` X ) -> ( F ` U ) C_ X ) $=
    ( cmre cfv wcel crn cuni fvssunirn cpw wf wss mrcf uniss mreuni sseqtrd
    frn 3syl sstrid ) ADFGHZBCGCIZJZDCBKUBUDAJZDUBDLZACMUCANUDUENACDEOUFACS
    UCAPTADQRUA $.
  $}

  ${
    mrcidb.h1 $e |- F = ( mrCls ` C ) $.
    $( A set is closed iff it is equal to its closure.  (Contributed by
       Stefan O'Rear, 31-Jan-2015.) $)
    mrcidb $p |- ( C e. ( Moore ` X ) -> ( U e. C <-> ( F ` U ) = U ) ) $=
    ( cmre cfv wcel wceq mrcid wa simpr mrcssv adantr eqsstrrd mrccl syldan
    wss eqeltrrd impbida ) ADFGHZBAHBCGZBIZABCDEJUAUCKZUBBAUAUCLZUAUCBDRUBA
    HUDBUBDUEUAUBDRUCABCDEMNOABCDEPQST $.
  $}

  ${
    $d C s $.  $d F s $.  $d U s $.  $d V s $.  $d X s $.
    mrcss.h1 $e |- F = ( mrCls ` C ) $.
    $( Closure preserves subset ordering.  (Contributed by Stefan O'Rear,
       31-Jan-2015.) $)
    mrcss $p |- ( ( C e. ( Moore ` X ) /\ U C_ V /\ V C_ X ) -> ( F ` U ) C_ (
      F
  ` V ) ) $=
    ( v.vs cmre cfv wcel wss w3a cv crab cint wi sstr2 adantr wceq mrcval
    ss2rabdv intss syl 3ad2ant2 simp1 sstr 3adant1 syl2anc 3adant2 3sstr4d
    ) AEHIJZBDKZDEKZLZBGMZKZGANZOZDUOKZGANZOZBCIZDCIZULUKURVAKZUMULUTUQKVDU
    LUSUPGAULUSUPPUOAJBDUOQRUAUTUQUBUCUDUNUKBEKZVBURSUKULUMUEULUMVEUKBDEUFU
    GGABCEFTUHUKUMVCVASULGADCEFTUIUJ $.
  $}

  ${
    $d C s $.  $d F s $.  $d U s $.  $d X s $.
    mrcssid.h1 $e |- F = ( mrCls ` C ) $.
    $( The closure of a set is a superset.  (Contributed by Stefan O'Rear,
       31-Jan-2015.) $)
    mrcssid $p |- ( ( C e. ( Moore ` X ) /\ U C_ X ) -> U C_ ( F ` U ) ) $=
    ( v.vs cmre cfv wcel wss wa cv crab cint ssintub mrcval sseqtrrid ) ADG
    HIBDJKBFLJFAMNBBCHFBAOFABCDEPQ $.
  $}

  ${
    mrcidb2.h1 $e |- F = ( mrCls ` C ) $.
    $( A set is closed iff it contains its closure.  (Contributed by Stefan
       O'Rear, 2-Apr-2015.) $)
    mrcidb2 $p |- ( ( C e. ( Moore ` X ) /\ U C_ X ) -> ( U e. C <-> ( F ` U )
      C_
  U ) ) $=
    ( cmre cfv wcel wss wa wceq mrcidb adantr eqss mrcssid biantrud bitr4id
    wb bitrd ) ADFGHZBDIZJZBAHZBCGZBKZUDBIZTUCUERUAABCDELMUBUEUFBUDIZJUFUDB
    NUBUGUFABCDEOPQS $.
  $}

  ${
    mrcidm.h1 $e |- F = ( mrCls ` C ) $.
    $( The closure operation is idempotent.  (Contributed by Stefan O'Rear,
       31-Jan-2015.) $)
    mrcidm $p |- ( ( C e. ( Moore ` X ) /\ U C_ X ) -> ( F ` ( F ` U ) ) = ( F
      `
  U ) ) $=
    ( cmre cfv wcel wss wceq mrccl mrcid syldan ) ADFGHBDIBCGZAHNCGNJABCDEK
    ANCDELM $.
  $}

  ${
    mrcsscl.h1 $e |- F = ( mrCls ` C ) $.
    $( The closure is the minimal closed set; any closed set which contains
       the generators is a superset of the closure.  (Contributed by Stefan
       O'Rear, 31-Jan-2015.) $)
    mrcsscl $p |- ( ( C e. ( Moore ` X ) /\ U C_ V /\ V e. C ) -> ( F ` U ) C_
      V
  ) $=
    ( cmre cfv wcel wss w3a mress 3adant2 mrcss syld3an3 wceq mrcid sseqtrd
    ) AEGHIZBDJZDAIZKBCHZDCHZDSTUADEJZUBUCJSUAUDTADELMABCDEFNOSUAUCDPTADCEF
    QMR $.
  $}

  ${
    $d C s $.  $d C x $.  $d F s $.  $d F x $.  $d U s $.  $d U x $.
    $d X s $.  $d X x $.  $d s x $.
    mrcuni.h1 $e |- F = ( mrCls ` C ) $.
    $( Idempotence of closure under a general union.  (Contributed by
       Stefan O'Rear, 31-Jan-2015.) $)
    mrcuni $p |- ( ( C e. ( Moore ` X ) /\ U C_ ~P X ) -> ( F ` U. U ) = ( F `
      U.
  ( F " U ) ) ) $=
    ( v.vs vx.wal cfv wcel wss wa cuni cv wral syl2anc adantr unissb sylibr
    mrcss syl3anc cmre cpw cima simpl simpll ssel2 adantll mrcssid wfun cdm
    elpwid wi mrcf ffund sseq2d biimpar funfvima2 imp elssuni syl ralrimiva
    fdmd sstrd mrcssv ralrimivw wfn ffnd sseq1 ralima mpbird adantl sspwuni
    wb sylan bilani wceq mrcidm sseqtrd eqssd ) ADUAHIZBDUBZJZKZBLZCHZCBUCZ
    LZCHZWCVTWDWGJZWGDJZWEWHJVTWBUDZWCFMZWGJZFBNWIWCWMFBWCWLBIZKZWLWLCHZWGW
    OVTWLDJZWLWPJVTWBWNUEWBWNWQVTWBWNKWLDBWAWLUFUKUGAWLCDEUHOWOWPWFIZWPWGJW
    CWNWRWCCUIZBCUJZJZWNWRULVTWSWBVTWAACACDEUMZUNPVTXAWBVTWTWABVTWAACXBVBUO
    UPBWLCUQOURWPWFUSUTVCVAFBWGQRWCWQFWFNZWJWCXCGMZCHZDJZGBNZWCXFGBVTXFWBAX
    DCDEVDPVEVTCWAVFZWBXCXGVMVTWAACXBVGZWQXFFWABGCWLXEDVHVIVNVJFWFDQRAWDCWG
    DESTWCWHWECHZWEWCVTWGWEJZWEDJZWHXJJWKWCWLWEJZFWFNZXKWCXNXEWEJZGBNZWCXOG
    BWCXDBIZKVTXDWDJZWDDJZXOVTWBXQUEXQXRWCXDBUSVKWCXSXQWBXSVTBDVLVOZPAXDCWD
    DESTVAVTXHWBXNXPVMXIXMXOFWABGCWLXEWEVHVIVNVJFWFWEQRVTXLWBAWDCDEVDPAWGCW
    EDESTWCVTXSXJWEVPWKXTAWDCDEVQOVRVS $.
  $}

  ${
    mrcun.h1 $e |- F = ( mrCls ` C ) $.
    $( Idempotence of closure under a pair union.  (Contributed by Stefan
       O'Rear, 31-Jan-2015.) $)
    mrcun $p |- ( ( C e. ( Moore ` X ) /\ U C_ X /\ V C_ X ) -> ( F ` ( U u. V
      )
  ) = ( F ` ( ( F ` U ) u. ( F ` V ) ) ) ) $=
    ( cfv wcel wss cpr cuni cun wceq elpw2g syl biimpar syl2anc fveq2d fvex
    wb cmre w3a cima cpw simp1 mre1cl 3adant3 3adant2 prssd mrcuni wfn mrcf
    uniprg ffnd 3ad2ant1 fnimapr syl3anc unieqd unipr eqtrdi 3eqtr3d ) AEUA
    GHZBEIZDEIZUBZBDJZKZCGZCVFUCZKZCGZBDLZCGBCGZDCGZLZCGVEVBVFEUDZIVHVKMVBV
    CVDUEVEBDVPVBVCBVPHZVDVBVQVCVBEAHZVQVCTAEUFZBEANOPUGZVBVDDVPHZVCVBWAVDV
    BVRWAVDTVSDEANOPUHZUIAVFCEFUJQVEVGVLCVEVQWAVGVLMVTWBBDVPVPUMQRVEVJVOCVE
    VJVMVNJZKVOVEVIWCVECVPUKZVQWAVIWCMVBVCWDVDVBVPACACEFULUNUOVTWBVPBDCUPUQ
    URVMVNBCSDCSUSUTRVA $.
  $}

  ${
    mrcssvd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrcssvd.h2 $e |- N = ( mrCls ` A ) $.
    $( The Moore closure of a set is a subset of the base.  Deduction form
       of ~ mrcssv .  (Contributed by David Moews, 1-May-2017.) $)
    mrcssvd $p |- ( ph -> ( N ` B ) C_ X ) $=
    ( cmre cfv wcel wss mrcssv syl ) ABEHIJCDIEKFBCDEGLM $.
  $}

  ${
    mrcssd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrcssd.h2 $e |- N = ( mrCls ` A ) $.
    mrcssd.h3 $e |- ( ph -> U C_ V ) $.
    mrcssd.h4 $e |- ( ph -> V C_ X ) $.
    $( Moore closure preserves subset ordering.  Deduction form of
       ~ mrcss .  (Contributed by David Moews, 1-May-2017.) $)
    mrcssd $p |- ( ph -> ( N ` U ) C_ ( N ` V ) ) $=
    ( cmre cfv wcel wss mrcss syl3anc ) ABFKLMCENEFNCDLEDLNGIJBCDEFHOP $.
  $}

  ${
    mrcssidd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrcssidd.h2 $e |- N = ( mrCls ` A ) $.
    mrcssidd.h3 $e |- ( ph -> U C_ X ) $.
    $( A set is contained in its Moore closure.  Deduction form of
       ~ mrcssid .  (Contributed by David Moews, 1-May-2017.) $)
    mrcssidd $p |- ( ph -> U C_ ( N ` U ) ) $=
    ( cmre cfv wcel wss mrcssid syl2anc ) ABEIJKCELCCDJLFHBCDEGMN $.
  $}

  ${
    mrcidmd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrcidmd.h2 $e |- N = ( mrCls ` A ) $.
    mrcidmd.h3 $e |- ( ph -> U C_ X ) $.
    $( Moore closure is idempotent.  Deduction form of ~ mrcidm .
       (Contributed by David Moews, 1-May-2017.) $)
    mrcidmd $p |- ( ph -> ( N ` ( N ` U ) ) = ( N ` U ) ) $=
    ( cmre cfv wcel wss wceq mrcidm syl2anc ) ABEIJKCELCDJZDJPMFHBCDEGNO $.
  $}

  ${
    mressmrcd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mressmrcd.h2 $e |- N = ( mrCls ` A ) $.
    mressmrcd.h3 $e |- ( ph -> S C_ ( N ` T ) ) $.
    mressmrcd.h4 $e |- ( ph -> T C_ S ) $.
    $( In a Moore system, if a set is between another set and its closure,
       the two sets have the same closure.  Deduction form.  (Contributed
       by David Moews, 1-May-2017.) $)
    mressmrcd $p |- ( ph -> ( N ` S ) = ( N ` T ) ) $=
    ( cfv mrcssvd mrcssd sstrd mrcidmd sseqtrd eqssd ) ACEKZDEKZARSEKSABCES
    FGHIABDEFGHLZMABDEFGHADCFJACSFITNZNOPABDECFGHJUAMQ $.
  $}

  ${
    submrc.h1 $e |- F = ( mrCls ` C ) $.
    submrc.h2 $e |- G = ( mrCls ` ( C i^i ~P D ) ) $.
    $( In a closure system which is cut off above some level, closures
       below that level act as normal.  (Contributed by Stefan O'Rear,
       9-Mar-2015.) $)
    submrc $p |- ( ( C e. ( Moore ` X ) /\ D e. C /\ U C_ D ) -> ( G ` U ) = (
      F
  ` U ) ) $=
    ( cmre cfv wcel wss w3a 3adant3 mrcssidd mrccl syl2anc mrcsscl syl3anc
    cpw submre simp1 simp3 mress sstrd 3com23 fvex elpw sylibr elind elin1d
    cin eqssd ) AFIJKZBAKZCBLZMZCEJZCDJZUQABTZULZBIJKZCUSLUSVAKURUSLUNUOVBU
    PBAFUANZUQACDFUNUOUPUBZGUQCBFUNUOUPUCZUNUOBFLUPABFUDNUEZOUQAUTUSUQUNCFL
    USAKVDVFACDFGPQUQUSBLZUSUTKUNUPUOVGACDBFGRUFUSBCDUGUHUIUJVACEUSBHRSUQUN
    CURLURAKUSURLVDUQVACEBVCHVEOUQAUTURUQVBUPURVAKVCVEVACEBHPQUKACDURFGRSUM
    $.
  $}

  ${
    mrieqvlemd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrieqvlemd.h2 $e |- N = ( mrCls ` A ) $.
    mrieqvlemd.h3 $e |- ( ph -> S C_ X ) $.
    mrieqvlemd.h4 $e |- ( ph -> Y e. S ) $.
    $( In a Moore system, if ` Y ` is a member of ` S ` , ` ( S \ { Y } ) `
       and ` S ` have the same closure if and only if ` Y ` is in the
       closure of ` ( S \ { Y } ) ` .  Used in the proof of ~ mrieqvd and
       ~ mrieqv2d .  Deduction form.  (Contributed by David Moews,
       1-May-2017.) $)
    mrieqvlemd $p |- ( ph -> ( Y e. ( N ` ( S \ { Y } ) ) <-> ( N ` ( S \ { Y }
      )
  ) = ( N ` S ) ) ) $=
    ( csn cdif cfv wcel wceq wa adantr cun mrcssidd simpr cmre wss ssdifssd
    undif1 eqsstrrid unssad difssd mressmrcd eqcomd sseldd eleqtrrd impbida
    snssd unssd ) AFCFKZLZDMZNZUQCDMZOZAURPZUSUQVABCUPDEABEUAMNURGQZHVACUOU
    QVACUORUPUORUQCUOUDVAUPUOUQVABUPDEVBHVACEUOACEUBURIQUCSVAFUQAURTUMUNUEU
    FVACUOUGUHUIAUTPFUSUQAFUSNUTACUSFABCDEGHISJUJQAUTTUKUL $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d F x $.  $d F y $.  $d F z $.
    $d V x $.  $d V y $.  $d V z $.  $d ph x $.  $d ph y $.  $d ph z $.
    $d x y $.  $d x z $.  $d y z $.
    ismrcd1.h1 $e |- ( ph -> B e. V ) $.
    ismrcd1.h2 $e |- ( ph -> F : ~P B --> ~P B ) $.
    ismrcd1.h3 $e |- ( ( ph /\ x C_ B ) -> x C_ ( F ` x ) ) $.
    ismrcd1.h4 $e |- ( ( ph /\ x C_ B /\ y C_ x ) -> ( F ` y ) C_ ( F ` x ) )
      $.
    ismrcd1.h5 $e |- ( ( ph /\ x C_ B ) -> ( F ` ( F ` x ) ) = ( F ` x ) ) $.
    $( Any function from the subsets of a set to itself, which is extensive
       (satisfies ~ mrcssid ), isotone (satisfies ~ mrcss ), and idempotent
       (satisfies ~ mrcidm ) has a collection of fixed points which is a
       Moore collection, and itself is the closure operator for that
       collection.  This can be taken as an alternate definition for the
       closure operators.  This is the first half, ~ ismrcd2 is the second.
       (Contributed by Stefan O'Rear, 1-Feb-2015.) $)
    ismrcd1 $p |- ( ph -> dom ( F i^i _I ) e. ( Moore ` B ) ) $=
    ( vz wss wcel cfv wceq wb cv syl2anc 3ad2ant1 cid cin inss1 ax-mp fssdm
    cdm cpw dmss ssid elpwg mpbiri ffvelcdmd elpwid velpw sylan2b ralrimiva
    syl wral fveq2 sseq12d rspcva eqssd wfn ffnd fnelfp mpbird wne w3a cint
    id c0 wel wa wi wal cuni simp2 sstrd simp3 intssuni2 unipw sseqtrdi cvv
    intex sylbi adantr 3expib alrimiv sselda intss1 adantl jca sseq1 anbi2d
    3ad2ant3 sseq1d imbi12d spcgv syl3c mpbid sseqtrd ssint sylibr ismred )
    ALEUAUBZUFZCACUGZXGXFEXEEMXFEUFMEUAUCXEEUHUDHUEZACXFNZCEOZCPZAXJCAXJCAX
    GXGCEHACXGNZCCMZCUIACFNXLXMQGCCFUJUQUKZULUMAXLBRZXOEOZMZBXGURZCXJMZXNAX
    QBXGXOXGNZAXOCMZXQBCUNIUOUPZXQXSBCXGXOCPZXOCXPXJYCVJXOCEUSUTVASVBAEXGVC
    ZXLXIXKQAXGXGEHVDZXNXGECVESVFALRZXFMZYFVKVGZVHZYFVIZXFNZYJEOZYJPZYIYLYJ
    YIYLXOMZBYFURYLYJMYIYNBYFYIBLVLZVMZYLXPXOYPYJXGNZYADRZXOMZVMZYREOZXPMZV
    NZDVOZYAYJXOMZVMZYLXPMZYIYQYOYIYQYJCMZYIYJXGVPZCYIYFXGMYHYJUUIMYIYFXFXG
    AYGYHVQZAYGXFXGMYHXHTVRZAYGYHVSYFXGVTSCWAWBYHAYQUUHQZYGYHYJWCNUULYFWDYJ
    CWCUJWEWOVFZWFYIUUDYOAYGUUDYHAUUCDAYAYSUUBJWGWHTWFYPYAUUEYPXOCYIYFXGXOU
    UKWIZUMYOUUEYIXOYFWJWKWLUUCUUFUUGVNDYJXGYRYJPZYTUUFUUBUUGUUOYSUUEYAYRYJ
    XOWMWNUUOUUAYLXPYRYJEUSWPWQWRWSYPXOXFNZXPXOPZYIYFXFXOUUJWIYPYDXTUUPUUQQ
    YIYDYOAYGYDYHYETZWFUUNXGEXOVESWTXAUPBYLYFXBXCYIYQXRYJYLMZUUMAYGXRYHYBTX
    QUUSBYJXGXOYJPZXOYJXPYLUUTVJXOYJEUSUTVASVBYIYDYQYKYMQUURUUMXGEYJVESVFXD
    $.
  $}

  ${
    $d B x $.  $d B y $.  $d B z $.  $d F x $.  $d F y $.  $d F z $.
    $d V x $.  $d V y $.  $d V z $.  $d ph x $.  $d ph y $.  $d ph z $.
    $d x y $.  $d x z $.  $d y z $.
    ismrcd2.h1 $e |- ( ph -> B e. V ) $.
    ismrcd2.h2 $e |- ( ph -> F : ~P B --> ~P B ) $.
    ismrcd2.h3 $e |- ( ( ph /\ x C_ B ) -> x C_ ( F ` x ) ) $.
    ismrcd2.h4 $e |- ( ( ph /\ x C_ B /\ y C_ x ) -> ( F ` y ) C_ ( F ` x ) )
      $.
    ismrcd2.h5 $e |- ( ( ph /\ x C_ B ) -> ( F ` ( F ` x ) ) = ( F ` x ) ) $.
    $( Second half of ~ ismrcd1 .  (Contributed by Stefan O'Rear,
       1-Feb-2015.) $)
    ismrcd2 $p |- ( ph -> F = ( mrCls ` dom ( F i^i _I ) ) ) $=
    ( vz cfv wcel wa wss adantr wi cvv wceq cpw cid cin cdm cmrc wf ismrcd1
    ffnd cmre wfn eqid mrcf ffn 3syl cv mrcssvd elpwi mrcssid syl2an 3expib
    wal alrimivv vex fvex weq wb sseq1 adantl sseq12 anbi12d imbi12d spc2gv
    fveq2 mp2an syl mp2and mrccl sylibr fnelfp syl2anc mpbid sseqtrd anbi2d
    elpw id sseq12d chvarvv sylan2 2fveq3 eqeq12d ffvelcdmda mpbird mrcsscl
    syl3anc eqssd eqfnfvd ) ALCUAZEEUBUCUDZUEMZAWQWQEHUHZAWRCUIMNZWQWRWSUFW
    SWQUJABCDEFGHIJKUGZWRWSCWSUKZULWQWRWSUMUNALUOZWQNZOZXDEMZXDWSMZXFXGXHEM
    ZXHXFXHCPZXDXHPZXGXIPZAXJXEAWRXDWSCXBXCUPZQAXAXDCPZXKXEXBXDCUQZWRXDWSCX
    CURUSAXJXKOZXLRZXEABUOZCPZDUOZXRPZOZXTEMZXREMZPZRZBVADVAZXQAYFDBAXSYAYE
    JUTVBXDSNXHSNYGXQRLVCXDWSVDZYFXQDXDXHBSSDLVEZXRXHTZOZYBXPYEXLYKXSXJYAXK
    YJXSXJVFYIXRXHCVGVHXTXDXRXHVIVJYIYCXGTYDXITYEXLVFYJXTXDEVMXRXHEVMYCXGYD
    XIVIUSVKVLVNVOQVPXFXHWRNZXIXHTZAXAXNYLXEXBXOWRXDWSCXCVQUSXFEWQUJZXHWQNZ
    YLYMVFAYNXEWTQZAYOXEAXJYOXMXHCYHWDVRQWQEXHVSVTWAWBXFXAXDXGPZXGWRNZXHXGP
    AXAXEXBQXEAXNYQXOAXSOZXRYDPZRAXNOZYQRBLBLVEZYSUUAYTYQUUBXSXNAXRXDCVGWCZ
    UUBXRXDYDXGUUBWEXRXDEVMZWFVKIWGWHXFYRXGEMZXGTZXEAXNUUFXOYSYDEMZYDTZRUUA
    UUFRBLUUBYSUUAUUHUUFUUCUUBUUGUUEYDXGXRXDEEWIUUDWJVKKWGWHXFYNXGWQNYRUUFV
    FYPAWQWQXDEHWKWQEXGVSVTWLWRXDWSXGCXCWMWNWOWP $.
  $}

  ${
    $d B w $.  $d B x $.  $d B y $.  $d B z $.  $d F w $.  $d F x $.
    $d F y $.  $d F z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.
    $d x z $.  $d y z $.
    $( A function is a Moore closure operator iff it satisfies ~ mrcssid ,
       ~ mrcss , and ~ mrcidm .  (Contributed by Stefan O'Rear,
       1-Feb-2015.) $)
    ismrc $p |- ( F e. ( mrCls " ( Moore ` B ) ) <-> ( B e. _V /\ F : ~P B -->
      ~P
  B /\ A. x A. y ( ( x C_ B /\ y C_ x ) -> ( x C_ ( F ` x ) /\ ( F ` y ) C_ ( F
  ` x ) /\ ( F ` ( F ` x ) ) = ( F ` x ) ) ) ) ) $=
    ( vz vw cmrc cmre cfv wcel cvv cv wss wa wceq w3a wi wal syl wb cima wf
    cpw wrex wfun crn cuni wfn fnmrc fnfun fvelima mpan elfvex eqid mresspw
    ax-mp mrcf fssd mrcssid adantrr mrcss 3expb ancom2s mrcidm 3jca ex feq1
    alrimivv fveq1 sseq2d sseq12d fveq12d eqeq12d 3anbi123d imbi2d 3anbi23d
    2albidv syl5ibcom rexlimiv cid cin cdm simp1 simp2 3simpb imim2i 2alimi
    ssid weq sseq1 adantr sseq12 ancoms anbi12d fveq2 2fveq3 imbi12d spc2gv
    el2v 3ad2ant3 mpan2i imp simpld syl2anr 3impib simprd ismrcd2 fvssunirn
    id ismrcd1 fndmi sseqtrri funfvima2 mp2an eqeltrd impbii ) DGBHIZUAZJZB
    KJZBUCZYADUBZALZBMZCLZYCMZNZYCYCDIZMZYEDIZYHMZYHDIZYHOZPZQZCRARZPZXSELZ
    GIZDOZEXQUDZYQGUEZXSUUAGHUFUGZUHUUBUIUUCGUJUPZEDXQGUKULYTYQEXQYRXQJZXTY
    AYAYSUBZYGYCYCYSIZMZYEYSIZUUGMZUUGYSIZUUGOZPZQZCRARZPYTYQUUEXTUUFUUOYRB
    HUMUUEYAYRYAYSYRYSBYSUNZUQYRBUOURUUEUUNACUUEYGUUMUUEYGNUUHUUJUULUUEYDUU
    HYFYRYCYSBUUPUSUTUUEYFYDUUJUUEYFYDUUJYRYEYSYCBUUPVAVBVCUUEYDUULYFYRYCYS
    BUUPVDUTVEVFVHVEYTUUFYBUUOYPXTYAYAYSDVGYTUUNYOACYTUUMYNYGYTUUHYIUUJYKUU
    LYMYTUUGYHYCYCYSDVIZVJYTUUIYJUUGYHYEYSDVIUUQVKYTUUKYLUUGYHYTUUGYHYSDYTX
    IUUQVLUUQVMVNVOVQVPVRVSSYQDDVTWAWBZGIZXRYQEBFDKXTYBYPWCZXTYBYPWDZYQYRBM
    ZNZYRYRDIZMZUVDDIZUVDOZYQUVBUVEUVGNZYQUVBYRYRMZUVHYRWHYPXTUVBUVINZUVHQZ
    YBYPYGYIYMNZQZCRARZUVKYOUVMACYNUVLYGYIYKYMWEWFWGUVNUVKQEEUVMUVKAYRYRCKK
    AEWIZCEWIZNZYGUVJUVLUVHUVQYDUVBYFUVIUVOYDUVBTZUVPYCYRBWJZWKUVPUVOYFUVIT
    YEYRYCYRWLWMWNUVQYIUVEYMUVGUVOYIUVETUVPUVOYCYRYHUVDUVOXIYCYRDWOZVKWKUVO
    YMUVGTUVPUVOYLUVFYHUVDYCYRDDWPUVTVMWKWNWQWRWSSWTXAXBZXCZYQUVBFLZYRMZUWC
    DIZUVDMZYQYGYKQZCRARZUVBUWDNZUWFQZYPXTUWHYBYOUWGACYNYKYGYIYKYMWDWFWGWTU
    WHUWJQEFUWGUWJAYRUWCCKKUVOCFWIZNZYGUWIYKUWFUWLYDUVBYFUWDUVOUVRUWKUVSWKU
    WKUVOYFUWDTYEUWCYCYRWLWMWNUWKYJUWEOYHUVDOYKUWFTUVOYEUWCDWOUVTYJUWEYHUVD
    WLXDWQWRWSSXEZUVCUVEUVGUWAXFZXGYQUURXQJZUUSXRJZYQEBFDKUUTUVAUWBUWMUWNXJ
    UUBXQGWBZMUWOUWPQUUDXQUUCUWQHBXHUUCGUIXKXLXQUURGXMXNSXOXP $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Closure families without a specified base
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d A x $.  $d B x $.  $d X x $.
    $( If ` A ` is a collection of subsets of ` X ` , like a Moore
       collection or a topology, two equivalent ways to say that arbitrary
       intersections of elements of ` A ` relative to ` X ` belong to some
       class ` B ` : the LHS singles out the empty intersection (the empty
       intersection relative to ` X ` is ` X ` and the intersection of a
       nonempty family of subsets of ` X ` is included in ` X ` , so there
       is no need to intersect it with ` X ` ).  In typical applications,
       ` B ` is ` A ` itself.  (Contributed by BJ, 7-Dec-2021.) $)
    bj-0int $p |- ( A C_ ~P X -> ( ( X e. B /\ A. x e. ( ~P A \ { (/) } ) |^| x
  e. B ) <-> A. x e. ~P A ( X i^i |^| x ) e. B ) ) $=
    ( cpw wss wcel cv cint c0 csn wral wa cin wb wceq dfss2 a1i wi eleq1
    cdif cvv ssv int0 sseqtrri mpbi eqcomi eleq1i eldifsn sstr2 intss2 syl6
    wne elpwi syl11 impd biimtrid incom eqeq1i eqcom sylbb sylbi syl5 ralbi
    syld ralrimiv anbi12d biancomd 0elpw inteq ineq2 3syl bj-raldifsn ax-mp
    syl bitr4di ) BDEZFZDCGZAHZIZCGZABEZJKUAZLZMZDWANZCGZAWDLZDJIZNZCGZMZWH
    AWCLZVRWFWIWLVRVSWLWEWIVSWLOVRDWKCWKDDWJFWKDPDUBWJDUCUDUEDWJQUFUGUHRVRW
    BWHOZAWDLWEWIOVRWOAWDVRVTWDGZWADFZWOWPVTWCGZVTJUMZMVRWQVTWCJUIVRWRWSWQV
    TBFZVRWSWQSZWRWTVRVTVQFXAVTBVQUJVTDUKULVTBUNUOUPUQWQWAWGPZVRWOWQWADNZWA
    PZXBWADQXDWGWAPXBXCWGWAWADURUSWGWAUTVAVBXBWOSVRWAWGCTRVCVEVFWBWHAWDVDVO
    VGVHJWCGWNWMOBVIWHWLAWCJVTJPWAWJPWGWKPWHWLOVTJVJWAWJDVKWGWKCTVLVMVNVP
    $.
  $}

  ${
    $d A x $.
    $( A Moore collection is a set.  Therefore, the class ` Moore_ ` of all
       Moore sets defined in ~ df-bj-moore is actually the class of all
       Moore collections.  This is also illustrated by the lack of sethood
       condition in ~ bj-ismoore .

       The closed sets of a topology form a Moore collection, so a topology
       is a set, and this remark also applies to many other families of
       sets (namely, as soon as the whole set is required to be a set of
       the family, then the associated kind of family has no proper
       classes: that this condition suffices to impose sethood can be seen
       in this proof, which relies crucially on ~ uniexr ).

       Note: if, in the above predicate, we substitute ` ~P X ` for ` A ` ,
       then the last ` e. ~P X ` could be weakened to ` C_ X ` , and then
       the predicate would be obviously satisfied since ` |- U. ~P X = X `
       ( ~ unipw ), making ` ~P X ` a Moore collection in this weaker
       sense, for any class ` X ` , even proper, but the addition of this
       single case does not add anything interesting.  Instead, we have the
       biconditional ~ bj-discrmoore .  (Contributed by BJ, 8-Dec-2021.) $)
    bj-mooreset $p |- ( A. x e. ~P A ( U. A i^i |^| x ) e. A -> A e. _V ) $=
    ( cuni cv cint cin wcel cpw wral cvv c0 wi 0elpw wceq rint0 rspcv ax-mp
    eleq1d uniexr syl ) BCZADZEFZBGZABHZIZUABGZBJGKUEGUFUGLBMUDUGAKUEUBKNUC
    UABUAUBORPQBBST $.
  $}

  ${
$( Token for the class of Moore collections. $)
    $( Syntax for the class of Moore collections. $)
    cmoore $a class Moore_ $.
  $}

  ${
    $d x y $.
    $( Define the class of Moore collections.  This is indeed the class of
       all Moore collections since these all are sets, as proved in
       ~ bj-mooreset , and as illustrated by the lack of sethood condition
       in ~ bj-ismoore .

       This is to ~ df-mre (defining ` Moore ` ) what ~ df-top (defining
       ` Top ` ) is to ~ df-topon (defining ` TopOn ` ).

       For the sake of consistency, the function defined at ~ df-mre should
       be denoted by "MooreOn".

       Note: ~ df-mre singles out the empty intersection.  This is not
       necessary.  It could be written instead ` |- Moore = `
` ( x e. _V |-> { y e. ~P ~P x | A. z e. ~P y ( x i^i |^| z ) e. y } ) ` and
       the equivalence of both definitions is proved by ~ bj-0int .

       There is no added generality in defining a "Moore predicate" for
       arbitrary classes, since a Moore class satisfying such a predicate
       is automatically a set (see ~ bj-mooreset ).

       TODO: move to the main section.  For many families of sets, one can
       define both the function associating to each set the set of families
       of that kind on it (like ~ df-mre and ~ df-topon ) or the class of
       all families of that kind, independent of a base set (like
       ~ df-bj-moore or ~ df-top ).  In general, the former will be more
       useful and the extra generality of the latter is not necessary.
       Moore collections, however, are particular in that they are more
       ubiquitous and are used in a wide variety of applications (for many
       families of sets, the family of families of a given kind is often a
       Moore collection, for instance).  Therefore, in the case of Moore
       families, having both definitions is useful.

       (Contributed by BJ, 27-Apr-2021.) $)
    df-bj-moore $a |- Moore_ = { x | A. y e. ~P x ( U. x i^i |^| y ) e. x } $.
  $}

  ${
    $d A x $.  $d A y $.  $d x y $.
    $( Characterization of Moore collections.  There is no sethood
       hypothesis on ` A ` : it is implied by either side (this is obvious
       for the LHS, and is the content of ~ bj-mooreset for the RHS).
       (Contributed by BJ, 9-Dec-2021.) $)
    bj-ismoore $p |- ( A e. Moore_ <-> A. x e. ~P A ( U. A i^i |^| x ) e. A )
      $=
    ( vy.tru cmoore wcel cvv cuni cint cin wral elex bj-mooreset wceq unieq
    cv cpw pweq ineq1d id eleq12d raleqbidv df-bj-moore elab2g pm5.21nii )
    BDEBFEBGZAOHZIZBEZABPZJZBDKABLCOZGZUFIZUKEZAUKPZJUJCBDFUKBMZUNUHAUOUIUK
    BQUPUMUGUKBUPULUEUFUKBNRUPSTUACAUBUCUD $.
  $}

  ${
    $d A x $.
    $( Necessary condition to be a Moore collection.  (Contributed by BJ,
       9-Dec-2021.) $)
    bj-ismoored0 $p |- ( A e. Moore_ -> U. A e. A ) $=
    ( vx.wal cmoore wcel cuni cv cint cin cpw wral bj-ismoore c0 0elpw wceq
    wi rint0 eleq1d rspcv ax-mp sylbi ) ACDAEZBFZGHZADZBAIZJZUAADZBAKLUEDUF
    UGOAMUDUGBLUEUBLNUCUAAUAUBPQRST $.
  $}

  ${
    $d A x $.  $d B x $.
    bj-ismoored.h1 $e |- ( ph -> A e. Moore_ ) $.
    bj-ismoored.h2 $e |- ( ph -> B C_ A ) $.
    $( Necessary condition to be a Moore collection.  (Contributed by BJ,
       9-Dec-2021.) $)
    bj-ismoored $p |- ( ph -> ( U. A i^i |^| B ) e. A ) $=
    ( vx.wal cuni cv cint cin wcel cpw wceq inteq ineq2d eleq1d cmoore wral
    bj-ismoore sylib sselpwd rspcdva ) ABGZFHZIZJZBKZUCCIZJZBKFBLZCUDCMZUFU
    IBUKUEUHUCUDCNOPABQKUGFUJRDFBSTACBQDEUAUB $.
  $}

  ${
    bj-ismoored2.h1 $e |- ( ph -> A e. Moore_ ) $.
    bj-ismoored2.h2 $e |- ( ph -> B C_ A ) $.
    bj-ismoored2.h3 $e |- ( ph -> B =/= (/) ) $.
    $( Necessary condition to be a Moore collection.  (Contributed by BJ,
       9-Dec-2021.) $)
    bj-ismoored2 $p |- ( ph -> |^| B e. A ) $=
    ( cuni cint cin wss wceq c0 intssuni2 syl2anc sseqin2 sylib bj-ismoored
    wne eqeltrrd ) ABGZCHZIZUABAUATJZUBUAKACBJCLRUCEFCBMNUATOPABCDEQS $.
  $}

  ${
    $d A x $.  $d ph x $.
    bj-ismooredr.h1 $e |- ( ( ph /\ x C_ A ) -> ( U. A i^i |^| x ) e. A ) $.
    $( Sufficient condition to be a Moore collection.  There is no sethood
       hypothesis on ` A ` : it is a consequence of the only hypothesis.
       (Contributed by BJ, 9-Dec-2021.) $)
    bj-ismooredr $p |- ( ph -> A e. Moore_ ) $=
    ( cuni cint cin wcel cpw wral cmoore wss elpwi syl5 ralrimiv bj-ismoore
    cv ex sylibr ) ACEBQZFGCHZBCIZJCKHAUABUBTUBHTCLZAUATCMAUCUADRNOBCPS $.
  $}

  ${
    $d A x $.  $d ph x $.
    bj-ismooredr2.h1 $e |- ( ph -> U. A e. A ) $.
    bj-ismooredr2.h2 $e |- ( ( ph /\ ( x C_ A /\ x =/= (/) ) ) -> |^| x e. A )
      $.
    $( Sufficient condition to be a Moore collection (variant of
       ~ bj-ismooredr singling out the empty intersection).  There is no
       sethood hypothesis on ` A ` : it is a consequence of the first
       hypothesis.  (Contributed by BJ, 9-Dec-2021.) $)
    bj-ismooredr2 $p |- ( ph -> A e. Moore_ ) $=
    ( cv wss wa c0 wne cuni cint cin wcel anassrs intssuni2 wceq dfss sylbi
    wi wb incom eqeq2i eleq1 biimpd syl adantll mpd ex wn nne eleq1a syl2im
    rint0 biimtrid adantr pm2.61d bj-ismooredr ) ABCABFZCGZHZUSIJZCKZUSLZMZ
    CNZVAVBVFVAVBHVDCNZVFAUTVBVGEOUTVBVGVFTZAUTVBHVDVCGZVHUSCPVIVDVDVCMZQZV
    HVDVCRVKVGVFVKVDVEQVGVFUAVJVEVDVDVCUBUCVDVECUDSUESUFUGUHUIAVBUJZVFTUTVL
    USIQZAVFUSIUKAVCCNVMVEVCQVFDVCUSUNVCCVEULUMUOUPUQUR $.
  $}

  ${
    $d A x $.
    $( The powerclass ` ~P A ` is a Moore collection if and only if ` A `
       is a set.  It is then called the discrete Moore collection.
       (Contributed by BJ, 9-Dec-2021.) $)
    bj-discrmoore $p |- ( A e. _V <-> ~P A e. Moore_ ) $=
    ( vx.wal cvv wcel cpw cmoore cuni cv cint cin unipw ineq1i inex1g inss1
    wss a1i elpwd eqeltrid adantr bj-ismooredr pwexr impbii ) ACDZAEZFDUCBU
    DUCUDGZBHZIZJZUDDUFUDOUCUHAUGJZUDUEAUGAKLUCUIACAUGCMUIAOUCAUGNPQRSTAFUA
    UB $.
  $}

  ${
    $( The empty set is not a Moore collection.  (Contributed by BJ,
       9-Dec-2021.) $)
    bj-0nmoore $p |- -. (/) e. Moore_ $=
    ( c0 cmoore wcel cuni noel bj-ismoored0 mto ) ABCADZACHEAFG $.
  $}

  ${
    $d A x $.  $d V x $.
    $( A singleton is a Moore collection.  See ~ bj-snmooreb for a
       biconditional version.  (Contributed by BJ, 10-Apr-2024.) $)
    bj-snmoore $p |- ( A e. V -> { A } e. Moore_ ) $=
    ( vx.wal wcel csn cuni unisng snidg eqeltrd cv wss c0 wne wa cint wi wn
    wceq wo cvv df-ne sssn biorf biimpar syl2anb inteq intsng eqtr ex intex
    syl2im elsng sylbi biimprd sylan9r syldan ancoms impcom bj-ismooredr2
    wb ) ABDZCAEZVAVBFAVBABGABHICJZVBKZVCLMZNVAVCOZVBDZVEVDVAVGPZVEVDVCVBRZ
    VHVEVCLRZQZVJVISZVIVDVCLUAVCAUBVKVIVLVJVIUCUDUEVIVAVFARZVEVGVIVFVBOZRZV
    AVNARZVMVCVBUFABUGVOVPVMVFVNAUHUIUKVEVGVMVEVFTDVGVMUTVCUJVFATULUMUNUOUP
    UQURUS $.
  $}

  ${
    $( A singleton is a Moore collection, biconditional version of
       ~ bj-snmoore .  (Contributed by BJ, 9-Dec-2021.)  (Proof shortened
       by BJ, 10-Apr-2024.) $)
    bj-snmooreb $p |- ( A e. _V <-> { A } e. Moore_ ) $=
    ( cvv wcel csn cmoore bj-snmoore wn c0 wceq snprc biimpi bj-0nmoore a1i
    eqneltrd con4i impbii ) ABCZADZECZABFQSQGZRHETRHIAJKHECGTLMNOP $.
  $}

  ${
    $d A x $.  $d B x $.  $d V x $.
    $( A pair formed of two nested sets is a Moore collection.  (If in the
       statement ` B ` is a proper class, then the result follows from
       ~ bj-snmoore ).  A direct consequence is ~ bj-pr0moore .

       More generally, any nonempty well-ordered chain of sets that is a
       set is a Moore collection.

       We also have the biconditional ` |- ( ( A i^i B ) e. V -> `
       ` ( { A , B } e. Moore_ <-> ( A C_ B \/ B C_ A ) ) ) ` .
       (Contributed by BJ, 11-Apr-2024.) $)
    bj-prmoore $p |- ( ( A e. V /\ A C_ B ) -> { A , B } e. Moore_ ) $=
    ( vx.wal cvv wcel wss wa cmoore wceq syl adantr eqeltrd c0 inteq adantl
    cint wo ex wfal cpr cuni cun pm3.22 adantrr uniprg simprr ssequn1 sylib
    eqtrd prid2g cv wne bianass csn wi intsng sylan9eqr prid1g ad2antrr cin
    biid intprg dfss2 bilani 3eqtrd ad3antlr jaod sspr andir eqneqall simpl
    imp orim12i falim bj-jaoi1 sylbi sylanb bj-ismooredr2 prprc2 bj-snmoore
    impel wn eqcomd ad2antrl eqeltrrd pm2.61ian ) BEFZACFZABGZHZABUAZIFWHWK
    HZDWLWMWLUBZBWLWMWNABUCZBWMWIWHHZWNWOJWHWIWPWJWHWIUDZUEABCEUFKWMWJWOBJW
    HWIWJUGABUHUIUJWHBWLFZWKABEUKZLMWMWHWIHZWJHZDULZWLGZXBNUMZHZXBQZWLFZWKW
    IWJWHWKVBUNXAXBAUOZJZXBBUOZJZXBWLJZRZRZXGXEXAXIXGXMWTXIXGUPWJWTXIXGWTXI
    HXFAWLXIWTXFXHQZAXBXHOWIXOAJWHACUQPURWTAWLFZXIWIXPWHABCUSZPLMSLXAXKXGXL
    WTXKXGUPWJWTXKXGWTXKHXFBWLXKWTXFXJQZBXBXJOWHXRBJWIBEUQLURWHWRWIXKWSUTMS
    LXAXLXGXAXLHZXFAWLXSXFWLQZABVAZAXLXFXTJXAXBWLOPXSWPXTYAJWTWPWJXLWQUTABC
    EVCKXAYAAJZXLWJYBWTABVDVELVFWIXPWHWJXLXQVGMSVHVHXCXBNJZXIRZXMRZXDXNXBAB
    VIYEXDHYDXDHZXMXDHZRXNYDXMXDVJYFXIYGXMYFYCXDHZXIXDHZRZXIYCXIXDVJYJTXIRX
    IYHTYIXIYCXDTTXBNVKVMXIXDVLVNTXIXIVOVPKVQXMXDVLVNVQVRWBVRVSWHWCZWKHZXHW
    LIYLWIYKHZXHWLJYKWIYMWJYKWIUDUEYMWLXHYKWLXHJWIABVTPWDKWIXHIFYKWJACWAWEW
    FWG $.
  $}

  ${
    $( A pair containing the empty set is a Moore collection.  (Contributed
       by BJ, 4-Oct-2026.) $)
    bj-pr0moore $p |- { (/) , A } e. Moore_ $=
    ( c0 cvv wcel wss cpr cmoore 0ex 0ss bj-prmoore mp2an ) BCDBAEBAFGDHAIB
    ACJK $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Independent sets in a Moore system
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d A c $.  $d A s $.  $d A x $.  $d N c $.  $d X s $.  $d c s $.
    $d c x $.  $d s x $.
    mrisval.h1 $e |- N = ( mrCls ` A ) $.
    mrisval.h2 $e |- I = ( mrInd ` A ) $.
    $( Value of the set of independent sets of a Moore system.
       (Contributed by David Moews, 1-May-2017.) $)
    mrisval $p |- ( A e. ( Moore ` X ) -> I = { s e. ~P X | A. x e. s -. x e. (
      N
  ` ( s \ { x } ) ) } ) $=
    ( vc cmre cfv wcel cv wn wral cuni cpw crab cmri cmrc csn cdif crn wceq
    fvssunirn sseli unieq pweqd eqtr4di fveq1d eleq2d notbid ralbidv df-mri
    fveq2 rabeqbidv vuniex pwex rabex fvmpt3i eqtrid mreuni rabeqdv eqtrd
    syl ) BFJKZLZDAMZCMZVHUAUBZEKZLZNZAVIOZCBPZQZRZVNCFQZRVGDBSKZVQHVGBJUCP
    ZLVSVQUDVFVTBJFUEUFIBVHVJIMZTKZKZLZNZAVIOZCWAPZQZRVQVTSWABUDZWFVNCWHVPW
    IWGVOWABUGUHWIWEVMAVIWIWDVLWIWCVKVHWIVJWBEWIWBBTKEWABTUOGUIUJUKULUMUPAC
    IUNWFCWHWGIUQURUSUTVEVAVGVNCVPVRVGVOFBFVBUHVCVD $.
  $}

  ${
    $d A s $.  $d A x $.  $d N s $.  $d S s $.  $d S x $.  $d X s $.
    $d s x $.
    ismri.h1 $e |- N = ( mrCls ` A ) $.
    ismri.h2 $e |- I = ( mrInd ` A ) $.
    $( Criterion for a set to be an independent set of a Moore system.
       (Contributed by David Moews, 1-May-2017.) $)
    ismri $p |- ( A e. ( Moore ` X ) -> ( S e. I <-> ( S C_ X /\ A. x e. S -. x
  e. ( N ` ( S \ { x } ) ) ) ) ) $=
    ( v.vs cmre cfv wcel cpw cv cdif wn wral wa eleq2d cvv csn crab mrisval
    wss wceq difeq1 fveq2d notbid raleqbi1dv elrab bitrdi elfvex elpw2g syl
    wb anbi1d bitrd ) BFJKLZCDLZCFMZLZANZCVBUAZOZEKZLZPZACQZRZCFUDZVHRURUSC
    VBINZVCOZEKZLZPZAVKQZIUTUBZLVIURDVQCABIDEFGHUCSVPVHICUTVOVGAVKCVKCUEZVN
    VFVRVMVEVBVRVLVDEVKCVCUFUGSUHUIUJUKURVAVJVHURFTLVAVJUOBFJULCFTUMUNUPUQ
    $.
  $}

  ${
    $d A x $.  $d S x $.
    ismri2.h1 $e |- N = ( mrCls ` A ) $.
    ismri2.h2 $e |- I = ( mrInd ` A ) $.
    $( Criterion for a subset of the base set in a Moore system to be
       independent.  (Contributed by David Moews, 1-May-2017.) $)
    ismri2 $p |- ( ( A e. ( Moore ` X ) /\ S C_ X ) -> ( S e. I <-> A. x e. S
      -.
  x e. ( N ` ( S \ { x } ) ) ) ) $=
    ( cmre cfv wcel wss cv csn cdif wn wral ismri baibd ) BFIJKCDKCFLAMZCTN
    OEJKPACQABCDEFGHRS $.
  $}

  ${
    $d A x $.  $d S x $.
    ismri2d.h1 $e |- N = ( mrCls ` A ) $.
    ismri2d.h2 $e |- I = ( mrInd ` A ) $.
    ismri2d.h3 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    ismri2d.h4 $e |- ( ph -> S C_ X ) $.
    $( Criterion for a subset of the base set in a Moore system to be
       independent.  Deduction form.  (Contributed by David Moews,
       1-May-2017.) $)
    ismri2d $p |- ( ph -> ( S e. I <-> A. x e. S -. x e. ( N ` ( S \ { x } ) )
      )
  ) $=
    ( cmre cfv wcel wss cv csn cdif wn wral wb ismri2 syl2anc ) ACGLMNDGODE
    NBPZDUDQRFMNSBDTUAJKBCDEFGHIUBUC $.
  $}

  ${
    $d A x $.  $d S x $.
    ismri2dd.h1 $e |- N = ( mrCls ` A ) $.
    ismri2dd.h2 $e |- I = ( mrInd ` A ) $.
    ismri2dd.h3 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    ismri2dd.h4 $e |- ( ph -> S C_ X ) $.
    ismri2dd.h5 $e |- ( ph -> A. x e. S -. x e. ( N ` ( S \ { x } ) ) ) $.
    $( Definition of independence of a subset of the base set in a Moore
       system.  One-way deduction form.  (Contributed by David Moews,
       1-May-2017.) $)
    ismri2dd $p |- ( ph -> S e. I ) $=
    ( wcel cv csn cdif cfv wn wral ismri2d mpbird ) ADEMBNZDUBOPFQMRBDSLABC
    DEFGHIJKTUA $.
  $}

  ${
    $d A x $.  $d S x $.
    mriss.h1 $e |- I = ( mrInd ` A ) $.
    $( An independent set of a Moore system is a subset of the base set.
       (Contributed by David Moews, 1-May-2017.) $)
    mriss $p |- ( ( A e. ( Moore ` X ) /\ S e. I ) -> S C_ X ) $=
    ( vx.wal cmre cfv wcel wss cv csn cdif cmrc wn wral eqid ismri simprbda
    ) ADGHIBCIBDJFKZBTLMANHZHIOFBPFABCUADUAQERS $.
  $}

  ${
    mrissd.h1 $e |- I = ( mrInd ` A ) $.
    mrissd.h2 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrissd.h3 $e |- ( ph -> S e. I ) $.
    $( An independent set of a Moore system is a subset of the base set.
       Deduction form.  (Contributed by David Moews, 1-May-2017.) $)
    mrissd $p |- ( ph -> S C_ X ) $=
    ( cmre cfv wcel wss mriss syl2anc ) ABEIJKCDKCELGHBCDEFMN $.
  $}

  ${
    $d A x $.  $d N x $.  $d S x $.  $d Y x $.  $d ph x $.
    ismri2dad.h1 $e |- N = ( mrCls ` A ) $.
    ismri2dad.h2 $e |- I = ( mrInd ` A ) $.
    ismri2dad.h3 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    ismri2dad.h4 $e |- ( ph -> S e. I ) $.
    ismri2dad.h5 $e |- ( ph -> Y e. S ) $.
    $( Consequence of a set in a Moore system being independent.  Deduction
       form.  (Contributed by David Moews, 1-May-2017.) $)
    ismri2dad $p |- ( ph -> -. Y e. ( N ` ( S \ { Y } ) ) ) $=
    ( vx.wal cv csn cdif cfv wcel wn wral ismri2d mpbid wceq wa simpr sneqd
    mrissd difeq2d fveq2d eleq12d notbid rspcdv mpd ) AMNZCUNOZPZEQZRZSZMCT
    ZGCGOZPZEQZRZSZACDRUTKAMBCDEFHIJABCDFIJKUGUAUBAUSVEMGCLAUNGUCZUDZURVDVG
    UNGUQVCAVFUEZVGUPVBEVGUOVACVGUNGVHUFUHUIUJUKULUM $.
  $}

  ${
    $d A x $.  $d S x $.  $d ph x $.
    mrieqvd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrieqvd.h2 $e |- N = ( mrCls ` A ) $.
    mrieqvd.h3 $e |- I = ( mrInd ` A ) $.
    mrieqvd.h4 $e |- ( ph -> S C_ X ) $.
    $( In a Moore system, a set is independent if and only if, for all
       elements of the set, the closure of the set with the element removed
       is unequal to the closure of the original set.  Part of Proposition
       4.1.3 in [FaureFrolicher] p. 83.  (Contributed by David Moews,
       1-May-2017.) $)
    mrieqvd $p |- ( ph -> ( S e. I <-> A. x e. S ( N ` ( S \ { x } ) ) =/= ( N
      `
  S ) ) ) $=
    ( wcel cv csn cdif cfv wn wral wne adantr ismri2d cmre simpr mrieqvlemd
    wa wss necon3bbid ralbidva bitrd ) ADELBMZDUJNOFPZLZQZBDRUKDFPZSZBDRABC
    DEFGIJHKUAAUMUOBDAUJDLZUEZULUKUNUQCDFGUJACGUBPLUPHTIADGUFUPKTAUPUCUDUGU
    HUI $.
  $}

  ${
    $d A x $.  $d I s $.  $d I x $.  $d N s $.  $d N x $.  $d S s $.
    $d S x $.  $d ph s $.  $d ph x $.  $d s x $.
    mrieqv2d.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrieqv2d.h2 $e |- N = ( mrCls ` A ) $.
    mrieqv2d.h3 $e |- I = ( mrInd ` A ) $.
    mrieqv2d.h4 $e |- ( ph -> S C_ X ) $.
    $( In a Moore system, a set is independent if and only if all its
       proper subsets have closure properly contained in the closure of the
       set.  Part of Proposition 4.1.3 in [FaureFrolicher] p. 83.
       (Contributed by David Moews, 1-May-2017.) $)
    mrieqv2d $p |- ( ph -> ( S e. I <-> A. s ( s C. S -> ( N ` s ) C. ( N ` S )
      )
  ) ) $=
    ( vx.wal wcel wpss cfv wa w3a 3ad2ant1 adantr 3expia cv wi wal 3ad2ant3
    wn wex pssnel cdif cmre wceq simprr difsnb sylib simpl3 pssssd eqsstrrd
    csn ssdifd simpl2 mrissd ssdifssd mrcssd difssd simprl sseldd ismri2dad
    mrcssidd ssnelpssd sspsstrd exlimddv alrimiv wral wne cvv elfvexd ssexd
    ex wss difexd simp1r difsnpss simp2 psseq1d mpbird simp3 fveq2d spcimdv
    mpd 3impia pssned 3com23 mrieqvlemd necon3bbid ralrimiv ismri2d sylibrd
    mpbid impbid ) ADEMZCUAZDNZWTFOZDFOZNZUBZCUCZAWSXFAWSPXECAWSXAXDAWSXAQZ
    LUAZDMZXHWTMUEZPZXDLXAAXKLUFWSLWTDUGUDXGXKPZXBDXHUQZUHZFOZXCXLBWTFXNGXG
    BGUIOMZXKAWSXPXAHRSZIXLWTWTXMUHZXNXLXJXRWTUJXGXIXJUKXHWTULUMXLWTDXMXLWT
    DAWSXAXKUNUOURUPXLDGXMXLBDEGJXQAWSXAXKUSZUTZVAVBXLXOXCXHXLBXNFDGXQIXLDX
    MVCXTVBXLDXCXHXLBDFGXQIXTVGXGXIXJVDZVEXLBDEFGXHIJXQXSYAVFVHVIVJTVKVQAXF
    XHXOMZUEZLDVLZWSAXFYDAXFPYCLDAXFXIYCAXFXIQZYCXOXCVMZAXIXFYFAXIXFQXOXCAX
    IXFXOXCNZAXIPZXEYGCXNVNYHDXMVNYHDGVNYHBUIGAXPXIHSVOADGVRZXIKSVPVSYHWTXN
    UJZXEYGYHYJXEQZXDYGYKXAXDYKXAXNDNZYKXIYLAXIYJXEVTXHDWAUMYKWTXNDYHYJXEWB
    ZWCWDYHYJXEWEWHYKXBXOXCYKWTXNFYMWFWCWQTWGWIWJWKYEYBXOXCYEBDFGXHAXFXPXIH
    RIAXFYIXIKRAXFXIWEWLWMWDTWNVQALBDEFGIJHKWOWPWR $.
  $}

  ${
    $d A s $.  $d I s $.  $d N s $.  $d S s $.  $d T s $.  $d X s $.
    $d ph s $.
    mrissmrcd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrissmrcd.h2 $e |- N = ( mrCls ` A ) $.
    mrissmrcd.h3 $e |- I = ( mrInd ` A ) $.
    mrissmrcd.h4 $e |- ( ph -> S C_ ( N ` T ) ) $.
    mrissmrcd.h5 $e |- ( ph -> T C_ S ) $.
    mrissmrcd.h6 $e |- ( ph -> S e. I ) $.
    $( In a Moore system, if an independent set is between a set and its
       closure, the two sets are equal (since the two sets must have equal
       closures by ~ mressmrcd , and so are equal by ~ mrieqv2d .)
       (Contributed by David Moews, 1-May-2017.) $)
    mrissmrcd $p |- ( ph -> S = T ) $=
    ( v.vs wpss wn wceq cfv wi psseq1d mressmrcd necomd necon2bi syl cv wal
    pssne mrissd mrieqv2d mpbid cvv ssexd wa simpr fveq2d imbi12d spcdv mpd
    wcel mtod wss wo sspss sylib ord eqcomd ) ADCADCOZPDCQZAVGDFRZCFRZOZAVJ
    VIQVKPABCDFGHIKLUAVKVJVIVKVIVJVIVJUGUBUCUDANUEZCOZVLFRZVJOZSZNUFZVGVKSZ
    ACEUSVQMABNCEFGHIJABCEGJHMUHUIUJAVPVRNDUKADCEMLULAVLDQZUMZVMVGVOVKVTVLD
    CAVSUNZTVTVNVIVJVTVLDFWAUOTUPUQURUTAVGVHADCVAVGVHVBLDCVCVDVEURVF $.
  $}

  ${
    $d A x $.  $d S x $.  $d T x $.  $d ph x $.
    mrissmrid.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mrissmrid.h2 $e |- N = ( mrCls ` A ) $.
    mrissmrid.h3 $e |- I = ( mrInd ` A ) $.
    mrissmrid.h4 $e |- ( ph -> S e. I ) $.
    mrissmrid.h5 $e |- ( ph -> T C_ S ) $.
    $( In a Moore system, subsets of independent sets are independent.
       (Contributed by David Moews, 1-May-2017.) $)
    mrissmrid $p |- ( ph -> T e. I ) $=
    ( vx.wal mrissd sstrd cdif cfv wcel wn wral cv csn ismri2d mpbid ssdifd
    sseld ssdifssd mrcssd ssneld imim12d ralimdv2 mpd ismri2dd ) AMBDEFGIJH
    ADCGLABCEGJHKNZOAMUAZCUOUBZPZFQZRSZMCTZUODUPPZFQZRSZMDTACERUTKAMBCEFGIJ
    HUNUCUDAUSVCMCDAUODRUOCRUSVCADCUOLUFAVBURUOABVAFUQGHIADCUPLUEACGUPUNUGU
    HUIUJUKULUM $.
  $}

  ${
    $d N s $.  $d N y $.  $d N z $.  $d S s $.  $d S y $.  $d S z $.
    $d X s $.  $d X y $.  $d Y s $.  $d Y y $.  $d Y z $.  $d Z s $.
    $d Z y $.  $d Z z $.  $d ph s $.  $d ph y $.  $d ph z $.  $d s y $.
    $d s z $.  $d y z $.
    mreexd.h1 $e |- ( ph -> X e. V ) $.
    mreexd.h2 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u. { y }
      )
  ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    mreexd.h3 $e |- ( ph -> S C_ X ) $.
    mreexd.h4 $e |- ( ph -> Y e. X ) $.
    mreexd.h5 $e |- ( ph -> Z e. ( N ` ( S u. { Y } ) ) ) $.
    mreexd.h6 $e |- ( ph -> -. Z e. ( N ` S ) ) $.
    $( In a Moore system, the closure operator is said to have the
       _exchange property_ if, for all elements ` y ` and ` z ` of the base
       set and subsets ` S ` of the base set such that ` z ` is in the
       closure of ` ( S u. { y } ) ` but not in the closure of ` S ` ,
       ` y ` is in the closure of ` ( S u. { z } ) ` (Definition 3.1.9 in
       [FaureFrolicher] p. 57 to 58.)  This theorem allows to construct
       substitution instances of this definition.  (Contributed by David
       Moews, 1-May-2017.) $)
    mreexd $p |- ( ph -> Y e. ( N ` ( S u. { Z } ) ) ) $=
    ( csn cun cfv wcel cv cdif wral cpw sselpwd wceq adantr ad2antrr simplr
    wa simpr sneqd uneq12d fveq2d eleqtrrd neleqtrrd eldifd simpllr eleq12d
    wn rspcdv rspcimdv mpd ) ABUAZDUAZCUAZQZRZFSZTZCVEVDQZRZFSZVEFSZUBZUCZB
    HUCZDHUDZUCIEJQZRZFSZTZLAVQWBDEVRAEHGKMUEAVEEUFZUJZVPWBBIHAIHTWCNUGWDVD
    IUFZUJZVJWBCJVOWFJVMVNWFJEIQZRZFSZVMAJWITWCWEOUHWFVLWHFWFVEEVKWGAWCWEUI
    ZWFVDIWDWEUKULUMUNUOWFVNEFSZJAJWKTUTWCWEPUHWFVEEFWJUNUPUQWFVFJUFZUJZVDI
    VIWAWDWEWLUIWMVHVTFWMVEEVGVSAWCWEWLURWMVFJWFWLUKULUMUNUSVAVBVBVC $.
  $}

  ${
    $d A x $.  $d N s $.  $d N y $.  $d N z $.  $d S s $.  $d S x $.
    $d S y $.  $d S z $.  $d X s $.  $d X y $.  $d Y s $.  $d Y x $.
    $d Y y $.  $d Y z $.  $d ph s $.  $d ph x $.  $d ph y $.  $d ph z $.
    $d s x $.  $d s y $.  $d s z $.  $d x y $.  $d x z $.  $d y z $.
    mreexmrid.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mreexmrid.h2 $e |- N = ( mrCls ` A ) $.
    mreexmrid.h3 $e |- I = ( mrInd ` A ) $.
    mreexmrid.h4 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u. {
      y
  } ) ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    mreexmrid.h5 $e |- ( ph -> S e. I ) $.
    mreexmrid.h6 $e |- ( ph -> Y e. X ) $.
    mreexmrid.h7 $e |- ( ph -> -. Y e. ( N ` S ) ) $.
    $( In a Moore system whose closure operator has the exchange property,
       if a set is independent and an element is not in its closure, then
       adding the element to the set gives another independent set.  Lemma
       4.1.5 in [FaureFrolicher] p. 84.  (Contributed by David Moews,
       1-May-2017.) $)
    mreexmrid $p |- ( ph -> ( S u. { Y } ) e. I ) $=
    ( cun cfv wcel vx.wal csn mrissd snssd unssd cv cdif wn wa w3a cvv cmre
    3ad2ant1 elfvexd wral cpw ssdifssd simp3 difundir wceq mrcssidd ssneldd
    simp2 nelneq syl2anc elsni difsnb sylib uneq2d eqtrid eleqtrd ismri2dad
    nsyl fveq2d mreexd undif1 ssequn2 neleqtrrd pm2.65i df-3an mtbi adantlr
    wss imnani adantl ad2antrr eqneltrd sneqd difeq2d difun2 eqtrdi wo elun
    eqtrd bilani mpjaodan ralrimiva ismri2dd ) AUABFJUBZRZGHILMKAFWSIABFGIM
    KOUCZAJIPUDUEAUAUFZWTXBUBZUGZHSZTZUHZUAWTAXBWTTZUIZXBFTZXGXBWSTZAXJXGXH
    AXJUIZXFAXJXFUJZXLXFUIXMJFXCUGZXCRZHSZTXMCDEXNHUKIJXBXMBULIAXJBIULSTXFK
    UMZUNAXJCUFZEUFZDUFUBRHSTDXSXRUBRHSXSHSUGUOCIUOEIUPUOXFNUMXMFIXCXMBFGIM
    XQAXJFGTXFOUMZUCUQAXJJITXFPUMXMXBXEXNWSRZHSAXJXFURXMXDYAHXMXDXNWSXCUGZR
    YAFWSXCUSXMYBWSXNXMXKUHYBWSUTXMXBJUTZXKXMXJJFTUHZYCUHAXJXFVCZAXJYDXFAFF
    HSZJABFHIKLXAVAQVBZUMXBJFVDVEXBJVFZVMXBWSVGVHVIVJVNVKXMBFGHIXBLMXQXTYEV
    LVOXMXPYFJAXJJYFTUHZXFQUMXMXOFHXMXOFXCRZFFXCVPXMXCFWCYJFUTXMXBFYEUDXCFV
    QVHVJVNVRVSAXJXFVTWAWDWBXIXKUIZXEYFXBYKXBJYFXKYCXIYHWEZAYIXHXKQWFWGYKXD
    FHYKXDFWSUGZFYKXDWTWSUGYMYKXCWSWTYKXBJYLWHWIFWSWJWKAYMFUTZXHXKAYDYNYGJF
    VGVHWFWNVNVRXHXJXKWLAXBFWSWMWOWPWQWR $.
  $}

  ${
    $d F f $.  $d F g $.  $d F h $.  $d F j $.  $d G f $.  $d G g $.
    $d G h $.  $d G j $.  $d H f $.  $d H g $.  $d H h $.  $d H j $.
    $d I f $.  $d I g $.  $d I h $.  $d I i $.  $d I j $.  $d I t $.
    $d I u $.  $d I v $.  $d K f $.  $d K g $.  $d K h $.  $d K t $.
    $d K u $.  $d K v $.  $d N f $.  $d N g $.  $d N h $.  $d N t $.
    $d N u $.  $d N v $.  $d X f $.  $d X g $.  $d X h $.  $d X t $.
    $d X u $.  $d X v $.  $d f g $.  $d f h $.  $d f i $.  $d f j $.
    $d f ph $.  $d f t $.  $d f u $.  $d f v $.  $d g h $.  $d g i $.
    $d g j $.  $d g ph $.  $d g t $.  $d g u $.  $d g v $.  $d h i $.
    $d h j $.  $d h ph $.  $d h t $.  $d h u $.  $d h v $.  $d i j $.
    $d i t $.  $d i u $.  $d i v $.  $d j ph $.  $d j t $.  $d j u $.
    $d j v $.  $d t u $.  $d t v $.  $d u v $.
    mreexexlemd.h1 $e |- ( ph -> X e. J ) $.
    mreexexlemd.h2 $e |- ( ph -> F C_ ( X \ H ) ) $.
    mreexexlemd.h3 $e |- ( ph -> G C_ ( X \ H ) ) $.
    mreexexlemd.h4 $e |- ( ph -> F C_ ( N ` ( G u. H ) ) ) $.
    mreexexlemd.h5 $e |- ( ph -> ( F u. H ) e. I ) $.
    mreexexlemd.h6 $e |- ( ph -> ( F ~~ K \/ G ~~ K ) ) $.
    mreexexlemd.h7 $e |- ( ph -> A. t A. u e. ~P ( X \ t ) A. v e. ~P ( X \ t )
      (
  ( ( u ~~ K \/ v ~~ K ) /\ u C_ ( N ` ( v u. t ) ) /\ ( u u. t ) e. I ) -> E.
  i e. ~P v ( u ~~ i /\ ( i u. t ) e. I ) ) ) $.
    $( This lemma is used to generate substitution instances of the
       induction hypothesis in ~ mreexexd .  (Contributed by David Moews,
       1-May-2017.) $)
    mreexexlemd $p |- ( ph -> E. j e. ~P G ( F ~~ j /\ ( j u. H ) e. I ) ) $=
    ( cbvex4vw.vf cbvex4vw.vg vh cen wbr wo cun cfv wss wcel cv wa cpw wrex
    w3a cdif wral wal weq simplr breq1d simpr orbi12d simpll uneq12d fveq2d
    wi sseq12d 3anbi123d simpllr breq12d simplll anbi12d cbvrexdva2 imbi12d
    eleq1d pweqd wceq simpl difeq2d adantr cbvraldva2 cbvalvw sylib cvv a1i
    ssun2 difexd sselpwd eleqtrrd ad2antrr uneq2d rexeqbidv rspcdv rspcimdv
    ssexd spcimdv mpd mp3and ) AGLUEUFZHLUEUFZUGZGHIUHZMUIZUJZGIUHZJUKZGFUL
    ZUEUFZXIIUHZJUKZUMZFHUNZUOZTRSAUBULZLUEUFZUCULZLUEUFZUGZXPXRUDULZUHZMUI
    ZUJZXPYAUHZJUKZUPZXPXIUEUFZXIYAUHZJUKZUMZFXRUNZUOZVHZUCNYAUQZUNZURZUBYP
    URZUDUSZXCXFXHUPZXOVHZACULZLUEUFZBULZLUEUFZUGZUUBUUDDULZUHZMUIZUJZUUBUU
    GUHZJUKZUPZUUBEULZUEUFZUUNUUGUHZJUKZUMZEUUDUNZUOZVHZBNUUGUQZUNZURZCUVCU
    RZDUSYSUAUVEYRDUDDUDUTZUVDYQCUVCYPUBUVFCUBUTZUMZUVAYNBUVCYPUCUVHBUCUTZU
    MZUUMYGUUTYMUVJUUFXTUUJYDUULYFUVJUUCXQUUEXSUVJUUBXPLUEUVFUVGUVIVAZVBUVJ
    UUDXRLUEUVHUVIVCZVBVDUVJUUBXPUUIYCUVKUVJUUHYBMUVJUUDXRUUGYAUVLUVFUVGUVI
    VEZVFVGVIUVJUUKYEJUVJUUBXPUUGYAUVKUVMVFVQVJUVJUURYKEUUSYLFUVJEFUTZUMZUU
    OYHUUQYJUVOUUBXPUUNXIUEUVFUVGUVIUVNVKUVJUVNVCZVLUVOUUPYIJUVOUUNXIUUGYAU
    VPUVFUVGUVIUVNVMVFVQVNUVOUUDXRUVHUVIUVNVAVRVOVPUVHUVCYPVSUVIUVHUVBYOUVH
    UUGYANUVFUVGVTWAVRZWBWCUVQWCWDWEAYRUUAUDIWFAIXGJSIXGUJAIGWHWGWQAYAIVSZU
    MZYQUUAUBGYPUVSGNIUQZUNZYPAGUWAUKUVRAGUVTWFANIKOWIZPWJWBUVSYOUVTUVSYAIN
    AUVRVCWAVRZWKUVSXPGVSZUMZYNUUAUCHYPUWEHUWAYPAHUWAUKUVRUWDAHUVTWFUWBQWJW
    LUVSYPUWAVSUWDUWCWBWKUWEXRHVSZUMZYGYTYMXOUWGXTXCYDXFYFXHUWGXQXAXSXBUWGX
    PGLUEUVSUWDUWFVAZVBUWGXRHLUEUWEUWFVCZVBVDUWGXPGYCXEUWHUWGYBXDMUWGXRHYAI
    UWIAUVRUWDUWFVKZVFVGVIUWGYEXGJUWGXPGYAIUWHUWJVFVQVJUWGYKXMFYLXNUWGXRHUW
    IVRUWGYHXJYJXLUWGXPGXIUEUWHVBUWGYIXKJUWGYAIXIUWJWMVQVNWNVPWOWPWRWSWT $.
  $}

  ${
    $d F g $.  $d F s $.  $d F y $.  $d F z $.  $d G g $.  $d G s $.
    $d G y $.  $d G z $.  $d H g $.  $d H s $.  $d H y $.  $d H z $.
    $d N g $.  $d N s $.  $d N y $.  $d N z $.  $d X s $.  $d X y $.
    $d Y g $.  $d Y s $.  $d Y y $.  $d Y z $.  $d g ph $.  $d g s $.
    $d g y $.  $d g z $.  $d ph s $.  $d ph y $.  $d ph z $.  $d s y $.
    $d s z $.  $d y z $.
    mreexexlem2d.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mreexexlem2d.h2 $e |- N = ( mrCls ` A ) $.
    mreexexlem2d.h3 $e |- I = ( mrInd ` A ) $.
    mreexexlem2d.h4 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u.
      {
  y } ) ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    mreexexlem2d.h5 $e |- ( ph -> F C_ ( X \ H ) ) $.
    mreexexlem2d.h6 $e |- ( ph -> G C_ ( X \ H ) ) $.
    mreexexlem2d.h7 $e |- ( ph -> F C_ ( N ` ( G u. H ) ) ) $.
    mreexexlem2d.h8 $e |- ( ph -> ( F u. H ) e. I ) $.
    mreexexlem2d.h9 $e |- ( ph -> Y e. F ) $.
    $( Used in ~ mreexexlem4d to prove the induction step in ~ mreexexd .
       See the proof of Proposition 4.2.1 in [FaureFrolicher] p. 86 to 87.
       (Contributed by David Moews, 1-May-2017.) $)
    mreexexlem2d $p |- ( ph -> E. g e. G ( -. g e. ( F \ { Y } ) /\ ( ( F \ { Y
      }
  ) u. ( H u. { g } ) ) e. I ) ) $=
    ( cv wcel csn cdif wn cun wa wex wrex cfv wss cmre simpr ssun2 difundir
    adantr wceq cin c0 incom ssdifin0 syl eqtr3id minel difsnb sylib uneq2d
    syl2anc eqtrid sseqtrrid mrissd ssdifssd mrcssidd sstrd mrcssvd mrcidmd
    unssd mrcssd sseqtrd sseldd sselid ismri2dad pm2.65da nss simprl simprr
    ssun1 ssneldd unass wral cpw difss unss1 mp1i mrissmrid fveq2d neleqtrd
    difss2d mreexmrid eqeltrrid jca32 ex eximdv mpd df-rex sylibr ) AEUCZHU
    DZXIGMUEZUFZUDUGZXLIXIUEZUHUHZJUDZUIZUIZEUJZXQEHUKAXJXIGIUHZXKUFZKULZUD
    UGZUIZEUJZXSAHYBUMZUGYEAYFMYBUDAYFUIZGYBMYGGHIUHZKULZYBAGYIUMYFTURYGYIY
    BKULYBYGBYHKYBLABLUNULUDZYFNURZOYGHIYBAYFUOAIYBUMYFAIYAYBAXLIUHZIYAIXLU
    PAYAXLIXKUFZUHYLGIXKUQAYMIXLAMIUDUGZYMIUSAMGUDZIGUTZVAUSYNUBAYPGIUTZVAG
    IVBAGLIUFZUMYQVAUSRGLIVCVDVEMGIVFVJMIVGVHVIVKZVLABYAKLNOAXTLXKABXTJLPNU
    AVMVNZVOZVPURVSYGBYAKLYKOVQVTYGBYAKLYKOAYALUMYFYTURVRWAVPAYOYFUBURZWBYG
    BXTJKLMOPYKAXTJUDZYFUAURYGGXTMGIWIUUBWCWDWEEHYBWFVHAYDXREAYDXRAYDUIZXJX
    MXPAXJYCWGZUUDXLYBXIAXLYBUMYDAXLYAYBAYLXLYAXLIWIYSVLUUAVPURAXJYCWHZWJUU
    DXOYLXNUHJXLIXNWKUUDBCDFYLJKLXIAYJYDNURZOPACUCZFUCZDUCUEUHKULUDDUUIUUHU
    EUHKULUUIKULUFWLCLWLFLWMWLYDQURUUDBXTYLJKLUUGOPAUUCYDUAURXLGUMYLXTUMUUD
    GXKWNXLGIWOWPWQUUDHLXIUUDHLIAHYRUMYDSURWTUUEWBUUDYBYLKULXIUUFUUDYAYLKAY
    AYLUSYDYSURWRWSXAXBXCXDXEXFXQEHXGXH $.
  $}

  ${
    $d F i $.  $d G i $.  $d H i $.  $d I i $.
    mreexexlem3d.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mreexexlem3d.h2 $e |- N = ( mrCls ` A ) $.
    mreexexlem3d.h3 $e |- I = ( mrInd ` A ) $.
    mreexexlem3d.h4 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u.
      {
  y } ) ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    mreexexlem3d.h5 $e |- ( ph -> F C_ ( X \ H ) ) $.
    mreexexlem3d.h6 $e |- ( ph -> G C_ ( X \ H ) ) $.
    mreexexlem3d.h7 $e |- ( ph -> F C_ ( N ` ( G u. H ) ) ) $.
    mreexexlem3d.h8 $e |- ( ph -> ( F u. H ) e. I ) $.
    mreexexlem3d.h9 $e |- ( ph -> ( F = (/) \/ G = (/) ) ) $.
    $( Base case of the induction in ~ mreexexd .  (Contributed by David
       Moews, 1-May-2017.) $)
    mreexexlem3d $p |- ( ph -> E. i e. ~P G ( F ~~ i /\ ( i u. H ) e. I ) ) $=
    ( cpw wcel cen wbr cun cv wa wrex c0 wceq simpr wss cdif cin cfv adantr
    cmre uneq1d uncom un0 eqtr3i eqtrdi fveq2d mrissd unssbd mrcssidd unssd
    sseqtrd ssun2 a1i mrissmrcd ssequn1 sylibr ssind disjdif sseqtrdi sylib
    ss0b mpjaodan 0elpw eqeltrdi cvv elfvexd difss2d ssexd enrefg syl breq2
    uneq1 eleq1d anbi12d rspcev syl12anc ) AGHUBZUCGGUDUEZGIUFZJUCZGFUGZUDU
    EZWSIUFZJUCZUHZFWOUIAGUJWOAGUJUKZXDHUJUKZAXDULAXEUHZGUJUMXDXFGILIUNZUOU
    JXFGIXGXFWQIUKGIUMXFBWQIJKLABLURUPUCXEMUQZNOXFGIIKUPZXFGHIUFZKUPZXIAGXK
    UMXESUQXFXJIKXFXJUJIUFZIXFHUJIAXEULUSIUJUFXLIIUJUTIVAVBVCVDVIXFBIKLXHNX
    FGILXFBWQJLOXHAWRXETUQZVEVFVGVHIWQUMXFIGVJVKXMVLGIVMVNAGXGUMXEQUQVOILVP
    VQGVSVRUAVTHWAWBAGWCUCWPAGLWCABURLMWDAGLIQWEWFGWCWGWHTXCWPWRUHFGWOWSGUK
    ZWTWPXBWRWSGGUDWIXNXAWQJWSGIWJWKWLWMWN $.
  $}

  ${
    $d F i $.  $d F j $.  $d F q $.  $d F r $.  $d F s $.  $d F y $.
    $d F z $.  $d G i $.  $d G j $.  $d G q $.  $d G r $.  $d G s $.
    $d G y $.  $d G z $.  $d H i $.  $d H j $.  $d H q $.  $d H r $.
    $d H s $.  $d H y $.  $d H z $.  $d I f $.  $d I g $.  $d I h $.
    $d I i $.  $d I j $.  $d I q $.  $d I r $.  $d L f $.  $d L g $.
    $d L h $.  $d N f $.  $d N g $.  $d N h $.  $d N q $.  $d N s $.
    $d N y $.  $d N z $.  $d X f $.  $d X g $.  $d X h $.  $d X s $.
    $d X y $.  $d f g $.  $d f h $.  $d f i $.  $d f j $.  $d g h $.
    $d g i $.  $d g j $.  $d h i $.  $d h j $.  $d i j $.  $d i ph $.
    $d i q $.  $d i r $.  $d j q $.  $d j r $.  $d ph q $.  $d ph r $.
    $d ph s $.  $d ph y $.  $d ph z $.  $d q r $.  $d q s $.  $d q y $.
    $d q z $.  $d r s $.  $d r y $.  $d r z $.  $d s y $.  $d s z $.
    $d y z $.
    mreexexlem4d.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mreexexlem4d.h2 $e |- N = ( mrCls ` A ) $.
    mreexexlem4d.h3 $e |- I = ( mrInd ` A ) $.
    mreexexlem4d.h4 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u.
      {
  y } ) ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    mreexexlem4d.h5 $e |- ( ph -> F C_ ( X \ H ) ) $.
    mreexexlem4d.h6 $e |- ( ph -> G C_ ( X \ H ) ) $.
    mreexexlem4d.h7 $e |- ( ph -> F C_ ( N ` ( G u. H ) ) ) $.
    mreexexlem4d.h8 $e |- ( ph -> ( F u. H ) e. I ) $.
    mreexexlem4d.h9 $e |- ( ph -> L e. _om ) $.
    mreexexlem4d.h10 $e |- ( ph -> A. h A. f e. ~P ( X \ h ) A. g e. ~P ( X \ h
      )
  ( ( ( f ~~ L \/ g ~~ L ) /\ f C_ ( N ` ( g u. h ) ) /\ ( f u. h ) e. I ) ->
  E. j e. ~P g ( f ~~ j /\ ( j u. h ) e. I ) ) ) $.
    mreexexlem4d.h11 $e |- ( ph -> ( F ~~ suc L \/ G ~~ suc L ) ) $.
    $( Induction step of the induction in ~ mreexexd .  (Contributed by
       David Moews, 1-May-2017.) $)
    mreexexlem4d $p |- ( ph -> E. j e. ~P G ( F ~~ j /\ ( j u. H ) e. I ) ) $=
    ( vr vq vi cv cen wbr cun wcel wa cpw wrex c0 wceq cmre cfv adantr cdif
    csn wral wss animorrl mreexexlem3d wne wex n0 bilani simpr mreexexlem2d
    wn w3a 3anass cvv ad2antrr simpr2 difsnb sylib ssdifssd ssdifd eqsstrrd
    elfvexd difun1 sseqtrrdi simpr1 uncom uneq2i difsnid uneq1d eqtr3id syl
    unass eqtrid fveq2d sseqtrrd simpr3 csuc wo com simplr 3anan12 dif1ennn
    wi sylbir expcom syl2anc orim12d mpd mreexexlemd ad3antrrr ssexd simprl
    wal difss2d simplr1 snssd unssd sselpwd ad3antlr cin simprrl en2sn el2v
    elpwid a1i disjdifr ssdifin0 syl22anc eqbrtrrd eqtr2i simprrr eqeltrrid
    unen breq2 rexlimddv eleq1d anbi12d rspcev syl12anc sylan2br pm2.61dane
    uneq1 adantlr exlimddv ) AJIUKZULUMZUUJLUNZMUOZUPZIKUQZURZJUSAJUSUTZUPB
    CDGIJKLMOPABPVAVBUOZUUQQVCRSACUKZGUKZDUKVEUNOVBUODUUTUUSVEUNOVBUUTOVBVD
    VFCPVFGPUQVFZUUQTVCAJPLVDZVGZUUQUAVCAKUVBVGZUUQUBVCAJKLUNZOVBZVGZUUQUCV
    CAJLUNMUOZUUQUDVCAUUQKUSUTVHVIAJUSVJZUPUHUKZJUOZUUPUHUVIUVKUHVKAUHJVLVM
    AUVKUUPUVIAUVKUPZUIUKZJUVJVEZVDZUOVPZUVOLUVMVEZUNZUNMUOZUPZUUPUIKUVLBCD
    UIGJKLMOPUVJAUURUVKQVCRSAUVAUVKTVCAUVCUVKUAVCAUVDUVKUBVCAUVGUVKUCVCAUVH
    UVKUDVCAUVKVNVOUVMKUOZUVTUPUVLUWAUVPUVSVQZUUPUWAUVPUVSVRUVLUWBUPZUVOUJU
    KZULUMZUWDUVRUNZMUOZUPZUUPUJKUVQVDZUQZUWCFEHIUJUVOUWIUVRMVSNOPUWCBVAPAU
    URUVKUWBQVTWGZUWCUVOUVBUVQVDZPUVRVDZUWCUVOUVOUVQVDZUWLUWCUVPUWNUVOUTUVL
    UWAUVPUVSWAUVMUVOWBWCUWCUVOUVBUVQUWCJUVBUVNAUVCUVKUWBUAVTWDWEWFPLUVQWHZ
    WIUWCUWIUWLUWMUWCKUVBUVQAUVDUVKUWBUBVTWEUWOWIUWCJUWIUVRUNZOVBZUVNUWCJUV
    FUWQAUVGUVKUWBUCVTUWCUWPUVEOUWCUWAUWPUVEUTUVLUWAUVPUVSWJZUWAUWPUWIUVQLU
    NZUNZUVEUVRUWSUWILUVQWKWLUWAUWTUWIUVQUNZLUNUVEUWIUVQLWQUWAUXAKLKUVMWMWN
    WOWRWPWSWTWDUVLUWAUVPUVSXAUWCJNXBZULUMZKUXBULUMZXCZUVONULUMZUWINULUMZXC
    AUXEUVKUWBUGVTUWCUXCUXFUXDUXGUWCNXDUOZUVKUXCUXFXHAUXHUVKUWBUEVTZAUVKUWB
    XEUXCUXHUVKUPZUXFUXCUXJUPUXHUXCUVKVQUXFUXHUXCUVKXFJNUVJXGXIXJXKUWCUXHUW
    AUXDUXGXHUXIUWRUXDUXHUWAUPZUXGUXDUXKUPUXHUXDUWAVQUXGUXHUXDUWAXFKNUVMXGX
    IXJXKXLXMAEUKZNULUMFUKZNULUMXCUXLUXMHUKZUNOVBVGUXLUXNUNMUOVQUXLUUJULUMU
    UJUXNUNMUOUPIUXMUQURXHFPUXNVDUQZVFEUXOVFHXRUVKUWBUFVTXNUWCUWDUWJUOZUWHU
    PZUPZUWDUVQUNZUUOUOJUXSULUMZUXSLUNZMUOZUUPUXRUXSKVSUXRKPVSUWCPVSUOUXQUW
    KVCUXRKPLAUVDUVKUWBUXQUBXOXSXPUXRUWDUVQKUXRUWDKUVQUXRUWDUWIUWCUXPUWHXQY
    IZXSUXRUVMKUWAUVPUVSUVLUXQXTYAYBYCUXRUVOUVNUNZJUXSULUVKUYDJUTAUWBUXQJUV
    JWMYDUXRUWEUVNUVQULUMZUVOUVNYEUSUTZUWDUVQYEUSUTZUYDUXSULUMUWCUXPUWEUWGY
    FUYEUXRUYEUHUIUVJUVMVSVSYGYHYJUYFUXRUVNJYKYJUXRUWDUWIVGUYGUYCUWDKUVQYLW
    PUVOUWDUVNUVQYRYMYNUXRUYAUWFMUYAUWDUWSUNUWFUWDUVQLWQUWSUVRUWDUVQLWKWLYO
    UWCUXPUWEUWGYPYQUUNUXTUYBUPIUXSUUOUUJUXSUTZUUKUXTUUMUYBUUJUXSJULYSUYHUU
    LUYAMUUJUXSLUUGUUAUUBUUCUUDYTUUEYTUUHUUIUUF $.
  $}

  ${
    $d F f $.  $d F g $.  $d F h $.  $d F l $.  $d F q $.  $d G f $.
    $d G g $.  $d G h $.  $d G l $.  $d G q $.  $d H q $.  $d I f $.
    $d I g $.  $d I h $.  $d I i $.  $d I k $.  $d I l $.  $d I q $.
    $d I s $.  $d I y $.  $d I z $.  $d N f $.  $d N g $.  $d N h $.
    $d N k $.  $d N l $.  $d N s $.  $d N y $.  $d N z $.  $d X f $.
    $d X g $.  $d X h $.  $d X k $.  $d X l $.  $d X s $.  $d X y $.
    $d X z $.  $d f g $.  $d f h $.  $d f i $.  $d f k $.  $d f l $.
    $d f ph $.  $d f q $.  $d f s $.  $d f y $.  $d f z $.  $d g h $.
    $d g i $.  $d g k $.  $d g l $.  $d g ph $.  $d g q $.  $d g s $.
    $d g y $.  $d g z $.  $d h i $.  $d h k $.  $d h l $.  $d h ph $.
    $d h q $.  $d h s $.  $d h y $.  $d h z $.  $d i k $.  $d i l $.
    $d i q $.  $d i s $.  $d i y $.  $d i z $.  $d k l $.  $d k ph $.
    $d k s $.  $d k y $.  $d k z $.  $d l ph $.  $d ph q $.  $d ph s $.
    $d ph y $.  $d ph z $.  $d s y $.  $d s z $.  $d y z $.
    mreexexd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mreexexd.h2 $e |- N = ( mrCls ` A ) $.
    mreexexd.h3 $e |- I = ( mrInd ` A ) $.
    mreexexd.h4 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u. { y
      }
  ) ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    mreexexd.h5 $e |- ( ph -> F C_ ( X \ H ) ) $.
    mreexexd.h6 $e |- ( ph -> G C_ ( X \ H ) ) $.
    mreexexd.h7 $e |- ( ph -> F C_ ( N ` ( G u. H ) ) ) $.
    mreexexd.h8 $e |- ( ph -> ( F u. H ) e. I ) $.
    mreexexd.h9 $e |- ( ph -> ( F e. Fin \/ G e. Fin ) ) $.
    $( Exchange-type theorem.  In a Moore system whose closure operator has
       the exchange property, if ` F ` and ` G ` are disjoint from ` H ` ,
       ` ( F u. H ) ` is independent, ` F ` is contained in the closure of
       ` ( G u. H ) ` , and either ` F ` or ` G ` is finite, then there is
       a subset ` q ` of ` G ` equinumerous to ` F ` such that
       ` ( q u. H ) ` is independent.  This implies the case of Proposition
       4.2.1 in [FaureFrolicher] p. 86 where either ` ( A \ B ) ` or
       ` ( B \ A ) ` is finite.  The theorem is proven by induction using
       ~ mreexexlem3d for the base case and ~ mreexexlem4d for the
       induction step.  (Contributed by David Moews, 1-May-2017.)  Remove
       dependencies on ~ ax-rep and ~ axac2 .  (Revised by Brendan Leahy,
       2-Jun-2021.) $)
    mreexexd $p |- ( ph -> E. q e. ~P G ( F ~~ q /\ ( q u. H ) e. I ) ) $=
    ( cbvex4vw.vg cbvex4vw.vf vh vi vl vk cvv cfn wcel ccrd cfv cif elfvexd
    cmre wn wo cen wbr exmid wi ficardid ensymd iftrue breqtrrd a1i orcanai
    wa syl wceq iffalse adantl ex orim12d mpi com cun wss w3a cpw wrex cdif
    cv wral wal ficardom ifclda c0 csuc breq2 orbi12d 3anbi1d imbi1d albidv
    2ralbidv imbi2d weq csn simplrl elpwid simplrr simpr2 simpr3 simpr1 en0
    ad2antrr orbi12i sylib mreexexlem3d ralrimivva alrimiv nfa1 nf3an nfra1
    nfv nfal nfra2w nfan 3ad2ant1 simpll2 simpll3 mreexexlem4d expr ralrimi
    alrimi 3exp com12 a2d finds mpcom mreexexlemd ) AUBUCUDUELFGHIUHFUIUJZF
    UKULZGUKULZUMZJKABUOKMUNQRSTAYLYLUPZUQFYOURUSZGYOURUSZUQYLUTAYLYQYPYRYL
    YQVAAYLFYMYOURYLYMFFVBVCYLYMYNVDVEVFAYPYRAYPVHZGYNYOURYSGUIUJZGYNURUSAY
    LYTUAVGZYTYNGGVBVCVIYPYOYNVJAYLYMYNVKVLVEVMVNVOYOVPUJAUCWCZYOURUSZUBWCZ
    YOURUSZUQZUUBUUDUDWCZVQJULVRZUUBUUGVQIUJZVSZUUBUEWCZURUSUUKUUGVQIUJVHUE
    UUDVTWAZVAZUBKUUGWBZVTZWDUCUUOWDZUDWEZAYLYMYNVPYLYMVPUJAFWFVLYSYTYNVPUJ
    UUAGWFVIWGAUUBUFWCZURUSZUUDUURURUSZUQZUUHUUIVSZUULVAZUBUUOWDUCUUOWDZUDW
    EZVAAUUBWHURUSZUUDWHURUSZUQZUUHUUIVSZUULVAZUBUUOWDUCUUOWDZUDWEZVAAUUBUG
    WCZURUSZUUDUVMURUSZUQZUUHUUIVSZUULVAZUBUUOWDZUCUUOWDZUDWEZVAAUUBUVMWIZU
    RUSZUUDUWBURUSZUQZUUHUUIVSZUULVAZUBUUOWDZUCUUOWDZUDWEZVAAUUQVAUFYOUGUUR
    WHVJZUVEUVLAUWKUVDUVKUDUWKUVCUVJUCUUOUUOUBUWKUVBUVIUULUWKUVAUVHUUHUUIUW
    KUUSUVFUUTUVGUURWHUUBURWJUURWHUUDURWJWKWLWMWOWNWPUFUGWQZUVEUWAAUWLUVDUV
    TUDUWLUVCUVRUCUUOUUOUBUWLUVBUVQUULUWLUVAUVPUUHUUIUWLUUSUVNUUTUVOUURUVMU
    UBURWJUURUVMUUDURWJWKWLWMWOWNWPUURUWBVJZUVEUWJAUWMUVDUWIUDUWMUVCUWGUCUU
    OUUOUBUWMUVBUWFUULUWMUVAUWEUUHUUIUWMUUSUWCUUTUWDUURUWBUUBURWJUURUWBUUDU
    RWJWKWLWMWOWNWPUURYOVJZUVEUUQAUWNUVDUUPUDUWNUVCUUMUCUUOUUOUBUWNUVBUUJUU
    LUWNUVAUUFUUHUUIUWNUUSUUCUUTUUEUURYOUUBURWJUURYOUUDURWJWKWLWMWOWNWPAUVK
    UDAUVJUCUUOUUOUBAUUBUUOUJZUUDUUOUJZVHZVHZUVIUULUWRUVIVHZBCDEUEUUBUUDUUG
    IJKABKUOULUJZUWQUVIMXFNOACWCZEWCZDWCWRVQJULUJDUXBUXAWRVQJULUXBJULWBWDCK
    WDEKVTWDZUWQUVIPXFUWSUUBUUNAUWOUWPUVIWSWTUWSUUDUUNAUWOUWPUVIXAWTUWRUVHU
    UHUUIXBUWRUVHUUHUUIXCUWSUVHUUBWHVJZUUDWHVJZUQUWRUVHUUHUUIXDUVFUXDUVGUXE
    UUBXEUUDXEXGXHXIVMXJXKUVMVPUJZAUWAUWJAUXFUWAUWJVAAUXFUWAUWJAUXFUWAVSZUW
    IUDAUXFUWAUDAUDXOUXFUDXOUVTUDXLXMUXGUWHUCUUOAUXFUWAUCAUCXOUXFUCXOUVTUCU
    DUVSUCUUOXNXPXMUXGUWOUWHUXGUWOVHUWGUBUUOUXGUWOUBAUXFUWAUBAUBXOUXFUBXOUV
    TUBUDUVRUCUUOUUOUBXQXPXMUWOUBXOXRUXGUWOUWPUWGUXGUWQVHZUWFUULUXHUWFVHZBC
    DUCUBEUDUEUUBUUDUUGIUVMJKUXGUWTUWQUWFAUXFUWTUWAMXSXFNOUXGUXCUWQUWFAUXFU
    XCUWAPXSXFUXIUUBUUNUXGUWOUWPUWFWSWTUXIUUDUUNUXGUWOUWPUWFXAWTUXHUWEUUHUU
    IXBUXHUWEUUHUUIXCAUXFUWAUWQUWFXTAUXFUWAUWQUWFYAUXHUWEUUHUUIXDYBVMYCYDVM
    YDYEYFYGYHYIYJYK $.
  $}

  ${
    $d I i $.  $d I s $.  $d I y $.  $d I z $.  $d N s $.  $d N y $.
    $d N z $.  $d S i $.  $d T i $.  $d X s $.  $d X y $.  $d X z $.
    $d i ph $.  $d ph s $.  $d ph y $.  $d ph z $.  $d s y $.  $d s z $.
    $d y z $.
    mreexdomd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mreexdomd.h2 $e |- N = ( mrCls ` A ) $.
    mreexdomd.h3 $e |- I = ( mrInd ` A ) $.
    mreexdomd.h4 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u. {
      y
  } ) ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    mreexdomd.h5 $e |- ( ph -> S C_ ( N ` T ) ) $.
    mreexdomd.h6 $e |- ( ph -> T C_ X ) $.
    mreexdomd.h7 $e |- ( ph -> ( S e. Fin \/ T e. Fin ) ) $.
    mreexdomd.h8 $e |- ( ph -> S e. I ) $.
    $( In a Moore system whose closure operator has the exchange property,
       if ` S ` is independent and contained in the closure of ` T ` , and
       either ` S ` or ` T ` is finite, then ` T ` dominates ` S ` .  This
       is an immediate consequence of ~ mreexexd .  (Contributed by David
       Moews, 1-May-2017.) $)
    mreexdomd $p |- ( ph -> S ~<_ T ) $=
    ( vi c0 cv cen wbr cun wcel cdom cpw cdif mrissd dif0 sseqtrrdi cfv un0
    wa fveq2i eqeltrid mreexexd simprrl wss simprl elpwid wi cvv cmre ssexd
    elfvexd ssdomg syl adantr mpd endomtr syl2anc rexlimddv ) AFSUAZUBUCZVN
    TUDHUEZUNZFGUFUCZSGUGZABCDEFGTHIJSKLMNAFJJTUHZABFHJMKRUIJUJZUKAGJVTPWAU
    KAFGIULGTUDZIULOWBGIGUMUOUKAFTUDFHFUMRUPQUQAVNVSUEZVQUNZUNZVOVNGUFUCZVR
    AWCVOVPURWEVNGUSZWFWEVNGAWCVQUTVAAWGWFVBZWDAGVCUEWHAGJVCABVDJKVFPVEVNGV
    CVGVHVIVJFVNGVKVLVM $.
  $}

  ${
    $d I s $.  $d I y $.  $d I z $.  $d N s $.  $d N y $.  $d N z $.
    $d X s $.  $d X y $.  $d X z $.  $d ph s $.  $d ph y $.  $d ph z $.
    $d s y $.  $d s z $.  $d y z $.
    mreexfidimd.h1 $e |- ( ph -> A e. ( Moore ` X ) ) $.
    mreexfidimd.h2 $e |- N = ( mrCls ` A ) $.
    mreexfidimd.h3 $e |- I = ( mrInd ` A ) $.
    mreexfidimd.h4 $e |- ( ph -> A. s e. ~P X A. y e. X A. z e. ( ( N ` ( s u.
      {
  y } ) ) \ ( N ` s ) ) y e. ( N ` ( s u. { z } ) ) ) $.
    mreexfidimd.h5 $e |- ( ph -> S e. I ) $.
    mreexfidimd.h6 $e |- ( ph -> T e. I ) $.
    mreexfidimd.h7 $e |- ( ph -> S e. Fin ) $.
    mreexfidimd.h8 $e |- ( ph -> ( N ` S ) = ( N ` T ) ) $.
    $( In a Moore system whose closure operator has the exchange property,
       if two independent sets have equal closure and one is finite, then
       they are equinumerous.  Proven by using ~ mreexdomd twice.  This
       implies a special case of Theorem 4.2.2 in [FaureFrolicher] p. 87.
       (Contributed by David Moews, 1-May-2017.) $)
    mreexfidimd $p |- ( ph -> S ~~ T ) $=
    ( cdom wbr cen cfv mrissd mrcssidd sseqtrd wcel orcd mreexdomd sseqtrrd
    cfn olcd sbth syl2anc ) AFGSTGFSTFGUATABCDEFGHIJKLMNAFFIUBZGIUBZABFIJKL
    ABFHJMKOUCZUDRUEABGHJMKPUCZAFUJUFZGUJUFZQUGOUHABCDEGFHIJKLMNAGUOUNABGIJ
    KLUQUDRUIUPAURUSQUKPUHFGULUM $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Algebraic closure systems
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d C c $.  $d C f $.  $d C s $.  $d X c $.  $d X f $.  $d X s $.
    $d X x $.  $d c f $.  $d c s $.  $d c x $.  $d f s $.  $d f x $.
    $d s x $.
    $( A set is an algebraic closure system iff it is specified by some
       function of the finite subsets, such that a set is closed iff it
       does not expand under the operation.  (Contributed by Stefan O'Rear,
       2-Apr-2015.) $)
    isacs $p |- ( C e. ( ACS ` X ) <-> ( C e. ( Moore ` X ) /\ E. f ( f : ~P X
  --> ~P X /\ A. s e. ~P X ( s e. C <-> U. ( f " ( ~P s i^i Fin ) ) C_ s ) ) )
  ) $=
    ( vc vx.wal cacs cfv wcel cvv cmre cpw cv wf wb wral wa wex elfvex crab
    cfn cin cima cuni wss adantr wel wceq fveq2 pweq feq23d raleqdv anbi12d
    exbidv df-acs fvex rabex fvmpt eleq2d eleq2 bibi1d ralbidv anbi2d elrab
    rabeqbidv bitrdi pm5.21nii ) CDGHZIZDJIZCDKHZIZDLZVMAMZNZBMZCIZVNVPLUAU
    BUCUDVPUEZOZBVMPZQZARZQZCDGSVLVJWBCDKSUFVJVICVOBEUGZVROZBVMPZQZARZEVKTZ
    IWCVJVHWICFDFMZLZWKVNNZWEBWKPZQZARZEWJKHZTWIJGWJDUHZWOWHEWPVKWJDKUIWQWN
    WGAWQWLVOWMWFWQWKWKVMVMVNWJDUJZWRUKWQWEBWKVMWRULUMUNVEFABEUOWHEVKDKUPUQ
    URUSWHWBECVKEMZCUHZWGWAAWTWFVTVOWTWEVSBVMWTWDVQVRWSCVPUTVAVBVCUNVDVFVG
    $.
  $}

  ${
    $d C f $.  $d C s $.  $d X f $.  $d X s $.  $d f s $.
    $( Algebraic closure systems are closure systems.  (Contributed by
       Stefan O'Rear, 2-Apr-2015.) $)
    acsmre $p |- ( C e. ( ACS ` X ) -> C e. ( Moore ` X ) ) $=
    ( cbvex4vw.vf v.vs cacs cfv wcel cmre cpw cv cfn cin cima cuni wss wral
    wf wb wa wex isacs simplbi ) ABEFGABHFGBIZUCCJZQDJZAGUDUEIKLMNUEORDUCPS
    CTCDABUAUB $.
  $}

  ${
    $d C f $.  $d C s $.  $d C t $.  $d C y $.  $d F f $.  $d F s $.
    $d F t $.  $d F y $.  $d F z $.  $d X f $.  $d X s $.  $d X t $.
    $d X y $.  $d f s $.  $d f t $.  $d f y $.  $d f z $.  $d s t $.
    $d s y $.  $d s z $.  $d t y $.  $d t z $.  $d y z $.
    isacs2.h1 $e |- F = ( mrCls ` C ) $.
    $( In the definition of an algebraic closure system, we may always take
       the operation being closed over as the Moore closure.  (Contributed
       by Stefan O'Rear, 2-Apr-2015.) $)
    isacs2 $p |- ( C e. ( ACS ` X ) <-> ( C e. ( Moore ` X ) /\ A. s e. ~P X (
      s
  e. C <-> A. y e. ( ~P s i^i Fin ) ( F ` y ) C_ s ) ) ) $=
    ( cbvex4vw.vf vt vz cfv wcel cpw cv cfn cin wss wb wral wa sseq1d isacs
    cacs cmre cima cuni wex ciun wfun wceq ffun funiunfv syl bitr3di bibi2d
    iunss ralbidv pm5.32i exbii simpll elinel1 elpwid adantl simplr mrcsscl
    wf syl3anc ralrimiva ad4ant14 wi weq fveq2 simplll elpwi ad2antlr sstrd
    mrccl syl2anc eleq1 pweq ineq1d sseq2 raleqbidv bibi12d simprr ad2antrr
    mresspw ad3antrrr sseldd rspcdva mpbid mrcssidd vex elpw sylibr elinel2
    elind sstr2 ralimdva cbvralvw sylib mpbird impbida ex exlimdv mrcf fssd
    cmrc fvexi feq1 fveq1 bitrdi anbi12d spcev sylan impbid bitrid bitri
    imp ) CEUBJKCEUCJKZELZXTGMZVEZHMZCKZYAYCLZNOZUDUEZYCPZQZHXTRZSZGUFZSXSB
    MZCKZAMZDJZYMPZAYMLZNOZRZQZBXTRZSGHCEUAXSYLUUBYLYBYDIMZYAJZYCPZIYFRZQZH
    XTRZSZGUFZXSUUBYKUUIGYBYJUUHYBYIUUGHXTYBYHUUFYDYBIYFUUDUGZYCPYHUUFYBUUK
    YGYCYBYAUHUUKYGUIXTXTYAUJIYFYAUKULTIYFUUDYCUOUMUNUPUQURXSUUJUUBXSUUIUUB
    GXSUUIUUBXSUUISZUUABXTUULYMXTKZSZYNYTXSYNYTUUIUUMXSYNSZYQAYSUUOYOYSKZSX
    SYOYMPZYNYQXSYNUUPUSUUPUUQUUOUUPYOYMYOYRNUTVAZVBXSYNUUPVCCYODYMEFVDVFVG
    VHUUNYTSZYNUUDYMPZIYSRZUUSYOYAJZYMPZAYSRZUVAUUNYTUVDUUNYQUVCAYSUUNUUPSZ
    UVBYPPZYQUVCVIUVEUUDYPPZUVFIYPLZNOZYOIAVJZUUDUVBYPUUCYOYAVKTUVEYPCKZUVG
    IUVIRZUVEXSYOEPUVKXSUUIUUMUUPVLZUVEYOYMEUUPUUQUUNUURVBUUMYMEPUULUUPYMEV
    MVNVOZCYODEFVPVQZUVEUUGUVKUVLQHXTYPYCYPUIZYDUVKUUFUVLYCYPCVRUVPUUEUVGIY
    FUVIUVPYEUVHNYCYPVSVTYCYPUUDWAWBWCUULUUHUUMUUPXSYBUUHWDZWEUVECXTYPXSCXT
    PUUIUUMUUPCEWFZWGUVOWHWIWJUVEUVHNYOUVEYOYPPYOUVHKUVECYODEUVMFUVNWKYOYPA
    WLWMWNUUPYONKUUNYOYRNWOVBWPWIUVBYPYMWQULWRXRUVCUUTAYSIAIVJUVBUUDYMYOUUC
    YAVKTWSWTUUSUUGYNUVAQHXTYMHBVJZYDYNUUFUVAYCYMCVRZUVSUUEUUTIYFYSUVSYEYRN
    YCYMVSVTZYCYMUUDWAWBWCUULUUHUUMYTUVQWEUULUUMYTVCWIXAXBVGXCXDXSUUBUUJXSX
    TXTDVEZUUBUUJXSXTCXTDCDEFXEUVRXFUUIUWBUUBSGDDCXGFXHYADUIZYBUWBUUHUUBXTX
    TYADXIUWCUUHYDYPYCPZAYFRZQZHXTRUUBUWCUUGUWFHXTUWCUUFUWEYDUWCUUFUUCDJZYC
    PZIYFRUWEUWCUUEUWHIYFUWCUUDUWGYCUUCYADXJTUPUWHUWDIYFAUVJUWGYPYCUUCYODVK
    TWSXKUNUPUWFUUAHXTBUVSYDYNUWEYTUVTUVSUWDYQAYFYSUWAYCYMYPWAWBWCWSXKXLXMX
    NXCXOXPUQXQ $.
  $}

  ${
    $d C s $.  $d C y $.  $d F s $.  $d F y $.  $d S s $.  $d S y $.
    $d X s $.  $d X y $.  $d s y $.
    acsfiel.h1 $e |- F = ( mrCls ` C ) $.
    $( A set is closed in an algebraic closure system iff it contains all
       closures of finite subsets.  (Contributed by Stefan O'Rear,
       2-Apr-2015.) $)
    acsfiel $p |- ( C e. ( ACS ` X ) -> ( S e. C <-> ( S C_ X /\ A. y e. ( ~P S
  i^i Fin ) ( F ` y ) C_ S ) ) ) $=
    ( v.vs cacs cfv wcel wss wa cv cpw cfn cin wral cmre acsmre wb mress ex
    sylan pm4.71rd wceq eleq1 ineq1d sseq2 raleqbidv bibi12d isacs2 simprbi
    pweq adantr cdm elfvdm elpw2g syl biimpar rspcdva pm5.32da bitrd ) BEHI
    JZCBJZCEKZVDLVEAMDIZCKZACNZOPZQZLVCVDVEVCVDVEVCBERIJZVDVEBESBCEUAUCUBUD
    VCVEVDVJVCVELGMZBJZVFVLKZAVLNZOPZQZTZVDVJTGENZCVLCUEZVMVDVQVJVLCBUFVTVN
    VGAVPVIVTVOVHOVLCUMUGVLCVFUHUIUJVCVRGVSQZVEVCVKWAAGBDEFUKULUNVCCVSJZVEV
    CEHUOZJWBVETBEHUPCEWCUQURUSUTVAVB $.
  $}

  ${
    $d C y $.  $d F y $.  $d S y $.  $d X y $.
    acsfiel2.h1 $e |- F = ( mrCls ` C ) $.
    $( A set is closed in an algebraic closure system iff it contains all
       closures of finite subsets.  (Contributed by Stefan O'Rear,
       3-Apr-2015.) $)
    acsfiel2 $p |- ( ( C e. ( ACS ` X ) /\ S C_ X ) -> ( S e. C <-> A. y e. (
      ~P
  S i^i Fin ) ( F ` y ) C_ S ) ) $=
    ( cacs cfv wcel wss cv cpw cfn cin wral acsfiel baibd ) BEGHICBICEJAKDH
    CJACLMNOABCDEFPQ $.
  $}

  ${
    acsmred.h1 $e |- ( ph -> A e. ( ACS ` X ) ) $.
    $( An algebraic closure system is also a Moore system.  Deduction form
       of ~ acsmre .  (Contributed by David Moews, 1-May-2017.) $)
    acsmred $p |- ( ph -> A e. ( Moore ` X ) ) $=
    ( cacs cfv wcel cmre acsmre syl ) ABCEFGBCHFGDBCIJ $.
  $}

  ${
    $d F a $.  $d F f $.  $d F s $.  $d F t $.  $d V a $.  $d V t $.
    $d X a $.  $d X f $.  $d X s $.  $d X t $.  $d a s $.  $d a t $.
    $d f s $.  $d f t $.  $d s t $.
    $( A closure system determined by a function is a closure system and
       algebraic.  (Contributed by Stefan O'Rear, 3-Apr-2015.) $)
    isacs1i $p |- ( ( X e. V /\ F : ~P X --> ~P X ) -> { s e. ~P X | U. ( F " (
  ~P s i^i Fin ) ) C_ s } e. ( ACS ` X ) ) $=
    ( cbvex4vw.vf vt va wcel cpw cfn cin cima cuni wss wral pweq unieqd cvv
    wa cv wf crab cmre cfv wb wex cacs ssrab2 a1i cint wceq imaeq2d sseq12d
    ineq1d id inss1 elpw2g mpbiri ad2antrr crn imassrn adantl sstrid unissd
    frn unipw sseqtrdi adantr wel inss2 intss1 sspwd ssrind syl ssel2 elrab
    imass2 simprbi adantll sstrd ralrimiva ssint sylibr ssind ismred2 fssxp
    weq elrabd cxp pwexg xpexd ssexg syl2anr simpr elrab3 rgen jctir imaeq1
    feq1 sseq1d bibi2d ralbidv anbi12d spcedv isacs sylanbrc ) DCHZDIZXHBUA
    ZSZBATZIZJKZLZMZXKNZAXHUBZDUCUDHXHXHETZUAZFTZXQHZXRXTIZJKZLZMZXTNZUEZFX
    HOZSZEUFXQDUGUDHXJFXQDXQXHNXJXPAXHUHUIXJXTXQNZSZXPBDXTUJZKZIZJKZLZMZYMN
    AYMXHXKYMUKZXOYQXKYMYRXNYPYRXMYOBYRXLYNJXKYMPUNULQYRUOUMXGYMXHHZXIYJXGY
    SYMDNDYLUPYMDCUQURUSYKYQDYLXJYQDNYJXJYQXHMDXJYPXHXJYPBUTZXHBYOVAXIYTXHN
    XGXHXHBVEVBVCVDDVFVGVHYKYQGTZNZGXTOYQYLNYKUUBGXTYKGFVIZSZYQBUUAIZJKZLZM
    ZUUAUUDYPUUGUUDYOUUFNYPUUGNUUDYNUUEJUUDYMUUAUUCYMUUANYKUUCYMYLUUADYLVJU
    UAXTVKVCVBVLVMYOUUFBVQVNVDYJUUCUUHUUANZXJYJUUCSUUAXQHZUUIXTXQUUAVOUUJUU
    AXHHUUIXPUUIAUUAXHAGWGZXOUUHXKUUAUUKXNUUGUUKXMUUFBUUKXLUUEJXKUUAPUNULQU
    UKUOUMVPVRVNVSVTWAGYQXTWBWCWDWHWEXJYIXIYABYCLZMZXTNZUEZFXHOZSERBXIBXHXH
    WIZNUUQRHBRHXGXHXHBWFXGXHXHRRDCWJZUURWKBUUQRWLWMXJXIUUPXGXIWNUUOFXHXPUU
    NAXTXHAFWGZXOUUMXKXTUUSXNUULUUSXMYCBUUSXLYBJXKXTPUNULQUUSUOUMWOWPWQXRBU
    KZXSXIYHUUPXHXHXRBWSUUTYGUUOFXHUUTYFUUNYAUUTYEUUMXTUUTYDUULXRBYCWRQWTXA
    XBXCXDEFXQDXEXF $.
  $}

  ${
    $d V a $.  $d V b $.  $d V c $.  $d X a $.  $d X b $.  $d X c $.
    $d X x $.  $d a b $.  $d a c $.  $d a d $.  $d a e $.  $d a f $.
    $d a x $.  $d b c $.  $d b d $.  $d b e $.  $d b f $.  $d b x $.
    $d c d $.  $d c e $.  $d c f $.  $d c x $.  $d d e $.  $d d f $.
    $d d x $.  $d e x $.  $d f x $.
    $( Algebraicity is a composable property; combining several algebraic
       closure properties gives another.  (Contributed by Stefan O'Rear,
       3-Apr-2015.) $)
    mreacs $p |- ( X e. V -> ( ACS ` X ) e. ( Moore ` ~P X ) ) $=
    ( vx.wal va cbvex4vw.vf vb vc vd ve cv cfv cpw cmre wcel wss wb wral wa
    cvv iunss cacs wceq fveq2 pweq fveq2d eleq12d wtru acsmre mresspw elpwd
    syl ssriv a1i cint cin cfn cima cuni wex vex mremre mp1i sstr mrerintcl
    wf mpan2 syl2anc cmrc ciun cmpt cxp wel ssel2 acsmred mrcssvd ralrimiva
    eqid adantr sylibr elpw2 fmpttd fssxp vpwex ssexg sylancl adantlr elpwi
    xpex ad2antlr acsfiel2 ralbidva ralbii ralcom bitri bitr4di adantl wfun
    elrint2 funmpt funiunfv ax-mp sseq1i weq iuneq2d sstrid sselda ad2antrr
    inss1 sspwd fvmptd3 sseq1d bitrid bitr3id jca feq1 imaeq1 unieqd bibi2d
    3bitr4d ralbidv anbi12d spcedv isacs sylanbrc ismred2 mptru vtoclg ) CJ
    ZUAKZYHLZMKZNZBUAKZBLZMKZNCBAYHBUBZYIYMYKYOYHBUAUCYPYJYNMYHBUDUEUFYLUGD
    YIYJYIYJLZOUGDYIYQDJZYINZYRYJYHMKZYRYHUHZYSYRYTNYRYJOUUAYRYHUIUKUJULUMY
    RYIOZYJYRUNUOZYINZUGUUBUUCYTNZYJYJEJZVEZFJZUUCNZUUFUUHLZUPUOZUQZURZUUHO
    ZPZFYJQZRZEUSUUDUUBYTYKNZYRYTOZUUEYHSNZUURUUBCUTZSYHVAVBUUBYIYTOUUSDYIY
    TUUAULYRYIYTVCVFYTYRYJVDVGUUBUUQYJYJGYJHYRGJZHJZVHKZKZVIZVJZVEZUUIUVGUU
    KUQZURZUUHOZPZFYJQZRESUVGUUBUVGYJYJVKZOZUVNSNUVGSNUUBUVHUVOUUBGYJUVFYJU
    UBUVBYJNZRZUVFYHOZUVFYJNUVQUVEYHOZHYRQZUVRUUBUVTUVPUUBUVSHYRUUBHDVLZRZU
    VCUVBUVDYHUWBUVCYHYRYIUVCVMZVNZUVDVQZVOVPVRHYRUVEYHTVSUVFYHUVAVTVSWAZYJ
    YJUVGWBUKYJYJCWCZUWGWHUVGUVNSWDWEUUBUVHUVMUWFUUBUVLFYJUUBUUHYJNZRZFHVLZ
    HYRQZHYRIJZUVDKZVIZUUHOZIUUKQZUUIUVKUWIUWKUWMUUHOZIUUKQZHYRQZUWPUWIUWJU
    WRHYRUWIUWARUVCYINZUUHYHOZUWJUWRPUUBUWAUWTUWHUWCWFUWHUXAUUBUWAUUHYHWGZW
    IIUVCUUHUVDYHUWEWJVGWKUWPUWQHYRQZIUUKQUWSUWOUXCIUUKHYRUWMUUHTWLUWQIUUKY
    RHWMWNWOUWHUUIUWKPUUBYJYRHUUHWRWPUVKIUUKUWLUVGKZVIZUUHOZUWIUWPUXEUVJUUH
    UVGWQUXEUVJUBGYJUVFWSIUUKUVGWTXAXBUXFUXDUUHOZIUUKQUWIUWPIUUKUXDUUHTUWIU
    XGUWOIUUKUWIUWLUUKNZRZUXDUWNUUHUXIGUWLUVFUWNYJUVGSUVGVQGIXCHYRUVEUWMUVB
    UWLUVDUCXDUWIUUKYJUWLUWIUUKUUJYJUUJUPXHUWHUUJYJOUUBUWHUUHYHUXBXIWPXEXFU
    XIUWNYHOZUUTUWNSNUXIUWMYHOZHYRQZUXJUUBUXLUWHUXHUUBUXKHYRUWBUVCUWLUVDYHU
    WDUWEVOVPXGHYRUWMYHTVSUVAUWNYHSWDWEXJXKWKXLXMXSVPXNUUFUVGUBZUUGUVHUUPUV
    MYJYJUUFUVGXOUXMUUOUVLFYJUXMUUNUVKUUIUXMUUMUVJUUHUXMUULUVIUUFUVGUUKXPXQ
    XKXRXTYAYBEFUUCYHYCYDWPYEYFYG $.
  $}

  ${
    $d K a $.  $d K b $.  $d K c $.  $d T a $.  $d T b $.  $d T c $.
    $d V a $.  $d V b $.  $d V c $.  $d X a $.  $d X b $.  $d X c $.
    $d a b $.  $d a c $.  $d b c $.
    $( Algebraicity of a conditional point closure condition.  (Contributed
       by Stefan O'Rear, 3-Apr-2015.) $)
    acsfn $p |- ( ( ( X e. V /\ K e. X ) /\ ( T C_ X /\ T e. Fin ) ) -> { a e.
      ~P
  X | ( T C_ a -> K e. a ) } e. ( ACS ` X ) ) $=
    ( vb vc wcel wa wss cfn cv wi cpw wceq c0 wral syl wb adantl csn funmpt
    crab cif cmpt cin cima cuni cacs ciun wfun funiunfv mp1i elinel1 elpwid
    cfv elpwi sylan9ssr velpw sylibr adantll weq eqeq1 ifbid eqid snex ifex
    0ex fvmpt iuneq2dv eqtr3d sseq1d iunss sseq1 bibi1d snssg adantr bitr3d
    biimt 0ss a1i pm2.21 2thd ifbothda ralbidv ad3antlr bitrid inss1 sstrid
    sspwd ralss bi2.04 ralbii elpwg biimparc ad2antlr eleq1 imbi1d ceqsralv
    simplrr biantrud elin bitr4di vex elpw2 bitr3di 3bitrd 3bitrrd rabbidva
    wn wf simpll snelpwi 0elpw ifcl sylancl fmpttd isacs1i syl2anc eqeltrd
    ) DCHZBDHZIZADJZAKHZIZIZAELZJZBYHHZMZEDNZUCFYLFLZAOZBUAZPUDZUEZYHNZKUFZ
    UGUHZYHJZEYLUCZDUIUPZYGYKUUAEYLYGYHYLHZIZUUAGYSGLZAOZYOPUDZUJZYHJZUUGYJ
    MZGYSQZYKUUEYTUUIYHUUEGYSUUFYQUPZUJZYTUUIYQUKUUNYTOUUEFYLYPUBGYSYQULUMU
    UEGYSUUMUUHUUEUUFYSHZIUUFYLHZUUMUUHOUUDUUOUUPYGUUDUUOIUUFDJUUPUUOUUDUUF
    YHDUUOUUFYHUUFYRKUNUOYHDUQZURGDUSUTVAFUUFYPUUHYLYQFGVBYNUUGYOPYMUUFAVCV
    DYQVEUUGYOPBVFVHVGVIRVJVKVLUUJUUHYHJZGYSQZUUEUULGYSUUHYHVMYBUUSUULSYAYF
    UUDYBUURUUKGYSUUGYOYHJZUUKSPYHJZUUKSZUURUUKSYBYOPYOUUHOUUTUURUUKYOUUHYH
    VNVOPUUHOUVAUURUUKPUUHYHVNVOYBUUGIYJUUTUUKYBYJUUTSUUGBYHDVPVQUUGYJUUKSY
    BUUGYJVSTVRUUGXJZUVBYBUVCUVAUUKUVAUVCYHVTWAUUGYJWBWCTWDWEWFWGUUEUULUUOU
    UKMZGYLQZAYSHZYJMZYKUUEYSYLJZUULUVESUUDUVHYGUUDYSYRYLYRKWHUUDYHDUUQWJWI
    TUUKGYSYLWKRUVEUUGUUOYJMZMZGYLQZUUEUVGUVDUVJGYLUUOUUGYJWLWMUUEAYLHZUVKU
    VGSYFUVLYCUUDYEUVLYDADKWNWOWPUVIUVGGAYLUUGUUOUVFYJUUFAYSWQWRWSRWGUUEUVF
    YIYJUUEAYRHZUVFYIUUEUVMUVMYEIUVFUUEYEUVMYCYDYEUUDWTXAAYRKXBXCAYHEXDXEXF
    WRXGXHXIYGYAYLYLYQXKUUBUUCHYAYBYFXLYGFYLYPYLYGYPYLHZYMYLHYGYOYLHZPYLHUV
    NYBUVOYAYFBDXMWPDXNYNYOPYLXOXPVQXQEYQCDXRXSXT $.
  $}

  ${
    $d K a $.  $d V a $.  $d X a $.
    $( Algebraicity of a point closure condition.  (Contributed by Stefan
       O'Rear, 3-Apr-2015.) $)
    acsfn0 $p |- ( ( X e. V /\ K e. X ) -> { a e. ~P X | K e. a } e. ( ACS ` X
      )
  ) $=
    ( wcel wa cv cpw crab c0 wss wi cacs cfv 0ss a1bi rabbii cfn 0fi acsfn
    mpanr12 eqeltrid ) CBEACEFZADGZEZDCHZIJUDKZUELZDUFIZCMNZUEUHDUFUGUEUDOP
    QUCJCKJREUIUJECOSJABCDTUAUB $.
  $}

  ${
    $d E a $.  $d V a $.  $d V b $.  $d X a $.  $d X b $.  $d a b $.
    $( Algebraicity of a one-argument closure condition.  (Contributed by
       Stefan O'Rear, 3-Apr-2015.) $)
    acsfn1 $p |- ( ( X e. V /\ A. b e. X E e. X ) -> { a e. ~P X | A. b e. a E
      e.
  a } e. ( ACS ` X ) ) $=
    ( wcel wral wa cv cpw crab csn wss wi ciin cin cacs cfv wel wb syl snss
    elpwi ralss vex imbi1i ralbii bitrdi rabbiia riinrab eqtr4i cmre mreacs
    cfn simpll simpr snssi ad2antlr snfi a1i acsfn syl22anc ex ralimdva imp
    mreriincl syl2an2r eqeltrid ) CBFZACFZECGZHADIZFZEVLGZDCJZKZVOECEIZLZVL
    MZVMNZDVOKZOPZCQRZVPVTECGZDVOKWBVNWDDVOVLVOFZVNEDSZVMNZECGZWDWEVLCMVNWH
    TVLCUCVMEVLCUDUAWGVTECWFVSVMVQVLEUEUBUFUGUHUIVTEVODCUJUKVIWCVOULRFVKWAW
    CFZECGZWBWCFBCUMVIVKWJVIVJWIECVIVQCFZHZVJWIWLVJHZVIVJVRCMZVRUNFZWIVIWKV
    JUOWLVJUPWKWNVIVJVQCUQURWOWMVQUSUTVRABCDVAVBVCVDVEEWCWACVOVFVGVH $.
  $}

  ${
    $d E a $.  $d K a $.  $d K b $.  $d K c $.  $d V a $.  $d V b $.
    $d V c $.  $d X a $.  $d X b $.  $d X c $.  $d a b $.  $d a c $.
    $d b c $.
    $( Algebraicity of a one-argument closure condition with additional
       constant.  (Contributed by Stefan O'Rear, 3-Apr-2015.) $)
    acsfn1c $p |- ( ( X e. V /\ A. b e. K A. c e. X E e. X ) -> { a e. ~P X |
      A.
  b e. K A. c e. a E e. a } e. ( ACS ` X ) ) $=
    ( wcel wral wa cv cpw crab ciin cin cacs cfv riinrab cmre mreacs acsfn1
    ex ralimdv imp mreriincl syl2an2r eqeltrrid ) DCHZADHGDIZFBIZJAEKZHGUKI
    ZFBIEDLZMUMFBULEUMMZNOZDPQZULFUMEBRUHUPUMSQHUJUNUPHZFBIZUOUPHCDTUHUJURU
    HUIUQFBUHUIUQACDEGUAUBUCUDFUPUNBUMUEUFUG $.
  $}

  ${
    $d E a $.  $d V a $.  $d V b $.  $d V c $.  $d X a $.  $d X b $.
    $d X c $.  $d a b $.  $d a c $.  $d b c $.
    $( Algebraicity of a two-argument closure condition.  (Contributed by
       Stefan O'Rear, 3-Apr-2015.) $)
    acsfn2 $p |- ( ( X e. V /\ A. b e. X A. c e. X E e. X ) -> { a e. ~P X | A.
      b
  e. a A. c e. a E e. a } e. ( ACS ` X ) ) $=
    ( wcel wral wa cv crab wss wi ciin cin cfv wel ralss vex riinrab cpw wb
    cpr cacs elpwi r19.21v impexp prss imbi1i bitr3i ralbii 3bitr3g ralbidv
    bitrd syl rabbiia eqtr4i mreacs ad2antrr cfn simpll simprr prssi ancoms
    cmre ad2ant2lr prfi a1i acsfn syl22anc ralimdva imp mreriincl eqeltrrid
    expr syl2anc ex syl2an2r eqeltrid ) CBGZACGZFCHZECHZIADJZGZFWDHZEWDHZDC
    UAZKZWHECFJZEJZUCZWDLZWEMZFCHZDWHKZNOZCUDPZWIWOECHZDWHKWQWGWSDWHWDWHGWD
    CLZWGWSUBWDCUEWTWGEDQZWFMZECHWSWFEWDCRWTXBWOECWTXAWEMZFWDHFDQZXCMZFCHXB
    WOXCFWDCRXAWEFWDUFXEWNFCXEXDXAIZWEMWNXDXAWEUGXFWMWEWJWKWDFSESUHUIUJUKUL
    UMUNUOUPWOEWHDCTUQVTWRWHVEPGZWCWPWRGZECHZWQWRGBCURZVTWCXIVTWBXHECVTWKCG
    ZIZWBXHXLWBIZWPWHFCWNDWHKZNOZWRWNFWHDCTXMXGXNWRGZFCHZXOWRGVTXGXKWBXJUSX
    LWBXQXLWAXPFCXLWJCGZWAXPXLXRWAIZIZVTWAWLCLZWLUTGZXPVTXKXSVAXLXRWAVBXKXR
    YAVTWAXRXKYAWJWKCVCVDVFYBXTWJWKVGVHWLABCDVIVJVOVKVLFWRXNCWHVMVPVNVQVKVL
    EWRWPCWHVMVRVS $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Noetherian algebraic closure systems
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $( Class of Noetherian closure systems. $)
    cnacs $a class NoeACS $.
  $}

  ${
    $d c g $.  $d c s $.  $d c x $.  $d g s $.  $d g x $.  $d s x $.
    $( Define a closure system of _Noetherian type_ (not standard
       terminology) as an algebraic system where all closed sets are
       finitely generated.  (Contributed by Stefan O'Rear, 4-Apr-2015.) $)
    df-nacs $a |- NoeACS = ( x e. _V |-> { c e. ( ACS ` x ) | A. s e. c E. g e.
      (
  ~P x i^i Fin ) s = ( ( mrCls ` c ) ` g ) } ) $.
  $}

  ${
    $d C c $.  $d C g $.  $d C s $.  $d F c $.  $d F g $.  $d F s $.
    $d X c $.  $d X g $.  $d X s $.  $d X x $.  $d c g $.  $d c s $.
    $d c x $.  $d g s $.  $d g x $.  $d s x $.
    isnacs.h1 $e |- F = ( mrCls ` C ) $.
    $( Expand definition of Noetherian-type closure system.  (Contributed
       by Stefan O'Rear, 4-Apr-2015.) $)
    isnacs $p |- ( C e. ( NoeACS ` X ) <-> ( C e. ( ACS ` X ) /\ A. s e. C E. g
  e. ( ~P X i^i Fin ) s = ( F ` g ) ) ) $=
    ( vc vx.wal cnacs cfv wcel cvv cacs cv wceq cpw cfn wrex wral cmrc crab
    cin wa elfvex adantr pweq ineq1d rexeqdv ralbidv rabeqbidv df-nacs fvex
    fveq2 rabex fvmpt eleq2d eqtr4di fveq1d eqeq2d rexbidv raleqbi1dv elrab
    bitrdi pm5.21nii ) CEIJZKZELKZCEMJZKZBNZANZDJZOZAEPZQUBZRZBCSZUCZCEIUDV
    IVGVQCEMUDUEVGVFCVJVKGNZTJZJZOZAVORZBVSSZGVHUAZKVRVGVEWECHEWBAHNZPZQUBZ
    RZBVSSZGWFMJZUAWELIWFEOZWJWDGWKVHWFEMUMWLWIWCBVSWLWBAWHVOWLWGVNQWFEUFUG
    UHUIUJHABGUKWDGVHEMULUNUOUPWDVQGCVHWCVPBVSCVSCOZWBVMAVOWMWAVLVJWMVKVTDW
    MVTCTJDVSCTUMFUQURUSUTVAVBVCVD $.
  $}

  ${
    $d C g $.  $d C s $.  $d F g $.  $d F s $.  $d S g $.  $d S s $.
    $d X g $.  $d X s $.  $d g s $.
    nacsfg.h1 $e |- F = ( mrCls ` C ) $.
    $( In a Noetherian-type closure system, all closed sets are finitely
       generated.  (Contributed by Stefan O'Rear, 4-Apr-2015.) $)
    nacsfg $p |- ( ( C e. ( NoeACS ` X ) /\ S e. C ) -> E. g e. ( ~P X i^i Fin
      )
  S = ( F ` g ) ) $=
    ( v.vs wcel cnacs cfv cv wceq cpw cfn cin wrex wral cacs isnacs simprbi
    eqeq1 rexbidv rspcva sylan2 ancoms ) CBHZBEIJHZCAKDJZLZAEMNOZPZUGUFGKZU
    HLZAUJPZGBQZUKUGBERJHUOAGBDEFSTUNUKGCBULCLUMUIAUJULCUHUAUBUCUDUE $.
  $}

  ${
    $d C g $.  $d C s $.  $d F g $.  $d F s $.  $d X g $.  $d X s $.
    $d g s $.
    isnacs2.h1 $e |- F = ( mrCls ` C ) $.
    $( Express Noetherian-type closure system with fewer quantifiers.
       (Contributed by Stefan O'Rear, 4-Apr-2015.) $)
    isnacs2 $p |- ( C e. ( NoeACS ` X ) <-> ( C e. ( ACS ` X ) /\ ( F " ( ~P X
  i^i Fin ) ) = C ) ) $=
    ( v.vs cbvex4vw.vg cnacs cfv wcel cacs cv wceq cpw cfn wrex wral wa wss
    3syl bitr4di cin cima isnacs eqcom rexbii wfn wb cmre acsmre mrcf inss1
    wf ffn fvelimab sylancl bitr4id ralbidv dfss3 crn imassrn frn biantrurd
    sstrid eqss bitrd pm5.32i bitri ) ACGHIACJHIZEKZFKBHZLZFCMZNUAZOZEAPZQV
    HBVMUBZALZQFEABCDUCVHVOVQVHVOAVPRZVQVHVOVIVPIZEAPVRVHVNVSEAVHVNVJVILZFV
    MOZVSVKVTFVMVIVJUDUEVHBVLUFZVMVLRVSWAUGVHACUHHIZVLABULZWBACUIZABCDUJZVL
    ABUMSVLNUKFVLVMVIBUNUOUPUQEAVPURTVHVRVPARZVRQVQVHWGVRVHVPBUSZABVMUTVHWC
    WDWHARWEWFVLABVASVCVBVPAVDTVEVFVG $.
  $}

  ${
    $d C g $.  $d F g $.  $d S g $.  $d X g $.
    mrefg2.h1 $e |- F = ( mrCls ` C ) $.
    $( Slight variation on finite generation for closure systems.
       (Contributed by Stefan O'Rear, 4-Apr-2015.) $)
    mrefg2 $p |- ( C e. ( Moore ` X ) -> ( E. g e. ( ~P X i^i Fin ) S = ( F ` g
      )
  <-> E. g e. ( ~P S i^i Fin ) S = ( F ` g ) ) ) $=
    ( cmre cfv wcel cv wceq cpw cfn cin wb wa wss elpw 3bitr4g elin mrcssid
    simpr mrcssv adantr impbida anbi1d pweq ineq1d eleq2d bibi2d syl5ibrcom
    sstrd vex pm5.32rd rexbidv2 ) BEGHIZCAJZDHZKZUSAELZMNZCLZMNZUPUSUQVAIZU
    QVCIZUPVDVEOUSVDUQURLZMNZIZOUPUQUTIZUQMIZPUQVFIZVJPVDVHUPVIVKVJUPUQEQZU
    QURQZVIVKUPVLVMBUQDEFUAUPVMPUQUREUPVMUBUPUREQVMBUQDEFUCUDULUEUQEAUMZRUQ
    URVNRSUFUQUTMTUQVFMTSUSVEVHVDUSVCVGUQUSVBVFMCURUGUHUIUJUKUNUO $.
  $}

  ${
    $d C g $.  $d F g $.  $d S g $.  $d X g $.
    mrefg3.h1 $e |- F = ( mrCls ` C ) $.
    $( Slight variation on finite generation for closure systems.
       (Contributed by Stefan O'Rear, 4-Apr-2015.) $)
    mrefg3 $p |- ( ( C e. ( Moore ` X ) /\ S e. C ) -> ( E. g e. ( ~P X i^i Fin
      )
  S = ( F ` g ) <-> E. g e. ( ~P S i^i Fin ) S C_ ( F ` g ) ) ) $=
    ( cmre cfv wcel wa cv wceq cpw cfn cin wrex wss wb mrefg2 adantr simpll
    eqss inss1 sseli elpwid adantl simplr mrcsscl syl3anc biantrud rexbidva
    bitr4id bitrd ) BEGHIZCBIZJZCAKZDHZLZAEMNOPZUSACMZNOZPZCURQZAVBPUNUTVCR
    UOABCDEFSTUPUSVDAVBUPUQVBIZJZUSVDURCQZJVDCURUBVFVGVDVFUNUQCQZUOVGUNUOVE
    UAVEVHUPVEUQCVBVAUQVANUCUDUEUFUNUOVEUGBUQDCEFUHUIUJULUKUM $.
  $}

  ${
    $( A closure system of Noetherian type is algebraic.  (Contributed by
       Stefan O'Rear, 4-Apr-2015.) $)
    nacsacs $p |- ( C e. ( NoeACS ` X ) -> C e. ( ACS ` X ) ) $=
    ( cnacs cfv wcel cacs cmrc cpw cfn cin cima wceq eqid isnacs2 simplbi )
    ABCDEABFDEAGDZBHIJKALAPBPMNO $.
  $}

