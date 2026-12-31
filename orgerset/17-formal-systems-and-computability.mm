$(
###############################################################################
  FORMAL SYSTEMS AND COMPUTABILITY
###############################################################################
$)



$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Formal languages
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Syntax of propositional logic
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( A variable in a sentence of propositional calculus. $)
    cpropvar $a class propvar $.
  $}

  ${
    $( The negation of a sentence of propositional calculus. $)
    cpropneg $a class prop-. $.
  $}

  ${
    $( The implication between two sentences of propositional calculus. $)
    cpropimp $a class prop-> $.
  $}

  ${
    $( The language of Propositional Calculus. $)
    cprop $a class PROP $.
  $}

  ${
    $d A w $.  $d A x $.  $d A z $.  $d n x $.  $d w x $.  $d x z $.
    dfproplem.h1 $e |- A e. _V $.
    $( Given a set A, the set of all variables encoded as natural numbers,
       negations of elements in A, and implications between elements of A
       forms a set.  This lemma is used when using ~ fvmptd on the defining
       function of ` PROP ` .  (Contributed by Thomas van Maaren,
       21-Aug-2026.) $)
    dfproplem $p |- { x | ( E. z e. A ( x = ( prop-. ` z ) \/ E. w e. A x = ( w
  prop-> z ) ) \/ E. n e. NN x = ( propvar ` n ) ) } e. _V $=
    ( cv cfv csn ciun cun cn wceq wrex wo cab iunsn eqtri snex iunex co cvv
    cpropneg cpropimp cpropvar wcel df-iun df-sn uneq12i unab eqabri rexbii
    abbii unex nnex eqeltrri ) CBCGZUCHZIZDBDGUQUDUAZIZJZKZJZELEGUEHZIZJZKZ
    AGZURMZVIUTMDBNZOZCBNZVIVEMELNZOAPZUBVHVMAPZVNAPZKVOVDVPVGVQVDVIVCUFZCB
    NZAPVPCBVCAUGVSVMAVRVLCBVLAVCVCVJAPZVKAPZKVLAPUSVTVBWAAURUHDBUTAQUIVJVK
    AUJRUKULUMRELVEAQUIVMVNAUJRVDVGCBVCFUSVBURSDBVAFUTSTUNTELVFUOVESTUNUP
    $.
  $}

  ${
    $( Variables in sentences of propositional calculus are encoded by
       appending a zero after the number of the variable.  (Contributed by
       Thomas van Maaren, 21-Aug-2026.) $)
    df-propvar $a |- propvar = ( n e. NN |-> ( <" n "> ++ <" 0 "> ) ) $.
  $}

  ${
    $( The negation of a sentence of propositional calculus is encoded by
       appending a one after the sentence.  (Contributed by Thomas van
       Maaren, 21-Aug-2026.) $)
    df-propneg $a |- prop-. = ( x e. _V |-> ( x ++ <" 1 "> ) ) $.
  $}

  ${
    $d x y $.
    $( The implication between two sentences of propositional calculus is
       encoded by concatenating the two sentences and appending a two at
       the end.  (Contributed by Thomas van Maaren, 21-Aug-2026.) $)
    df-propimp $a |- prop-> = ( x e. _V , y e. _V |-> ( ( x ++ y ) ++ <" 2 "> )
      )
  $.
  $}

  ${
    $d n w $.  $d n x $.  $d n y $.  $d n z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Define the language of propositional calculus.  This definition is
       noncircular.  For a more usable and intuitive, but circular,
       definition see ~ dfprop .  (Contributed by Thomas van Maaren,
       21-Aug-2026.) $)
    df-prop $a |- PROP = setrecs ( ( y e. _V |-> { x | ( E. z e. y ( x = (
      prop-.
  ` z ) \/ E. w e. y x = ( w prop-> z ) ) \/ E. n e. NN x = ( propvar ` n ) ) }
  ) ) $.
  $}

  ${
    $d n w $.  $d n x $.  $d n y $.  $d n z $.  $d w x $.  $d w y $.
    $d w z $.  $d x y $.  $d x z $.  $d y z $.
    $( Variables encoded as natural numbers are sentences of propositional
       calculus.  (Contributed by Thomas van Maaren, 21-Aug-2026.) $)
    varprop $p |- ( n e. NN -> ( propvar ` n ) e. PROP ) $=
    ( vy.tru vx.wal vz vw cv cn wcel c0 cvv cfv wceq wrex wo cpropvar cprop
    cab 0ex a1i ax-mp cpropneg cpropimp co cmpt df-prop wss 0ss setrec1 wal
    wi wa rspe olcd ex alrimiv elab6g sylibr rexeq orbi2d rexeqbi1dv orbi1d
    wb fvex abbidv eqid dfproplem fvmpt eleqtrrdi sseldd ) AFZGHZIBJCFZDFZU
    AKLZVLEFVMUBUCLZEBFZMZNZDVPMZVLVJOKZLZAGMZNZCQZUDZKZPVTVKIPWECBDEAUEIJH
    ZVKRSIPUFVKPUGSUHVKVTVNVOEIMZNZDIMZWBNZCQZWFVKWAWKUJZCUIZVTWLHZVKWMCVKW
    AWKVKWAUKWBWJWAAGULUMUNUOVTJHWOWNVBVJOVCWKCVTJUPTUQWGWFWLLRBIWDWLJWEVPI
    LZWCWKCWPVSWJWBVRWIDVPIWPVQWHVNVOEVPIURUSUTVAVDWEVECIDEARVFVGTVHVI $.
  $}

  ${
    $d n u $.  $d n w $.  $d n x $.  $d n y $.  $d n z $.  $d u w $.
    $d u x $.  $d u y $.  $d u z $.  $d w x $.  $d w y $.  $d w z $.
    $d x y $.  $d x z $.  $d y z $.
    $( The negation of a sentence of propositional calculus is a sentence
       of propositional calculus.  (Contributed by Thomas van Maaren,
       21-Aug-2026.) $)
    negprop $p |- ( x e. PROP -> ( prop-. ` x ) e. PROP ) $=
    ( vy.tru vu vz vw vn cv cprop wcel csn cvv cpropneg cfv wceq wrex wo wa
    cab wex ax-mp cpropimp co cpropvar cmpt df-prop snexg snssi setrec1 wal
    cn wi weq velsn anbi1i exbii fveq2 eqeq2d equsexvw bitri bilanri df-rex
    biimpri orc reximi orcd 3syl ex alrimiv fvex elab6g sylibr vsnex orbi2d
    wb rexeq rexeqbi1dv orbi1d abbidv eqid dfproplem fvmpt eleqtrrdi sseldd
    ) AGZHIZWDJZBKCGZDGZLMZNZWGEGWHUAUBNZEBGZOZPZDWLOZWGFGUCMNFUJOZPZCRZUDZ
    MZHWDLMZWEWFHWSCBDEFUEWDHUFWDHUGUHWEXAWJWKEWFOZPZDWFOZWPPZCRZWTWEWGXANZ
    XEUKZCUIZXAXFIZWEXHCWEXGXEWEXGQWHWFIZWJQZDSZWJDWFOZXEXMXGWEXMDAULZWJQZD
    SXGXLXPDXKXOWJDWDUMUNUOWJXGDAXOWIXAWGWHWDLUPUQURUSUTXNXMWJDWFVAVBXNXDWP
    WJXCDWFWJXBVCVDVEVFVGVHXAKIXJXIVNWDLVIXECXAKVJTVKWFKIWTXFNAVLZBWFWRXFKW
    SWLWFNZWQXECXRWOXDWPWNXCDWLWFXRWMXBWJWKEWLWFVOVMVPVQVRWSVSCWFDEFXQVTWAT
    WBWC $.
  $}

  ${
    $d n u $.  $d n v $.  $d n w $.  $d n x $.  $d n y $.  $d n z $.
    $d u v $.  $d u w $.  $d u x $.  $d u y $.  $d u z $.  $d v w $.
    $d v x $.  $d v y $.  $d v z $.  $d w x $.  $d w y $.  $d w z $.
    $d x z $.  $d y z $.
    $( The implication between two sentences of propositional calculus is a
       sentence of propositional calculus.  (Contributed by Thomas van
       Maaren, 21-Aug-2026.) $)
    impprop $p |- ( ( x e. PROP /\ y e. PROP ) -> ( x prop-> y ) e. PROP ) $=
    ( vw vz vv vu vn cv cprop wcel wa cvv wceq cpropimp wrex wo wex weq vex
    sylibr cpr cpropneg cfv co cpropvar cab cmpt df-prop prex prssi setrec1
    cn a1i wi wal w3a oveq2 eqeq2d oveq1 ceqsex2v 3anass exbii 19.42v bitri
    bilanri sylib olc elpr orc anim1i eximi df-rex olcd anim12i syl orcd ex
    alrimiv wb ovex elab6g ax-mp rexeq orbi2d rexeqbi1dv orbi1d abbidv eqid
    dfproplem fvmpt eleqtrrdi sseldd ) AHZIJBHZIJKZWMWNUAZCLDHZEHZUBUCMZWQF
    HZWRNUDZMZFCHZOZPZEXCOZWQGHUEUCMGULOZPZDUFZUGZUCZIWMWNNUDZWOWPIXJDCEFGU
    HWPLJZWOWMWNUIZUMWMWNIUJUKWOXLWSXBFWPOZPZEWPOZXGPZDUFZXKWOWQXLMZXRUNZDU
    OZXLXSJZWOYADWOXTXRWOXTKZXQXGYDWRWPJZXPKZEQZXQYDEBRZFARZXBKZFQZKZEQZYGY
    DYHYIXBUPZFQZEQZYMYPXTWOXBWQWTWNNUDZMXTEWNWMFBSASYHXAYQWQWRWNWTNUQURYIY
    QXLWQWTWMWNNUSURUTVEYOYLEYOYHYJKZFQYLYNYRFYHYIXBVAVBYHYJFVCVDVBVFYLYFEY
    HYEYKXPYHEARZYHPYEYHYSVGWRWMWNESVHTYKXOWSYKWTWPJZXBKZFQXOYJUUAFYIYTXBYI
    YIFBRZPYTYIUUBVIWTWMWNFSVHTVJVKXBFWPVLTVMVNVKVOXPEWPVLTVPVQVRXLLJYCYBVS
    WMWNNVTXRDXLLWAWBTXMXKXSMXNCWPXIXSLXJXCWPMZXHXRDUUCXFXQXGXEXPEXCWPUUCXD
    XOWSXBFXCWPWCWDWEWFWGXJWHDWPEFGXNWIWJWBWKWL $.
  $}

  ${
    $d n x $.  $d w x $.  $d w z $.  $d x z $.
    $( The set of variables encoded as a natural number, negations of
       sentences of propositional calculus, and implications between
       sentences of propositional calculus is a subset of ` PROP ` .
       (Contributed by Thomas van Maaren, 21-Aug-2026.) $)
    dfprop1 $p |- { x | ( E. z e. PROP ( x = ( prop-. ` z ) \/ E. w e. PROP x =
      (
  w prop-> z ) ) \/ E. n e. NN x = ( propvar ` n ) ) } C_ PROP $=
    ( cv cpropneg cfv wceq cprop wrex wo cn wcel simpr adantr eqeltrd simpl
    wa wex rexlimiva cpropimp co negprop df-rex anbi2i 19.42v bitr4i simprr
    cpropvar impprop syl2an2 exlimiv sylbi jaodan varprop jaoi abssi ) AEZB
    EZFGZHZURCEZUSUAUBZHZCIJZKZBIJZURDEZUIGZHZDLJZKAIVGURIMZVKVFVLBIUSIMZVA
    VLVEVMVARURUTIVMVANVMUTIMVABUCOPVMVERZVMVBIMZVDRZRZCSZVLVNVMVPCSZRVRVEV
    SVMVDCIUDUEVMVPCUFUGVQVLCVQURVCIVMVOVDUHVPVOVMVMVCIMVOVDQVMVPQCBUJUKPUL
    UMUNTVJVLDLVHLMZVJRURVIIVTVJNVTVIIMVJDUOOPTUPUQ $.
  $}

  ${
    $d a n $.  $d a w $.  $d a x $.  $d a y $.  $d a z $.  $d n w $.
    $d n x $.  $d n y $.  $d n z $.  $d w x $.  $d w y $.  $d w z $.
    $d x y $.  $d x z $.  $d y z $.
    $( Every sentence of propositional calculus is either a variable
       encoded as a natural number, a negation of a sentence of
       propositional calculus, or an implication between two sentences of
       propositional calculus.  (Contributed by Thomas van Maaren,
       21-Aug-2026.) $)
    dfprop2 $p |- PROP C_ { x | ( E. z e. PROP ( x = ( prop-. ` z ) \/ E. w e.
  PROP x = ( w prop-> z ) ) \/ E. n e. NN x = ( propvar ` n ) ) } $=
    ( vy.tru va cprop cv cpropneg cfv wceq cpropimp wrex wo cab wtru ssrexv
    wss cvv orim1d co cpropvar cn cmpt df-prop wi wal dfprop1 sstr2 mpi weq
    rexeq orbi2d rexeqbi1dv orbi1d abbidv eqid vex dfproplem orim2d reximdv
    fvmpt elv syld ss2abdv eqsstrid syl ax-gen a1i setrec2v mptru ) GAHZBHZ
    IJKZVLCHVMLUAKZCGMZNZBGMZVLDHUBJKDUCMZNZAOZRPGWAESVNVOCEHZMZNZBWBMZVSNZ
    AOZUDZFAEBCDUEFHZWARZWIWHJZWARZUFZFUGPWMFWJWIGRZWLWJWAGRWNABCDUHWIWAGUI
    UJWNWKVNVOCWIMZNZBWIMZVSNZAOZWAWKWSKFEWIWGWSSWHEFUKZWFWRAWTWEWQVSWDWPBW
    BWIWTWCWOVNVOCWBWIULUMUNUOUPWHUQAWIBCDFURUSVBVCWNWRVTAWNWRWPBGMZVSNVTWN
    WQXAVSWPBWIGQTWNXAVRVSWNWPVQBGWNWOVPVNVOCWIGQUTVATVDVEVFVGVHVIVJVK $.
  $}

  ${
    $d n w $.  $d n x $.  $d n z $.  $d w x $.  $d w z $.  $d x z $.
    $( The set of sentences of propositional calculus is equal to the set
       of sentences that are either a variable encoded as a natural number,
       a negation of a sentence propositional calculus, or an implication
       between two sentences of propositional calculus.  (Contributed by
       Thomas van Maaren, 21-Aug-2026.) $)
    dfprop $p |- PROP = { x | ( E. z e. PROP ( x = ( prop-. ` z ) \/ E. w e.
      PROP
  x = ( w prop-> z ) ) \/ E. n e. NN x = ( propvar ` n ) ) } $=
    ( cprop cv cpropneg cfv wceq cpropimp co wo cpropvar cn dfprop2 dfprop1
    wrex cab eqssi ) EAFZBFZGHITCFUAJKICEQLBEQTDFMHIDNQLARABCDOABCDPS $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Metamath systems
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Statements, substitutions and derivability
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( The set of constants. $)
    cmcn $a class mCN $.
  $}

  ${
    $( The set of variables. $)
    cmvar $a class mVR $.
  $}

  ${
    $( The type function. $)
    cmty $a class mType $.
  $}

  ${
    $( The set of variable typecodes. $)
    cmvt $a class mVT $.
  $}

  ${
    $( The set of typecodes. $)
    cmtc $a class mTC $.
  $}

  ${
    $( The set of axioms. $)
    cmax $a class mAx $.
  $}

  ${
    $( The set of raw expressions. $)
    cmrex $a class mREx $.
  $}

  ${
    $( The set of expressions. $)
    cmex $a class mEx $.
  $}

  ${
    $( The set of distinct variables. $)
    cmdv $a class mDV $.
  $}

  ${
    $( The variables in an expression. $)
    cmvrs $a class mVars $.
  $}

  ${
    $( The set of raw substitutions. $)
    cmrsub $a class mRSubst $.
  $}

  ${
    $( The set of substitutions. $)
    cmsub $a class mSubst $.
  $}

  ${
    $( The set of variable hypotheses. $)
    cmvh $a class mVH $.
  $}

  ${
    $( The set of pre-statements. $)
    cmpst $a class mPreSt $.
  $}

  ${
    $( The reduct of a pre-statement. $)
    cmsr $a class mStRed $.
  $}

  ${
    $( The set of statements. $)
    cmsta $a class mStat $.
  $}

  ${
    $( The set of formal systems. $)
    cmfs $a class mFS $.
  $}

  ${
    $( The closure of a set of statements. $)
    cmcls $a class mCls $.
  $}

  ${
    $( The set of provable pre-statements. $)
    cmpps $a class mPPSt $.
  $}

  ${
    $( The set of theorems. $)
    cmthm $a class mThm $.
  $}

  ${
    $( Define the set of constants in a Metamath formal system.
       (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-mcn $a |- mCN = Slot 1 $.
  $}

  ${
    $( Define the set of variables in a Metamath formal system.
       (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-mvar $a |- mVR = Slot 2 $.
  $}

  ${
    $( Define the type function in a Metamath formal system.  (Contributed
       by Mario Carneiro, 14-Jul-2016.) $)
    df-mty $a |- mType = Slot 3 $.
  $}

  ${
    $( Define the set of typecodes in a Metamath formal system.
       (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-mtc $a |- mTC = Slot 4 $.
  $}

  ${
    $( Define the set of axioms in a Metamath formal system.  (Contributed
       by Mario Carneiro, 14-Jul-2016.) $)
    df-mmax $a |- mAx = Slot 5 $.
  $}

  ${
    $( Define the set of variable typecodes in a Metamath formal system.
       (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-mvt $a |- mVT = ( t e. _V |-> ran ( mType ` t ) ) $.
  $}

  ${
    $( Define the set of "raw expressions", which are expressions without a
       typecode attached.  (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-mrex $a |- mREx = ( t e. _V |-> Word ( ( mCN ` t ) u. ( mVR ` t ) ) ) $.
  $}

  ${
    $( Define the set of expressions, which are strings of constants and
       variables headed by a typecode constant.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mex $a |- mEx = ( t e. _V |-> ( ( mTC ` t ) X. ( mREx ` t ) ) ) $.
  $}

  ${
    $( Define the set of distinct variable conditions, which are pairs of
       distinct variables.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-mdv $a |- mDV = ( t e. _V |-> ( ( ( mVR ` t ) X. ( mVR ` t ) ) \ _I ) )
      $.
  $}

  ${
    $d e t $.
    $( Define the set of variables in an expression.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mvrs $a |- mVars = ( t e. _V |-> ( e e. ( mEx ` t ) |-> ( ran ( 2nd ` e
      )
  i^i ( mVR ` t ) ) ) ) $.
  $}

  ${
    $d t v $.
    $( Define the mapping from variables to their variable hypothesis.
       (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-mvh $a |- mVH = ( t e. _V |-> ( v e. ( mVR ` t ) |-> <. ( ( mType ` t )
      `
  v ) , <" v "> >. ) ) $.
  $}

  ${
    $d d t $.
    $( Define the set of all pre-statements.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mpst $a |- mPreSt = ( t e. _V |-> ( ( { d e. ~P ( mDV ` t ) | `' d = d }
  X. ( ~P ( mEx ` t ) i^i Fin ) ) X. ( mEx ` t ) ) ) $.
  $}

  ${
    $d a h $.  $d a s $.  $d a t $.  $d a z $.  $d h s $.  $d h t $.
    $d h z $.  $d s t $.  $d s z $.  $d t z $.
    $( Define the reduct of a pre-statement.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-msr $a |- mStRed = ( t e. _V |-> ( s e. ( mPreSt ` t ) |-> [_ ( 2nd ` (
  1st ` s ) ) / h ]_ [_ ( 2nd ` s ) / a ]_ <. ( ( 1st ` ( 1st ` s ) ) i^i [_ U.
  ( ( mVars ` t ) " ( h u. { a } ) ) / z ]_ ( z X. z ) ) , h , a >. ) ) $.
  $}

  ${
    $( Define the set of all statements.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-msta $a |- mStat = ( t e. _V |-> ran ( mStRed ` t ) ) $.
  $}

  ${
    $d t v $.
    $( Define the set of all formal systems.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mfs $a |- mFS = { t | ( ( ( ( mCN ` t ) i^i ( mVR ` t ) ) = (/) /\ (
      mType
  ` t ) : ( mVR ` t ) --> ( mTC ` t ) ) /\ ( ( mAx ` t ) C_ ( mStat ` t ) /\ A.
  v e. ( mVT ` t ) -. ( `' ( mType ` t ) " { v } ) e. Fin ) ) } $.
  $}

  ${
    $d T t $.
    mvtval.h1 $e |- V = ( mVT ` T ) $.
    mvtval.h2 $e |- Y = ( mType ` T ) $.
    $( The set of variable typecodes.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mvtval $p |- V = ran Y $=
    ( vt cmvt cfv cmty crn cvv wcel wceq cv fveq2 rneqd df-mvt fvex fvprc
    c0 rnex fvmpt wn rn0 eqcomi 3eqtr4a pm2.61i rneqi 3eqtr4i ) AGHZAIHZJZB
    CJAKLZUJULMFAFNZIHZJULKGUNAMUOUKUNAIOPFQUKAIRUAUBUMUCZTTJZUJULUQTUDUEAG
    SUPUKTAISPUFUGDCUKEUHUI $.
  $}

  ${
    $d C t $.  $d T t $.  $d V t $.
    mrexval.h1 $e |- C = ( mCN ` T ) $.
    mrexval.h2 $e |- V = ( mVR ` T ) $.
    mrexval.h3 $e |- R = ( mREx ` T ) $.
    $( The set of "raw expressions", which are expressions without a
       typecode, that is, just sequences of constants and variables.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mrexval $p |- ( T e. W -> R = Word ( C u. V ) ) $=
    ( vt wcel cmrex cfv cun cword cvv wceq cmcn cmvar fveq2 eqtr4di elex cv
    uneq12d wrdeq syl df-mrex fvex unex wrdexi fvmpt3i eqtrid ) CEJZBCKLZAD
    MZNZHULCOJUMUOPCEUAICIUBZQLZUPRLZMZNZUOOKUPCPZUSUNPUTUOPVAUQAURDVAUQCQL
    AUPCQSFTVAURCRLDUPCRSGTUCUSUNUDUEIUFUSUQURUPQUGUPRUGUHUIUJUEUK $.
  $}

  ${
    $d K t $.  $d R t $.  $d T t $.
    mexval.h1 $e |- K = ( mTC ` T ) $.
    mexval.h2 $e |- E = ( mEx ` T ) $.
    mexval.h3 $e |- R = ( mREx ` T ) $.
    $( The set of expressions, which are pairs whose first element is a
       typecode, and whose second element is a raw expression.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mexval $p |- E = ( K X. R ) $=
    ( vt cmex cfv cxp cvv wceq cmtc cmrex fveq2 eqtr4di fvex c0 fvprc cv wn
    wcel xpeq12d df-mex xpex fvmpt3i xp0 eqcomi eqtrid xpeq2d 3eqtr4a eqtri
    pm2.61i ) CBIJZDAKZFBLUCZUOUPMHBHUAZNJZUROJZKUPLIURBMZUSDUTAVAUSBNJDURB
    NPEQVAUTBOJZAURBOPGQUDHUEUSUTURNRURORUFUGUQUBZSDSKZUOUPVDSDUHUIBITVCASD
    VCAVBSGBOTUJUKULUNUM $.
  $}

  ${
    mexval2.h1 $e |- K = ( mTC ` T ) $.
    mexval2.h2 $e |- E = ( mEx ` T ) $.
    mexval2.h3 $e |- C = ( mCN ` T ) $.
    mexval2.h4 $e |- V = ( mVR ` T ) $.
    $( The set of expressions, which are pairs whose first element is a
       typecode, and whose second element is a list of constants and
       variables.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mexval2 $p |- E = ( K X. Word ( C u. V ) ) $=
    ( cvv wcel cun cword cxp cfv eqtrid c0 cmex fvprc cmtc wceq eqid mexval
    cmrex mrexval xpeq2d wn 0xp eqcomi xpeq1d 3eqtr4a pm2.61i ) BJKZCDAELMZ
    NZUAUMCDBUDOZNUOUPBCDFGUPUBZUCUMUPUNDAUPBEJHIUQUEUFPUMUGZQQUNNZCUOUSQUN
    UHUIURCBROQGBRSPURDQUNURDBTOQFBTSPUJUKUL $.
  $}

  ${
    $d T t $.  $d V t $.
    mdvval.h1 $e |- V = ( mVR ` T ) $.
    mdvval.h2 $e |- D = ( mDV ` T ) $.
    $( The set of disjoint variable conditions, which are pairs of distinct
       variables.  (This definition differs from appendix C, which uses
       unordered pairs instead.  We use ordered pairs, but all sets of
       disjoint variable conditions of interest will be symmetric, so it
       does not matter.)  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mdvval $p |- D = ( ( V X. V ) \ _I ) $=
    ( vt cmdv cfv cxp cid cdif cvv wcel wceq cv cmvar fveq2 difeq1d fvprc
    c0 eqtr4di sqxpeqd df-mdv fvex xpex difexg ax-mp fvmpt3i wn 0dif eqcomi
    eqtrid xpeq2d xp0 eqtrdi 3eqtr4a pm2.61i eqtri ) ABGHZCCIZJKZEBLMZUSVAN
    FBFOZPHZVDIZJKZVALGVCBNZVEUTJVGVDCVGVDBPHZCVCBPQDUAUBRFUCVELMVFLMVDVDVC
    PUDZVIUEVEJLUFUGUHVBUIZTTJKZUSVAVKTJUJUKBGSVJUTTJVJUTCTITVJCTCVJCVHTDBP
    SULUMCUNUORUPUQUR $.
  $}

  ${
    $d E e $.  $d E t $.  $d T e $.  $d T t $.  $d V e $.  $d V t $.
    $d X e $.  $d e t $.
    mvrsval.h1 $e |- V = ( mVR ` T ) $.
    mvrsval.h2 $e |- E = ( mEx ` T ) $.
    mvrsval.h3 $e |- W = ( mVars ` T ) $.
    $( The set of variables in an expression.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mvrsval $p |- ( X e. E -> ( W ` X ) = ( ran ( 2nd ` X ) i^i V ) ) $=
    ( ve vt wcel cv c2nd cfv cin cvv wceq cmex cmvar fveq2 crn cmvrs elfvex
    cmpt eleq2s eqtr4di ineq2d mpteq12dv df-mvrs mptfvmpt syl eqtrid ineq1d
    rneqd adantl id fvex rnex inex1 a1i fvmptd ) EBKZIEILZMNZUAZCOZEMNZUAZC
    OZBDPVBDAUBNZIBVFUDZHVBAPKZVJVKQVLEARNZBEARUCGUEIVFJRUBIJLZRNZVEVNSNZOZ
    UDBPAAVNAQZIVOVQBVFVRVOVMBVNARTGUFVRVPCVEVRVPASNCVNASTFUFUGUHJIUIGUJUKU
    LVCEQZVFVIQVBVSVEVHCVSVDVGVCEMTUNUMUOVBUPVIPKVBVHCVGEMUQURUSUTVA $.
  $}

  ${
    mvrsfpw.h1 $e |- V = ( mVR ` T ) $.
    mvrsfpw.h2 $e |- E = ( mEx ` T ) $.
    mvrsfpw.h3 $e |- W = ( mVars ` T ) $.
    $( The set of variables in an expression is a finite subset of ` V ` .
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mvrsfpw $p |- ( X e. E -> ( W ` X ) e. ( ~P V i^i Fin ) ) $=
    ( wcel cfv c2nd crn cin cpw cfn mvrsval wss inss2 cc0 eqid a1i chash co
    cfzo wfo fzofi wfn cmcn cun cword wf cmtc cxp xp2nd mexval2 eleq2s wrdf
    3syl dffn4 sylib fofi sylancr inss1 ssfi sylancl elfpw sylanbrc eqeltrd
    ffn ) EBIZEDJEKJZLZCMZCNOMZABCDEFGHPVJVMCQZVMOIZVMVNIVOVJVLCRUAVJVLOIZV
    MVLQVPVJSVKUBJZUDUCZOIVSVLVKUEZVQSVRUFVJVKVSUGZVTVJVKAUHJZCUIZUJZIZVSWC
    VKUKWAWEEAULJZWDUMBEWFWDUNWBABWFCWFTGWBTFUOUPWCVKUQVSWCVKVIURVSVKUSUTVS
    VLVKVAVBVLCVCVLVMVDVEVMCVFVGVH $.
  $}

  ${
    $d T t $.  $d T v $.  $d V t $.  $d V v $.  $d Y t $.  $d Y v $.
    $d t v $.
    mvhfval.h1 $e |- V = ( mVR ` T ) $.
    mvhfval.h2 $e |- Y = ( mType ` T ) $.
    mvhfval.h3 $e |- H = ( mVH ` T ) $.
    $( Value of the function mapping variables to their corresponding
       variable expressions.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mvhfval $p |- H = ( v e. V |-> <. ( Y ` v ) , <" v "> >. ) $=
    ( vt cmvh cfv cv cop cmpt cvv wceq cmvar cmty fveq2 c0 cs1 wcel eqtr4di
    fveq1d opeq1d mpteq12dv df-mvh mptfvmpt wn eqcomi fvprc mpteq1d 3eqtr4a
    mpt0 eqtrid pm2.61i eqtri ) CBJKZADALZEKZUSUAZMZNZHBOUBZURVCPAVBIQJAILZ
    QKZUSVERKZKZVAMZNDOBBVEBPZAVFVIDVBVJVFBQKZDVEBQSFUCVJVHUTVAVJUSVGEVJVGB
    RKEVEBRSGUCUDUEUFAIUGFUHVDUIZTATVBNZURVCVMTAVBUNUJBJUKVLADTVBVLDVKTFBQU
    KUOULUMUPUQ $.
  $}

  ${
    $d T v $.  $d V v $.  $d X v $.  $d Y v $.
    mvhval.h1 $e |- V = ( mVR ` T ) $.
    mvhval.h2 $e |- Y = ( mType ` T ) $.
    mvhval.h3 $e |- H = ( mVH ` T ) $.
    $( Value of the function mapping variables to their corresponding
       variable expressions.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mvhval $p |- ( X e. V -> ( H ` X ) = <. ( Y ` X ) , <" X "> >. ) $=
    ( vv cv cfv cs1 cop wceq fveq2 s1eq opeq12d mvhfval opex fvmpt ) IDIJZE
    KZUALZMDEKZDLZMCBUADNUBUDUCUEUADEOUADPQIABCEFGHRUDUEST $.
  $}

  ${
    $d E t $.  $d T d $.  $d T t $.  $d V d $.  $d V t $.  $d d t $.
    mpstval.h1 $e |- V = ( mDV ` T ) $.
    mpstval.h2 $e |- E = ( mEx ` T ) $.
    mpstval.h3 $e |- P = ( mPreSt ` T ) $.
    $( A pre-statement is an ordered triple, whose first member is a
       symmetric set of disjoint variable conditions, whose second member
       is a finite set of expressions, and whose third member is an
       expression.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mpstval $p |- P = ( ( { d e. ~P V | `' d = d } X. ( ~P E i^i Fin ) ) X. E )
  $=
    ( vt cmpst cfv cv wceq cpw crab cfn cxp cmdv cmex c0 ccnv cin cvv fveq2
    wcel eqtr4di pweqd rabeqdv ineq1d xpeq12d df-mpst fvexi pwex rabex xpex
    inex1 fvmpt wn xp0 eqcomi fvprc eqtrid xpeq2d 3eqtr4a pm2.61i eqtri ) A
    BJKZELZUAVHMZEDNZOZCNZPUBZQZCQZHBUCUEZVGVOMIBVIEILZRKZNZOZVQSKZNZPUBZQZ
    WAQVOUCJVQBMZWDVNWACWEVTVKWCVMWEVIEVSVJWEVRDWEVRBRKDVQBRUDFUFUGUHWEWBVL
    PWEWACWEWABSKZCVQBSUDGUFZUGUIUJWGUJIEUKVNCVKVMVIEVJDDBRFULUMUNVLPCCBSGU
    LZUMUPUOWHUOUQVPURZTVNTQZVGVOWJTVNUSUTBJVAWICTVNWICWFTGBSVAVBVCVDVEVF
    $.
  $}

  ${
    $d D d $.  $d T d $.  $d V d $.
    elmpst.h1 $e |- V = ( mDV ` T ) $.
    elmpst.h2 $e |- E = ( mEx ` T ) $.
    elmpst.h3 $e |- P = ( mPreSt ` T ) $.
    $( Property of being a pre-statement.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    elmpst $p |- ( <. D , H , A >. e. P <-> ( ( D C_ V /\ `' D = D ) /\ ( H C_
      E
  /\ H e. Fin ) /\ A e. E ) ) $=
    ( vd cop ccnv wceq cpw cfn cxp wcel wa bitri cv crab cin wss w3a opelxp
    cotp cnveq id eqeq12d elrab cmdv fvexi elpw2 anbi1i elfpw anbi12i df-ot
    mpstval eleq12i df-3an 3bitr4i ) BFLZALZKUAZMZVENZKGOZUBZEOPUCZQZEQZRZB
    GUDZBMZBNZSZFEUDFPRSZSZAERZSZBFAUGZCRVQVRVTUEVMVCVKRZVTSWAVCAVKEUFWCVSV
    TWCBVIRZFVJRZSVSBFVIVJUFWDVQWEVRWDBVHRZVPSVQVGVPKBVHVEBNZVFVOVEBVEBUHWG
    UIUJUKWFVNVPBGGDULHUMUNUOTFEUPUQTUOTWBVDCVLBFAURCDEGKHIJUSUTVQVRVTVAVB
    $.
  $}

  ${
    $d P a $.  $d P h $.  $d P s $.  $d P t $.  $d P z $.  $d T a $.
    $d T h $.  $d T s $.  $d T t $.  $d V t $.  $d V z $.  $d a h $.
    $d a s $.  $d a t $.  $d a z $.  $d h s $.  $d h t $.  $d h z $.
    $d s t $.  $d s z $.  $d t z $.
    msrfval.h1 $e |- V = ( mVars ` T ) $.
    msrfval.h2 $e |- P = ( mPreSt ` T ) $.
    msrfval.h3 $e |- R = ( mStRed ` T ) $.
    $( Value of the reduct of a pre-statement.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    msrfval $p |- R = ( s e. P |-> [_ ( 2nd ` ( 1st ` s ) ) / h ]_ [_ ( 2nd ` s
      )
  / a ]_ <. ( ( 1st ` ( 1st ` s ) ) i^i [_ U. ( V " ( h u. { a } ) ) / z ]_ ( z
  X. z ) ) , h , a >. ) $=
    ( vt cmsr cfv cv csb cmpt cmpst cmvrs c0 c1st c2nd csn cun cima cxp cin
    cuni cotp cvv wcel fveq2 eqtr4di imaeq1d unieqd csbeq1d ineq2d csbeq2dv
    wceq oteq1d mpteq12dv df-msr mptfvmpt mpt0 eqcomi fvprc mpteq1d 3eqtr4a
    wn eqtrid pm2.61i eqtri ) DEMNZBCFBOZUANZUBNZHVNUBNZVOUANZAGFOZHOZUCUDZ
    UEZUHZAOZWDUFZPZUGZVSVTUIZPZPZQZKEUJUKZVMWKUSBWJLRMBLOZRNZFVPHVQVRAWMSN
    ZWAUEZUHZWEPZUGZVSVTUIZPZPZQCUJEEWMEUSZBWNXBCWJXCWNERNZCWMERULJUMXCFVPX
    AWIXCHVQWTWHXCWSWGVSVTXCWRWFVRXCAWQWCWEXCWPWBXCWOGWAXCWOESNGWMESULIUMUN
    UOUPUQUTURURVAALBFHVBJVCWLVIZTBTWJQZVMWKXFTBWJVDVEEMVFXEBCTWJXECXDTJERV
    FVJVGVHVKVL $.
  $}

  ${
    $d A a $.  $d A h $.  $d A s $.  $d A z $.  $d D a $.  $d D h $.
    $d D s $.  $d D z $.  $d H a $.  $d H h $.  $d H s $.  $d H z $.
    $d P a $.  $d P h $.  $d P s $.  $d P z $.  $d T a $.  $d T h $.
    $d T s $.  $d V z $.  $d Z a $.  $d Z h $.  $d Z s $.  $d Z z $.
    $d a h $.  $d a s $.  $d a z $.  $d h s $.  $d h z $.  $d s z $.
    msrval.h1 $e |- V = ( mVars ` T ) $.
    msrval.h2 $e |- P = ( mPreSt ` T ) $.
    msrval.h3 $e |- R = ( mStRed ` T ) $.
    msrval.h4 $e |- Z = U. ( V " ( H u. { A } ) ) $.
    $( Value of the reduct of a pre-statement.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    msrval $p |- ( <. D , H , A >. e. P -> ( R ` <. D , H , A >. ) = <. ( D i^i
      (
  Z X. Z ) ) , H , A >. ) $=
    ( v.vs wcel c1st cfv c2nd cvv wceq wa vh va vz cotp cv csn cun cima cxp
    cuni csb cin cmpt msrfval a1i fvexd simpllr cfn cmex cmdv wss ccnv eqid
    fveq2d elmpst simp1bi simpld ad3antrrr fvex ssex simp2bi simprd simp3bi
    syl ot1stg eqtrd cmvrs fvexi imaexg ax-mp uniex id simplr ot2ndg 3eqtrd
    syl3anc ot3rdg uneq12d imaeq2d unieqd eqtr4di sylan9eqr sqxpeqd ineq12d
    simpr sneqd csbied oteq123d otex fvmptd ) BFAUDZCNZMXAUAMUEZOPZQPZUBXCQ
    PZXDOPZUCGUAUEZUBUEZUFZUGZUHZUJZUCUEZXNUIZUKZULZXHXIUDZUKZUKZBHHUIZULZF
    AUDZCDRDMCXTUMSXBUCMCDEUAGUBIJKUNUOXBXCXASZTZUAXEXSYCRYEXDQUPYEXHXESZTZ
    UBXFXRYCRYGXCQUPYGXIXFSZTZXQYBXHFXIAYIXGBXPYAYIXGXAOPZOPZBYIXDYJOYIXCXA
    OXBYDYFYHUQZVDZVDYIBRNZFURNZAEUSPZNZYKBSYIBEUTPZVAZYNXBYSYDYFYHXBYSBVBB
    SZXBYSYTTZFYPVAZYOTZYQABCEYPFYRYRVCYPVCJVEZVFVGVHBYREUTVIVJVNZXBYOYDYFY
    HXBUUBYOXBUUAUUCYQUUDVKVLVHZXBYQYDYFYHXBUUAUUCYQUUDVMVHZBFARURYPVOWFVPY
    IUCXMXOYARXMRNYIXLGRNXLRNGEVQIVRGXKRVSVTWAUOYIXNXMSZTXNHUUHYIXNXMHUUHWB
    YIXMGFAUFZUGZUHZUJHYIXLUUKYIXKUUJGYIXHFXJUUIYIXHXEYJQPZFYEYFYHWCYIXDYJQ
    YMVDYIYNYOYQUULFSUUEUUFUUGBFARURYPWDWFWEZYIXIAYIXIXFXAQPZAYGYHWOYIXCXAQ
    YLVDYIYQUUNASUUGBFAYPWGVNWEZWPWHWIWJLWKWLWMWQWNUUMUUOWRWQWQXBWBYCRNXBYB
    FAWSUOWT $.
  $}

  ${
    $d T d $.
    mpstssv.h1 $e |- P = ( mPreSt ` T ) $.
    $( A pre-statement is an ordered triple.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mpstssv $p |- P C_ ( ( _V X. _V ) X. _V ) $=
    ( vd ccnv wceq cmdv cfv cpw crab cmex cfn cin cxp cvv eqid mpstval xpss
    cv wss ssv xpss12 mp2an eqsstri ) ADSZEUEFDBGHZIJZBKHZILMZNZUHNZOONZONZ
    ABUHUFDUFPUHPCQUJULTUHOTUKUMTUGUIRUHUAUJULUHOUBUCUD $.
  $}

  ${
    mpst123.h1 $e |- P = ( mPreSt ` T ) $.
    $( Decompose a pre-statement into a triple of values.  (Contributed by
       Mario Carneiro, 18-Jul-2016.) $)
    mpst123 $p |- ( X e. P -> X = <. ( 1st ` ( 1st ` X ) ) , ( 2nd ` ( 1st ` X
      )
  ) , ( 2nd ` X ) >. ) $=
    ( wcel cvv cxp c1st cfv c2nd cotp wceq mpstssv sseli cop 1st2nd2 opeq1d
    xp1st syl eqtrd df-ot eqtr4di ) CAECFFGZFGZEZCCHIZHIZUFJIZCJIZKZLAUDCAB
    DMNUECUGUHOZUIOZUJUECUFUIOULCUCFPUEUFUKUIUEUFUCEUFUKLCUCFRUFFFPSQTUGUHU
    IUAUBS $.
  $}

  ${
    mpstrcl.h1 $e |- P = ( mPreSt ` T ) $.
    $( The elements of a pre-statement are sets.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mpstrcl $p |- ( <. D , H , A >. e. P -> ( D e. _V /\ H e. _V /\ A e. _V ) )
  $=
    ( cotp wcel cop cvv cxp w3a df-ot mpstssv sseli eqeltrrid opelxp anbi1i
    wa df-3an 3bitr4i sylib ) BEAGZCHZBEIZAIZJJKZJKZHZBJHZEJHZAJHZLZUDUFUCU
    HBEAMCUHUCCDFNOPUEUGHZULSUJUKSZULSUIUMUNUOULBEJJQRUEAUGJQUJUKULTUAUB $.
  $}

  ${
    $d P a $.  $d P h $.  $d P s $.  $d P z $.  $d R s $.  $d T a $.
    $d T h $.  $d T s $.  $d T z $.  $d a h $.  $d a s $.  $d a z $.
    $d h s $.  $d h z $.  $d s z $.
    msrf.h1 $e |- P = ( mPreSt ` T ) $.
    msrf.h2 $e |- R = ( mStRed ` T ) $.
    $( The reduct of a pre-statement is a pre-statement.  (Contributed by
       Mario Carneiro, 18-Jul-2016.) $)
    msrf $p |- R : P --> P $=
    ( v.vs vh va vz cv cfv wcel csb cin cotp eqid wceq wss ccnv wa wfn wral
    c1st c2nd cmvrs csn cun cima cuni cxp otex csbex msrfval fnmpti mpst123
    wf fveq2d id eqeltrrd msrval syl eqtrd cmdv cmex cfn inss1 elmpst sylib
    w3a simp1d simpld sstrid cnvin simprd cnvxp a1i eqtrid simp2d syl3anbrc
    ineq12d jca simp3d eqeltrd rgen ffnfv mpbir2an ) AABUPBAUAFJZBKZALZFAUB
    FAGWGUCKZUDKZHWGUDKZWJUCKZICUEKZGJZHJZUFUGUHUIIJZWQUJMNZWOWPOZMZMBGWKWT
    HWLWSWRWOWPUKULULIFABCGWNHWNPZDEUMUNWIFAWGALZWHWMWNWKWLUFUGUHUIZXCUJZNZ
    WKWLOZAXBWHWMWKWLOZBKZXFXBWGXGBACWGDUOZUQXBXGALZXHXFQXBWGXGAXIXBURUSZWL
    WMABCWKWNXCXADEXCPUTVAVBXBXECVCKZRZXESZXEQZTWKCVDKZRWKVELTZWLXPLZXFALXB
    XMXOXBXEWMXLWMXDVFXBWMXLRZWMSZWMQZXBXSYATZXQXRXBXJYBXQXRVIXKWLWMACXPWKX
    LXLPZXPPZDVGVHZVJZVKVLXBXNXTXDSZNXEWMXDVMXBXTWMYGXDXBXSYAYFVNYGXDQXBXCX
    CVOVPVTVQWAXBYBXQXRYEVRXBYBXQXRYEWBWLXEACXPWKXLYCYDDVGVSWCWDFAABWEWF $.
  $}

  ${
    msrrcl.h1 $e |- P = ( mPreSt ` T ) $.
    msrrcl.h2 $e |- R = ( mStRed ` T ) $.
    $( If ` X ` and ` Y ` have the same reduct, then one is a pre-statement
       iff the other is.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    msrrcl $p |- ( ( R ` X ) = ( R ` Y ) -> ( X e. P <-> Y e. P ) ) $=
    ( cfv wceq wcel wi msrf ffvelcdmi a1i eleq1 imbitrrid cvv cxp ndmfvrcl
    c0 wb wa fdmi 0nelxp mpstssv sseli mto adantl biimpa syl 2thd pm5.21ndd
    ex ) DBHZEBHZIZUNAJZDAJZEAJZURUQKUPAADBABCFGLZMNUSUQUPUOAJZAAEBUTMUNUOA
    OZPUPUQURUSUAUPUQUBZURUSUQURUPDAABAABUTUCZTAJTQQRZQRZJVEQUDAVFTACFUEUFU
    GZSUHVCVAUSUPUQVAVBUIEAABVDVGSUJUKUMUL $.
  $}

  ${
    $d R t $.  $d T t $.
    mstaval.h1 $e |- R = ( mStRed ` T ) $.
    mstaval.h2 $e |- S = ( mStat ` T ) $.
    $( Value of the set of statements.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mstaval $p |- S = ran R $=
    ( vt cmsta cfv crn cvv wcel wceq cv cmsr fveq2 eqtr4di rneqd df-msta c0
    fvprc fvexi rnex fvmpt wn rn0 eqcomi eqtrid 3eqtr4a pm2.61i eqtri ) BCG
    HZAIZECJKZUKULLFCFMZNHZIULJGUNCLZUOAUPUOCNHZAUNCNODPQFRAACNDUAUBUCUMUDZ
    SSIZUKULUSSUEUFCGTURASURAUQSDCNTUGQUHUIUJ $.
  $}

  ${
    $d R s $.  $d T s $.  $d X s $.
    msrid.h1 $e |- R = ( mStRed ` T ) $.
    msrid.h2 $e |- S = ( mStat ` T ) $.
    $( The reduct of a statement is itself.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    msrid $p |- ( X e. S -> ( R ` X ) = X ) $=
    ( v.vs cfv wceq wcel eqid c1st c2nd cin cotp fveq2d eqeltrrd msrval syl
    id crn cv cmpst wrex wf wfn wb msrf ffn fvelrnb mp2b cmvrs csn cun cima
    cxp mpst123 eqtrd ffvelcdmi inass inidm ineq2i eqtri a1i oteq1d 3eqtr4d
    cuni fveq2 eqeq12d syl5ibcom rexlimiv sylbi mstaval eleq2s ) DAHZDIZDAU
    AZBDVQJZGUBZAHZDIZGCUCHZUDZVPWBWBAUEAWBUFVRWCUGWBACWBKZEUHZWBWBAUIGWBDA
    UJUKWAVPGWBVSWBJZVTAHZVTIWAVPWFVSLHZLHZCULHZWHMHZVSMHZUMUNUOVGZWMUPZNZW
    KWLOZAHZWPWGVTWFWQWOWNNZWKWLOZWPWFWPWBJWQWSIWFVTWPWBWFVTWIWKWLOZAHZWPWF
    VSWTAWBCVSWDUQZPWFWTWBJXAWPIWFVSWTWBXBWFTQWLWIWBACWKWJWMWJKZWDEWMKZRSUR
    ZWBWBVSAWEUSQWLWOWBACWKWJWMXCWDEXDRSWFWRWOWKWLWRWOIWFWRWIWNWNNZNWOWIWNW
    NUTXFWNWIWNVAVBVCVDVEURWFVTWPAXEPXEVFWAWGVOVTDVTDAVHWATVIVJVKVLABCEFVMV
    N $.
  $}

  ${
    msrfo.h1 $e |- R = ( mStRed ` T ) $.
    msrfo.h2 $e |- S = ( mStat ` T ) $.
    msrfo.h3 $e |- P = ( mPreSt ` T ) $.
    $( The reduct of a pre-statement is a statement.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    msrfo $p |- R : P -onto-> S $=
    ( wfo crn wfn wf msrf ffn ax-mp dffn4 mpbi wceq wb mstaval foeq3 mpbir
    ) ACBHZABIZBHZBAJZUDAABKUEABDGELAABMNABOPCUCQUBUDRBCDEFSCUCABTNUA $.
  $}

  ${
    mstapst.h1 $e |- P = ( mPreSt ` T ) $.
    mstapst.h2 $e |- S = ( mStat ` T ) $.
    $( A statement is a pre-statement.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mstapst $p |- S C_ P $=
    ( cmsr cfv crn eqid mstaval wf wss msrf frn ax-mp eqsstri ) BCFGZHZAQBC
    QIZEJAAQKRALAQCDSMAAQNOP $.
  $}

  ${
    elmsta.h1 $e |- P = ( mPreSt ` T ) $.
    elmsta.h2 $e |- S = ( mStat ` T ) $.
    elmsta.h3 $e |- V = ( mVars ` T ) $.
    elmsta.h4 $e |- Z = U. ( V " ( H u. { A } ) ) $.
    $( Property of being a statement.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    elmsta $p |- ( <. D , H , A >. e. S <-> ( <. D , H , A >. e. P /\ D C_ ( Z
      X.
  Z ) ) ) $=
    ( cotp wcel wss c1st cfv wceq syl cvv cxp mstapst sseli cin cmsr msrval
    eqid msrid eqtr3d fveq2d inss1 w3a mpstrcl simp1d sylancr simp2d simp3d
    wa ssexg ot1stg syl3anc 3eqtr3d inss2 eqsstrrdi jca adantr dfss2 bilani
    crn oteq1d eqtrd wfn wf msrf ffn ax-mp simpl fnfvelrn mstaval eleqtrrdi
    eqeltrrd impbii ) BFAMZDNZWCCNZBHHUAZOZURZWDWEWGDCWCCDEIJUBUCZWDBBWFUDZ
    WFWDWJFAMZPQZPQZWCPQZPQZWJBWDWLWNPWDWKWCPWDWCEUEQZQZWKWCWDWEWQWKRZWIABC
    WPEFGHKIWPUGZLUFZSWPDEWCWSJUHUIUJUJWDWJTNZFTNZATNZWMWJRWDWJBOBTNZXABWFU
    KWDXDXBXCWDWEXDXBXCULZWIABCEFIUMSZUNWJBTUSUOWDXDXBXCXFUPWDXDXBXCXFUQWJF
    ATTTUTVAWDXEWOBRXFBFATTTUTSVBBWFVCVDVEWHWCWPVIZDWHWQWCXGWHWQWKWCWEWRWGW
    TVFWHWJBFAWGWJBRWEBWFVGVHVJVKWHWPCVLZWEWQXGNCCWPVMXHCWPEIWSVNCCWPVOVPWE
    WGVQCWCWPVRUOWAWPDEWSJVSVTWB $.
  $}

  ${
    $d A t $.  $d C t $.  $d F t $.  $d F v $.  $d K t $.  $d S t $.
    $d T t $.  $d T v $.  $d V t $.  $d Y t $.  $d t v $.
    ismfs.h1 $e |- C = ( mCN ` T ) $.
    ismfs.h2 $e |- V = ( mVR ` T ) $.
    ismfs.h3 $e |- Y = ( mType ` T ) $.
    ismfs.h4 $e |- F = ( mVT ` T ) $.
    ismfs.h5 $e |- K = ( mTC ` T ) $.
    ismfs.h6 $e |- A = ( mAx ` T ) $.
    ismfs.h7 $e |- S = ( mStat ` T ) $.
    $( A formal system is a tuple
       ` <. mCN , mVR , mType , mVT , mTC , mAx >. ` such that: ` mCN ` and
       ` mVR ` are disjoint; ` mType ` is a function from ` mVR ` to
       ` mVT ` ; ` mVT ` is a subset of ` mTC ` ; ` mAx ` is a set of
       statements; and for each variable typecode, there are infinitely
       many variables of that type.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    ismfs $p |- ( T e. W -> ( T e. mFS <-> ( ( ( C i^i V ) = (/) /\ Y : V --> K
      )
  /\ ( A C_ S /\ A. v e. F -. ( `' Y " { v } ) e. Fin ) ) ) ) $=
    ( cfv fveq2 eqtr4di vt cv cmcn cmvar c0 wceq cmtc cmty wf wa cmax cmsta
    cin wss ccnv csn cima cfn wcel wn cmvt wral cmfs ineq12d eqeq1d feq123d
    anbi12d sseq12d cnveqd imaeq1d eleq1d notbid raleqbidv df-mfs elab2g )
    UAUBZUCRZVPUDRZUMZUEUFZVRVPUGRZVPUHRZUIZUJZVPUKRZVPULRZUNZWBUOZBUBUPZUQ
    ZURUSZUTZBVPVARZVBZUJZUJCHUMZUEUFZHGJUIZUJZADUNZJUOZWIUQZURUSZUTZBFVBZU
    JZUJUAEVCIVPEUFZWDWSWOXFXGVTWQWCWRXGVSWPUEXGVQCVRHXGVQEUCRCVPEUCSKTXGVR
    EUDRHVPEUDSLTZVDVEXGVRHWAGWBJXGWBEUHRJVPEUHSMTZXHXGWAEUGRGVPEUGSOTVFVGX
    GWGWTWNXEXGWEAWFDXGWEEUKRAVPEUKSPTXGWFEULRDVPEULSQTVHXGWLXDBWMFXGWMEVAR
    FVPEVASNTXGWKXCXGWJXBURXGWHXAWIXGWBJXIVIVJVKVLVMVGVGBUAVNVO $.
  $}

  ${
    $d T v $.
    mfsdisj.h1 $e |- C = ( mCN ` T ) $.
    mfsdisj.h2 $e |- V = ( mVR ` T ) $.
    $( The constants and variables of a formal system are disjoint.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mfsdisj $p |- ( T e. mFS -> ( C i^i V ) = (/) ) $=
    ( vv cmfs wcel cin c0 wceq cmtc cfv cmty wf cmax cmsta wss wa eqid ccnv
    cv csn cima cfn wn cmvt wral ismfs ibi simplld ) BGHZACIJKZCBLMZBNMZOZB
    PMZBQMZRUOUAFUBUCUDUEHUFFBUGMZUHSZULUMUPSUTSUQFAURBUSUNCGUODEUOTUSTUNTU
    QTURTUIUJUK $.
  $}

  ${
    $d T v $.
    mtyf2.h1 $e |- V = ( mVR ` T ) $.
    mtyf2.h2 $e |- K = ( mTC ` T ) $.
    mtyf2.h3 $e |- Y = ( mType ` T ) $.
    $( The type function maps variables to typecodes.  (Contributed by
       Mario Carneiro, 18-Jul-2016.) $)
    mtyf2 $p |- ( T e. mFS -> Y : V --> K ) $=
    ( vv cmfs wcel cmcn cfv cin c0 wceq wf cmax cmsta wa eqid wss ccnv cima
    cv csn cfn wn cmvt wral ismfs ibi simplrd ) AIJZAKLZCMNOZCBDPZAQLZARLZU
    ADUBHUDUEUCUFJUGHAUHLZUISZUMUOUPSUTSUQHUNURAUSBCIDUNTEGUSTFUQTURTUJUKUL
    $.
  $}

  ${
    mtyf.h1 $e |- V = ( mVR ` T ) $.
    mtyf.h2 $e |- F = ( mVT ` T ) $.
    mtyf.h3 $e |- Y = ( mType ` T ) $.
    $( The type function maps variables to variable typecodes.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mtyf $p |- ( T e. mFS -> Y : V --> F ) $=
    ( cmfs wcel crn wf cmtc cfv wfo eqid mtyf2 wfn ffn dffn4 sylib fof 3syl
    wceq wb mvtval feq3 ax-mp sylibr ) AHIZCDJZDKZCBDKZUICALMZDKZCUJDNZUKAU
    MCDEUMOGPUNDCQUOCUMDRCDSTCUJDUAUBBUJUCULUKUDABDFGUEBUJCDUFUGUH $.
  $}

  ${
    mvtss.h1 $e |- F = ( mVT ` T ) $.
    mvtss.h2 $e |- K = ( mTC ` T ) $.
    $( The set of variable typecodes is a subset of all typecodes.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mvtss $p |- ( T e. mFS -> F C_ K ) $=
    ( cmfs wcel cmty cfv crn eqid mvtval cmvar mtyf2 frnd eqsstrid ) AFGZBA
    HIZJCABRDRKZLQAMIZCRACTRTKESNOP $.
  $}

  ${
    $d T v $.
    maxsta.h1 $e |- A = ( mAx ` T ) $.
    maxsta.h2 $e |- S = ( mStat ` T ) $.
    $( An axiom is a statement.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    maxsta $p |- ( T e. mFS -> A C_ S ) $=
    ( vv cmfs wcel cmcn cfv cmvar cin c0 wceq cmtc cmty wf wa wss eqid ccnv
    cv csn cima cfn wn cmvt wral ismfs ibi simprld ) CGHZCIJZCKJZLMNUNCOJZC
    PJZQRZABSZUPUAFUBUCUDUEHUFFCUGJZUHZULUQURUTRRAFUMBCUSUOUNGUPUMTUNTUPTUS
    TUOTDEUIUJUK $.
  $}

  ${
    $d F v $.  $d T v $.  $d X v $.  $d Y v $.
    mvtinf.h1 $e |- F = ( mVT ` T ) $.
    mvtinf.h2 $e |- Y = ( mType ` T ) $.
    $( Each variable typecode has infinitely many variables.  (Contributed
       by Mario Carneiro, 18-Jul-2016.) $)
    mvtinf $p |- ( ( T e. mFS /\ X e. F ) -> -. ( `' Y " { X } ) e. Fin ) $=
    ( vv cmfs wcel ccnv cv csn cima cfn wn wral cfv wceq wa eqid cmcn cmvar
    cin c0 cmtc cmax cmsta wss ismfs ibi simprrd sneq imaeq2d eleq1d notbid
    wf rspccva sylan ) AHIZDJZGKZLZMZNIZOZGBPZCBIUTCLZMZNIZOZUSAUAQZAUBQZUC
    UDRVLAUEQZDUPSZAUFQZAUGQZUHZVFUSVNVQVFSSVOGVKVPABVMVLHDVKTVLTFEVMTVOTVP
    TUIUJUKVEVJGCBVACRZVDVIVRVCVHNVRVBVGUTVACULUMUNUOUQUR $.
  $}

  ${
    $d E v $.  $d H v $.  $d T v $.  $d V v $.
    mvhf.h1 $e |- V = ( mVR ` T ) $.
    mvhf.h2 $e |- E = ( mEx ` T ) $.
    mvhf.h3 $e |- H = ( mVH ` T ) $.
    $( The function mapping variables to variable expressions is a
       function.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mvhf $p |- ( T e. mFS -> H : V --> E ) $=
    ( vv cmfs wcel cv cmty cfv cs1 cop wa cmtc cmrex cxp eqid cmcn cun wceq
    mtyf2 ffvelcdmda cword elun2 adantl s1cld mrexval adantr opelxpi mexval
    eleqtrrd syl2anc eleqtrrdi mvhfval fmptd ) AIJZHDHKZALMZMZUTNZOZBCUSUTD
    JZPZVDAQMZARMZSZBVFVBVGJVCVHJVDVIJUSDVGUTVAAVGDVAEVGTZVATZUDUEVFVCAUAMZ
    DUBZUFZVHVFUTVMVEUTVMJUSUTDVLUGUHUIUSVHVNUCVEVLVHADIVLTEVHTZUJUKUNVBVCV
    GVHULUOVHABVGVJFVOUMUPHACDVAEVKGUQUR $.
  $}

  ${
    $d E v $.  $d H v $.  $d H w $.  $d T v $.  $d T w $.  $d V v $.
    $d V w $.  $d v w $.
    mvhf1.h1 $e |- V = ( mVR ` T ) $.
    mvhf1.h2 $e |- E = ( mEx ` T ) $.
    mvhf1.h3 $e |- H = ( mVH ` T ) $.
    $( The function mapping variables to variable expressions is
       one-to-one.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mvhf1 $p |- ( T e. mFS -> H : V -1-1-> E ) $=
    ( vv vw wcel cv cfv wceq wral wa cs1 cop wb mvhval adantl cmfs wf1 mvhf
    wf cmty eqid eqeqan12d fvex cvv cword s1cli elexi opth simprbi imbitrid
    wi s111 sylbid ralrimivva dff13 sylanbrc ) AUAJZDBCUDHKZCLZIKZCLZMZVCVE
    MZUPZIDNHDNDBCUBABCDEFGUCVBVIHDDIVBVCDJZVEDJZOZOZVGVCAUELZLZVCPZQZVEVNL
    ZVEPZQZMZVHVLVGWARVBVJVKVDVQVFVTACDVCVNEVNUFZGSACDVEVNEWBGSUGTWAVPVSMZV
    MVHWAVOVRMWCVOVPVRVSVCVNUHVPUIUJVCUKULUMUNVLWCVHRVBDVCVEUQTUOURUSHDBICU
    TVA $.
  $}

  ${
    $d C a $.  $d C d $.  $d C h $.  $d C x $.  $d P a $.  $d P d $.
    $d P h $.  $d P x $.  $d T a $.  $d T d $.  $d T h $.  $d T x $.
    $d a d $.  $d a h $.  $d a x $.  $d d h $.  $d d x $.  $d h x $.
    mppspstlem.h1 $e |- P = ( mPreSt ` T ) $.
    mppspstlem.h2 $e |- J = ( mPPSt ` T ) $.
    mppspstlem.h3 $e |- C = ( mCls ` T ) $.
    $( Lemma for ~ mppspst .  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mppspstlem $p |- { <. <. d , h >. , a >. | ( <. d , h , a >. e. P /\ a e. (
      d
  C h ) ) } C_ P $=
    ( vx.wal cv cotp wcel co wa coprab cop wceq wex df-oprab eqeq2i biimpri
    cab df-ot eleq1d biimpar adantrr exlimiv exlimivv abssi eqsstri ) GLZDL
    ZFLZMZBNZUOUMUNAONZPZGDFQKLZUMUNRUORZSZUSPZFTZDTGTZKUDBUSGDFKUAVEKBVDUT
    BNZGDVCVFFVBUQVFURVBVFUQVBUTUPBUTUPSVBUPVAUTUMUNUOUEUBUCUFUGUHUIUJUKUL
    $.
  $}

  ${
    $d e f $.  $d e t $.  $d e v $.  $d f t $.  $d f v $.  $d t v $.
    $( Define a substitution of raw expressions given a mapping from
       variables to expressions.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-mrsub $a |- mRSubst = ( t e. _V |-> ( f e. ( ( mREx ` t ) ^pm ( mVR ` t
      )
  ) |-> ( e e. ( mREx ` t ) |-> ( ( freeMnd ` ( ( mCN ` t ) u. ( mVR ` t ) ) )
  gsum ( ( v e. ( ( mCN ` t ) u. ( mVR ` t ) ) |-> if ( v e. dom f , ( f ` v )
  , <" v "> ) ) o. e ) ) ) ) ) $.
  $}

  ${
    $d e f $.  $d e t $.  $d f t $.
    $( Define a substitution of expressions given a mapping from variables
       to expressions.  (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-msub $a |- mSubst = ( t e. _V |-> ( f e. ( ( mREx ` t ) ^pm ( mVR ` t )
      )
  |-> ( e e. ( mEx ` t ) |-> <. ( 1st ` e ) , ( ( ( mRSubst ` t ) ` f ) ` ( 2nd
  ` e ) ) >. ) ) ) $.
  $}

  ${
    $d c d $.  $d c h $.  $d c m $.  $d c o $.  $d c p $.  $d c s $.
    $d c t $.  $d c x $.  $d c y $.  $d d h $.  $d d m $.  $d d o $.
    $d d p $.  $d d s $.  $d d t $.  $d d x $.  $d d y $.  $d h m $.
    $d h o $.  $d h p $.  $d h s $.  $d h t $.  $d h x $.  $d h y $.
    $d m o $.  $d m p $.  $d m s $.  $d m t $.  $d m x $.  $d m y $.
    $d o p $.  $d o s $.  $d o t $.  $d o x $.  $d o y $.  $d p s $.
    $d p t $.  $d p x $.  $d p y $.  $d s t $.  $d s x $.  $d s y $.
    $d t x $.  $d t y $.  $d x y $.
    $( Define the closure of a set of statements relative to a set of
       disjointness constraints.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-mcls $a |- mCls = ( t e. _V |-> ( d e. ~P ( mDV ` t ) , h e. ~P ( mEx `
      t
  ) |-> |^| { c | ( ( h u. ran ( mVH ` t ) ) C_ c /\ A. m A. o A. p ( <. m , o
  , p >. e. ( mAx ` t ) -> A. s e. ran ( mSubst ` t ) ( ( ( s " ( o u. ran (
  mVH ` t ) ) ) C_ c /\ A. x A. y ( x m y -> ( ( ( mVars ` t ) ` ( s ` ( ( mVH
  ` t ) ` x ) ) ) X. ( ( mVars ` t ) ` ( s ` ( ( mVH ` t ) ` y ) ) ) ) C_ d ) )
  -> ( s ` p ) e. c ) ) ) } ) ) $.
  $}

  ${
    $d a d $.  $d a h $.  $d a t $.  $d d h $.  $d d t $.  $d h t $.
    $( Define the set of provable pre-statements.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mpps $a |- mPPSt = ( t e. _V |-> { <. <. d , h >. , a >. | ( <. d , h ,
      a
  >. e. ( mPreSt ` t ) /\ a e. ( d ( mCls ` t ) h ) ) } ) $.
  $}

  ${
    $( Define the set of theorems.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-mthm $a |- mThm = ( t e. _V |-> ( `' ( mStRed ` t ) " ( ( mStRed ` t ) "
      (
  mPPSt ` t ) ) ) ) $.
  $}

  ${
    $d C e $.  $d C f $.  $d C t $.  $d C v $.  $d G e $.  $d G f $.
    $d G t $.  $d R e $.  $d R f $.  $d R t $.  $d R v $.  $d T e $.
    $d T f $.  $d T t $.  $d T v $.  $d V e $.  $d V f $.  $d V t $.
    $d V v $.  $d e f $.  $d e t $.  $d e v $.  $d f t $.  $d f v $.
    $d t v $.
    mrsubffval.h1 $e |- C = ( mCN ` T ) $.
    mrsubffval.h2 $e |- V = ( mVR ` T ) $.
    mrsubffval.h3 $e |- R = ( mREx ` T ) $.
    mrsubffval.h4 $e |- S = ( mRSubst ` T ) $.
    mrsubffval.h5 $e |- G = ( freeMnd ` ( C u. V ) ) $.
    $( The substitution of some variables for expressions in a raw
       expression.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mrsubffval $p |- ( T e. W -> S = ( f e. ( R ^pm V ) |-> ( e e. R |-> ( G
      gsum
  ( ( v e. ( C u. V ) |-> if ( v e. dom f , ( f ` v ) , <" v "> ) ) o. e ) ) )
  ) ) $=
    ( cfv cpm co cv cmpt vt wcel cmrsub cun cdm cs1 cif ccom cgsu wceq elex
    cvv cmrex cmvar cmcn cfrmd fveq2 eqtr4di oveq12d uneq12d fveq2d mpteq1d
    coeq1d mpteq12dv df-mrsub ovex mptex fvmpt syl eqtrid ) FJUBZEFUCPZBDIQ
    RZGDHACIUDZASZBSZUEUBVOVPPVOUFUGZTZGSZUHZUIRZTZTZNVKFULUBVLWCUJFJUKUAFB
    UASZUMPZWDUNPZQRZGWEWDUOPZWFUDZUPPZAWIVQTZVSUHZUIRZTZTWCULUCWDFUJZBWGWN
    VMWBWOWEDWFIQWOWEFUMPDWDFUMUQMURZWOWFFUNPIWDFUNUQLURZUSWOGWEWMDWAWPWOWJ
    HWLVTUIWOWJVNUPPHWOWIVNUPWOWHCWFIWOWHFUOPCWDFUOUQKURWQUTZVAOURWOWKVRVSW
    OAWIVNVQWRVBVCUSVDVDAUABGVEBVMWBDIQVFVGVHVIVJ $.
  $}

  ${
    $d A e $.  $d A f $.  $d A v $.  $d C e $.  $d C f $.  $d C v $.
    $d F e $.  $d F f $.  $d F v $.  $d G e $.  $d G f $.  $d R e $.
    $d R f $.  $d R v $.  $d T e $.  $d T f $.  $d T v $.  $d V e $.
    $d V f $.  $d V v $.  $d e f $.  $d e v $.  $d f v $.
    mrsubfval.h1 $e |- C = ( mCN ` T ) $.
    mrsubfval.h2 $e |- V = ( mVR ` T ) $.
    mrsubfval.h3 $e |- R = ( mREx ` T ) $.
    mrsubfval.h4 $e |- S = ( mRSubst ` T ) $.
    mrsubfval.h5 $e |- G = ( freeMnd ` ( C u. V ) ) $.
    $( The substitution of some variables for expressions in a raw
       expression.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mrsubfval $p |- ( ( F : A --> R /\ A C_ V ) -> ( S ` F ) = ( e e. R |-> ( G
  gsum ( ( v e. ( C u. V ) |-> if ( v e. A , ( F ` v ) , <" v "> ) ) o. e ) ) )
  ) $=
    ( cvv wcel cfv cmpt c0 cbvex4vw.vf wf wss wa cun cs1 cif ccom cgsu wceq
    cv co wi cdm cpm mrsubffval adantr dmeq ad2antrl sylan9eqr eleq2d simpr
    fdm fveq1d ifbieq1d mpteq2dv coeq1d oveq2d cmrex fvexi a1i cmvar simprl
    simprr elpm2r syl22anc mptex fvmptd ex wn 0fv cmrsub fvprc mpteq1d mpt0
    eqtrid eqtrdi 3eqtr4a a1d pm2.61i ) FPQZADHUBZAJUCZUDZHERZGDIBCJUEZBUKZ
    AQZWQHRZWQUFZUGZSZGUKZUHZUIULZSZUJZUMWKWNXGWKWNUDZUAHGDIBWPWQUAUKZUNZQZ
    WQXIRZWTUGZSZXCUHZUIULZSZXFDJUOULZEPWKEUAXRXQSUJWNBUACDEFGIJPKLMNOUPUQX
    HXIHUJZUDZGDXPXEXTXOXDIUIXTXNXBXCXTBWPXMXAXTXKWRXLWSWTXTXJAWQXSXHXJHUNZ
    AXIHURWLYAAUJWKWMADHVCUSUTVAXTWQXIHXHXSVBVDVEVFVGVHVFXHDPQZJPQZWLWMHXRQ
    YBXHDFVIMVJZVKYCXHJFVLLVJVKWKWLWMVMWKWLWMVNDJAHPPVOVPXFPQXHGDXEYDVQVKVR
    VSWKVTZXGWNYEHTRTWOXFHWAYEHETYEEFWBRTNFWBWCWFVDYEXFGTXESTYEGDTXEYEDFVIR
    TMFVIWCWFWDGXEWEWGWHWIWJ $.
  $}

  ${
    $d A e $.  $d A v $.  $d C e $.  $d C v $.  $d F e $.  $d F v $.
    $d G e $.  $d R e $.  $d R v $.  $d T e $.  $d T v $.  $d V e $.
    $d V v $.  $d X e $.  $d X v $.  $d e v $.
    mrsubval.h1 $e |- C = ( mCN ` T ) $.
    mrsubval.h2 $e |- V = ( mVR ` T ) $.
    mrsubval.h3 $e |- R = ( mREx ` T ) $.
    mrsubval.h4 $e |- S = ( mRSubst ` T ) $.
    mrsubval.h5 $e |- G = ( freeMnd ` ( C u. V ) ) $.
    $( The substitution of some variables for expressions in a raw
       expression.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mrsubval $p |- ( ( F : A --> R /\ A C_ V /\ X e. R ) -> ( ( S ` F ) ` X ) =
      (
  G gsum ( ( v e. ( C u. V ) |-> if ( v e. A , ( F ` v ) , <" v "> ) ) o. X ) )
  ) $=
    ( ve wcel cv cfv cgsu wf wss w3a cun cs1 cif cmpt ccom co cvv mrsubfval
    wceq 3adant3 wa simpr coeq2d oveq2d simp3 ovexd fvmptd ) ADGUAZAIUBZJDQ
    ZUCZPJHBCIUDBRZAQVEGSVEUEUFUGZPRZUHZTUIZHVFJUHZTUIDGESZUJVAVBVKPDVIUGUL
    VCABCDEFPGHIKLMNOUKUMVDVGJULZUNZVHVJHTVMVGJVFVDVLUOUPUQVAVBVCURVDHVJTUS
    UT $.
  $}

  ${
    $d E e $.  $d E f $.  $d E t $.  $d O e $.  $d O f $.  $d O t $.
    $d R e $.  $d R f $.  $d R t $.  $d T e $.  $d T f $.  $d T t $.
    $d V e $.  $d V f $.  $d V t $.  $d e f $.  $d e t $.  $d f t $.
    msubffval.h1 $e |- V = ( mVR ` T ) $.
    msubffval.h2 $e |- R = ( mREx ` T ) $.
    msubffval.h3 $e |- S = ( mSubst ` T ) $.
    msubffval.h4 $e |- E = ( mEx ` T ) $.
    msubffval.h5 $e |- O = ( mRSubst ` T ) $.
    $( A substitution applied to an expression.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    msubffval $p |- ( T e. W -> S = ( f e. ( R ^pm V ) |-> ( e e. E |-> <. (
      1st
  ` e ) , ( ( O ` f ) ` ( 2nd ` e ) ) >. ) ) ) $=
    ( vt cpm cfv cmpt fveq2 eqtr4di wcel cvv co cv c1st c2nd cop wceq cmsub
    elex cmrex cmvar cmex cmrsub oveq12d fveq1d opeq2d mpteq12dv ovex mptex
    df-msub fvmpt eqtrid syl ) DIUADUBUAZCABHPUCZEFEUDZUEQZVGUFQZAUDZGQZQZU
    GZRZRZUHDIUJVECDUIQVOLODAOUDZUKQZVPULQZPUCZEVPUMQZVHVIVJVPUNQZQZQZUGZRZ
    RVOUBUIVPDUHZAVSWEVFVNWFVQBVRHPWFVQDUKQBVPDUKSKTWFVRDULQHVPDULSJTUOWFEV
    TWDFVMWFVTDUMQFVPDUMSMTWFWCVLVHWFVIWBVKWFVJWAGWFWADUNQGVPDUNSNTUPUPUQUR
    UROAEVAAVFVNBHPUSUTVBVCVD $.
  $}

  ${
    $d A e $.  $d A f $.  $d E e $.  $d E f $.  $d F e $.  $d F f $.
    $d O e $.  $d O f $.  $d R e $.  $d R f $.  $d T e $.  $d T f $.
    $d V e $.  $d V f $.  $d e f $.
    msubfval.h1 $e |- V = ( mVR ` T ) $.
    msubfval.h2 $e |- R = ( mREx ` T ) $.
    msubfval.h3 $e |- S = ( mSubst ` T ) $.
    msubfval.h4 $e |- E = ( mEx ` T ) $.
    msubfval.h5 $e |- O = ( mRSubst ` T ) $.
    $( A substitution applied to an expression.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    msubfval $p |- ( ( F : A --> R /\ A C_ V ) -> ( S ` F ) = ( e e. E |-> <. (
  1st ` e ) , ( ( O ` F ) ` ( 2nd ` e ) ) >. ) ) $=
    ( cbvex4vw.vf cvv wcel wa cfv c0 wf wss cv c1st c2nd cop cmpt wi cpm co
    wceq msubffval adantr simplr fveq2d fveq1d opeq2d mpteq2dva cmrex fvexi
    cmvar pm3.2i a1i elpm2r sylan cmex mptex fvmptd ex wn mpt0 eqtr4i cmsub
    0fv fvprc eqtrid mpteq1d 3eqtr4a a1d pm2.61i ) DPQZABGUAAIUBRZGCSZEFEUC
    ZUDSZWDUESZGHSZSZUFZUGZUKZUHWAWBWKWAWBRZOGEFWEWFOUCZHSZSZUFZUGZWJBIUIUJ
    ZCPWACOWRWQUGUKWBOBCDEFHIPJKLMNULUMWLWMGUKZRZEFWPWIWTWDFQZRZWOWHWEXBWFW
    NWGXBWMGHWLWSXAUNUOUPUQURWABPQZIPQZRZWBGWRQXEWAXCXDBDUSKUTIDVAJUTVBVCBI
    AGPPVDVEWJPQWLEFWIFDVFMUTVGVCVHVIWAVJZWKWBXFGTSZETWIUGZWCWJXGTXHGVNEWIV
    KVLXFGCTXFCDVMSTLDVMVOVPUPXFEFTWIXFFDVFSTMDVFVOVPVQVRVSVT $.
  $}

  ${
    $d A e $.  $d E e $.  $d F e $.  $d O e $.  $d R e $.  $d T e $.
    $d V e $.  $d X e $.
    msubval.h1 $e |- V = ( mVR ` T ) $.
    msubval.h2 $e |- R = ( mREx ` T ) $.
    msubval.h3 $e |- S = ( mSubst ` T ) $.
    msubval.h4 $e |- E = ( mEx ` T ) $.
    msubval.h5 $e |- O = ( mRSubst ` T ) $.
    $( A substitution applied to an expression.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    msubval $p |- ( ( F : A --> R /\ A C_ V /\ X e. E ) -> ( ( S ` F ) ` X ) =
      <.
  ( 1st ` X ) , ( ( O ` F ) ` ( 2nd ` X ) ) >. ) $=
    ( ve wcel c1st cfv c2nd fveq2d wf wss w3a cv cop cvv cmpt wceq msubfval
    3adant3 wa simpr opeq12d simp3 opex a1i fvmptd ) ABFUAZAHUBZIEPZUCZOIOU
    DZQRZVBSRZFGRZRZUEZIQRZISRZVERZUEZEFCRZUFURUSVLOEVGUGUHUTABCDOEFGHJKLMN
    UIUJVAVBIUHZUKZVCVHVFVJVNVBIQVAVMULZTVNVDVIVEVNVBISVOTTUMURUSUTUNVKUFPV
    AVHVJUOUPUQ $.
  $}

  ${
    msubrsub.h1 $e |- V = ( mVR ` T ) $.
    msubrsub.h2 $e |- R = ( mREx ` T ) $.
    msubrsub.h3 $e |- S = ( mSubst ` T ) $.
    msubrsub.h4 $e |- E = ( mEx ` T ) $.
    msubrsub.h5 $e |- O = ( mRSubst ` T ) $.
    $( A substitution applied to an expression.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    msubrsub $p |- ( ( F : A --> R /\ A C_ V /\ X e. E ) -> ( 2nd ` ( ( S ` F )
      `
  X ) ) = ( ( O ` F ) ` ( 2nd ` X ) ) ) $=
    ( wf cfv c1st c2nd wceq fvex wss wcel w3a cop msubval op2ndd syl ) ABFO
    AHUAIEUBUCIFCPPZIQPZIRPZFGPZPZUDSUHRPULSABCDEFGHIJKLMNUEUIULUHIQTUJUKTU
    FUG $.
  $}

  ${
    msubty.h1 $e |- V = ( mVR ` T ) $.
    msubty.h2 $e |- R = ( mREx ` T ) $.
    msubty.h3 $e |- S = ( mSubst ` T ) $.
    msubty.h4 $e |- E = ( mEx ` T ) $.
    $( The type of a substituted expression is the same as the original
       type.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    msubty $p |- ( ( F : A --> R /\ A C_ V /\ X e. E ) -> ( 1st ` ( ( S ` F ) `
      X
  ) ) = ( 1st ` X ) ) $=
    ( wf wss wcel w3a cfv c1st wceq fvex c2nd cmrsub cop msubval op1std syl
    eqid ) ABFMAGNHEOPHFCQQZHRQZHUAQZFDUBQZQZQZUCSUHRQUISABCDEFUKGHIJKLUKUG
    UDUIUMUHHRTUJULTUEUF $.
  $}

  ${
    $d A c $.  $d A d $.  $d A h $.  $d A m $.  $d A o $.  $d A p $.
    $d A s $.  $d A t $.  $d B c $.  $d B d $.  $d B h $.  $d B m $.
    $d B o $.  $d B p $.  $d B s $.  $d B t $.  $d B x $.  $d B y $.
    $d C m $.  $d C o $.  $d C p $.  $d C s $.  $d C t $.  $d C x $.
    $d D d $.  $d D h $.  $d D t $.  $d E c $.  $d E d $.  $d E h $.
    $d E m $.  $d E o $.  $d E p $.  $d E s $.  $d E t $.  $d K c $.
    $d K d $.  $d K h $.  $d K m $.  $d K o $.  $d K p $.  $d K s $.
    $d K t $.  $d K x $.  $d K y $.  $d T c $.  $d T d $.  $d T h $.
    $d T m $.  $d T o $.  $d T p $.  $d T s $.  $d T t $.  $d T x $.
    $d T y $.  $d c d $.  $d c h $.  $d c m $.  $d c o $.  $d c p $.
    $d c s $.  $d c t $.  $d c x $.  $d c y $.  $d d h $.  $d d m $.
    $d d o $.  $d d p $.  $d d s $.  $d d t $.  $d d x $.  $d d y $.
    $d h m $.  $d h o $.  $d h p $.  $d h s $.  $d h t $.  $d h x $.
    $d h y $.  $d m o $.  $d m p $.  $d m s $.  $d m t $.  $d m x $.
    $d m y $.  $d o p $.  $d o s $.  $d o t $.  $d o x $.  $d o y $.
    $d p s $.  $d p t $.  $d p x $.  $d p y $.  $d s t $.  $d s x $.
    $d s y $.  $d t x $.  $d t y $.  $d x y $.
    mclsrcl.h1 $e |- D = ( mDV ` T ) $.
    mclsrcl.h2 $e |- E = ( mEx ` T ) $.
    mclsrcl.h3 $e |- C = ( mCls ` T ) $.
    $( Reverse closure for the closure function.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mclsrcl $p |- ( A e. ( K C B ) -> ( T e. _V /\ K C_ D /\ B C_ E ) ) $=
    ( vt vd vh wcel cvv wss c0 cmcls cfv cv vc vm vo vp v.vs vx.wal co wceq
    vy.tru n0i wn fvprc eqtrid oveqd 0ov eqtrdi nsyl2 wa cmdv cmex wi fveq2
    cpw eqtr4di eleq2d fvex sseq2d bitrid anbi12d imbi12d cmvh crn cun cotp
    elpw2 cmax cima wbr cmvrs cxp wal cmsub wral cab cint cmpo pwex df-mcls
    vex mpoex fvmpt2 mp2an elmpocl vtoclg mpcom simpld simprd 3jca ) AGBCUG
    ZNZEONZGDPZBFPZWTWSQUHXAWSAUJXAUKZWSGBQUGQXDCQGBXDCERSZQJERULUMUNGBUOUP
    UQZWTXBXCXAWTXBXCURZXFAGBKTZRSZUGZNZGXHUSSZVCZNZBXHUTSZVCZNZURZVAWTXGVA
    KEOXHEUHZXKWTXRXGXSXJWSAXSXICGBXSXIXECXHERVBJVDUNVEXSXNXBXQXCXNGXLPXSXB
    GXLXHUSVFZVOXSXLDGXSXLEUSSDXHEUSVBHVDVGVHXQBXOPXSXCBXOXHUTVFZVOXSXOFBXS
    XOEUTSFXHEUTVBIVDVGVHVIVJLXMXPMMTXHVKSZVLZVMUATZPUBTZUCTZUDTZVNXHVPSNUE
    TZYFYCVMVQYDPUFTZUITZYEVRYIYBSYHSXHVSSZSYJYBSYHSYKSVTLTPVAUIWAUFWAURYGY
    HSYDNVAUEXHWBSVLWCVAUDWAUCWAUBWAURUAWDWEZGBXIAXHONLXMXPMYLWFZONXIYMUHKW
    ILXMXPMYLXLXTWGXOYAWGWJKOYMORUFUIKUEMUBUCUDUALWHWKWLWMWNWOZWPWTXBXCYNWQ
    WR $.
  $}

  ${
    $d C a $.  $d C d $.  $d C h $.  $d C t $.  $d C x $.  $d P a $.
    $d P d $.  $d P h $.  $d P t $.  $d P x $.  $d T a $.  $d T d $.
    $d T h $.  $d T t $.  $d T x $.  $d a d $.  $d a h $.  $d a t $.
    $d a x $.  $d d h $.  $d d t $.  $d d x $.  $d h t $.  $d h x $.
    $d t x $.
    mppsval.h1 $e |- P = ( mPreSt ` T ) $.
    mppsval.h2 $e |- J = ( mPPSt ` T ) $.
    mppsval.h3 $e |- C = ( mCls ` T ) $.
    $( Definition of a provable pre-statement, essentially just a
       reorganization of the arguments of df-mcls .  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mppsval $p |- J = { <. <. d , h >. , a >. | ( <. d , h , a >. e. P /\ a e.
      (
  d C h ) ) } $=
    ( vt vx.wal cmpps cfv cv wcel wa cmpst c0 wex cotp co coprab wceq cmcls
    cvv fveq2 eqtr4di eleq2d oveqd anbi12d oprabbidv fvexi mppspstlem ssexi
    df-mpps fvmpt wn fvprc cop cab df-oprab wne abn0 elfvex eleq2s ad2antrl
    exlimivv sylbi necon1bi eqtrid eqtr4d pm2.61i eqtri ) ECMNZGOZDOZFOZUAZ
    BPZVRVPVQAUBZPZQZGDFUCZICUFPZVOWDUDKCVSKOZRNZPZVRVPVQWFUENZUBZPZQZGDFUC
    WDUFMWFCUDZWLWCGDFWMWHVTWKWBWMWGBVSWMWGCRNZBWFCRUGHUHUIWMWJWAVRWMWIAVPV
    QWMWICUENAWFCUEUGJUHUJUIUKULKDFGUPWDBBCRHUMABCDEFGHIJUNUOUQWEURZVOSWDCM
    USWOWDLOVPVQUTVRUTUDZWCQZFTDTZGTZLVAZSWCGDFLVBWEWTSWTSVCWSLTWEWSLVDWRWE
    LGWQWEDFVTWEWPWBWEVSWNBVSCRVEHVFVGVHVHVIVJVKVLVMVN $.
  $}

  ${
    $d A a $.  $d A d $.  $d A h $.  $d C a $.  $d C d $.  $d C h $.
    $d D a $.  $d D d $.  $d D h $.  $d H a $.  $d H d $.  $d H h $.
    $d P a $.  $d P d $.  $d P h $.  $d T a $.  $d T d $.  $d T h $.
    $d a d $.  $d a h $.  $d d h $.
    elmpps.h1 $e |- P = ( mPreSt ` T ) $.
    elmpps.h2 $e |- J = ( mPPSt ` T ) $.
    elmpps.h3 $e |- C = ( mCls ` T ) $.
    $( Definition of a provable pre-statement, essentially just a
       reorganization of the arguments of df-mcls .  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    elmpps $p |- ( <. D , H , A >. e. J <-> ( <. D , H , A >. e. P /\ A e. ( D
      C
  H ) ) ) $=
    ( vd vh va cotp wcel cop cv wa cvv wceq co coprab df-ot mppsval eleq12i
    cxp oprabss sseli mpstssv eqeltrrid adantr opelxp w3a simp1 simp2 simp3
    wb oteq123d eleq1d oveq12d eleq12d anbi12d eloprabga 3expa sylanb sylbi
    pm5.21nii bitri ) CFANZGOCFPZAPZKQZLQZMQZNZDOZVNVLVMBUAZOZRZKLMUBZOZVID
    OZACFBUAZOZRZVIVKGVTCFAUCZBDELGMKHIJUDUEWAVKSSUFZSUFZOZWEVTWHVKVSKLMUGU
    HWBWIWDWBVKVIWHWFDWHVIDEHUIUHUJUKWIVJWGOZASOZRWAWEUQZVJAWGSULWJCSOZFSOZ
    RWKWLCFSSULWMWNWKWLVSWEKCFLMASSSVLCTZVMFTZVNATZUMZVPWBVRWDWRVOVIDWRVLCV
    MFVNAWOWPWQUNZWOWPWQUOZWOWPWQUPZURUSWRVNAVQWCXAWRVLCVMFBWSWTUTVAVBVCVDV
    EVFVGVH $.
  $}

  ${
    $d P a $.  $d P d $.  $d P h $.  $d T a $.  $d T d $.  $d T h $.
    $d a d $.  $d a h $.  $d d h $.
    mppspst.h1 $e |- P = ( mPreSt ` T ) $.
    mppspst.h2 $e |- J = ( mPPSt ` T ) $.
    $( A provable pre-statement is a pre-statement.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mppspst $p |- J C_ P $=
    ( vd vh va cv cotp wcel cmcls cfv co wa eqid mppsval mppspstlem eqsstri
    coprab ) CFIZGIZHIZJAKUCUAUBBLMZNKOFGHTAUDABGCHFDEUDPZQUDABGCHFDEUERS
    $.
  $}

  ${
    $d J t $.  $d R t $.  $d T t $.
    mthmval.h1 $e |- R = ( mStRed ` T ) $.
    mthmval.h2 $e |- J = ( mPPSt ` T ) $.
    mthmval.h3 $e |- U = ( mThm ` T ) $.
    $( A theorem is a pre-statement, whose reduct is also the reduct of a
       provable pre-statement.  Unlike the difference between pre-statement
       and statement, this application of the reduct is not necessarily
       trivial: there are theorems that are not themselves provable but are
       provable once enough "dummy variables" are introduced.  (Contributed
       by Mario Carneiro, 18-Jul-2016.) $)
    mthmval $p |- U = ( `' R " ( R " J ) ) $=
    ( vt cmthm cfv ccnv cima cvv wcel wceq cmsr cmpps fveq2 eqtr4di c0 fvex
    cv cnveqd imaeq12d df-mthm cnvex imaexg ax-mp fvmpt3i 0ima eqcomi fvprc
    wn eqtrid cnv0 eqtrdi imaeq1d 3eqtr4a pm2.61i eqtri ) CBIJZAKZADLZLZGBM
    NZVAVDOHBHUBZPJZKZVGVFQJZLZLZVDMIVFBOZVHVBVJVCVLVGAVLVGBPJZAVFBPRESZUCV
    LVGAVIDVNVLVIBQJDVFBQRFSUDUDHUEVHMNVKMNVGVFPUAUFVHVJMUGUHUIVEUMZTTVCLZV
    AVDVPTVCUJUKBIULVOVBTVCVOVBTKTVOATVOAVMTEBPULUNUCUOUPUQURUSUT $.
  $}

  ${
    $d J x $.  $d R x $.  $d T x $.  $d X x $.
    elmthm.h1 $e |- R = ( mStRed ` T ) $.
    elmthm.h2 $e |- J = ( mPPSt ` T ) $.
    elmthm.h3 $e |- U = ( mThm ` T ) $.
    $( A theorem is a pre-statement, whose reduct is also the reduct of a
       provable pre-statement.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    elmthm $p |- ( X e. U <-> E. x e. J ( R ` x ) = ( R ` X ) ) $=
    ( wcel ccnv cima cmpst cfv wa cv wceq wrex wb ax-mp mthmval eleq2i eqid
    wfn wf msrf ffn elpreima wss mppspst fvelimab mp2an anbi2i sseli msrrcl
    syl5ibcom rexlimiv pm4.71ri bitr4i 3bitri ) FDJFBKBELZLZJZFCMNZJZFBNZVA
    JZOZAPZBNVFQZAERZDVBFBCDEGHIUAUBBVDUDZVCVHSVDVDBUEVLVDBCVDUCZGUFVDVDBUG
    TZVDFVABUHTVHVEVKOVKVGVKVEVLEVDUIVGVKSVNVDCEVMHUJZAVDEVFBUKULUMVKVEVJVE
    AEVIEJVIVDJVJVEEVDVIVOUNVDBCVIFVMGUOUPUQURUSUT $.
  $}

  ${
    $d J x $.  $d R x $.  $d T x $.  $d X x $.  $d Y x $.
    mthmi.h1 $e |- R = ( mStRed ` T ) $.
    mthmi.h2 $e |- J = ( mPPSt ` T ) $.
    mthmi.h3 $e |- U = ( mThm ` T ) $.
    $( A statement whose reduct is the reduct of a provable pre-statement
       is a theorem.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mthmi $p |- ( ( X e. J /\ ( R ` X ) = ( R ` Y ) ) -> Y e. U ) $=
    ( vx.wal wcel cfv wceq wa cv wrex fveqeq2 rspcev elmthm sylibr ) EDKEAL
    FALZMZNJOZALUAMZJDPFCKUDUBJEDUCEUAAQRJABCDFGHIST $.
  $}

  ${
    mthmsta.h1 $e |- U = ( mThm ` T ) $.
    mthmsta.h2 $e |- S = ( mPreSt ` T ) $.
    $( A theorem is a pre-statement.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mthmsta $p |- U C_ S $=
    ( cmsr cfv ccnv cmpps cima eqid mthmval cdm cnvimass msrf fdmi sseqtri
    eqsstri ) CBFGZHSBIGZJZJZASBCTSKZTKDLUBSMASUANAASASBEUCOPQR $.
  $}

  ${
    $d J x $.  $d U x $.
    mppsthm.h1 $e |- J = ( mPPSt ` T ) $.
    mppsthm.h2 $e |- U = ( mThm ` T ) $.
    $( A provable pre-statement is a theorem.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mppsthm $p |- J C_ U $=
    ( vx.wal cv wcel cmsr cfv wceq eqid mthmi mpan2 ssriv ) FCBFGZCHPAIJZJZ
    RKPBHRLQABCPPQLDEMNO $.
  $}

  ${
    $d R x $.  $d T x $.  $d U x $.  $d Y x $.
    mthmblem.h1 $e |- R = ( mStRed ` T ) $.
    mthmblem.h2 $e |- U = ( mThm ` T ) $.
    $( Lemma for ~ mthmb .  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mthmblem $p |- ( ( R ` X ) = ( R ` Y ) -> ( X e. U -> Y e. U ) ) $=
    ( vx.wal wcel cmpst cfv cmpps cima wceq ccnv eqid mthmval eleq2i ax-mp
    wa wfn wb wf msrf ffn elpreima bitri eleq1 wrex wfun ffun fvelima mthmi
    cv mpan rexlimiva syl biimtrdi adantld biimtrid ) DCIZDBJKZIZDAKZABLKZM
    ZIZTZVDEAKZNZECIZVADAOVFMZIZVHCVLDABCVEFVEPZGQRAVBUAZVMVHUBVBVBAUCZVOVB
    ABVBPFUDZVBVBAUESVBDVFAUFSUGVJVGVKVCVJVGVIVFIZVKVDVIVFUHVRHUNZAKVINZHVE
    UIZVKAUJZVRWAVPWBVQVBVBAUKSHVIVEAULUOVTVKHVEABCVEVSEFVNGUMUPUQURUSUT $.
  $}

  ${
    mthmb.h1 $e |- R = ( mStRed ` T ) $.
    mthmb.h2 $e |- U = ( mThm ` T ) $.
    $( If two statements have the same reduct then one is a theorem iff the
       other is.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mthmb $p |- ( ( R ` X ) = ( R ` Y ) -> ( X e. U <-> Y e. U ) ) $=
    ( cfv wceq wcel mthmblem wi eqcoms impbid ) DAHZEAHZIDCJZECJZABCDEFGKRQ
    LPOABCEDFGKMN $.
  $}

  ${
    $d A v $.  $d C v $.  $d F v $.  $d R v $.  $d T v $.  $d V v $.
    $d X v $.
    mrsubcv.h1 $e |- C = ( mCN ` T ) $.
    mrsubcv.h2 $e |- V = ( mVR ` T ) $.
    mrsubcv.h3 $e |- R = ( mREx ` T ) $.
    mrsubcv.h4 $e |- S = ( mRSubst ` T ) $.
    $( The value of a substituted singleton.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mrsubcv $p |- ( ( F : A --> R /\ A C_ V /\ X e. ( C u. V ) ) -> ( ( S ` F )
      `
  <" X "> ) = if ( X e. A , ( F ` X ) , <" X "> ) ) $=
    ( vv wcel cs1 cfv cgsu wceq cvv cmcn wf wss cun w3a cfrmd cif cmpt ccom
    cv co cword simp3 s1cld wo elun elfvex eleq2s cmvar jaoi sylbi 3ad2ant3
    mrexval syl eleqtrrd eqid mrsubval syld3an3 ffvelcdmda ad2antrr eleqtrd
    wa simpl1 wn simplr ifclda s1co syl2anc eleq1 fveq2 s1eq ifbieq12d fvex
    fmpttd s1cli elexi ifex fvmpt s1eqd eqtrd oveq2d ffvelcdmd eqeltrrd cbs
    fvexi unex frmdbas ax-mp eqcomi gsumws1 3eqtrd ) ACFUAZAGUBZHBGUCZNZUDZ
    HOZFDPPZXCUEPZMXCMUIZANZXIFPZXIOZUFZUGZXFUHZQUJZXHHANZHFPZXFUFZOZQUJZXS
    XAXBXDXFCNXGXPRXEXFXCUKZCXEHXCXAXBXDULZUMXEESNZCYBRZXDXAYDXBXDHBNZHGNZU
    NYDHBGUOYFYDYGYDHETPBHETUPIUQYDHEURPGHEURUPJUQUSUTVABCEGSIJKVBVCZVDAMBC
    DEFXHGXFIJKLXHVEZVFVGXEXOXTXHQXEXOHXNPZOZXTXEXDXCYBXNUAXOYKRYCXEMXCXMYB
    XEXIXCNZVKZXJXKXLYBYMXJVKXKCYBYMACXIFXAXBXDYLVLVHXEYEYLXJYHVIVJYMXJVMZV
    KXIXCXEYLYNVNUMVOWCZXCYBHXNVPVQXEYJXSXDXAYJXSRXBMHXMXSXCXNXIHRXJXQXKXLX
    RXFXIHAVRXIHFVSXIHVTWAXNVEXQXRXFHFWBXFSUKHWDWEWFWGVAZWHWIWJXEXSYBNYAXSR
    XEYJXSYBYPXEXCYBHXNYOYCWKWLYBXSXHXHWMPZYBXCSNYQYBRBGBETIWNGEURJWNWOYQXC
    XHSYIYQVEWPWQWRWSVCWT $.
  $}

  ${
    mrsubvr.h1 $e |- V = ( mVR ` T ) $.
    mrsubvr.h2 $e |- R = ( mREx ` T ) $.
    mrsubvr.h3 $e |- S = ( mRSubst ` T ) $.
    $( The value of a substituted variable.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mrsubvr $p |- ( ( F : A --> R /\ A C_ V /\ X e. A ) -> ( ( S ` F ) ` <" X
      ">
  ) = ( F ` X ) ) $=
    ( wf wss wcel w3a cs1 cfv cif cmcn cun wceq ssun2 sseldd sselid mrsubcv
    simp2 simp3 eqid syld3an3 iftrue 3ad2ant3 eqtrd ) ABEKZAFLZGAMZNZGOZECP
    PZUNGEPZUPQZURULUMUNGDRPZFSZMUQUSTUOFVAGFUTUAUOAFGULUMUNUEULUMUNUFUBUCA
    UTBCDEFGUTUGHIJUDUHUNULUSURTUMUNURUPUIUJUK $.
  $}

  ${
    $d R e $.  $d R f $.  $d R v $.  $d S f $.  $d S v $.  $d T e $.
    $d T f $.  $d T v $.  $d V e $.  $d V f $.  $d V v $.  $d W e $.
    $d W f $.  $d W v $.  $d e f $.  $d e v $.  $d f v $.
    mrsubff.h1 $e |- V = ( mVR ` T ) $.
    mrsubff.h2 $e |- R = ( mREx ` T ) $.
    mrsubff.h3 $e |- S = ( mRSubst ` T ) $.
    $( A substitution is a function from ` R ` to ` R ` .  (Contributed by
       Mario Carneiro, 18-Jul-2016.) $)
    mrsubff $p |- ( T e. W -> S : ( R ^pm V ) --> ( R ^m R ) ) $=
    ( cbvex4vw.vf ve vv wcel co wf cfv cv cmpt wa cvv eqid cpm cmap cun cdm
    cmcn cfrmd cs1 ccom cgsu cword cmnd fvex cmvar fvexi unex frmdmnd simpr
    cif mp1i wceq mrexval ad2antrr eleqtrd elpmi simpld ad3antlr ffvelcdmda
    wss simplr s1cld ifclda fmpttd wrdco syl2anc cbs frmdbas eqcomi gsumwcl
    wn ax-mp eleqtrrd cmrex elmap sylibr mrsubffval feq1d mpbird ) CELZADUA
    MZAAUBMZBNWIWJIWIJACUEOZDUCZUFOZKWLKPZIPZUDZLZWNWOOZWNUGZURZQZJPZUHZUIM
    ZQZQZNWHIWIXEWJWHWOWILZRZAAXENXEWJLXHJAXDAXHXBALZRZXDWLUJZAXJWMUKLZXCXK
    UJLZXDXKLWLSLZXLXJWKDCUEULDCUMFUNUOZWLWMSWMTZUPUSXJXBXKLWLXKXANXMXJXBAX
    KXHXIUQWHAXKUTZXGXIWKACDEWKTZFGVAVBZVCXJKWLWTXKXJWNWLLZRZWQWRWSXKYAWQRW
    RAXKYAWPAWNWOXGWPAWONZWHXIXTXGYBWPDVHADWOVDVEVFVGXJXQXTWQXSVBVCYAWQVSZR
    WNWLXJXTYCVIVJVKVLWLXKXAXBVMVNXKWMXCWMVOOZXKXNYDXKUTXOYDWLWMSXPYDTVPVTV
    QVRVNXSWAVLAAXEACWBGUNZYEWCWDVLWHWIWJBXFKIWKABCJWMDEXRFGHXPWEWFWG $.
  $}

  ${
    $d R e $.  $d R f $.  $d R v $.  $d R x $.  $d S f $.  $d S v $.
    $d T e $.  $d T f $.  $d T v $.  $d T x $.  $d V e $.  $d V f $.
    $d V v $.  $d V x $.  $d e f $.  $d e v $.  $d e x $.  $d f v $.
    $d f x $.  $d v x $.
    mrsubrn.h1 $e |- V = ( mVR ` T ) $.
    mrsubrn.h2 $e |- R = ( mREx ` T ) $.
    mrsubrn.h3 $e |- S = ( mRSubst ` T ) $.
    $( Although it is defined for partial mappings of variables, every
       partial substitution is a substitution on some complete mapping of
       the variables.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mrsubrn $p |- ran S = ( S " ( R ^m V ) ) $=
    ( cbvex4vw.vf vx.wal ve vv co cvv wcel wss cfv wa cif cmpt wceq crn cpm
    cmap cima wfn cv wral wf mrsubff ffnd cdm cs1 cmcn cun ccom cgsu eleq1w
    cfrmd fveq2 s1eq ifbieq12d eqid fvex cword s1cli elexi ifex adantl ifan
    fvmpt ifeq1da eqtr4di elpmi simprd sseld pm4.71rd bicomd ifbid mpteq2dv
    eqtr2d coeq1d oveq2d mrsubfval syl simpld adantr ffvelcdmda wn ad2antlr
    elun2 s1cld mrexval eleqtrrd ifclda fmpttd ssid sylancl 3eqtr4d mapsspm
    ad3antrrr a1i cmrex fvexi cmvar elmap fnfvima syl3anc eqeltrd ralrimiva
    sylibr ffnfv sylanbrc frnd c0 cmrsub rnfvprc 0ss eqsstrdi pm2.61i eqssi
    imassrn ) BUAZBADUCLZUDZCMNZYBYDOYEADUBLZYDBYEBYFUEZHUFZBPZYDNZHYFUGYFY
    DBUHYEYFAAUCLBABCDMEFGUIUJZYEYJHYFYEYHYFNZQZYIIDIUFZYHUKZNZYNYHPZYNULZR
    ZSZBPZYDYMJACUMPZDUNZURPZKUUCKUFZYONZUUEYHPZUUEULZRZSZJUFZUOZUPLZSZJAUU
    DKUUCUUEDNZUUEYTPZUUHRZSZUUKUOZUPLZSZYIUUAYMJAUUMUUTYMUULUUSUUDUPYMUUJU
    URUUKYMKUUCUUIUUQYMUUQUUOUUFQZUUGUUHRZUUIYMUUQUUOUUIUUHRUVCYMUUOUUPUUIU
    UHUUOUUPUUITYMIUUEYSUUIDYTYNUUETYPUUFYQYRUUGUUHIYOKUQYNUUEYHUSYNUUEUTVA
    YTVBUUFUUGUUHUUEYHVCUUHMVDUUEVEVFVGVJVHVKUUOUUFUUGUUHVIVLYMUVBUUFUUGUUH
    YMUUFUVBYMUUFUUOYMYODUUEYMYOAYHUHZYODOZYLUVDUVEQZYEADYHVMVHZVNVOVPVQVRV
    TVSWAWBVSYMUVFYIUUNTUVGYOKUUBABCJYHUUDDUUBVBZEFGUUDVBZWCWDYMDAYTUHZDDOU
    UAUVATYMIDYSAYMYNDNZQZYPYQYRAUVLYOAYNYHYMUVDUVKYMUVDUVEUVGWEWFWGUVLYPWH
    ZQZYRUUCVDZAUVNYNUUCUVKYNUUCNYMUVMYNDUUBWJWIWKYEAUVOTYLUVKUVMUUBACDMUVH
    EFWLWTWMWNWOZDWPDKUUBABCJYTUUDDUVHEFGUVIWCWQWRYMYGYCYFOZYTYCNZUUAYDNYEY
    GYLYKWFUVQYMADWSXAYMUVJUVRUVPADYTACXBFXCDCXDEXCXEXJYFYCBYTXFXGXHXIHYFYD
    BXKXLXMYEWHYBXNYDXOCBGXPYDXQXRXSBYCYAXT $.
  $}

  ${
    $d R f $.  $d R g $.  $d R v $.  $d S f $.  $d S g $.  $d S v $.
    $d T f $.  $d T g $.  $d T v $.  $d V f $.  $d V g $.  $d V v $.
    $d W f $.  $d W g $.  $d W v $.  $d f g $.  $d f v $.  $d g v $.
    mrsubff1.h1 $e |- V = ( mVR ` T ) $.
    mrsubff1.h2 $e |- R = ( mREx ` T ) $.
    mrsubff1.h3 $e |- S = ( mRSubst ` T ) $.
    $( When restricted to complete mappings, the substitution-producing
       function is one-to-one.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mrsubff1 $p |- ( T e. W -> ( S |` ( R ^m V ) ) : ( R ^m V ) -1-1-> ( R ^m R
      )
  ) $=
    ( cbvex4vw.vf cbvex4vw.vg vv wcel cmap co wf cv cfv wceq wral wa wi wf1
    cres cpm mrsubff wss mapsspm a1i fssresd cs1 fveq1 simplrl elmapi ssidd
    syl simpr mrsubvr syl3anc simplrr imbitrid ralrimdva wb fvres eqeqan12d
    eqeq12d adantl wfn ffn eqfnfv syl2an 3imtr4d ralrimivva dff13 sylanbrc
    ) CELZADMNZAAMNZBVPUCZOIPZVRQZJPZVRQZRZVSWARZUAZJVPSIVPSVPVQVRUBVOADUDN
    ZVQVPBABCDEFGHUEVPWFUFVOADUGUHUIVOWEIVPVPJVOVSVPLZWAVPLZTZTZVSBQZWABQZR
    ZKPZVSQZWNWAQZRZKDSZWCWDWJWMWQKDWMWNUJZWKQZWSWLQZRWJWNDLZTZWQWSWKWLUKXC
    WTWOXAWPXCDAVSOZDDUFZXBWTWORXCWGXDVOWGWHXBULVSADUMZUOXCDUNZWJXBUPZDABCV
    SDWNFGHUQURXCDAWAOZXEXBXAWPRXCWHXIVOWGWHXBUSWAADUMZUOXGXHDABCWADWNFGHUQ
    URVEUTVAWIWCWMVBVOWGWHVTWKWBWLVSVPBVCWAVPBVCVDVFWIWDWRVBZVOWGXDXIXKWHXF
    XJXDVSDVGWADVGXKXIDAVSVHDAWAVHKDVSWAVIVJVJVFVKVLIVPVQJVRVMVN $.
  $}

  ${
    mrsubff1o.h1 $e |- V = ( mVR ` T ) $.
    mrsubff1o.h2 $e |- R = ( mREx ` T ) $.
    mrsubff1o.h3 $e |- S = ( mRSubst ` T ) $.
    $( When restricted to complete mappings, the substitution-producing
       function is bijective to the set of all substitutions.  (Contributed
       by Mario Carneiro, 18-Jul-2016.) $)
    mrsubff1o $p |- ( T e. W -> ( S |` ( R ^m V ) ) : ( R ^m V ) -1-1-onto->
      ran
  S ) $=
    ( wcel cmap co cres crn wf1o wf1 mrsubff1 f1f1orn syl wceq wb mrsubrn
    cima df-ima eqtri f1oeq3 ax-mp sylibr ) CEIZADJKZBUILZMZUJNZUIBMZUJNZUH
    UIAAJKZUJOULABCDEFGHPUIUOUJQRUMUKSUNULTUMBUIUBUKABCDFGHUABUIUCUDUMUKUIU
    JUEUFUG $.
  $}

  ${
    mrsubf.h1 $e |- S = ( mRSubst ` T ) $.
    mrsubf.h2 $e |- R = ( mREx ` T ) $.
    $( A substitution is a function.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mrsubf $p |- ( F e. ran S -> F : R --> R ) $=
    ( crn wcel cmap co wf cvv cmvar cfv cpm wss c0 wceq n0i cmrsub eqid frn
    rnfvprc nsyl2 mrsubff 3syl id sseldd elmapi syl ) DBGZHZDAAIJZHAADKULUK
    UMDULCLHZACMNZOJZUMBKUKUMPULUKQRUNUKDSTCBEUCUDABCUOLUOUAFEUEUPUMBUBUFUL
    UGUHDAAUIUJ $.
  $}

  ${
    $d F f $.  $d F v $.  $d R f $.  $d R v $.  $d S f $.  $d T f $.
    $d T v $.  $d X f $.  $d X v $.  $d Y f $.  $d Y v $.  $d f v $.
    mrsubccat.h1 $e |- S = ( mRSubst ` T ) $.
    mrsubccat.h2 $e |- R = ( mREx ` T ) $.
    $( Substitution distributes over concatenation.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mrsubccat $p |- ( ( F e. ran S /\ X e. R /\ Y e. R ) -> ( F ` ( X ++ Y ) )
      =
  ( ( F ` X ) ++ ( F ` Y ) ) ) $=
    ( vv wcel cconcat co cfv wceq wa cvv eqid syl2anc cgsu syl3anc cv cmvar
    cbvex4vw.vf crn cmap wrex wi wfun cima cpm wf c0 cmrsub rnfvprc mrsubff
    n0i nsyl2 ffun 3syl mrsubrn eleq2i biimpi fvelima cmcn cun cs1 cif cmpt
    cfrmd ccom cplusg cword simprl cmrex elfvex eleq2s simprr elmapi adantr
    mrexval ffvelcdmda ad2antrr wn simplr s1cld ifclda fmpttd ccatco oveq2d
    eleqtrd cmnd fvex unex frmdmnd mp1i wrdco frmdbas ax-mp eqcomi gsumccat
    cbs gsumwcl frmdadd 3eqtrd wss ccatcl eleqtrrd mrsubval oveq12d 3eqtr4d
    ssidd fveq1 eqeq12d syl5ibcom ex com23 rexlimiv syl 3impib ) DBUDZJZEAJ
    ZFAJZEFKLZDMZEDMZFDMZKLZNZYAUCUAZBMZDNZUCACUBMZUELZUFZYBYCOZYIUGZYABUHZ
    DBYNUIZJZYOYACPJZAYMUJLZAAUELZBUKYRYAXTULNUUAXTDUPUMCBGUNUQABCYMPYMQZHG
    UOUUBUUCBURUSYAYTXTYSDABCYMUUDHGUTVAVBUCDYNBVCRYLYQUCYNYJYNJZYPYLYIUUEY
    PYLYIUGUUEYPOZYDYKMZEYKMZFYKMZKLZNYLYIUUFCVDMZYMVEZVIMZIUULIUAZYMJZUUNY
    JMZUUNVFZVGZVHZYDVJZSLZUUMUUSEVJZSLZUUMUUSFVJZSLZKLZUUGUUJUUFUVAUUMUVBU
    VDKLZSLZUVCUVEUUMVKMZLZUVFUUFUUTUVGUUMSUUFEUULVLZJZFUVKJZUULUVKUUSUKZUU
    TUVGNUUFEAUVKUUEYBYCVMZUUFYBUUAAUVKNZUVOUUAECVNMAECVNVOHVPUUKACYMPUUKQZ
    UUDHVTUSZWJZUUFFAUVKUUEYBYCVQZUVRWJZUUFIUULUURUVKUUFUUNUULJZOZUUOUUPUUQ
    UVKUWCUUOOUUPAUVKUWCYMAUUNYJUUFYMAYJUKZUWBUUEUWDYPYJAYMVRVSZVSWAUUFUVPU
    WBUUOUVRWBWJUWCUUOWCZOUUNUULUUFUWBUWFWDWEWFWGZUULUVKEFUUSWHTWIUUFUUMWKJ
    ZUVBUVKVLZJZUVDUWIJZUVHUVJNUULPJZUWHUUFUUKYMCVDWLCUBWLWMZUULUUMPUUMQZWN
    WOZUUFUVLUVNUWJUVSUWGUULUVKUUSEWPRZUUFUVMUVNUWKUWAUWGUULUVKUUSFWPRZUVKU
    VIUUMUVBUVDUUMXAMZUVKUWLUWRUVKNUWMUWRUULUUMPUWNUWRQWQWRWSZUVIQZWTTUUFUV
    CUVKJZUVEUVKJZUVJUVFNUUFUWHUWJUXAUWOUWPUVKUUMUVBUWSXBRUUFUWHUWKUXBUWOUW
    QUVKUUMUVDUWSXBRUVKUVIUULUUMUVCUVEUWNUWSUWTXCRXDUUFUWDYMYMXEZYDAJUUGUVA
    NUWEUUFYMXKZUUFYDUVKAUUFUVLUVMYDUVKJUVSUWAUULEFXFRUVRXGYMIUUKABCYJUUMYM
    YDUVQUUDHGUWNXHTUUFUUHUVCUUIUVEKUUFUWDUXCYBUUHUVCNUWEUXDUVOYMIUUKABCYJU
    UMYMEUVQUUDHGUWNXHTUUFUWDUXCYCUUIUVENUWEUXDUVTYMIUUKABCYJUUMYMFUVQUUDHG
    UWNXHTXIXJYLUUGYEUUJYHYDYKDXLYLUUHYFUUIYGKEYKDXLFYKDXLXIXMXNXOXPXQXRXS
    $.
  $}

  ${
    $d C f $.  $d F f $.  $d R f $.  $d S f $.  $d T f $.  $d V f $.
    $d X f $.
    mrsubcn.h1 $e |- S = ( mRSubst ` T ) $.
    mrsubcn.h2 $e |- R = ( mREx ` T ) $.
    mrsubcn.h3 $e |- V = ( mVR ` T ) $.
    mrsubcn.h4 $e |- C = ( mCN ` T ) $.
    $( A substitution does not change the value of constant substrings.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mrsubcn $p |- ( ( F e. ran S /\ X e. ( C \ V ) ) -> ( F ` <" X "> ) = <" X
      ">
  ) $=
    ( cbvex4vw.vf wcel cfv wceq cmap co cvv wf adantr crn cv wrex cdif wfun
    cs1 cima cpm c0 cmrsub rnfvprc nsyl2 mrsubff ffun mrsubrn eleq2i biimpi
    n0i fvelima syl2anc wa cif wss cun elmapi adantl ssidd eldifi elun1 syl
    3syl mrsubcv syl3anc wn eldifn iffalsed eqtrd fveq1 syl5ibcom rexlimdva
    eqeq1d mpan9 ) ECUAZMZLUBZCNZEOZLBFPQZUCZGAFUDMZGUFZENZWKOZWDCUEZECWHUG
    ZMZWIWDDRMZBFUHQZBBPQZCSWNWDWCUIOWQWCEURUJDCHUKULBCDFRJIHUMWRWSCUNVKWDW
    PWCWOEBCDFJIHUOUPUQLEWHCUSUTWJWGWMLWHWJWEWHMZVAZWKWFNZWKOWGWMXAXBGFMZGW
    ENZWKVBZWKXAFBWESZFFVCGAFVDMZXBXEOWTXFWJWEBFVEVFXAFVGWJXGWTWJGAMXGGAFVH
    GAFVIVJTFABCDWEFGKJIHVLVMXAXCXDWKWJXCVNWTGAFVOTVPVQWGXBWLWKWKWFEVRWAVSV
    TWB $.
  $}

  ${
    $d E e $.  $d E f $.  $d E g $.  $d O e $.  $d O f $.  $d O g $.
    $d T e $.  $d T g $.  $d e f $.  $d e g $.  $d f g $.
    elmsubrn.h1 $e |- E = ( mEx ` T ) $.
    elmsubrn.h2 $e |- O = ( mRSubst ` T ) $.
    elmsubrn.h3 $e |- S = ( mSubst ` T ) $.
    $( Characterization of substitution in terms of raw substitution,
       without reference to the generating functions.  (Contributed by
       Mario Carneiro, 18-Jul-2016.) $)
    elmsubrn $p |- ran S = ran ( f e. ran O |-> ( e e. E |-> <. ( 1st ` e ) , (
      f
  ` ( 2nd ` e ) ) >. ) ) $=
    ( cbvex4vw.vg cvv wcel crn cv cfv cop cmpt wceq co c0 c1st c2nd cpm wfn
    ccom cmrex cmvar eqid msubffval cmap mrsubff fnfvelrn sylan eqidd fveq1
    ffnd feqmptd opeq2d mpteq2dv fmptco eqtr4d rneqd cres rnco resmpt ax-mp
    wss ssid rneqi eqtri eqtrdi wn eqcomi cmsub fvprc eqtrid cmrsub rnfvprc
    mpt0 mpteq1d 3eqtr4a pm2.61i ) CKLZBMZAFMZDEDNZUAOZWFUBOZANZOZPZQZQZMZR
    WCWDWMFUEZMZWNWCBWOWCBJCUFOZCUGOZUCSZDEWGWHJNZFOZOZPZQZQWOJWQBCDEFWRKWR
    UHZWQUHZIGHUIWCJWSWEAXAWLXDFWMWCFWSUDWTWSLXAWELWCWSWQWQUJSZFWQFCWRKXEXF
    HUKZUPWSWTFULUMWCJWSXGFXHUQWCWMUNWIXARZDEWKXCXIWJXBWGWHWIXAUOURUSUTVAVB
    WPWMWEVCZMWNWMFVDXJWMWEWEVGXJWMRWEVHAWEWEWLVEVFVIVJVKWCVLZBWMXKTATWLQZB
    WMXLTAWLVSVMXKBCVNOTICVNVOVPXKAWETWLVQCFHVRVTWAVBWB $.
  $}

  ${
    $d R e $.  $d R f $.  $d R g $.  $d S f $.  $d S g $.  $d T e $.
    $d T f $.  $d T g $.  $d V e $.  $d V f $.  $d V g $.  $d e f $.
    $d e g $.  $d f g $.
    msubrn.h1 $e |- V = ( mVR ` T ) $.
    msubrn.h2 $e |- R = ( mREx ` T ) $.
    msubrn.h3 $e |- S = ( mSubst ` T ) $.
    $( Although it is defined for partial mappings of variables, every
       partial substitution is a substitution on some complete mapping of
       the variables.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    msubrn $p |- ran S = ( S " ( R ^m V ) ) $=
    ( cbvex4vw.vf ve cbvex4vw.vg crn co cvv wcel wss cfv cv cmpt eqid wa wf
    cmap cima cpm cmex c1st c2nd cop msubffval rneqd wceq wrex wfun mrsubff
    cmrsub adantr ffund wfn fnfvelrn sylan mrsubrn eleqtrdi fvelima syl2anc
    ffnd elmapi adantl ssid sylancl fvex mptex fnmpti fneq1d mpbiri mapsspm
    msubfval a1i simpr fnfvima syl3anc eqeltrrd adantlr fveq1 opeq2d eleq1d
    mpteq2dv syl5ibcom rexlimdva mpd fmpttd eqsstrd wn c0 cmsub rnfvprc 0ss
    frnd eqsstrdi pm2.61i imassrn eqssi ) BKZBADUBLZUCZCMNZXBXDOXEXBHADUDLZ
    ICUEPZIQZUFPZXHUGPZHQZCUOPZPZPZUHZRZRZKXDXEBXQHABCIXGXLDMEFGXGSZXLSZUIZ
    UJXEXFXDXQXEHXFXPXDXEXKXFNZTZJQZXLPZXMUKZJXCULZXPXDNZYBXLUMXMXLXCUCZNYF
    YBXFAAUBLZXLXEXFYIXLUAYAAXLCDMEFXSUNZUPUQYBXMXLKZYHXEXLXFURYAXMYKNXEXFY
    IXLYJVEXFXKXLUSUTAXLCDEFXSVAVBJXMXCXLVCVDYBYEYGJXCYBYCXCNZTIXGXIXJYDPZU
    HZRZXDNZYEYGXEYLYPYAXEYLTZYCBPZYOXDYQDAYCUAZDDOYRYOUKYLYSXEYCADVFVGDVHD
    ABCIXGYCXLDEFGXRXSVPVIYQBXFURZXCXFOZYLYRXDNXEYTYLXEYTXQXFURHXFXPXQIXGXO
    CUEVJVKXQSVLXEXFBXQXTVMVNUPUUAYQADVOVQXEYLVRXFXCBYCVSVTWAWBYEYOXPXDYEIX
    GYNXOYEYMXNXIXJYDXMWCWDWFWEWGWHWIWJWQWKXEWLXBWMXDWNCBGWOXDWPWRWSBXCWTXA
    $.
  $}

  ${
    $d E e $.  $d E f $.  $d R e $.  $d R f $.  $d S f $.  $d T e $.
    $d T f $.  $d V e $.  $d V f $.  $d W e $.  $d W f $.  $d e f $.
    msubff.h1 $e |- V = ( mVR ` T ) $.
    msubff.h2 $e |- R = ( mREx ` T ) $.
    msubff.h3 $e |- S = ( mSubst ` T ) $.
    msubff.h4 $e |- E = ( mEx ` T ) $.
    $( A substitution is a function from ` E ` to ` E ` .  (Contributed by
       Mario Carneiro, 18-Jul-2016.) $)
    msubff $p |- ( T e. W -> S : ( R ^pm V ) --> ( E ^m E ) ) $=
    ( cbvex4vw.vf ve wcel co cmap wf cv cfv cmpt wa cpm c1st cmrsub cop cxp
    c2nd cmtc xp1st eqid mexval eleq2s adantl mrsubff ffvelcdmda elmapi syl
    xp2nd ffvelcdm syl2an opelxp sylanbrc eleqtrrdi fmpttd cmex fvexi elmap
    sylibr msubffval feq1d mpbird ) CFMZAEUANZDDONZBPVLVMKVLLDLQZUBRZVNUFRZ
    KQZCUCRZRZRZUDZSZSZPVKKVLWBVMVKVQVLMTZDDWBPWBVMMWDLDWADWDVNDMZTZWACUGRZ
    AUEZDWFVOWGMZVTAMZWAWHMWEWIWDWIVNWHDVNWGAUHACDWGWGUIJHUJZUKULWDAAVSPZVP
    AMZWJWEWDVSAAONZMWLVKVLWNVQVRAVRCEFGHVRUIZUMUNVSAAUOUPWMVNWHDVNWGAUQWKU
    KAAVPVSURUSVOVTWGAUTVAWKVBVCDDWBDCVDJVEZWPVFVGVCVKVLVMBWCKABCLDVREFGHIJ
    WOVHVIVJ $.
  $}

  ${
    msubf.h1 $e |- S = ( mSubst ` T ) $.
    msubf.h2 $e |- E = ( mEx ` T ) $.
    $( A substitution is a function.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    msubf $p |- ( F e. ran S -> F : E --> E ) $=
    ( crn wcel cmap co wf cvv cmrex cfv cmvar cpm wss c0 wceq eqid n0i 3syl
    cmsub rnfvprc nsyl2 msubff frn id sseldd elmapi syl ) DAGZHZDCCIJZHCCDK
    UMULUNDUMBLHZBMNZBONZPJZUNAKULUNQUMULRSUOULDUAUCBAEUDUEUPABCUQLUQTUPTEF
    UFURUNAUGUBUMUHUIDCCUJUK $.
  $}

  ${
    $d R f $.  $d R g $.  $d R r $.  $d R v $.  $d S f $.  $d S g $.
    $d S r $.  $d S v $.  $d T f $.  $d T g $.  $d T r $.  $d T v $.
    $d V f $.  $d V g $.  $d V r $.  $d V v $.  $d f g $.  $d f r $.
    $d f v $.  $d g r $.  $d g v $.  $d r v $.
    msubff1.h1 $e |- V = ( mVR ` T ) $.
    msubff1.h2 $e |- R = ( mREx ` T ) $.
    msubff1.h3 $e |- S = ( mSubst ` T ) $.
    msubff1.h4 $e |- E = ( mEx ` T ) $.
    $( When restricted to complete mappings, the substitution-producing
       function is one-to-one.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    msubff1 $p |- ( T e. mFS -> ( S |` ( R ^m V ) ) : ( R ^m V ) -1-1-> ( E ^m
      E
  ) ) $=
    ( cbvex4vw.vf cbvex4vw.vg vv cmfs wcel co wf cfv wceq wa wb vr cmap wf1
    cres cv wral cpm msubff wss mapsspm a1i fssresd cmrsub wfn eqid mrsubff
    ad2antrr simplrl sselid ffvelcdmd elmapi ffn 3syl simplrr cmty cop c2nd
    wi c1st fveq1d adantr syl ssidd cmtc cxp mtyf2 ad3antrrr opelxpi mexval
    sylancom eleqtrrdi msubval syl3anc 3eqtr3d fvex opth simprbi vex fveq2i
    op2nd 3eqtr3g eqfnfvd f1fveq sylan fvres eqeqan12d adantl bitr3d mpbird
    mrsubff1 expr ralrimdva eqfnfv syl2an 3imtr4d ralrimivva dff13 sylanbrc
    ) CMNZAEUBOZDDUBOZBXJUDZPJUEZXLQZKUEZXLQZRZXMXORZVHZKXJUFJXJUFXJXKXLUCX
    IAEUGOZXKXJBABCDEMFGHIUHXJXTUIXIAEUJZUKULXIXSJXJXJKXIXMXJNZXOXJNZSZSZXM
    BQZXOBQZRZLUEZXMQYIXOQRZLEUFZXQXRYEYHYJLEYEYIENZYHYJYEYLYHSZSZYIXMXOYNX
    RXMCUMQZQZXOYOQZRZYNUAAYPYQYNYPAAUBOZNAAYPPYPAUNYNXTYSXMYOXIXTYSYOPYDYM
    AYOCEMFGYOUOZUPUQZYNXJXTXMYAXIYBYCYMURZUSUTYPAAVAAAYPVBVCYNYQYSNAAYQPYQ
    AUNYNXTYSXOYOUUAYNXJXTXOYAXIYBYCYMVDZUSUTYQAAVAAAYQVBVCYNUAUEZANZSZYICV
    EQZQZUUDVFZVGQZYPQZUUJYQQZUUDYPQUUDYQQUUFUUIVIQZUUKVFZUUMUULVFZRZUUKUUL
    RZUUFUUIYFQZUUIYGQZUUNUUOUUFUUIYFYGYEYLYHUUEVDVJUUFEAXMPZEEUIZUUIDNZUUR
    UUNRUUFYBUUTYNYBUUEUUBVKXMAEVAZVLUUFEVMZUUFUUICVNQZAVOZDYNUUEUUHUVENUUI
    UVFNUUFEUVEYIUUGXIEUVEUUGPYDYMUUECUVEEUUGFUVEUOZUUGUOVPVQYEYLYHUUEURUTU
    UHUUDUVEAVRVTACDUVEUVGIGVSWAZEABCDXMYOEUUIFGHIYTWBWCUUFEAXOPZUVAUVBUUSU
    UORUUFYCUVIYNYCUUEUUCVKXOAEVAZVLUVDUVHEABCDXOYOEUUIFGHIYTWBWCWDUUPUUMUU
    MRUUQUUMUUKUUMUULUUIVIWEUUJYPWEWFWGVLUUJUUDYPUUHUUDYIUUGWEUAWHWJZWIUUJU
    UDYQUVKWIWKWLYEXRYRTYMYEXMYOXJUDZQZXOUVLQZRZXRYRXIXJYSUVLUCYDUVOXRTAYOC
    EMFGYTWTXJYSXMXOUVLWMWNYDUVOYRTXIYBYCUVMYPUVNYQXMXJYOWOXOXJYOWOWPWQWRVK
    WSVJXAXBYDXQYHTXIYBYCXNYFXPYGXMXJBWOXOXJBWOWPWQYDXRYKTZXIYBUUTUVIUVPYCU
    VCUVJUUTXMEUNXOEUNUVPUVIEAXMVBEAXOVBLEXMXOXCXDXDWQXEXFJXJXKKXLXGXH $.
  $}

  ${
    msubff1o.h1 $e |- V = ( mVR ` T ) $.
    msubff1o.h2 $e |- R = ( mREx ` T ) $.
    msubff1o.h3 $e |- S = ( mSubst ` T ) $.
    $( When restricted to complete mappings, the substitution-producing
       function is bijective to the set of all substitutions.  (Contributed
       by Mario Carneiro, 18-Jul-2016.) $)
    msubff1o $p |- ( T e. mFS -> ( S |` ( R ^m V ) ) : ( R ^m V ) -1-1-onto->
      ran
  S ) $=
    ( cmfs wcel cmap co cres crn wf1o cmex cfv wf1 eqid msubff1 f1f1orn syl
    wceq wb cima msubrn df-ima eqtri f1oeq3 ax-mp sylibr ) CHIZADJKZBULLZMZ
    UMNZULBMZUMNZUKULCOPZURJKZUMQUOABCURDEFGURRSULUSUMTUAUPUNUBUQUOUCUPBULU
    DUNABCDEFGUEBULUFUGUPUNULUMUHUIUJ $.
  $}

  ${
    $d A c $.  $d A m $.  $d A o $.  $d A p $.  $d A s $.  $d B c $.
    $d B m $.  $d B o $.  $d B p $.  $d B s $.  $d B x $.  $d B y $.
    $d C m $.  $d C o $.  $d C p $.  $d C s $.  $d C x $.  $d E c $.
    $d E m $.  $d E o $.  $d E p $.  $d E s $.  $d H c $.  $d H m $.
    $d H o $.  $d H p $.  $d H s $.  $d H x $.  $d K c $.  $d K m $.
    $d K o $.  $d K p $.  $d K s $.  $d K x $.  $d K y $.  $d S c $.
    $d S s $.  $d S x $.  $d S y $.  $d T c $.  $d T m $.  $d T o $.
    $d T p $.  $d T s $.  $d T x $.  $d T y $.  $d V c $.  $d V x $.
    $d c m $.  $d c o $.  $d c p $.  $d c ph $.  $d c s $.  $d c x $.
    $d c y $.  $d m o $.  $d m p $.  $d m ph $.  $d m s $.  $d m x $.
    $d m y $.  $d o p $.  $d o ph $.  $d o s $.  $d o x $.  $d o y $.
    $d p ph $.  $d p s $.  $d p x $.  $d p y $.  $d ph s $.  $d ph x $.
    $d ph y $.  $d s x $.  $d s y $.  $d x y $.
    mclsssvlem.h1 $e |- D = ( mDV ` T ) $.
    mclsssvlem.h2 $e |- E = ( mEx ` T ) $.
    mclsssvlem.h3 $e |- C = ( mCls ` T ) $.
    mclsssvlem.h4 $e |- ( ph -> T e. mFS ) $.
    mclsssvlem.h5 $e |- ( ph -> K C_ D ) $.
    mclsssvlem.h6 $e |- ( ph -> B C_ E ) $.
    mclsssvlem.h7 $e |- H = ( mVH ` T ) $.
    mclsssvlem.h8 $e |- A = ( mAx ` T ) $.
    mclsssvlem.h9 $e |- S = ( mSubst ` T ) $.
    mclsssvlem.h10 $e |- V = ( mVars ` T ) $.
    $( Lemma for ~ mclsssv .  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mclsssvlem $p |- ( ph -> |^| { c | ( ( B u. ran H ) C_ c /\ A. m A. o A. p
      (
  <. m , o , p >. e. A -> A. s e. ran S ( ( ( s " ( o u. ran H ) ) C_ c /\ A. x
  A. y ( x m y -> ( ( V ` ( s ` ( H ` x ) ) ) X. ( V ` ( s ` ( H ` y ) ) ) ) C_
  K ) ) -> ( s ` p ) e. c ) ) ) } C_ E ) $=
    ( crn cun cv wss cotp wcel cima wbr cfv cxp wi wal wral cint cmvar cmfs
    wa cab eqid mvhf syl frnd unssd msubf cmpst cmsta maxsta mstapst sstrdi
    wf sselda ccnv cfn elmpst simp3bi ffvelcdm syl2anr ralrimiva ex alrimiv
    wceq a1d alrimivv cmex fvexi sseq2 anbi1d imbi12d ralbidv imbi2d albidv
    eleq2 2albidv anbi12d elab sylanbrc intss1 ) AMDNUIZUJZRUKZULZKUKZLUKZQ
    UKZUMZCUNZFUKZXKXFUJUOZXHULZBUKZEUKZXJUPXRNUQXOUQPUQXSNUQXOUQPUQUROULUS
    EUTBUTZVEZXLXOUQZXHUNZUSZFIUIZVAZUSZQUTZLUTKUTZVEZRVFZUNZYKVBMULAXGMULZ
    XNXPMULZXTVEZYBMUNZUSZFYEVAZUSZQUTZLUTKUTZYLADXFMUDAJVCUQZMNAJVDUNZUUBM
    NVRUBJMNUUBUUBVGTUEVHVIVJVKAYTKLAYSQAXNYRAXNVEZYQFYEUUDXOYEUNZVEYPYOUUE
    MMXOVRXLMUNZYPUUDIJMXOUGTVLUUDXMJVMUQZUNZUUFACUUGXMACJVNUQZUUGAUUCCUUIU
    LUBCUUIJUFUUIVGZVOVIUUGUUIJUUGVGZUUJVPVQVSUUHXJHULXJVTXJWIVEXKMULXKWAUN
    VEUUFXLXJUUGJMXKHSTUUKWBWCVIMMXLXOWDWEWJWFWGWHWKYJYMUUAVERMMJWLTWMXHMWI
    ZXIYMYIUUAXHMXGWNUULYHYTKLUULYGYSQUULYFYRXNUULYDYQFYEUULYAYOYCYPUULXQYN
    XTXHMXPWNWOXHMYBWTWPWQWRWSXAXBXCXDMYKXEVI $.
  $}

  ${
    $d A c $.  $d A d $.  $d A h $.  $d A m $.  $d A o $.  $d A p $.
    $d A s $.  $d A t $.  $d B c $.  $d B d $.  $d B h $.  $d B m $.
    $d B o $.  $d B p $.  $d B s $.  $d B t $.  $d B x $.  $d B y $.
    $d C m $.  $d C o $.  $d C p $.  $d C s $.  $d C t $.  $d C x $.
    $d D d $.  $d D h $.  $d D t $.  $d E c $.  $d E d $.  $d E h $.
    $d E m $.  $d E o $.  $d E p $.  $d E s $.  $d E t $.  $d H c $.
    $d H d $.  $d H h $.  $d H m $.  $d H o $.  $d H p $.  $d H s $.
    $d H t $.  $d H x $.  $d K c $.  $d K d $.  $d K h $.  $d K m $.
    $d K o $.  $d K p $.  $d K s $.  $d K t $.  $d K x $.  $d K y $.
    $d S c $.  $d S d $.  $d S h $.  $d S s $.  $d S t $.  $d S x $.
    $d S y $.  $d T c $.  $d T d $.  $d T h $.  $d T m $.  $d T o $.
    $d T p $.  $d T s $.  $d T t $.  $d T x $.  $d T y $.  $d V c $.
    $d V d $.  $d V h $.  $d V t $.  $d V x $.  $d c d $.  $d c h $.
    $d c m $.  $d c o $.  $d c p $.  $d c ph $.  $d c s $.  $d c t $.
    $d c x $.  $d c y $.  $d d h $.  $d d m $.  $d d o $.  $d d p $.
    $d d ph $.  $d d s $.  $d d t $.  $d d x $.  $d d y $.  $d h m $.
    $d h o $.  $d h p $.  $d h ph $.  $d h s $.  $d h t $.  $d h x $.
    $d h y $.  $d m o $.  $d m p $.  $d m ph $.  $d m s $.  $d m t $.
    $d m x $.  $d m y $.  $d o p $.  $d o ph $.  $d o s $.  $d o t $.
    $d o x $.  $d o y $.  $d p ph $.  $d p s $.  $d p t $.  $d p x $.
    $d p y $.  $d ph s $.  $d ph x $.  $d ph y $.  $d s t $.  $d s x $.
    $d s y $.  $d t x $.  $d t y $.  $d x y $.
    mclsval.h1 $e |- D = ( mDV ` T ) $.
    mclsval.h2 $e |- E = ( mEx ` T ) $.
    mclsval.h3 $e |- C = ( mCls ` T ) $.
    mclsval.h4 $e |- ( ph -> T e. mFS ) $.
    mclsval.h5 $e |- ( ph -> K C_ D ) $.
    mclsval.h6 $e |- ( ph -> B C_ E ) $.
    mclsval.h7 $e |- H = ( mVH ` T ) $.
    mclsval.h8 $e |- A = ( mAx ` T ) $.
    mclsval.h9 $e |- S = ( mSubst ` T ) $.
    mclsval.h10 $e |- V = ( mVars ` T ) $.
    $( The function mapping variables to variable expressions is
       one-to-one.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mclsval $p |- ( ph -> ( K C B ) = |^| { c | ( ( B u. ran H ) C_ c /\ A. m
      A.
  o A. p ( <. m , o , p >. e. A -> A. s e. ran S ( ( ( s " ( o u. ran H ) ) C_
  c /\ A. x A. y ( x m y -> ( ( V ` ( s ` ( H ` x ) ) ) X. ( V ` ( s ` ( H ` y
  ) ) ) ) C_ K ) ) -> ( s ` p ) e. c ) ) ) } ) $=
    ( vd vh vt cpw cv crn cun wss cotp wcel cima wbr cfv cxp wi wal wa wral
    cab cint cvv cmcls cmpo cmfs wceq elex cmdv cmex cmvh cmvrs cmsub fveq2
    eqtr4di pweqd rneqd uneq2d sseq1d eleq2d imaeq2d fveq1d fveq12d xpeq12d
    fveq2d imbi2d 2albidv anbi12d imbi1d raleqbidv albidv abbidv mpoeq123dv
    cmax imbi12d inteqd df-mcls fvexi pwex mpoex fvmpt eqtrid simprr uneq1d
    3syl simprl sseq2d anbi2d ralbidv elpw2 sylibr mclsssvlem ssex ovmpod
    syl ) AUIODUJHULZMULZUJUMZNUNZUOZRUMZUPZKUMZLUMZQUMZUQZCURZFUMZYJYEUOZU
    SZYGUPZBUMZEUMZYIUTZYRNVAZYNVAZPVAZYSNVAZYNVAZPVAZVBZUIUMZUPZVCZEVDBVDZ
    VEZYKYNVAYGURZVCZFIUNZVFZVCZQVDZLVDKVDZVEZRVGZVHZDYEUOZYGUPZYMYQYTUUGOU
    PZVCZEVDBVDZVEZUUMVCZFUUOVFZVCZQVDZLVDKVDZVEZRVGZVHZGVIAGJVJVAZUIYBYCUJ
    UVBVKZUAAJVLURJVIURUVQUVRVMUBJVLVNUKJUIUKUMZVOVAZULZUVSVPVAZULZUJYDUVSV
    QVAZUNZUOZYGUPZYLUVSWTVAZURZYNYJUWEUOZUSZYGUPZYTYRUWDVAZYNVAZUVSVRVAZVA
    ZYSUWDVAZYNVAZUWOVAZVBZUUHUPZVCZEVDBVDZVEZUUMVCZFUVSVSVAZUNZVFZVCZQVDZL
    VDKVDZVEZRVGZVHZVKUVRVIVJUVSJVMZUIUWAUWCUJUXNYBYCUVBUXOUVTHUXOUVTJVOVAH
    UVSJVOVTSWAWBUXOUWBMUXOUWBJVPVAMUVSJVPVTTWAWBUXOUXMUVAUXOUXLUUTRUXOUWGY
    HUXKUUSUXOUWFYFYGUXOUWEYEYDUXOUWDNUXOUWDJVQVANUVSJVQVTUEWAZWCZWDWEUXOUX
    JUURKLUXOUXIUUQQUXOUWIYMUXHUUPUXOUWHCYLUXOUWHJWTVACUVSJWTVTUFWAWFUXOUXE
    UUNFUXGUUOUXOUXFIUXOUXFJVSVAIUVSJVSVTUGWAWCUXOUXDUULUUMUXOUWLYQUXCUUKUX
    OUWKYPYGUXOUWJYOYNUXOUWEYEYJUXQWDWGWEUXOUXBUUJBEUXOUXAUUIYTUXOUWTUUGUUH
    UXOUWPUUCUWSUUFUXOUWNUUBUWOPUXOUWOJVRVAPUVSJVRVTUHWAZUXOUWMUUAYNUXOYRUW
    DNUXPWHWKWIUXOUWRUUEUWOPUXRUXOUWQUUDYNUXOYSUWDNUXPWHWKWIWJWEWLWMWNWOWPX
    AWQWMWNWRXBWSBEUKFUJKLQRUIXCUIYBYCUJUVBHHJVOSXDZXEMMJVPTXDZXEXFXGXKXHAU
    UHOVMZYDDVMZVEVEZUVAUVOUYCUUTUVNRUYCYHUVDUUSUVMUYCYFUVCYGUYCYDDYEAUYAUY
    BXIXJWEUYCUURUVLKLUYCUUQUVKQUYCUUPUVJYMUYCUUNUVIFUUOUYCUULUVHUUMUYCUUKU
    VGYQUYCUUJUVFBEUYCUUIUVEYTUYCUUHOUUGAUYAUYBXLXMWLWMXNWOXOWLWQWMWNWRXBAO
    HUPOYBURUCOHUXSXPXQADMUPDYCURUDDMUXTXPXQAUVPMUPUVPVIURABCDEFGHIJKLMNOPQ
    RSTUAUBUCUDUEUFUGUHXRUVPMUXTXSYAXT $.
  $}

  ${
    $d B c $.  $d B m $.  $d B o $.  $d B p $.  $d B s $.  $d B x $.
    $d B y $.  $d C m $.  $d C o $.  $d C p $.  $d C s $.  $d C x $.
    $d E c $.  $d E m $.  $d E o $.  $d E p $.  $d E s $.  $d K c $.
    $d K m $.  $d K o $.  $d K p $.  $d K s $.  $d K x $.  $d K y $.
    $d T c $.  $d T m $.  $d T o $.  $d T p $.  $d T s $.  $d T x $.
    $d T y $.  $d c m $.  $d c o $.  $d c p $.  $d c ph $.  $d c s $.
    $d c x $.  $d c y $.  $d m o $.  $d m p $.  $d m ph $.  $d m s $.
    $d m x $.  $d m y $.  $d o p $.  $d o ph $.  $d o s $.  $d o x $.
    $d o y $.  $d p ph $.  $d p s $.  $d p x $.  $d p y $.  $d ph s $.
    $d ph x $.  $d ph y $.  $d s x $.  $d s y $.  $d x y $.
    mclsssv.h1 $e |- D = ( mDV ` T ) $.
    mclsssv.h2 $e |- E = ( mEx ` T ) $.
    mclsssv.h3 $e |- C = ( mCls ` T ) $.
    mclsssv.h4 $e |- ( ph -> T e. mFS ) $.
    mclsssv.h5 $e |- ( ph -> K C_ D ) $.
    mclsssv.h6 $e |- ( ph -> B C_ E ) $.
    $( The closure of a set of expressions is a set of expressions.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mclsssv $p |- ( ph -> ( K C B ) C_ E ) $=
    ( vc vm vo vp cfv cv wal v.vs vx.wal vy.tru cmvh crn cun cotp cmax wcel
    co wss cima wbr cmvrs cxp wi wa cmsub wral cint eqid mclsval mclsssvlem
    cab eqsstrd ) AGBCUJBEUDRZUEZUFNSZUKOSZPSZQSZUGEUHRZUIUASZVJVGUFULVHUKU
    BSZUCSZVIUMVNVFRVMREUNRZRVOVFRVMRVPRUOGUKUPUCTUBTUQVKVMRVHUIUPUAEURRZUE
    USUPQTPTOTUQNVDUTFAUBVLBUCUACDVQEOPFVFGVPQNHIJKLMVFVAZVLVAZVQVAZVPVAZVB
    AUBVLBUCUACDVQEOPFVFGVPQNHIJKLMVRVSVTWAVCVE $.
  $}

  ${
    $d B c $.  $d B m $.  $d B o $.  $d B p $.  $d B s $.  $d B x $.
    $d B y $.  $d C m $.  $d C o $.  $d C p $.  $d C s $.  $d C x $.
    $d E c $.  $d E m $.  $d E o $.  $d E p $.  $d E s $.  $d H c $.
    $d H m $.  $d H o $.  $d H p $.  $d H s $.  $d H x $.  $d K c $.
    $d K m $.  $d K o $.  $d K p $.  $d K s $.  $d K x $.  $d K y $.
    $d T c $.  $d T m $.  $d T o $.  $d T p $.  $d T s $.  $d T x $.
    $d T y $.  $d c m $.  $d c o $.  $d c p $.  $d c ph $.  $d c s $.
    $d c x $.  $d c y $.  $d m o $.  $d m p $.  $d m ph $.  $d m s $.
    $d m x $.  $d m y $.  $d o p $.  $d o ph $.  $d o s $.  $d o x $.
    $d o y $.  $d p ph $.  $d p s $.  $d p x $.  $d p y $.  $d ph s $.
    $d ph x $.  $d ph y $.  $d s x $.  $d s y $.  $d x y $.
    ssmclslem.h1 $e |- D = ( mDV ` T ) $.
    ssmclslem.h2 $e |- E = ( mEx ` T ) $.
    ssmclslem.h3 $e |- C = ( mCls ` T ) $.
    ssmclslem.h4 $e |- ( ph -> T e. mFS ) $.
    ssmclslem.h5 $e |- ( ph -> K C_ D ) $.
    ssmclslem.h6 $e |- ( ph -> B C_ E ) $.
    ssmclslem.h7 $e |- H = ( mVH ` T ) $.
    $( Lemma for ~ ssmcls .  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    ssmclslem $p |- ( ph -> ( B u. ran H ) C_ ( K C B ) ) $=
    ( vc cv wss cfv wal vm vo vp v.vs vx.wal vy.tru crn cotp cmax wcel cima
    cun wbr cmvrs cxp wi wa cmsub wral cab cint co simpl a1i alrimiv sylibr
    ssintab eqid mclsval sseqtrrd ) ABGUGZULZVLPQZRZUAQZUBQZUCQZUHEUISZUJUD
    QZVPVKULUKVMRUEQZUFQZVOUMVTGSVSSEUNSZSWAGSVSSWBSUOHRUPUFTUETUQVQVSSVMUJ
    UPUDEURSZUGUSUPUCTUBTUATZUQZPUTVAZHBCVBAWEVNUPZPTVLWFRAWGPWGAVNWDVCVDVE
    WEPVLVGVFAUEVRBUFUDCDWCEUAUBFGHWBUCPIJKLMNOVRVHWCVHWBVHVIVJ $.
  $}

  ${
    vhmcls.h1 $e |- D = ( mDV ` T ) $.
    vhmcls.h2 $e |- E = ( mEx ` T ) $.
    vhmcls.h3 $e |- C = ( mCls ` T ) $.
    vhmcls.h4 $e |- ( ph -> T e. mFS ) $.
    vhmcls.h5 $e |- ( ph -> K C_ D ) $.
    vhmcls.h6 $e |- ( ph -> B C_ E ) $.
    vhmcls.h7 $e |- H = ( mVH ` T ) $.
    vhmcls.h8 $e |- V = ( mVR ` T ) $.
    vhmcls.h9 $e |- ( ph -> X e. V ) $.
    $( All variable hypotheses are in the closure.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    vhmcls $p |- ( ph -> ( H ` X ) e. ( K C B ) ) $=
    ( wcel crn cfv ssmclslem unssbd wfn cmfs mvhf ffn 3syl fnfvelrn syl2anc
    co wf sseldd ) AGUAZHBCULZJGUBZABUOUPABCDEFGHKLMNOPQUCUDAGIUEZJITUQUOTA
    EUFTIFGUMURNEFGIRLQUGIFGUHUISIJGUJUKUN $.
  $}

  ${
    ssmcls.h1 $e |- D = ( mDV ` T ) $.
    ssmcls.h2 $e |- E = ( mEx ` T ) $.
    ssmcls.h3 $e |- C = ( mCls ` T ) $.
    ssmcls.h4 $e |- ( ph -> T e. mFS ) $.
    ssmcls.h5 $e |- ( ph -> K C_ D ) $.
    ssmcls.h6 $e |- ( ph -> B C_ E ) $.
    $( The original expressions are also in the closure.  (Contributed by
       Mario Carneiro, 18-Jul-2016.) $)
    ssmcls $p |- ( ph -> B C_ ( K C B ) ) $=
    ( cmvh cfv crn co eqid ssmclslem unssad ) ABENOZPGBCQABCDEFUAGHIJKLMUAR
    ST $.
  $}

  ${
    $d B c $.  $d B m $.  $d B o $.  $d B p $.  $d B s $.  $d B x $.
    $d B y $.  $d C m $.  $d C o $.  $d C p $.  $d C s $.  $d C x $.
    $d E c $.  $d E m $.  $d E o $.  $d E p $.  $d E s $.  $d K c $.
    $d K m $.  $d K o $.  $d K p $.  $d K s $.  $d K x $.  $d K y $.
    $d T c $.  $d T m $.  $d T o $.  $d T p $.  $d T s $.  $d T x $.
    $d T y $.  $d X c $.  $d X m $.  $d X o $.  $d X p $.  $d X s $.
    $d X x $.  $d X y $.  $d Y c $.  $d Y m $.  $d Y o $.  $d Y p $.
    $d Y s $.  $d Y x $.  $d Y y $.  $d c m $.  $d c o $.  $d c p $.
    $d c ph $.  $d c s $.  $d c x $.  $d c y $.  $d m o $.  $d m p $.
    $d m ph $.  $d m s $.  $d m x $.  $d m y $.  $d o p $.  $d o ph $.
    $d o s $.  $d o x $.  $d o y $.  $d p ph $.  $d p s $.  $d p x $.
    $d p y $.  $d ph s $.  $d ph x $.  $d ph y $.  $d s x $.  $d s y $.
    $d x y $.
    ss2mcls.h1 $e |- D = ( mDV ` T ) $.
    ss2mcls.h2 $e |- E = ( mEx ` T ) $.
    ss2mcls.h3 $e |- C = ( mCls ` T ) $.
    ss2mcls.h4 $e |- ( ph -> T e. mFS ) $.
    ss2mcls.h5 $e |- ( ph -> K C_ D ) $.
    ss2mcls.h6 $e |- ( ph -> B C_ E ) $.
    ss2mcls.h7 $e |- ( ph -> X C_ K ) $.
    ss2mcls.h8 $e |- ( ph -> Y C_ B ) $.
    $( The closure is monotonic under subsets of the original set of
       expressions and the set of disjoint variable conditions.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    ss2mcls $p |- ( ph -> ( X C Y ) C_ ( K C B ) ) $=
    ( cfv wss wal vc vm vo vp v.vs vx.wal vy.tru cmvh crn cv cotp cmax wcel
    cun cima wbr cmvrs cxp wi wa cmsub wral cab cint co unss1 sstr2 syl5com
    imim2d 2alimdv anim2d imim1d ralimdv alimdv anim12d ss2abdv intss sstrd
    3syl syl eqid mclsval 3sstr4d ) AIEUHRZUIZUNZUAUJZSZUBUJZUCUJZUDUJZUKEU
    LRZUMZUEUJZWJWEUNUOWGSZUFUJZUGUJZWIUPZWPWDRWNREUQRZRWQWDRWNRWSRURZHSZUS
    ZUGTUFTZUTZWKWNRWGUMZUSZUEEVARZUIZVBZUSZUDTZUCTUBTZUTZUAVCZVDZBWEUNZWGS
    ZWMWOWRWTGSZUSZUGTUFTZUTZXEUSZUEXHVBZUSZUDTZUCTUBTZUTZUAVCZVDZHICVEGBCV
    EAYHXNSXOYISAYGXMUAAXQWHYFXLAIBSWFXPSXQWHUSQIBWEVFWFXPWGVGVSAYEXKUBUCAY
    DXJUDAYCXIWMAYBXFUEXHAXDYAXEAXCXTWOAXBXSUFUGAXAXRWRAHGSXAXRPWTHGVGVHVIV
    JVKVLVMVIVNVJVOVPYHXNVQVTAUFWLIUGUECDXGEUBUCFWDHWSUDUAJKLMAHGDPNVRAIBFQ
    OVRWDWAZWLWAZXGWAZWSWAZWBAUFWLBUGUECDXGEUBUCFWDGWSUDUAJKLMNOYJYKYLYMWBW
    C $.
  $}

  ${
    $d A c $.  $d A m $.  $d A o $.  $d A p $.  $d A s $.  $d B c $.
    $d B m $.  $d B o $.  $d B p $.  $d B s $.  $d B v $.  $d B x $.
    $d B y $.  $d C m $.  $d C o $.  $d C p $.  $d C s $.  $d C v $.
    $d C x $.  $d E c $.  $d E m $.  $d E o $.  $d E p $.  $d E s $.
    $d E v $.  $d H a $.  $d H b $.  $d H c $.  $d H m $.  $d H o $.
    $d H p $.  $d H s $.  $d H v $.  $d H x $.  $d H z $.  $d K a $.
    $d K b $.  $d K c $.  $d K m $.  $d K o $.  $d K p $.  $d K s $.
    $d K v $.  $d K x $.  $d K y $.  $d K z $.  $d L c $.  $d L m $.
    $d L o $.  $d L p $.  $d L s $.  $d L x $.  $d L y $.  $d M a $.
    $d M b $.  $d M m $.  $d M o $.  $d M p $.  $d M s $.  $d M x $.
    $d M y $.  $d O m $.  $d O o $.  $d O p $.  $d O s $.  $d O x $.
    $d O y $.  $d P c $.  $d P m $.  $d P o $.  $d P p $.  $d P s $.
    $d P x $.  $d P y $.  $d S a $.  $d S b $.  $d S c $.  $d S s $.
    $d S v $.  $d S x $.  $d S y $.  $d S z $.  $d T c $.  $d T m $.
    $d T o $.  $d T p $.  $d T s $.  $d T x $.  $d T y $.  $d V c $.
    $d V v $.  $d V x $.  $d W a $.  $d W b $.  $d W c $.  $d W m $.
    $d W o $.  $d W p $.  $d W s $.  $d W x $.  $d W z $.  $d a b $.
    $d a c $.  $d a m $.  $d a o $.  $d a p $.  $d a ph $.  $d a s $.
    $d a v $.  $d a x $.  $d a y $.  $d a z $.  $d b c $.  $d b m $.
    $d b o $.  $d b p $.  $d b ph $.  $d b s $.  $d b v $.  $d b x $.
    $d b y $.  $d b z $.  $d c m $.  $d c o $.  $d c p $.  $d c ph $.
    $d c s $.  $d c v $.  $d c x $.  $d c y $.  $d c z $.  $d m o $.
    $d m p $.  $d m ph $.  $d m s $.  $d m v $.  $d m x $.  $d m y $.
    $d m z $.  $d o p $.  $d o ph $.  $d o s $.  $d o v $.  $d o x $.
    $d o y $.  $d o z $.  $d p ph $.  $d p s $.  $d p v $.  $d p x $.
    $d p y $.  $d p z $.  $d ph s $.  $d ph v $.  $d ph x $.  $d ph y $.
    $d s v $.  $d s x $.  $d s y $.  $d s z $.  $d v x $.  $d v y $.
    $d v z $.  $d x y $.  $d x z $.  $d y z $.
    mclsax.h1 $e |- D = ( mDV ` T ) $.
    mclsax.h2 $e |- E = ( mEx ` T ) $.
    mclsax.h3 $e |- C = ( mCls ` T ) $.
    mclsax.h4 $e |- ( ph -> T e. mFS ) $.
    mclsax.h5 $e |- ( ph -> K C_ D ) $.
    mclsax.h6 $e |- ( ph -> B C_ E ) $.
    mclsax.h7 $e |- A = ( mAx ` T ) $.
    mclsax.h8 $e |- L = ( mSubst ` T ) $.
    mclsax.h9 $e |- V = ( mVR ` T ) $.
    mclsax.h10 $e |- H = ( mVH ` T ) $.
    mclsax.h11 $e |- W = ( mVars ` T ) $.
    mclsax.h12 $e |- ( ph -> <. M , O , P >. e. A ) $.
    mclsax.h13 $e |- ( ph -> S e. ran L ) $.
    mclsax.h14 $e |- ( ( ph /\ x e. O ) -> ( S ` x ) e. ( K C B ) ) $.
    mclsax.h15 $e |- ( ( ph /\ v e. V ) -> ( S ` ( H ` v ) ) e. ( K C B ) ) $.
    mclsax.h16 $e |- ( ( ph /\ ( x M y /\ a e. ( W ` ( S ` ( H ` x ) ) ) /\ b
      e.
  ( W ` ( S ` ( H ` y ) ) ) ) ) -> a K b ) $.
    $( The closure is closed under axiom application.  (Contributed by
       Mario Carneiro, 18-Jul-2016.) $)
    mclsax $p |- ( ph -> ( S ` P ) e. ( K C B ) ) $=
    ( vc vm vo vp v.vs vz cfv crn cun cv wss cotp wcel cima wbr cxp wi wral
    wal wa cab cint abid intss1 sylbir mclsval sseq1d imbitrrid sstr2 com12
    anim1d imim1d ralimdv imim2d alimdv 2alimdv adantl sylcom cmpst cvv w3a
    co cmsta eqid mstapst cmfs maxsta syl sseldd sselid mpstrcl simp1 simp2
    wceq simp3 oteq123d eleq1d uneq1d imaeq2d imbi1d 2albidv anbi12d fveq2d
    breqd imbi12d ralbidv spc3gv 3syl wo elun ralrimiva wf wfn wb ffn fveq2
    mvhf ralrn mpbird r19.21bi sseqtrrd sylibr fveq1 sylan2b wfun cdm msubf
    jaodan ffund cfn ccnv elmpst sylib simp2d simpld fdmd funimass4 syl2anc
    frnd unssd 3exp2 imp4b ralrimivv dfss3 cop eleq1 df-br bitr4di ralxp ex
    bitri alrimivv jca imaeq1 xpeq12d rspcv mpid embantd 3syld alrimiv fvex
    imbi2d elintab eleqtrrd ) AIJVDZDMVEZVFURVGZVHZUSVGZUTVGZVAVGZVIZCVJZVB
    VGZUWGUWCVFZVKZUWDVHZBVGZEVGZUWFVLZUWOMVDZUWKVDZSVDZUWPMVDZUWKVDZSVDZVM
    ZNVHZVNZEVPBVPZVQZUWHUWKVDZUWDVJZVNZVBOVEZVOZVNZVAVPZUTVPUSVPZVQZURVRZV
    SZNDGWSZAUXQUWBUWDVJZVNZURVPUWBUXSVJAUYBURAUXQUWJUWMUXTVHZUXGVQZUXJVNZV
    BUXLVOZVNZVAVPZUTVPUSVPZPQIVIZCVJZUWKQUWCVFZVKZUXTVHZUWOUWPPVLZUXEVNZEV
    PBVPZVQZIUWKVDZUWDVJZVNZVBUXLVOZVNZUYAAUXQUXTUWDVHZUYIUXQVUDAUXSUWDVHZU
    XQUWDUXRVJVUEUXQURVTUWDUXRWAWBAUXTUXSUWDABCDEVBGHOKUSUTLMNSVAURUBUCUDUE
    UFUGUKUHUIULWCZWDWEUXPVUDUYIVNUWEVUDUXPUYIVUDUXOUYHUSUTVUDUXNUYGVAVUDUX
    MUYFUWJVUDUXKUYEVBUXLVUDUYDUXHUXJVUDUYCUWNUXGUYCVUDUWNUWMUXTUWDWFWGWHWI
    WJWKWLWMWGWNWOAUYJKWPVDZVJZPWQVJQWQVJIWQVJWRUYIVUCVNAKWTVDZVUGUYJVUGVUI
    KVUGXAZVUIXAZXBACVUIUYJAKXCVJZCVUIVHUECVUIKUHVUKXDXEUMXFXGZIPVUGKQVUJXH
    UYGVUCUSPQUTVAIWQWQWQUWFPXKZUWGQXKZUWHIXKZWRZUWJUYKUYFVUBVUQUWIUYJCVUQU
    WFPUWGQUWHIVUNVUOVUPXIZVUNVUOVUPXJZVUNVUOVUPXLZXMXNVUQUYEVUAVBUXLVUQUYD
    UYRUXJUYTVUQUYCUYNUXGUYQVUQUWMUYMUXTVUQUWLUYLUWKVUQUWGQUWCVUSXOXPWDVUQU
    XFUYPBEVUQUWQUYOUXEVUQUWFPUWOUWPVURYAXQXRXSVUQUXIUYSUWDVUQUWHIUWKVUTXTX
    NYBYCYBYDYEAUYKVUBUYAUMAVUBJUYLVKZUXTVHZUYOUWRJVDZSVDZUXAJVDZSVDZVMZNVH
    ZVNZEVPBVPZVQZUYAAVVBVVJAVVBUWOJVDZUXTVJZBUYLVOZAVVMBUYLUWOUYLVJAUWOQVJ
    ZUWOUWCVJZYFVVMUWOQUWCYGAVVOVVMVVPUOAVVMBUWCAVVMBUWCVOZFVGMVDZJVDZUXTVJ
    ZFRVOZAVVTFRUPYHARLMYIZMRYJVVQVWAYKAVULVWBUEKLMRUJUCUKYNXEZRLMYLVVMVVTB
    RFMUWOVVRXKVVLVVSUXTUWOVVRJYMXNYOYEYPYQUUEUUAYHAJUUBUYLJUUCZVHVVBVVNYKA
    LLJAJUXLVJZLLJYIUNOKLJUIUCUUDXEZUUFAQUWCVWDAQLVWDAQLVHZQUUGVJZAPHVHPUUH
    PXKVQZVWGVWHVQZILVJZAVUHVWIVWJVWKWRVUMIPVUGKLQHUBUCVUJUUIUUJUUKUULALLJV
    WFUUMZYRAUWCLVWDARLMVWCUUPVWLYRUUQBUYLUXTJUUNUUOYPAVVIBEAUYOVVHAUYOVQZT
    VGZUAVGZNVLZUAVVFVOTVVDVOZVVHVWMVWPTVVDVVFUAAUYOVWNVVDVJZVWOVVFVJZVWPAU
    YOVWRVWSVWPUQUURUUSUUTVVHVCVGZNVJZVCVVGVOVWQVCVVGNUVAVXAVWPVCVVDVVFTUAV
    WTVWNVWOUVBZXKVXAVXBNVJVWPVWTVXBNUVCVWNVWONUVDUVEUVFUVHYSUVGUVIUVJAVWEV
    UBVVKUYAVNZVNUNVUAVXCVBJUXLUWKJXKZUYRVVKUYTUYAVXDUYNVVBUYQVVJVXDUYMVVAU
    XTUWKJUYLUVKWDVXDUYPVVIBEVXDUXEVVHUYOVXDUXDVVGNVXDUWTVVDUXCVVFVXDUWSVVC
    SUWRUWKJYTXTVXDUXBVVESUXAUWKJYTXTUVLWDUVSXRXSVXDUYSUWBUWDIUWKJYTXNYBUVM
    XEUVNUVOUVPUVQUXQURUWBIJUVRUVTYSVUFUWA $.
  $}

  ${
    $d A c $.  $d A m $.  $d A o $.  $d A p $.  $d A s $.  $d B c $.
    $d B m $.  $d B o $.  $d B p $.  $d B s $.  $d B v $.  $d B x $.
    $d B y $.  $d C m $.  $d C o $.  $d C p $.  $d C s $.  $d C v $.
    $d C x $.  $d E c $.  $d E m $.  $d E o $.  $d E p $.  $d E s $.
    $d E v $.  $d H c $.  $d H m $.  $d H o $.  $d H p $.  $d H s $.
    $d H v $.  $d H x $.  $d K c $.  $d K m $.  $d K o $.  $d K p $.
    $d K s $.  $d K v $.  $d K x $.  $d K y $.  $d L c $.  $d L m $.
    $d L o $.  $d L p $.  $d L s $.  $d L x $.  $d L y $.  $d Q c $.
    $d Q m $.  $d Q o $.  $d Q p $.  $d Q s $.  $d Q v $.  $d T c $.
    $d T m $.  $d T o $.  $d T p $.  $d T s $.  $d T x $.  $d T y $.
    $d V c $.  $d V v $.  $d V x $.  $d W c $.  $d W m $.  $d W o $.
    $d W p $.  $d W s $.  $d W x $.  $d c m $.  $d c o $.  $d c p $.
    $d c ph $.  $d c s $.  $d c v $.  $d c x $.  $d c y $.  $d m o $.
    $d m p $.  $d m ph $.  $d m s $.  $d m v $.  $d m x $.  $d m y $.
    $d o p $.  $d o ph $.  $d o s $.  $d o v $.  $d o x $.  $d o y $.
    $d p ph $.  $d p s $.  $d p v $.  $d p x $.  $d p y $.  $d ph s $.
    $d ph v $.  $d ph x $.  $d ph y $.  $d s v $.  $d s x $.  $d s y $.
    $d v x $.  $d v y $.  $d x y $.
    mclsind.h1 $e |- D = ( mDV ` T ) $.
    mclsind.h2 $e |- E = ( mEx ` T ) $.
    mclsind.h3 $e |- C = ( mCls ` T ) $.
    mclsind.h4 $e |- ( ph -> T e. mFS ) $.
    mclsind.h5 $e |- ( ph -> K C_ D ) $.
    mclsind.h6 $e |- ( ph -> B C_ E ) $.
    mclsind.h7 $e |- A = ( mAx ` T ) $.
    mclsind.h8 $e |- L = ( mSubst ` T ) $.
    mclsind.h9 $e |- V = ( mVR ` T ) $.
    mclsind.h10 $e |- H = ( mVH ` T ) $.
    mclsind.h11 $e |- W = ( mVars ` T ) $.
    mclsind.h12 $e |- ( ph -> B C_ Q ) $.
    mclsind.h13 $e |- ( ( ph /\ v e. V ) -> ( H ` v ) e. Q ) $.
    mclsind.h14 $e |- ( ( ph /\ ( <. m , o , p >. e. A /\ s e. ran L /\ ( s " (
      o
  u. ran H ) ) C_ Q ) /\ A. x A. y ( x m y -> ( ( W ` ( s ` ( H ` x ) ) ) X. (
  W ` ( s ` ( H ` y ) ) ) ) C_ K ) ) -> ( s ` p ) e. Q ) $.
    $( Induction theorem for closure: any other set ` Q ` closed under the
       axioms and the hypotheses contains all the elements of the closure.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mclsind $p |- ( ph -> ( K C B ) C_ Q ) $=
    ( vc co crn cun cv wss cotp wcel cima wbr cfv cxp wi wal wa cab mclsval
    wral cint cin ssind wfn cmfs mvhf ffnd ffvelcdmda elind ralrimiva ffnfv
    wf syl sylanbrc frnd unssd id inss2 sstrdi w3a cmap cmrex adantr msubff
    cpm eqid frn 3syl simpr2 sseldd elmapi cmpst maxsta mstapst simpr1 ccnv
    cmsta wceq cfn elmpst simp3bi ffvelcdmd 3adant3 3exp 3expd syl5 impd ex
    imp31 alrimiv cmex fvexi inex1 sseq2 anbi1d eleq2 imbi12d imbi2d albidv
    alrimivv ralbidv 2albidv anbi12d elab intss1 eqsstrd ) APDHUPDOUQZURZUO
    USZUTZLUSZMUSZTUSZVAZCVBZGUSZUUDYSURVCZUUAUTZBUSZEUSZUUCVDUUKOVEUUHVESV
    EUULOVEUUHVESVEVFPUTVGEVHBVHZVIZUUEUUHVEZUUAVBZVGZGQUQZVLZVGZTVHZMVHLVH
    ZVIZUOVJZVMZJABCDEGHIQKLMNOPSTUOUAUBUCUDUEUFUJUGUHUKVKAUVENJVNZJAUVFUVD
    VBZUVEUVFUTAYTUVFUTZUUGUUIUVFUTZUUMVIZUUOUVFVBZVGZGUURVLZVGZTVHZMVHLVHZ
    UVGADYSUVFADNJUFULVOARUVFOAORVPFUSZOVEZUVFVBZFRVLRUVFOWDARNOAKVQVBZRNOW
    DUDKNORUIUBUJVRWEZVSAUVSFRAUVQRVBVINJUVRARNUVQOUWAVTUMWAWBFRUVFOWCWFWGW
    HAUVOLMAUVNTAUUGUVMAUUGVIZUVLGUURUWBUUHUURVBZVIZUVIUUMUVKUVIUUIJUTZUWDU
    UMUVKVGZUVIUUIUVFJUVIWINJWJZWKAUUGUWCUWEUWFVGAUUGUWCUWEUWFAUUGUWCUWEWLZ
    UUMUVKAUWHUUMWLNJUUOAUWHUUONVBUUMAUWHVIZNNUUEUUHUWIUUHNNWMUPZVBNNUUHWDU
    WIUURUWJUUHUWIUVTKWNVEZRWQUPZUWJQWDUURUWJUTAUVTUWHUDWOZUWKQKNRVQUIUWKWR
    UHUBWPUWLUWJQWSWTAUUGUWCUWEXAXBUUHNNXCWEUWIUUFKXDVEZVBZUUENVBZUWICUWNUU
    FUWICKXIVEZUWNUWIUVTCUWQUTUWMCUWQKUGUWQWRZXEWEUWNUWQKUWNWRZUWRXFWKAUUGU
    WCUWEXGXBUWOUUCIUTUUCXHUUCXJVIUUDNUTUUDXKVBVIUWPUUEUUCUWNKNUUDIUAUBUWSX
    LXMWEXNXOUNWAXPXQYAXRXSWBXTYBYLUVCUVHUVPVIUOUVFNJNKYCUBYDYEUUAUVFXJZUUB
    UVHUVBUVPUUAUVFYTYFUWTUVAUVOLMUWTUUTUVNTUWTUUSUVMUUGUWTUUQUVLGUURUWTUUN
    UVJUUPUVKUWTUUJUVIUUMUUAUVFUUIYFYGUUAUVFUUOYHYIYMYJYKYNYOYPWFUVFUVDYQWE
    UWGWKYR $.
  $}

  ${
    $d A x $.  $d C x $.  $d H x $.  $d J x $.  $d M x $.  $d R x $.
    $d T x $.  $d U x $.
    mthmpps.h1 $e |- R = ( mStRed ` T ) $.
    mthmpps.h2 $e |- J = ( mPPSt ` T ) $.
    mthmpps.h3 $e |- U = ( mThm ` T ) $.
    mthmpps.h4 $e |- D = ( mDV ` T ) $.
    mthmpps.h5 $e |- V = ( mVars ` T ) $.
    mthmpps.h6 $e |- Z = U. ( V " ( H u. { A } ) ) $.
    mthmpps.h7 $e |- M = ( C u. ( D \ ( Z X. Z ) ) ) $.
    $( Given a theorem, there is an explicitly definable witnessing
       provable pre-statement for the provability of the theorem.
       (However, this pre-statement requires infinitely many disjoint
       variable conditions, which is sometimes inconvenient.)  (Contributed
       by Mario Carneiro, 18-Jul-2016.) $)
    mthmpps $p |- ( T e. mFS -> ( <. C , H , A >. e. U <-> ( <. M , H , A >. e.
      J
  /\ ( R ` <. M , H , A >. ) = ( R ` <. C , H , A >. ) ) ) ) $=
    ( wcel wceq vx.wal cmfs cotp cfv cmpst cmcls wss ccnv cmex cfn cxp cdif
    wa co cun w3a eqid simpr sselid elmpst sylib simp1d simpld difssd unssd
    mthmsta eqsstrid simprd cnvdif cmvar cid cnvxp cnvi eqtri mdvval cnveqi
    difeq12i 3eqtr4i a1i uneq12d cnvun 3eqtr4g simp2d simp3d syl3anbrc wrex
    jca cv elmthm c1st simpll adantr cin c2nd csn cima cuni mppspst mpst123
    simprl syl fveq2d simprr eqtr3d eqeltrrd msrval 3eqtr3d fvex inex1 otth
    sneqd imaeq2d unieqd eqtr4di sqxpeqd ineq2d inss1 eqsstrrdi eqidd eqtrd
    oteq123d simp1bi ssdifd unss12 syl2anc inundif eqcomi 3sstr4g rexlimddv
    ssidd ss2mcls elmpps simprbi sseldd sylanbrc ineq1i indir disjdifr 0ss
    c0 eqsstri ssequn2 mpbi 3eqtri oteq1d 3eqtr4d ex mthmi impbid1 ) EUBSZB
    GAUCZFSZIGAUCZHSZUUMDUDZUUKDUDZTZUMZUUJUULUURUUJUULUMZUUNUUQUUSUUMEUEUD
    ZSZAIGEUFUDZUNZSZUUNUUSICUGZIUHZITZUMGEUIUDZUGZGUJSZUMZAUVHSZUVAUUSUVEU
    VGUUSIBCKKUKZULZUOZCRUUSBUVNCUUSBCUGZBUHZBTZUUSUVPUVRUMZUVKUVLUUSUUKUUT
    SZUVSUVKUVLUPUUSFUUTUUKUUTEFNUUTUQZVFUUJUULURZUSZABUUTEUVHGCOUVHUQZUWAU
    TVAZVBZVCUUSCUVMVDVEVGZUUSUVQUVNUHZUOZUVOUVFIUUSUVQBUWHUVNUUSUVPUVRUWFV
    HUWHUVNTUUSUWHCUHZUVMUHZULUVNCUVMVIUWJCUWKUVMEVJUDZUWLUKZVKULZUHZUWNUWJ
    CUWOUWMUHZVKUHZULUWNUWMVKVIUWPUWMUWQVKUWLUWLVLVMVQVNCUWNCEUWLUWLUQOVOZV
    PUWRVRKKVLVQVNVSVTUVFUVOUHUWIIUVORVPBUVNWAVNRWBWGUUSUVSUVKUVLUWEWCZUUSU
    VSUVKUVLUWEWDAIUUTEUVHGCOUWDUWAUTWEZUUSUAWHZDUDZUUPTZUVDUAHUUSUULUXCUAH
    WFUWBUADEFHUUKLMNWIVAUUSUXAHSZUXCUMZUMZUXAWJUDZWJUDZGUVBUNZUVCAUXFGUVBC
    EUVHIUXHGOUWDUVBUQZUUJUULUXEWKUUSUVEUXEUWGWLUUSUVIUXEUUSUVIUVJUWSVCWLUX
    FUXHUVMWMZUXHUVMULZUOZUVOUXHIUXFUXKBUGUXLUVNUGUXMUVOUGUXFUXKBUVMWMZBUXF
    UXHJUXGWNUDZUXAWNUDZWOZUOZWPZWQZUXTUKZWMZUXNUXKUXFUYBUXNTZUXOGTZUXPATZU
    XFUYBUXOUXPUCZUXNGAUCZTUYCUYDUYEUPUXFUXHUXOUXPUCZDUDZUUPUYFUYGUXFUXBUYI
    UUPUXFUXAUYHDUXFUXAUUTSUXAUYHTUXFHUUTUXAUUTEHUWAMWRUUSUXDUXCWTZUSZUUTEU
    XAUWAWSXAZXBUUSUXDUXCXCXDUXFUYHUUTSUYIUYFTUXFUXAUYHUUTUYLUYKXEUXPUXHUUT
    DEUXOJUXTPUWALUXTUQXFXAUUSUUPUYGTZUXEUUSUVTUYMUWCABUUTDEGJKPUWALQXFXAZW
    LXGUYBUXOUXNGUXPAUXHUYAUXGWJXHXIUXGWNXHUXAWNXHXJVAZVBUXFUYAUVMUXHUXFUXT
    KUXFUXTJGAWOZUOZWPZWQKUXFUXSUYRUXFUXRUYQJUXFUXOGUXQUYPUXFUYCUYDUYEUYOWC
    ZUXFUXPAUXFUYCUYDUYEUYOWDZXKVTXLXMQXNXOXPXDBUVMXQXRUXFUXHCUVMUXFUXHGAUC
    ZUUTSZUXHCUGZUXFUXAVUAUUTUXFUXAUYHVUAUYLUXFUXHUXHUXOGUXPAUXFUXHXSUYSUYT
    YAXTZUYKXEVUBVUCUXHUHUXHTZVUBVUCVUEUMUVKUVLAUXHUUTEUVHGCOUWDUWAUTYBVCXA
    YCUXKBUXLUVNYDYEUXMUXHUXHUVMYFYGRYHUXFGYJYKUXFVUAHSZAUXISZUXFUXAVUAHVUD
    UYJXEVUFVUBVUGAUVBUXHUUTEGHUWAMUXJYLYMXAYNYIAUVBIUUTEGHUWAMUXJYLYOUUSIU
    VMWMZGAUCZUYGUUOUUPUUSVUHUXNGAVUHUXNTUUSVUHUVOUVMWMUXNUVNUVMWMZUOZUXNIU
    VOUVMRYPBUVNUVMYQVUJUXNUGVUKUXNTVUJYTUXNUVMCYRUXNYSUUAVUJUXNUUBUUCUUDVS
    UUEUUSUVAUUOVUITUWTAIUUTDEGJKPUWALQXFXAUYNUUFWGUUGDEFHUUMUUKLMNUUHUUI
    $.
  $}

  ${
    $d F f $.  $d F v $.  $d S f $.  $d T f $.  $d T v $.  $d f v $.
    mrsub0.h1 $e |- S = ( mRSubst ` T ) $.
    $( The value of the substituted empty string.  (Contributed by Mario
       Carneiro, 18-Jul-2016.) $)
    mrsub0 $p |- ( F e. ran S -> ( F ` (/) ) = (/) ) $=
    ( cbvex4vw.vf vv crn wcel cvv cv cfv wceq cmrex cmvar cmap co eqid cgsu
    c0 wf wrex n0i cmrsub rnfvprc nsyl2 wfun cima mrsubff ffun 3syl mrsubrn
    cpm eleq2i biimpi fvelima syl2anc wa cmcn cun cfrmd cs1 cif cmpt elmapi
    ccom wss adantl ssidd cword wrd0 mrexval adantr eleqtrrid mrsubval co02
    syl3anc oveq2i frmd0 gsum0 eqtri eqtrdi eqeq1d syl5ibcom rexlimdva sylc
    fveq1 ) CAGZHZBIHZEJZAKZCLZEBMKZBNKZOPZUAZSCKZSLZWHWGSLWIWGCUBUCBADUDUE
    ZWHAUFZCAWOUGZHZWPWHWIWMWNULPZWMWMOPZATWTWSWMABWNIWNQZWMQZDUHXCXDAUIUJW
    HXBWGXACWMABWNXEXFDUKUMUNECWOAUOUPWIWLWREWOWIWJWOHZUQZSWKKZSLWLWRXHXIBU
    RKZWNUSZUTKZFXKFJZWNHXMWJKXMVAVBVCZSVEZRPZSXHWNWMWJTZWNWNVFSWMHXIXPLXGX
    QWIWJWMWNVDVGXHWNVHXHSXKVIZWMXKVJWIWMXRLXGXJWMBWNIXJQZXEXFVKVLVMWNFXJWM
    ABWJXLWNSXSXEXFDXLQZVNVPXPXLSRPSXOSXLRXNVOVQXLSXKXLXTVRVSVTWAWLXIWQSSWK
    CWFWBWCWDWE $.
  $}

  ${
    $d F v $.  $d F x $.  $d F y $.  $d F z $.  $d S v $.  $d S x $.
    $d S y $.  $d S z $.  $d T v $.  $d T x $.  $d T y $.  $d T z $.
    $d V v $.  $d V x $.  $d V y $.  $d V z $.  $d X v $.  $d X x $.
    $d v x $.  $d v y $.  $d v z $.  $d x y $.  $d x z $.  $d y z $.
    mrsubvrs.h1 $e |- S = ( mRSubst ` T ) $.
    mrsubvrs.h2 $e |- V = ( mVR ` T ) $.
    mrsubvrs.h3 $e |- R = ( mREx ` T ) $.
    $( The set of variables in a substitution is the union, indexed by the
       variables in the original expression, of the variables in the
       substitution to that variable.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    mrsubvrs $p |- ( ( F e. ran S /\ X e. R ) -> ( ran ( F ` X ) i^i V ) = U_ x
  e. ( ran X i^i V ) ( ran ( F ` <" x "> ) i^i V ) ) $=
    ( crn wcel cfv cin ciun wceq cun c0 ineq1d eqtrdi vv vy.tru vz cs1 cmcn
    cv cword cvv n0i cmrsub rnfvprc nsyl2 eqid mrexval eleq2d wi cconcat co
    syl fveq2 rneqd rneq rn0 iuneq1d 0iun eqeq12d imbi2d mrsub0 uneq1 simpl
    0in wa simprl adantr eleqtrrd simprr mrsubccat syl3anc mrsubf ffvelcdmd
    s1cld wf eleqtrd ccatrn syl2anc eqtrd indir s1rn ad2antll uneq2d iunxun
    csn wss simpr snssd dfss2 sylib vex s1eq fveq2d iunxsn wn incom bilanri
    disjsn eqtrid cdif eldif biimpri sylan difun2 mrsubcn 3eqtr4a pm2.61dan
    eleqtrdi imbitrrid expcom a2d wrdind com12 sylbid imp ) ECKZLZGBLZGEMZK
    ZFNZAGKZFNZAUFZUDZEMZKZFNZOZPZYDYEGDUEMZFQZUGZLZYQYDBYTGYDDUHLZBYTPZYDY
    CRPUUBYCEUIUJDCHUKULYRBDFUHYRUMZIJUNUSZUOUUAYDYQYDUAUFZEMZKZFNZAUUFKZFN
    ZYOOZPZUPYDREMZKZFNZRPZUPYDUBUFZEMZKZFNZAUURKZFNZYOOZPZUPYDUURUCUFZUDZU
    QURZEMZKZFNZAUVHKZFNZYOOZPZUPYDYQUPUAGYSUBUCUUFRPZUUMUUQYDUVPUUIUUPUULR
    UVPUUHUUOFUVPUUGUUNUUFREUTVASUVPUULARYOOZRUVPAUUKRYOUVPUUKRFNZRUVPUUJRF
    UVPUUJRKZRUUFRVBVCTSFVKZTVDAYOVEZTVFVGUUFUURPZUUMUVEYDUWBUUIUVAUULUVDUW
    BUUHUUTFUWBUUGUUSUUFUUREUTVASUWBAUUKUVCYOUWBUUJUVBFUUFUURVBSVDVFVGUUFUV
    HPZUUMUVOYDUWCUUIUVKUULUVNUWCUUHUVJFUWCUUGUVIUUFUVHEUTVASUWCAUUKUVMYOUW
    CUUJUVLFUUFUVHVBSVDVFVGUUFGPZUUMYQYDUWDUUIYHUULYPUWDUUHYGFUWDUUGYFUUFGE
    UTVASUWDAUUKYJYOUWDUUJYIFUUFGVBSVDVFVGYDUUPUVRRYDUUORFYDUUOUVSRYDUUNRCD
    EHVHVAVCTSUVTTUURYTLZUVFYSLZVLZYDUVEUVOYDUWGUVEUVOUPUVEUVOYDUWGVLZUVAUV
    GEMZKZFNZQZUVDUWKQZPUVAUVDUWKVIUWHUVKUWLUVNUWMUWHUVKUUTUWJQZFNUWLUWHUVJ
    UWNFUWHUVJUUSUWIUQURZKZUWNUWHUVIUWOUWHYDUURBLUVGBLUVIUWOPYDUWGVJZUWHUUR
    YTBYDUWEUWFVMZYDUUCUWGUUEVNZVOZUWHUVGYTBUWHUVFYSYDUWEUWFVPZWAZUWSVOZBCD
    EUURUVGHJVQVRVAUWHUUSYTLUWIYTLUWPUWNPUWHUUSBYTUWHBBUUREYDBBEWBUWGBCDEHJ
    VSVNZUWTVTUWSWCUWHUWIBYTUWHBBUVGEUXDUXCVTUWSWCYSUUSUWIWDWEWFSUUTUWJFWGT
    UWHUVNUVDAUVFWLZFNZYOOZQZUWMUWHUVNAUVCUXFQZYOOUXHUWHAUVMUXIYOUWHUVMUVBU
    XEQZFNUXIUWHUVLUXJFUWHUVLUVBUVGKZQZUXJUWHUWEUVGYTLUVLUXLPUWRUXBYSUURUVG
    WDWEUWHUXKUXEUVBUWFUXKUXEPZYDUWEUVFYSWHWIZWJWFSUVBUXEFWGTVDAUVCUXFYOWKT
    UWHUXGUWKUVDUWHUVFFLZUXGUWKPUWHUXOVLZUXGAUXEYOOUWKUXPAUXFUXEYOUXPUXEFWM
    UXFUXEPUXPUVFFUWHUXOWNWOUXEFWPWQVDAUVFYOUWKUCWRYKUVFPZYNUWJFUXQYMUWIUXQ
    YLUVGEYKUVFWSWTVASXATUWHUXOXBZVLZUVQRUXGUWKUWAUXSAUXFRYOUXSUXFFUXENZRUX
    EFXCUXTRPUXRUWHFUVFXEXDXFZVDUXSUWKUXFRUXSUWJUXEFUXSUWJUXKUXEUXSUWIUVGUX
    SYDUVFYRFXGZLUWIUVGPUWHYDUXRUWQVNUXSUVFYSFXGZUYBUWHUWFUXRUVFUYCLZUXAUYD
    UWFUXRVLUVFYSFXHXIXJYRFXKXOYRBCDEFUVFHJIUUDXLWEVAUWHUXMUXRUXNVNWFSUYAWF
    XMXNWJWFVFXPXQXRXSXTYAYB $.
  $}

  ${
    $d E e $.  $d E f $.  $d E x $.  $d F f $.  $d F x $.  $d H e $.
    $d H f $.  $d T e $.  $d T f $.  $d T x $.  $d V f $.  $d V x $.
    $d X e $.  $d X f $.  $d X x $.  $d e f $.  $d e x $.  $d f x $.
    msubvrs.h1 $e |- S = ( mSubst ` T ) $.
    msubvrs.h2 $e |- E = ( mEx ` T ) $.
    msubvrs.h3 $e |- V = ( mVars ` T ) $.
    msubvrs.h4 $e |- H = ( mVH ` T ) $.
    $( The set of variables in a substitution is the union, indexed by the
       variables in the original expression, of the variables in the
       substitution to that variable.  (Contributed by Mario Carneiro,
       18-Jul-2016.) $)
    msubvrs $p |- ( ( T e. mFS /\ F e. ran S /\ X e. E ) -> ( V ` ( F ` X ) ) =
  U_ x e. ( V ` X ) ( V ` ( F ` ( H ` x ) ) ) ) $=
    ( ve wcel crn cfv wceq c2nd eqid syl cbvex4vw.vf cmfs cv ciun c1st cmpt
    cmrsub wrex wi elmsubrn eleq2i cmex fvexi mptex elrnmpti bitri wa cmvar
    cop w3a cin cs1 cmrex simp2 cmtc simp3 mexval eleqtrdi mrsubvrs syl2anc
    cxp xp2nd fveq2 2fveq3 opeq12d fvmpt3i fveq2d xp1st wf mrsubf ffvelcdmd
    opex eleq2s opelxpi eleqtrrdi mvrsval op2nd rneqd ineq1d 3eqtrd iuneq1d
    fvex cmty mvhf 3ad2ant1 inss2 sseli ffvelcdm syl2an adantl mvhval cword
    a1i cvv s1cli elexi op1std op2ndd eqtrd simpl1 mtyf2 adantr elun2 s1cld
    cmcn mrexval eleqtrrd iuneq2dv 3eqtr4d fveq1 iuneq2d eqeq12d syl5ibrcom
    cun 3expia com23 rexlimdva biimtrid 3imp ) CUBNZEBOZNZHDNZHEPZGPZAHGPZA
    UCZFPZEPZGPZUDZQZYLEMDMUCZUEPZUUCRPUAUCZPZUSZUFZQZUACUGPZOZUHZYJYMUUBUI
    ZYLEUAUUKUUHUFZOZNUULYKUUOEUABCMDUUJJUUJSZIUJUKUAUUKUUHEUUNUUNSMDUUGDCU
    LJUMUNUOUPYJUUIUUMUAUUKYJUUEUUKNZUQYMUUIUUBYJUUQYMUUIUUBUIYJUUQYMUTZUUB
    UUIHUUHPZGPZAYPYRUUHPZGPZUDZQUURHRPZUUEPZOZCURPZVAZAUVDOZUVGVAZYQVBZUUE
    PZOZUVGVAZUDZUUTUVCUURUUQUVDCVCPZNZUVHUVOQYJUUQYMVDZUURHCVEPZUVPVKZNZUV
    QUURHDUVTYJUUQYMVFZUVPCDUVSUVSSZJUVPSZVGZVHZHUVSUVPVLZTAUVPUUJCUUEUVGUV
    DUUPUVGSZUWDVIVJUURUUTHUEPZUVEUSZGPZUWJRPZOZUVGVAZUVHUURUUSUWJGUURYMUUS
    UWJQUWBMHUUGUWJDUUHUUCHQUUDUWIUUFUVEUUCHUEVMUUCHUUERVNVOUUHSZUUDUUFWBZV
    PTVQUURUWJDNUWKUWNQUURUWJUVTDUURUWIUVSNZUVEUVPNUWJUVTNUURUWAUWQUWFHUVSU
    VPVRTUURUVPUVPUVDUUEUURUUQUVPUVPUUEVSZUVRUVPUUJCUUEUUPUWDVTTZUURYMUVQUW
    BUVQHUVTDUWGUWEWCTWAUWIUVEUVSUVPWDVJUWEWECDUVGGUWJUWHJKWFTUURUWMUVFUVGU
    URUWLUVEUWLUVEQUURUWIUVEHUEWLUVDUUEWLWGXCWHWIWJUURUVCAUVJUVBUDUVOUURAYP
    UVJUVBUURYMYPUVJQUWBCDUVGGHUWHJKWFTWKUURAUVJUVBUVNUURYQUVJNZUQZUVBYQCWM
    PZPZUVLUSZGPZUXDRPZOZUVGVAZUVNUXAUVAUXDGUXAUVAYRUEPZYRRPZUUEPZUSZUXDUXA
    YRDNZUVAUXLQUURUVGDFVSZYQUVGNZUXMUWTYJUUQUXNYMCDFUVGUWHJLWNWOUVJUVGYQUV
    IUVGWPWQZUVGDYQFWRWSMYRUUGUXLDUUHUUCYRQUUDUXIUUFUXKUUCYRUEVMUUCYRUUERVN
    VOUWOUWPVPTUXAUXIUXCUXKUVLUXAYRUXCUVKUSQZUXIUXCQUXAUXOUXQUWTUXOUURUXPWT
    ZCFUVGYQUXBUWHUXBSZLXATZUXCUVKYRYQUXBWLZUVKXDXBYQXEXFZXGTUXAUXJUVKUUEUX
    AUXQUXJUVKQUXTUXCUVKYRUYAUYBXHTVQVOXIVQUXAUXDDNUXEUXHQUXAUXDUVTDUXAUXCU
    VSNUVLUVPNUXDUVTNUXAUVGUVSYQUXBUXAYJUVGUVSUXBVSYJUUQYMUWTXJZCUVSUVGUXBU
    WHUWCUXSXKTUXRWAUXAUVPUVPUVKUUEUURUWRUWTUWSXLUXAUVKCXOPZUVGYDZXBZUVPUXA
    YQUYEUXAUXOYQUYENUXRYQUVGUYDXMTXNUXAYJUVPUYFQUYCUYDUVPCUVGUBUYDSUWHUWDX
    PTXQWAUXCUVLUVSUVPWDVJUWEWECDUVGGUXDUWHJKWFTUXAUXGUVMUVGUXAUXFUVLUXFUVL
    QUXAUXCUVLUYAUVKUUEWLWGXCWHWIWJXRXIXSUUIYOUUTUUAUVCUUIYNUUSGHEUUHXTVQUU
    IAYPYTUVBUUIYSUVAGYREUUHXTVQYAYBYCYEYFYGYHYI $.
  $}

  ${
    $d C c $.  $d C r $.  $d C v $.  $d C x $.  $d C y $.  $d F c $.
    $d F r $.  $d F v $.  $d F w $.  $d F x $.  $d F y $.  $d R r $.
    $d R v $.  $d R x $.  $d R y $.  $d S c $.  $d S x $.  $d S y $.
    $d T r $.  $d T v $.  $d T x $.  $d T y $.  $d V c $.  $d V r $.
    $d V v $.  $d V w $.  $d V x $.  $d V y $.  $d W r $.  $d W v $.
    $d W x $.  $d W y $.  $d c r $.  $d c v $.  $d c w $.  $d c x $.
    $d c y $.  $d r v $.  $d r w $.  $d r x $.  $d r y $.  $d v w $.
    $d v x $.  $d v y $.  $d w x $.  $d w y $.  $d x y $.
    elmrsubrn.h1 $e |- S = ( mRSubst ` T ) $.
    elmrsubrn.h2 $e |- R = ( mREx ` T ) $.
    elmrsubrn.h3 $e |- V = ( mVR ` T ) $.
    elmrsubrn.h4 $e |- C = ( mCN ` T ) $.
    $( Characterization of the substitutions as functions from expressions
       to expressions that distribute under concatenation and map constants
       to themselves.  (The constant part uses ` ( C \ V ) ` because we
       don't know that ` C ` and ` V ` are disjoint until we get to
       ~ ismfs .)  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    elmrsubrn $p |- ( T e. W -> ( F e. ran S <-> ( F : R --> R /\ A. c e. ( C \
      V
  ) ( F ` <" c "> ) = <" c "> /\ A. x e. R A. y e. R ( F ` ( x ++ y ) ) = ( ( F
  ` x ) ++ ( F ` y ) ) ) ) ) $=
    ( vv wcel cfv wceq co c0 vw vr crn wf cs1 cdif wral cconcat w3a mrsubcn
    cv mrsubf ralrimiva mrsubccat 3expb ralrimivva 3jca cmpt cun cfrmd ccom
    wa cif cgsu cword mrexval adantr weq s1eq fveq2d eqid fvex fvmpt adantl
    difun2 eleq2i eldif bitr3i simpr2 eqeq12d rspccva sylan sylan2br eqcomd
    wn anassrs ifeqda mpteq2dva coeq1d oveq2d mpteq12dv elun2 simplr1 simpr
    wss s1cld ad2antrr eleqtrrd ffvelcdmd sylan2 cbvmptv fmptd ssid sylancl
    mrsubfval cmnd cvv cmhm cvrmd cmcn fvexi cmvar unex frmdmnd a1i eleqtrd
    ax-mp fmpttd cplusg simpr1 feq23d mpbid simpr3 wb simprl simprr frmdbas
    cbs eqcomi frmdadd syl2anc ffvelcdm ad2ant2lr 2ralbidva chash cc0 caddc
    ad2ant2l fveq2 eqtrdi raleqdv raleqbidv bitr3d 3ad2antr1 cn0 wrd0 lencl
    syl nn0cnd 0cnd addridd eleqtrrid fvoveq1 oveq1d oveq2 ccatidid rspc2va
    syl21anc ccatlen 3eqtrrd addcanad hasheq0 sylib frmd0 mpbiran syl3anbrc
    pm3.2i ismhm vrmdf fcompt vrmdval mpteq2ia frmdup3lem syl32anc 3eqtr4rd
    mpan cpm wfn cmap mrsubff ffnd cmrex elpm2r mpanl12 fnfvelrn eqeltrd ex
    impbid2 ) FIPZGEUCZPZDDGUDZJUKZUEZGQZUWNRZJCHUFZUGZAUKZBUKZUHSZGQZUWSGQ
    ZUWTGQZUHSZRZBDUGADUGZUIZUWKUWLUWRUXGDEFGKLULUWKUWPJUWQCDEFGHUWMKLMNUJU
    MUWKUXFADDBUWKUWSDPZUWTDPZUXFDEFGUWSUWTKLUNUOUPUQUWIUXHUWKUWIUXHVBZGUAH
    UAUKZUEZGQZURZEQZUWJUXKUBDCHUSZUTQZOUXQOUKZHPZUXSUXOQZUXSUEZVCZURZUBUKZ
    VAZVDSZURZUBUXQVEZUXROUXQUYBGQZURZUYEVAZVDSZURZUXPGUXKUBDUYGUYIUYMUWIDU
    YIRZUXHCDFHINMLVFZVGZUXKUYFUYLUXRVDUXKUYDUYKUYEUXKOUXQUYCUYJUXKUXSUXQPZ
    VBZUXTUYAUYBUYJUXTUYAUYJRUYSUAUXSUXNUYJHUXOUAOVHUXMUYBGUXLUXSVIVJZUXOVK
    UYBGVLVMVNUYSUXTWEZVBUYJUYBUXKUYRVUAUYJUYBRZUYRVUAVBZUXKUXSUWQPZVUBVUDU
    XSUXQHUFZPVUCVUEUWQUXSCHVOVPUXSUXQHVQVRUXKUWRVUDVUBUWIUWLUWRUXGVSUWPVUB
    JUXSUWQJOVHZUWOUYJUWNUYBVUFUWNUYBGUWMUXSVIZVJVUGVTWAWBWCWFWDWGWHWIWJWKU
    XKHDUXOUDZHHWOZUXPUYHRUXKOHUYJDUXOUXTUXKUYRUYJDPUXSHCWLUYSDDUYBGUWLUWRU
    XGUWIUYRWMUYSUYBUYIDUYSUXSUXQUXKUYRWNWPUWIUYOUXHUYRUYPWQZWRWSZWTUAHUXNO
    UYJUYTXAXBZHXCZHOCDEFUBUXOUXRHNMLKUXRVKZXEXDUXKUXRXFPZUXQXGPZUXQUYIUYKU
    DGUXRUXRXHSPZGUXQXIQZVAZUYKRGUYNRVUOUXKVUPVUOCHCFXJNXKHFXLMXKZXMZUXQUXR
    XGVUNXNXQZXOVUPUXKVVAXOUXKOUXQUYJUYIUYSUYJDUYIVUKVUJXPXRUXKUYIUYIGUDZUW
    SUWTUXRXSQZSZGQZUXCUXDVVDSZRZBUYIUGZAUYIUGZTGQZTRZVUQUXKUWLVVCUWIUWLUWR
    UXGXTUXKDDUYIUYIGUYQUYQYAYBZUXKUXGVVJUWIUWLUWRUXGYCZUWIUWRUWLUXGVVJYDUX
    GUWIUWLVBZVVHBDUGZADUGUXGVVJVVOVVHUXFADDBVVOUXIUXJVBZVBZVVFUXBVVGUXEVVR
    VVEUXAGVVRUWSUYIPUWTUYIPVVEUXARVVRUWSDUYIVVOUXIUXJYEVVOUYOVVQUWIUYOUWLU
    YPVGZVGZXPVVRUWTDUYIVVOUXIUXJYFVVTXPUYIVVDUXQUXRUWSUWTVUNUXRYHQZUYIVUPV
    WAUYIRVVAVWAUXQUXRXGVUNVWAVKYGXQYIZVVDVKZYJYKVJVVRUXCUYIPUXDUYIPVVGUXER
    VVRUXCDUYIUWLUXIUXCDPUWIUXJDDUWSGYLYMVVTXPVVRUXDDUYIUWLUXJUXDDPUWIUXIDD
    UWTGYLYRVVTXPUYIVVDUXQUXRUXCUXDVUNVWBVWCYJYKVTYNVVOVVPVVIADUYIVVSVVOVVH
    BDUYIVVSUUAUUBUUCUUDYBUXKVVKYOQZYPRZVVLUXKVWDVWDYPUXKVWDUXKVVKUYIPZVWDU
    UEPUXKVVCTUYIPVWFVVMUXQUUFZUYIUYITGYLXDZUXQVVKUUGUUHUUIZVWIUXKUUJUXKVWD
    YPYQSVWDVVKVVKUHSZYOQZVWDVWDYQSZUXKVWDVWIUUKUXKVVKVWJYOUXKTDPZVWMUXGVVK
    VWJRZUXKTUYIDVWGUYQUULZVWOVVNUXFVWNTUWTUHSZGQZVVKUXDUHSZRATTBDDUWSTRZUX
    BVWQUXEVWRUWSTUWTGUHUUMVWSUXCVVKUXDUHUWSTGYSUUNVTUWTTRZVWQVVKVWRVWJVWTV
    WPTGVWTVWPTTUHSTUWTTTUHUUOUUPYTVJVWTUXDVVKVVKUHUWTTGYSWJVTUUQUURVJUXKVW
    FVWFVWKVWLRVWHVWHUXQUXQVVKVVKUUSYKUUTUVAVVKXGPVWEVVLYDTGVLVVKXGUVBXQUVC
    VUQVUOVUOVBVVCVVJVVLUIVUOVUOVVBVVBUVGAUYIBUYIVVDVVDUXRUXRGTTVWBVWBVWCVW
    CUXQUXRVUNUVDZVXAUVHUVEUVFUXKVUSOUXQUXSVURQZGQZURZUYKUXKVVCUXQUYIVURUDZ
    VUSVXDRVVMVUPVXEVVAVURUXQXGVURVKZUVIXQOGVURUXQUYIUYIUVJXDOUXQVXCUYJUYRV
    XBUYBGVUPUYRVXBUYBRVVAUXSVURUXQXGVXFUVKUVPVJUVLYTUBUYKUYIVURGUXRUXQUXRX
    GVUNVWBVXFUVMUVNUVOUXKEDHUVQSZUVRZUXOVXGPZUXPUWJPUWIVXHUXHUWIVXGDDUVSSE
    DEFHIMLKUVTUWAVGUXKVUHVUIVXIVULVUMDXGPHXGPVUHVUIVBVXIDFUWBLXKVUTDHHUXOX
    GXGUWCUWDXDVXGUXOEUWEYKUWFUWGUWH $.
  $}

  ${
    $d F c $.  $d F x $.  $d F y $.  $d G c $.  $d G x $.  $d G y $.
    $d S c $.  $d S x $.  $d S y $.  $d T c $.  $d T x $.  $d T y $.
    $d c x $.  $d c y $.  $d x y $.
    mrsubco.h1 $e |- S = ( mRSubst ` T ) $.
    $( The composition of two substitutions is a substitution.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mrsubco $p |- ( ( F e. ran S /\ G e. ran S ) -> ( F o. G ) e. ran S ) $=
    ( vc vx.wal vy.tru wcel wa cfv wf cv wceq cconcat co adantr syl2anc syl
    fvco3 crn ccom cmrex cs1 cmcn cmvar cdif wral eqid mrsubf fco cun cword
    adantl eldifi elun1 s1cld cvv n0i cmrsub rnfvprc nsyl2 mrexval eleqtrrd
    mrsubcn adantll fveq2d adantlr 3eqtrd ralrimiva mrsubccat simpll simprl
    3expb ffvelcdmd simprr syl3anc eqtrd eleqtrd oveq12d 3eqtr4d ralrimivva
    c0 ccatcl w3a wb elmrsubrn mpbir3and ) CAUAZIZDWIIZJZCDUBZWIIZBUCKZWOWM
    LZFMZUDZWMKZWRNZFBUEKZBUFKZUGZUHZGMZHMZOPZWMKZXEWMKZXFWMKZOPZNZHWOUHGWO
    UHZWLWOWOCLZWOWODLZWPWJXNWKWOABCEWOUIZUJQWKXOWJWOABDEXPUJUNZWOWOWOCDUKR
    WLWTFXCWLWQXCIZJZWSWRDKZCKZWRCKZWRXSXOWRWOIWSYANWLXOXRXQQXSWRXAXBULZUMZ
    WOXSWQYCXRWQYCIZWLXRWQXAIYEWQXAXBUOWQXAXBUPSUNUQXSBURIZWOYDNZWLYFXRWJYF
    WKWJWIWCNYFWICUSUTBAEVAVBQZQXAWOBXBURXAUIZXBUIZXPVCZSVDWOWOWRCDTRXSXTWR
    CWKXRXTWRNWJXAWOABDXBWQEXPYJYIVEVFVGWJXRYBWRNWKXAWOABCXBWQEXPYJYIVEVHVI
    VJWLXLGWOWOHWLXEWOIZXFWOIZJZJZXGDKZCKZXEDKZCKZXFDKZCKZOPZXHXKYOYQYRYTOP
    ZCKZUUBYOYPUUCCWKYNYPUUCNZWJWKYLYMUUEWOABDXEXFEXPVKVNVFVGYOWJYRWOIYTWOI
    UUDUUBNWJWKYNVLYOWOWOXEDWLXOYNXQQZWLYLYMVMZVOYOWOWOXFDUUFWLYLYMVPZVOWOA
    BCYRYTEXPVKVQVRYOXOXGWOIXHYQNUUFYOXGYDWOYOXEYDIXFYDIXGYDIYOXEWOYDUUGWLY
    GYNWLYFYGYHYKSQZVSYOXFWOYDUUHUUIVSYCXEXFWDRUUIVDWOWOXGCDTRYOXIYSXJUUAOY
    OXOYLXIYSNUUFUUGWOWOXECDTRYOXOYMXJUUANUUFUUHWOWOXFCDTRVTWAWBWLYFWNWPXDX
    MWEWFYHGHXAWOABWMXBURFEXPYJYIWGSWH $.
  $}

  ${
    $d F f $.  $d F g $.  $d G f $.  $d G g $.  $d S f $.  $d S g $.
    $d T f $.  $d T g $.  $d T h $.  $d T x $.  $d T y $.  $d f g $.
    $d f h $.  $d f x $.  $d f y $.  $d g h $.  $d g x $.  $d g y $.
    $d h x $.  $d h y $.  $d x y $.
    msubco.h1 $e |- S = ( mSubst ` T ) $.
    $( The composition of two substitutions is a substitution.
       (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    msubco $p |- ( ( F e. ran S /\ G e. ran S ) -> ( F o. G ) e. ran S ) $=
    ( vx.wal cbvex4vw.vf vy.tru cbvex4vw.vg crn wcel cfv cop cmpt wceq wrex
    vh cv ccom eqid cmex c1st c2nd cmrsub elmsubrn eleq2i mptex elrnmpti wa
    fvex bitri reeanv cmtc cmrex cxp simpr mexval eleqtrdi xp1st syl mrsubf
    ad2antlr xp2nd ffvelcdmd opelxpi syl2anc eleqtrrdi op1std op2ndd fveq2d
    wf eqidd opeq12d fmptco fvco3 opeq2d mpteq2dva eqtr4d cvv mrsubco fveq1
    mpteq2dv elrnmpt1s sylancl eqeltrd sylan9eq eleq1d syl5ibrcom rexlimivv
    coeq1 coeq2 sylbir syl2anb ) CAJZKZCFBUALZFRZUBLZWQUCLZGRZLZMZNZOZGBUDL
    ZJZPZDHWPHRZUBLZXHUCLZIRZLZMZNZOZIXFPZCDSZWNKZDWNKZWOCGXFXCNZJZKXGWNYAC
    GABFWPXEWPTZXETZEUEUFGXFXCCXTXTTFWPXBBUAUJZUGUHUKXSDIXFXNNZJZKXPWNYFDIA
    BHWPXEYBYCEUEUFIXFXNDYEYETHWPXMYDUGUHUKXGXPUIXDXOUIZIXFPGXFPXRXDXOGXFXF
    IULYGXRGXFXFIWTXFKZXKXFKZUIZXRYGXCXNSZWNKYJYKHWPXIXJWTXKSZLZMZNZWNYJYKH
    WPXIXLWTLZMZNYOYJHWPWPFXMXBYQXNXCYJXHWPKZUIZXMBUMLZBUNLZUOZWPYSXIYTKZXL
    UUAKXMUUBKYSXHUUBKZUUCYSXHWPUUBYJYRUPUUABWPYTYTTYBUUATZUQZURZXHYTUUAUSU
    TYSUUAUUAXJXKYIUUAUUAXKVKZYHYRUUAXEBXKYCUUEVAVBZYSUUDXJUUAKZUUGXHYTUUAV
    CUTZVDXIXLYTUUAVEVFUUFVGYJXNVLYJXCVLWQXMOZWRXIXAYPXIXLWQXHUBUJZXJXKUJZV
    HUULWSXLWTXIXLWQUUMUUNVIVJVMVNYJHWPYNYQYSYMYPXIYSUUHUUJYMYPOUUIUUKUUAUU
    AXJWTXKVOVFVPVQVRYJYOQXFHWPXIXJQRZLZMZNZNZJZWNYJYLXFKYOVSKYOUUTKXEBWTXK
    YCVTHWPYNYDUGQXFUURYOYLUUSVSUUSTUUOYLOZHWPUUQYNUVAUUPYMXIXJUUOYLWAVPWBW
    CWDQABHWPXEYBYCEUEVGWEYGXQYKWNXDXOXQXCDSYKCXCDWJDXNXCWKWFWGWHWIWLWM $.
  $}

  ${
    $d B a $.  $d B b $.  $d B c $.  $d B d $.  $d B m $.  $d B o $.
    $d B p $.  $d B s $.  $d B t $.  $d B v $.  $d B x $.  $d B y $.
    $d C a $.  $d C b $.  $d C c $.  $d C m $.  $d C o $.  $d C p $.
    $d C s $.  $d C t $.  $d C v $.  $d C x $.  $d C y $.  $d C z $.
    $d E m $.  $d E o $.  $d E p $.  $d E s $.  $d E t $.  $d E u $.
    $d E v $.  $d H a $.  $d H b $.  $d H c $.  $d H m $.  $d H o $.
    $d H p $.  $d H s $.  $d H t $.  $d H u $.  $d H v $.  $d H w $.
    $d H x $.  $d H y $.  $d H z $.  $d K a $.  $d K b $.  $d K c $.
    $d K d $.  $d K m $.  $d K o $.  $d K p $.  $d K s $.  $d K t $.
    $d K u $.  $d K v $.  $d K x $.  $d K y $.  $d L a $.  $d L b $.
    $d L c $.  $d L d $.  $d L m $.  $d L o $.  $d L p $.  $d L s $.
    $d L v $.  $d L w $.  $d L x $.  $d L y $.  $d L z $.  $d M a $.
    $d M b $.  $d M m $.  $d M o $.  $d M p $.  $d M s $.  $d M v $.
    $d M w $.  $d M x $.  $d M y $.  $d M z $.  $d O m $.  $d O o $.
    $d O p $.  $d O s $.  $d O v $.  $d O w $.  $d O x $.  $d O z $.
    $d S a $.  $d S b $.  $d S c $.  $d S d $.  $d S m $.  $d S o $.
    $d S p $.  $d S s $.  $d S t $.  $d S u $.  $d S v $.  $d S x $.
    $d S y $.  $d T a $.  $d T b $.  $d T c $.  $d T d $.  $d T m $.
    $d T o $.  $d T p $.  $d T s $.  $d T u $.  $d T v $.  $d T w $.
    $d T x $.  $d T y $.  $d T z $.  $d V c $.  $d V t $.  $d V v $.
    $d V z $.  $d W a $.  $d W b $.  $d W c $.  $d W m $.  $d W o $.
    $d W p $.  $d W s $.  $d W u $.  $d W v $.  $d W w $.  $d W x $.
    $d W y $.  $d W z $.  $d a b $.  $d a c $.  $d a d $.  $d a m $.
    $d a o $.  $d a p $.  $d a ph $.  $d a s $.  $d a t $.  $d a u $.
    $d a v $.  $d a w $.  $d a x $.  $d a y $.  $d a z $.  $d b c $.
    $d b d $.  $d b m $.  $d b o $.  $d b p $.  $d b ph $.  $d b s $.
    $d b t $.  $d b u $.  $d b v $.  $d b w $.  $d b x $.  $d b y $.
    $d b z $.  $d c d $.  $d c m $.  $d c o $.  $d c p $.  $d c ph $.
    $d c s $.  $d c t $.  $d c u $.  $d c v $.  $d c w $.  $d c x $.
    $d c y $.  $d c z $.  $d d m $.  $d d o $.  $d d p $.  $d d ph $.
    $d d s $.  $d d t $.  $d d u $.  $d d v $.  $d d w $.  $d d x $.
    $d d y $.  $d d z $.  $d m o $.  $d m p $.  $d m s $.  $d m t $.
    $d m u $.  $d m v $.  $d m w $.  $d m x $.  $d m y $.  $d m z $.
    $d o p $.  $d o s $.  $d o t $.  $d o u $.  $d o v $.  $d o w $.
    $d o x $.  $d o y $.  $d o z $.  $d p s $.  $d p t $.  $d p u $.
    $d p v $.  $d p w $.  $d p x $.  $d p y $.  $d p z $.  $d ph t $.
    $d ph u $.  $d ph v $.  $d ph x $.  $d ph y $.  $d s t $.  $d s u $.
    $d s v $.  $d s w $.  $d s x $.  $d s y $.  $d s z $.  $d t u $.
    $d t v $.  $d t w $.  $d t x $.  $d t y $.  $d t z $.  $d u v $.
    $d u w $.  $d u x $.  $d u y $.  $d u z $.  $d v w $.  $d v x $.
    $d v y $.  $d v z $.  $d w x $.  $d w y $.  $d w z $.  $d x y $.
    $d x z $.  $d y z $.
    mclsppslem.h1 $e |- D = ( mDV ` T ) $.
    mclsppslem.h2 $e |- E = ( mEx ` T ) $.
    mclsppslem.h3 $e |- C = ( mCls ` T ) $.
    mclsppslem.h4 $e |- ( ph -> T e. mFS ) $.
    mclsppslem.h5 $e |- ( ph -> K C_ D ) $.
    mclsppslem.h6 $e |- ( ph -> B C_ E ) $.
    mclsppslem.h7 $e |- J = ( mPPSt ` T ) $.
    mclsppslem.h8 $e |- L = ( mSubst ` T ) $.
    mclsppslem.h9 $e |- V = ( mVR ` T ) $.
    mclsppslem.h10 $e |- H = ( mVH ` T ) $.
    mclsppslem.h11 $e |- W = ( mVars ` T ) $.
    mclsppslem.h12 $e |- ( ph -> <. M , O , P >. e. J ) $.
    mclsppslem.h13 $e |- ( ph -> S e. ran L ) $.
    mclsppslem.h14 $e |- ( ( ph /\ x e. O ) -> ( S ` x ) e. ( K C B ) ) $.
    mclsppslem.h15 $e |- ( ( ph /\ v e. V ) -> ( S ` ( H ` v ) ) e. ( K C B ) )
  $.
    mclsppslem.h16 $e |- ( ( ph /\ ( x M y /\ a e. ( W ` ( S ` ( H ` x ) ) ) /\
      b
  e. ( W ` ( S ` ( H ` y ) ) ) ) ) -> a K b ) $.
    mclsppslem.h17 $e |- ( ph -> <. m , o , p >. e. ( mAx ` T ) ) $.
    mclsppslem.h18 $e |- ( ph -> s e. ran L ) $.
    mclsppslem.h19 $e |- ( ph -> ( s " ( o u. ran H ) ) C_ ( `' S " ( K C B ) )
      )
  $.
    mclsppslem.h20 $e |- ( ph -> A. z A. w ( z m w -> ( ( W ` ( s ` ( H ` z ) )
      )
  X. ( W ` ( s ` ( H ` w ) ) ) ) C_ M ) ) $.
$(
  @{
    mclsppsfi.r @e |- R = ( mStRed ` T ) @.
    mclsppsfi.j @e |- J = ( mPPSt ` T ) @.
    mclsppsfi.u @e |- C = ( mCls ` T ) @.
    @( Any theorem has a proof using a _finite_ number of disjoint variable
       conditions and using only finitely many of the provided hypotheses, to
       reach the same conclusion.  This variation on ~ mclsppsfi also allows
       specifying a subset ` B ` of the hypotheses that will not be dropped.
       (Contributed by Mario Carneiro, 18-Jul-2016.) @)
    mclsppsfi2 @p |- ( ( T e. mFS /\ A e. ( D C H ) /\ B e. ( ~P H i^i Fin ) )
    -> E. d e. Fin E. h e. ( ~P H i^i Fin ) ( B C_ h /\ <. d , h , A >. e. J /\
                       ( R ` <. d , h , A >. ) = ( R ` <. D , h , A >. ) ) ) @=
      ? @.
      @( [18-Jul-2016] @)

    @( Any theorem has a proof using a _finite_ number of disjoint variable
       conditions and using only finitely many of the provided hypotheses, to
       reach the same conclusion.  (Contributed by Mario Carneiro,
       18-Jul-2016.) @)
    mclsppsfi @p |- ( ( T e. mFS /\ A e. ( D C H ) ) ->
              E. d e. Fin E. h e. ( ~P H i^i Fin ) ( <. d , h , A >. e. J /\
                       ( R ` <. d , h , A >. ) = ( R ` <. D , h , A >. ) ) ) @=
      ( wcel wa c0 cv wss cotp cfn wrex cmfs co cfv wceq w3a cpw cin 0fi elfpw
      0ss mpbir2an mclsppsfi2 mp3an3 3simpc reximi syl ) EUAMZACGBUBMZNOFPZQZIP
      USARZHMZVADUCCUSARDUCUDZUEZFGUFSUGZTZISTZVBVCNZFVETZISTUQUROVEMZVGVJOGQOS
      MGUJUHOGUIUKAOBCDEFGHIJKLULUMVFVIISVDVHFVEUTVBVCUNUOUOUP @.
      @( [18-Jul-2016] @)
  @}

  @{
    mthmppsfi.r @e |- R = ( mStRed ` T ) @.
    mthmppsfi.j @e |- J = ( mPPSt ` T ) @.
    mthmppsfi.u @e |- U = ( mThm ` T ) @.
    @( Any theorem has a proof using a _finite_ number of disjoint variable
       conditions.  (Unlike mclsppsfi , we do not need to prove that there is
       a finite subset of the hypotheses because ` H ` is already finite.)
       (Contributed by Mario Carneiro, 18-Jul-2016.) @)
    mthmppsfi @p |- ( ( T e. mFS /\ <. D , H , A >. e. U ) ->
                    E. d e. Fin ( <. d , H , A >. e. J /\
                       ( R ` <. d , H , A >. ) = ( R ` <. D , H , A >. ) ) ) @=
      ( vx wcel cotp wa cfv wceq cfn wss eqid vh cmfs cv wrex simpr elmthm c1st
      sylib w3a cpw cin cmcls co simpll cmpst mppspst simprl sselid mpst123 syl
      c2nd eqidd csn cun cima cuni fveq2d simprr eqtr3d eqeltrrd msrval mthmsta
      cmvrs simplr 3eqtr3d fvex inex1 otth simp2d simp3d oteq123d eqtrd simprbi
      cxp elmpps ssid a1i cmex cmdv ccnv elmpst simprd elfpw mclsppsfi2 syl3anc
      sylanbrc wi simpld eqssd oteq2d eleq1d adantr eqeq12d anbi12d biimpd expr
      expd 3impd rexlimdva reximdv mpd ) DUBMZBFANZEMZOZLUCZCPZXMCPZQZLGUDZHUC
      ZFANZGMZYBCPZXRQZOZHRUDZXOXNXTXLXNUELCDEGXMIJKUFUHXOXSYGLGXOXPGMZXSYGXOYH
      XSOZOZFUAUCZSZYAYKANZGMZYMCPZXPUGPZUGPZYKANZCPZQZUIZUAFUJRUKZUDZHRUDZYGYJ
      XLAYQFDULPZUMMZFUUBMZUUDXLXNYIUNYJYQFANZGMZUUFYJXPUUHGYJXPYQYPVAPZXPVAPZN
      ZUUHYJXPDUOPZMXPUULQYJGUUMXPUUMDGUUMTZJUPXOYHXSUQZURZUUMDXPUUNUSUTZYJYQYQ
      UUJFUUKAYJYQVBYJYQDVMPZUUJUUKVCVDVEVFZUUSWDZUKZBUURFAVCVDVEVFZUVBWDUKZQZU
      UJFQZUUKAQZYJUVAUUJUUKNZUVCFANZQUVDUVEUVFUIYJUULCPZXRUVGUVHYJXQUVIXRYJXPU
      ULCUUQVGXOYHXSVHZVIYJUULUUMMUVIUVGQYJXPUULUUMUUQUUPVJUUKYQUUMCDUUJUURUUSU
      URTZUUNIUUSTVKUTYJXMUUMMZXRUVHQYJEUUMXMUUMDEKUUNVLXLXNYIVNURZABUUMCDFUURU
      VBUVKUUNIUVBTVKUTVOUVAUUJUVCFUUKAYQUUTYPUGVPVQYPVAVPXPVAVPVRUHZVSYJUVDUVE
      UVFUVNVTWAWBZUUOVJUUIUUHUUMMUUFAUUEYQUUMDFGUUNJUUETZWEWCUTYJFFSZFRMZUUGUV
      QYJFWFWGYJFDWHPZSZUVRYJBDWIPZSBWJBQOZUVTUVROZAUVSMZYJUVLUWBUWCUWDUIUVMABU
      UMDUVSFUWAUWATUVSTUUNWKUHVSWLFFWMWPAFUUEYQCDUAFGHIJUVPWNWOYJUUCYFHRYJUUAY
      FUAUUBYJYKUUBMZOYLYNYTYFYJUWEYLYNYTYFWQWQYJUWEYLOZOZYNYTYFUWGYNYTOYFUWGYN
      YCYTYEUWGYMYBGUWGYKFYAAUWGYKFUWGYKFSZYKRMZUWGUWEUWHUWIOYJUWEYLUQYKFWMUHWR
      YJUWEYLVHWSZWTZXAUWGYOYDYSXRUWGYMYBCUWKVGUWGYSUUHCPZXRUWGYRUUHCUWGYKFYQAU
      WJWTVGYJUWLXRQUWFYJXQUWLXRYJXPUUHCUVOVGUVJVIXBWBXCXDXEXGXFXHXIXJXKXFXIXK
      @.
      @( [18-Jul-2016] @)
  @}
  $)
    $( The closure is closed under application of provable pre-statements.
       (Compare ~ mclsax .)  This theorem is what justifies the treatment
       of theorems as "equivalent" to axioms once they have been proven:
       the composition of one theorem in the proof of another yields a
       theorem.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mclsppslem $p |- ( ph -> ( s ` p ) e. ( `' S " ( K C B ) ) ) $=
    ( vc vd vt vu cv cfv ccnv co cima wcel crn wf msubf syl wss wceq wa cfn
    cotp cmpst w3a cmax cmsta cmfs eqid maxsta mstapst sstrdi sseldd elmpst
    sylib simp3d ffvelcdmd ccom syl2anc msubco wfn fco ffnd adantr cun wfun
    fvco3 cdm wb ffund simpld 3syl elpreima simplbda wbr wrex cxp cid ssbrd
    ciun imp fveq2d msubvrs syl3anc eqtrd eleq2d eliun bitrdi wi wal breq12
    brxp cvv simpl simpr biimtrrid vex simp2bi mvhf frn unssd fdmd sseqtrrd
    funimass3 mpbid cnvco imaeq1i imaco eqtri unssad sselda unssbd fnfvelrn
    sseqtrrdi sylan simp1d cdif mdvval eqsstri simprd anbi12d reeanv simpll
    difss xpeq12d sseq1d imbi12d spc2gv el2v 3anbi123d anbi2d imbi1d vtocl2
    ffn 3exp2 imp4b rexlimdvva sylbid exp4b 3imp2 mclsax eqeltrrd mpbir2and
    ) AUEVLZHVLZVMZLVNZSCIVOZVPZVQZUWIPVQZUWILVMZUWKVQZAPPUWGUWHAUWHTVRZVQZ
    PPUWHVSZVETMPUWHUOUIVTWAZANVLZJWBZUXAVNUXAWCZWDZOVLZPWBZUXEWEVQZWDZUWGP
    VQZAUXAUXEUWGWFZMWGVMZVQZUXDUXHUXIWHAMWIVMZUXKUXJAUXMMWJVMZUXKAMWKVQZUX
    MUXNWBUKUXMUXNMUXMWLZUXNWLZWMWAUXKUXNMUXKWLZUXQWNWOVDWPZUWGUXAUXKMPUXEJ
    UHUIUXRWQZWRZWSZWTAUWGLUWHXAZVMZUWOUWKAUWSUXIUYDUWOWCUWTUYBPPUWGLUWHXJX
    BAVHUXMCVIVJIJUWGUYCMPQSTUXAUXEUCUDUFUGUHUIUJUKULUMUXPUOUPUQURVDALUWQVQ
    ZUWRUYCUWQVQUTVETMLUWHUOXCXBAVHVLZUXEVQZWDUYCPXDZUYFUYCVNZUWKVPZVQZUYFU
    YCVMUWKVQZAUYHUYGAPPUYCAPPLVSZUWSPPUYCVSAUYEUYMUTTMPLUOUIVTWAZUWTPPPLUW
    HXEXBXFZXGAUXEUYJUYFAUXEQVRZUYJAUXEUYPXHZUWHVNZUWLVPZUYJAUWHUYQVPUWLWBZ
    UYQUYSWBZVFAUWHXIUYQUWHXKZWBUYTVUAXLAPPUWHUWTXMAUYQPVUBAUXEUYPPAUXFUXGA
    UXLUXHUXSUXLUXDUXHUXIUXTUUAWAXNAUXOUCPQVSZUYPPWBUKMPQUCUPUIUQUUBZUCPQUU
    CXOUUDAPPUWHUWTUUEUUFUYQUWLUWHUUGXBUUHUYJUYRUWJXAZUWKVPUYSUYIVUEUWKLUWH
    UUIUUJUYRUWJUWKUUKUULUUQZUUMUUNUYHUYKUYFPVQUYLPUYFUWKUYCXPXQXBAVJVLZUCV
    QZWDZUYHVUGQVMZUYJVQZVUJUYCVMUWKVQZAUYHVUHUYOXGVUIUYPUYJVUJAUYPUYJWBVUH
    AUXEUYPUYJVUFUUOXGAQUCXDZVUHVUJUYPVQAUXOVUCVUMUKVUDUCPQUVQXOUCVUGQUUPUU
    RWPUYHVUKVUJPVQVULPVUJUWKUYCXPXQXBAUYFVIVLZUXAXRZUFVLZUYFQVMZUYCVMZUDVM
    ZVQZUGVLZVUNQVMZUYCVMZUDVMZVQZVUPVVASXRZAVUOVUTVVEVVFAVUOWDZVUTVVEWDVUP
    VKVLZQVMZLVMZUDVMZVQZVKVUQUWHVMZUDVMZXSZVVAGVLZQVMZLVMZUDVMZVQZGVVBUWHV
    MZUDVMZXSZWDZVVFVVGVUTVVOVVEVWCVVGVUTVUPVKVVNVVKYCZVQVVOVVGVUSVWEVUPVVG
    VUSVVMLVMZUDVMZVWEVVGVURVWFUDVVGUWSVUQPVQVURVWFWCAUWSVUOUWTXGZVVGUCPUYF
    QAVUCVUOAUXOVUCUKVUDWAXGZVVGUYFUCVQZVUNUCVQZVVGUYFVUNUCUCXTZXRZVWJVWKWD
    AVUOVWMAUXAVWLUYFVUNAUXAJVWLAUXBUXCAUXDUXHUXIUYAUUSXNJVWLYAUUTVWLJMUCUP
    UHUVAVWLYAUVGUVBWOYBYDUYFVUNUCUCYOWRZXNWTZPPVUQLUWHXJXBYEVVGUXOUYEVVMPV
    QVWGVWEWCAUXOVUOUKXGZAUYEVUOUTXGZVVGPPVUQUWHVWHVWOWTVKTMPLQUDVVMUOUIURU
    QYFYGYHYIVKVUPVVNVVKYJYKVVGVVEVVAGVWBVVSYCZVQVWCVVGVVDVWRVVAVVGVVDVWALV
    MZUDVMZVWRVVGVVCVWSUDVVGUWSVVBPVQVVCVWSWCVWHVVGUCPVUNQVWIVVGVWJVWKVWNUV
    CWTZPPVVBLUWHXJXBYEVVGUXOUYEVWAPVQVWTVWRWCVWPVWQVVGPPVVBUWHVWHVXAWTGTMP
    LQUDVWAUOUIURUQYFYGYHYIGVVAVWBVVSYJYKUVDVWDVVLVVTWDZGVWBXSVKVVNXSVVGVVF
    VVLVVTVKVVNVWBGUVEVVGVXBVVFVKVVNVWBGVVGVVHVVNVQVVPVWBVQWDZWDAVVHVVPUAXR
    ZVXBVVFYLAVUOVXCUVFVVGVXCVXDVXCVVHVVPVVNVWBXTZXRVVGVXDVVHVVPVVNVWBYOVVG
    VXEUAVVHVVPAVUOVXEUAWBZAEVLZFVLZUXAXRZVXGQVMZUWHVMZUDVMZVXHQVMZUWHVMZUD
    VMZXTZUAWBZYLZFYMEYMZVUOVXFYLZVGVXSVXTYLVHVIVXRVXTEUYFVUNFYPYPVXGUYFWCZ
    VXHVUNWCZWDZVXIVUOVXQVXFVXGUYFVXHVUNUXAYNVYCVXPVXEUAVYCVXLVVNVXOVWBVYCV
    XKVVMUDVYCVXJVUQUWHVYCVXGUYFQVYAVYBYQYEYEYEVYCVXNVWAUDVYCVXMVVBUWHVYCVX
    HVUNQVYAVYBYRYEYEYEUVHUVIUVJUVKUVLWAYDYBYSYDAVXDVVLVVTVVFAVXDVVLVVTVVFA
    BVLZDVLZUAXRZVUPVYDQVMZLVMZUDVMZVQZVVAVYEQVMZLVMZUDVMZVQZWHZWDZVVFYLAVX
    DVVLVVTWHZWDZVVFYLBVVHVVPDVKYTGYTVYDVVHWCZVYEVVPWCZWDZVYPVYRVVFWUAVYOVY
    QAWUAVYFVXDVYJVVLVYNVVTVYDVVHVYEVVPUAYNWUAVYIVVKVUPWUAVYHVVJUDWUAVYGVVI
    LWUAVYDVVHQVYSVYTYQYEYEYEYIWUAVYMVVSVVAWUAVYLVVRUDWUAVYKVVQLWUAVYEVVPQV
    YSVYTYRYEYEYEYIUVMUVNUVOVCUVPUVRUVSXBUVTYSUWAUWBUWCUWDUWEALPXDUWMUWNUWP
    WDXLAPPLUYNXFPUWIUWKLXPWAUWF $.
  $}

  ${
    $d B a $.  $d B b $.  $d B m $.  $d B o $.  $d B p $.  $d B s $.
    $d B v $.  $d B x $.  $d B y $.  $d C a $.  $d C b $.  $d C m $.
    $d C o $.  $d C p $.  $d C s $.  $d C v $.  $d C x $.  $d C y $.
    $d C z $.  $d E m $.  $d E o $.  $d E p $.  $d E s $.  $d E v $.
    $d H a $.  $d H b $.  $d H m $.  $d H o $.  $d H p $.  $d H s $.
    $d H v $.  $d H w $.  $d H x $.  $d H y $.  $d H z $.  $d K a $.
    $d K b $.  $d K m $.  $d K o $.  $d K p $.  $d K s $.  $d K v $.
    $d K x $.  $d K y $.  $d L a $.  $d L b $.  $d L m $.  $d L o $.
    $d L p $.  $d L s $.  $d L v $.  $d L w $.  $d L x $.  $d L y $.
    $d L z $.  $d M a $.  $d M b $.  $d M m $.  $d M o $.  $d M p $.
    $d M s $.  $d M v $.  $d M w $.  $d M x $.  $d M y $.  $d M z $.
    $d O m $.  $d O o $.  $d O p $.  $d O s $.  $d O v $.  $d O w $.
    $d O x $.  $d O z $.  $d S a $.  $d S b $.  $d S m $.  $d S o $.
    $d S p $.  $d S s $.  $d S v $.  $d S x $.  $d S y $.  $d T a $.
    $d T b $.  $d T m $.  $d T o $.  $d T p $.  $d T s $.  $d T v $.
    $d T w $.  $d T x $.  $d T y $.  $d T z $.  $d V v $.  $d V z $.
    $d W a $.  $d W b $.  $d W m $.  $d W o $.  $d W p $.  $d W s $.
    $d W v $.  $d W w $.  $d W x $.  $d W y $.  $d W z $.  $d a b $.
    $d a m $.  $d a o $.  $d a p $.  $d a ph $.  $d a s $.  $d a v $.
    $d a w $.  $d a x $.  $d a y $.  $d a z $.  $d b m $.  $d b o $.
    $d b p $.  $d b ph $.  $d b s $.  $d b v $.  $d b w $.  $d b x $.
    $d b y $.  $d b z $.  $d m o $.  $d m p $.  $d m ph $.  $d m s $.
    $d m v $.  $d m w $.  $d m x $.  $d m y $.  $d m z $.  $d o p $.
    $d o ph $.  $d o s $.  $d o v $.  $d o w $.  $d o x $.  $d o y $.
    $d o z $.  $d p ph $.  $d p s $.  $d p v $.  $d p w $.  $d p x $.
    $d p y $.  $d p z $.  $d ph s $.  $d ph v $.  $d ph w $.  $d ph x $.
    $d ph y $.  $d ph z $.  $d s v $.  $d s w $.  $d s x $.  $d s y $.
    $d s z $.  $d v w $.  $d v x $.  $d v y $.  $d v z $.  $d w x $.
    $d w y $.  $d w z $.  $d x y $.  $d x z $.  $d y z $.
    mclspps.h1 $e |- D = ( mDV ` T ) $.
    mclspps.h2 $e |- E = ( mEx ` T ) $.
    mclspps.h3 $e |- C = ( mCls ` T ) $.
    mclspps.h4 $e |- ( ph -> T e. mFS ) $.
    mclspps.h5 $e |- ( ph -> K C_ D ) $.
    mclspps.h6 $e |- ( ph -> B C_ E ) $.
    mclspps.h7 $e |- J = ( mPPSt ` T ) $.
    mclspps.h8 $e |- L = ( mSubst ` T ) $.
    mclspps.h9 $e |- V = ( mVR ` T ) $.
    mclspps.h10 $e |- H = ( mVH ` T ) $.
    mclspps.h11 $e |- W = ( mVars ` T ) $.
    mclspps.h12 $e |- ( ph -> <. M , O , P >. e. J ) $.
    mclspps.h13 $e |- ( ph -> S e. ran L ) $.
    mclspps.h14 $e |- ( ( ph /\ x e. O ) -> ( S ` x ) e. ( K C B ) ) $.
    mclspps.h15 $e |- ( ( ph /\ v e. V ) -> ( S ` ( H ` v ) ) e. ( K C B ) ) $.
    mclspps.h16 $e |- ( ( ph /\ ( x M y /\ a e. ( W ` ( S ` ( H ` x ) ) ) /\ b
      e.
  ( W ` ( S ` ( H ` y ) ) ) ) ) -> a K b ) $.
    $( The closure is closed under application of provable pre-statements.
       (Compare ~ mclsax .)  This theorem is what justifies the treatment
       of theorems as "equivalent" to axioms once they have been proven:
       the composition of one theorem in the proof of another yields a
       theorem.  (Contributed by Mario Carneiro, 18-Jul-2016.) $)
    mclspps $p |- ( ph -> ( S ` P ) e. ( K C B ) ) $=
    ( vz vw v.vs vm vo vp wfn ccnv co cima wcel cfv crn msubf syl ffnd cmax
    wf wss wceq cfn cotp cmpst w3a eqid mppspst sselid elmpst simp1d simpld
    wa sylib simp2d cv wral ralrimiva wfun wb ffund fdmd sseqtrrd funimass5
    cdm syl2anc mpbird cmfs ffvelcdmda elpreima adantr mpbir2and cun wbr wi
    mvhf cxp wal 3ad2ant1 3ad2antl1 simp21 simp22 simp23 mclsppslem mclsind
    simp3 elmpps simprbi sseldd simplbda ) AIKVDZHIVENCFVFZVGZVHZHIVIYGVHZA
    KKIAIOVJZVHZKKIVOUNOJKIUIUCVKVLZVMZAPQFVFZYHHAURJVNVIZQUSEUTFGYHJVAVBKL
    PORSVCUBUCUDUEAPGVPZPVEPVQZAYQYRWHZQKVPZQVRVHZWHZHKVHZAPQHVSZJVTVIZVHZY
    SUUBUUCWAAMUUEUUDUUEJMUUEWBZUHWCUMWDHPUUEJKQGUBUCUUGWEWIZWFWGAYTUUAAYSU
    UBUUCUUHWJWGZYPWBUIUJUKULAQYHVPZBWKZIVIYGVHZBQWLZAUULBQUOWMAIWNQIWTZVPU
    UJUUMWOAKKIYMWPAQKUUNUUIAKKIYMWQWRBQYGIWSXAXBAEWKZRVHZWHUUOLVIZYHVHZUUQ
    KVHZUUQIVIYGVHZARKUUOLAJXCVHZRKLVOUEJKLRUJUCUKXKVLXDUPAUURUUSUUTWHWOZUU
    PAYFUVBYNKUUQYGIXEVLXFXGAVAWKZVBWKZVCWKVSYPVHZUTWKZYKVHZUVFUVDLVJXHVGYH
    VPZWAZURWKZUSWKZUVCXIUVJLVIUVFVISVIUVKLVIUVFVISVIXLPVPXJUSXMURXMZWABCDU
    RUSEUTFGHIJVAVBKLMNOPQRSVCTUAUBUCUDAUVIUVAUVLUEXNAUVINGVPUVLUFXNAUVICKV
    PUVLUGXNUHUIUJUKULAUVIUUDMVHZUVLUMXNAUVIYLUVLUNXNAUVIUUKQVHUULUVLUOXOAU
    VIUUPUUTUVLUPXOAUVIUUKDWKZPXITWKZUUKLVIIVISVIVHUAWKZUVNLVIIVISVIVHWAUVO
    UVPNXIUVLUQXOAUVEUVGUVHUVLXPAUVEUVGUVHUVLXQAUVEUVGUVHUVLXRAUVIUVLYAXSXT
    AUVMHYOVHZUMUVMUUFUVQHFPUUEJQMUUGUHUDYBYCVLYDYFYIUUCYJKHYGIXEYEXA $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Grammatical formal systems
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Mapping expressions to statements. $)
    cm0s $a class m0St $.
  $}

  ${
    $( The set of syntax axioms. $)
    cmsa $a class mSA $.
  $}

  ${
    $( The set of weakly grammatical formal systems. $)
    cmwgfs $a class mWGFS $.
  $}

  ${
    $( The syntax typecode function. $)
    cmsy $a class mSyn $.
  $}

  ${
    $( The syntax typecode function for expressions. $)
    cmesy $a class mESyn $.
  $}

  ${
    $( The set of grammatical formal systems. $)
    cmgfs $a class mGFS $.
  $}

  ${
    $( The set of proof trees. $)
    cmtree $a class mTree $.
  $}

  ${
    $( The set of syntax trees. $)
    cmst $a class mST $.
  $}

  ${
    $( The indexing set for a syntax axiom. $)
    cmsax $a class mSAX $.
  $}

  ${
    $( The set of unambiguous formal systems. $)
    cmufs $a class mUFS $.
  $}

  ${
    $( Define a function mapping expressions to statements.  (Contributed
       by Mario Carneiro, 14-Jul-2016.) $)
    df-m0s $a |- m0St = ( a e. _V |-> <. (/) , (/) , a >. ) $.
  $}

  ${
    $d a t $.
    $( Define the set of syntax axioms.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-msa $a |- mSA = ( t e. _V |-> { a e. ( mEx ` t ) | ( ( m0St ` a ) e. (
      mAx
  ` t ) /\ ( 1st ` a ) e. ( mVT ` t ) /\ Fun ( `' ( 2nd ` a ) |` ( mVR ` t ) )
  ) } ) $.
  $}

  ${
    $( Define the syntax typecode function.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-msyn $a |- mSyn = Slot 6 $.
  $}

  ${
    $d c e $.  $d c t $.  $d e t $.
    $( Define the syntax typecode function for expressions.  (Contributed
       by Mario Carneiro, 12-Jun-2023.) $)
    df-mesyn $a |- mESyn = ( t e. _V |-> ( c e. ( mTC ` t ) , e e. ( mREx ` t )
  |-> ( ( ( mSyn ` t ) ` c ) m0St e ) ) ) $.
  $}

  ${
    $d p t $.
    $( Define the indexing set for a syntax axiom's representation in a
       tree.  (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-msax $a |- mSAX = ( t e. _V |-> ( p e. ( mSA ` t ) |-> ( ( mVH ` t ) " (
      (
  mVars ` t ) ` p ) ) ) ) $.
  $}

  ${
    $d a d $.  $d a h $.  $d a s $.  $d a t $.  $d d h $.  $d d s $.
    $d d t $.  $d h s $.  $d h t $.  $d s t $.
    $( Define the set of weakly grammatical formal systems.  (Contributed
       by Mario Carneiro, 14-Jul-2016.) $)
    df-mwgfs $a |- mWGFS = { t e. mFS | A. d A. h A. a ( ( <. d , h , a >. e. (
  mAx ` t ) /\ ( 1st ` a ) e. ( mVT ` t ) ) -> E. s e. ran ( mSubst ` t ) a e.
  ( s " ( mSA ` t ) ) ) } $.
  $}

  ${
    $d a c $.  $d a d $.  $d a e $.  $d a h $.  $d a t $.  $d c d $.
    $d c e $.  $d c h $.  $d c t $.  $d d e $.  $d d h $.  $d d t $.
    $d e h $.  $d e t $.  $d h t $.
    $( Define the set of grammatical formal systems.  (Contributed by Mario
       Carneiro, 12-Jun-2023.) $)
    df-mgfs $a |- mGFS = { t e. mWGFS | ( ( mSyn ` t ) : ( mTC ` t ) --> ( mVT
      `
  t ) /\ A. c e. ( mVT ` t ) ( ( mSyn ` t ) ` c ) = c /\ A. d A. h A. a ( <. d
  , h , a >. e. ( mAx ` t ) -> A. e e. ( h u. { a } ) ( ( mESyn ` t ) ` e ) e.
  ( mPPSt ` t ) ) ) } $.
  $}

  ${
    $d d e $.  $d d h $.  $d d m $.  $d d o $.  $d d p $.  $d d r $.
    $d d s $.  $d d t $.  $d d x $.  $d d y $.  $d e h $.  $d e m $.
    $d e o $.  $d e p $.  $d e r $.  $d e s $.  $d e t $.  $d e x $.
    $d e y $.  $d h m $.  $d h o $.  $d h p $.  $d h r $.  $d h s $.
    $d h t $.  $d h x $.  $d h y $.  $d m o $.  $d m p $.  $d m r $.
    $d m s $.  $d m t $.  $d m x $.  $d m y $.  $d o p $.  $d o r $.
    $d o s $.  $d o t $.  $d o x $.  $d o y $.  $d p r $.  $d p s $.
    $d p t $.  $d p x $.  $d p y $.  $d r s $.  $d r t $.  $d r x $.
    $d r y $.  $d s t $.  $d s x $.  $d s y $.  $d t x $.  $d t y $.
    $d x y $.
    $( Define the set of proof trees.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-mtree $a |- mTree = ( t e. _V |-> ( d e. ~P ( mDV ` t ) , h e. ~P ( mEx
      `
  t ) |-> |^| { r | ( A. e e. ran ( mVH ` t ) e r <. ( m0St ` e ) , (/) >. /\
  A. e e. h e r <. ( ( mStRed ` t ) ` <. d , h , e >. ) , (/) >. /\ A. m A. o
  A. p ( <. m , o , p >. e. ( mAx ` t ) -> A. s e. ran ( mSubst ` t ) ( A. x A.
  y ( x m y -> ( ( ( mVars ` t ) ` ( s ` ( ( mVH ` t ) ` x ) ) ) X. ( ( mVars `
  t ) ` ( s ` ( ( mVH ` t ) ` y ) ) ) ) C_ d ) -> ( { ( s ` p ) } X. X_ e e. (
  o u. ( ( mVH ` t ) " U. ( ( mVars ` t ) " ( o u. { p } ) ) ) ) ( r " { ( s `
  e ) } ) ) C_ r ) ) ) } ) ) $.
  $}

  ${
    $( Define the function mapping syntax expressions to syntax trees.
       (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-mst $a |- mST = ( t e. _V |-> ( ( (/) ( mTree ` t ) (/) ) |` ( ( mEx ` t
      )
  |` ( mVT ` t ) ) ) ) $.
  $}

  ${
    $( Define the set of unambiguous formal systems.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mufs $a |- mUFS = { t e. mGFS | Fun ( mST ` t ) } $.
  $}

$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Models of formal systems
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( The universe of a model. $)
    cmuv $a class mUV $.
  $}

  ${
    $( The set of valuations. $)
    cmvl $a class mVL $.
  $}

  ${
    $( Substitution for a valuation. $)
    cmvsb $a class mVSubst $.
  $}

  ${
    $( The freshness relation of a model. $)
    cmfsh $a class mFresh $.
  $}

  ${
    $( The set of freshness relations. $)
    cmfr $a class mFRel $.
  $}

  ${
    $( The evaluation function of a model. $)
    cmevl $a class mEval $.
  $}

  ${
    $( The set of models. $)
    cmdl $a class mMdl $.
  $}

  ${
    $( The syntax function applied to elements of the model. $)
    cusyn $a class mUSyn $.
  $}

  ${
    $( The interpretation function of the model. $)
    cmitp $a class mItp $.
  $}

  ${
    $( The evaluation function derived from the interpretation. $)
    cmfitp $a class mFromItp $.
  $}

  ${
    $( Define the universe of a model.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-muv $a |- mUV = Slot 7 $.
  $}

  ${
    $( Define the freshness relation of a model.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mfsh $a |- mFresh = Slot ; 1 9 $.
  $}

  ${
    $( Define the evaluation function of a model.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mevl $a |- mEval = Slot ; 2 0 $.
  $}

  ${
    $d t v $.
    $( Define the set of valuations.  (Contributed by Mario Carneiro,
       14-Jul-2016.) $)
    df-mvl $a |- mVL = ( t e. _V |-> X_ v e. ( mVR ` t ) ( ( mUV ` t ) " { ( (
  mType ` t ) ` v ) } ) ) $.
  $}

  ${
    $d c r $.  $d c t $.  $d c v $.  $d c w $.  $d r t $.  $d r v $.
    $d r w $.  $d t v $.  $d t w $.  $d v w $.
    $( Define the set of freshness relations.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mfrel $a |- mFRel = ( t e. _V |-> { r e. ~P ( ( mUV ` t ) X. ( mUV ` t )
      )
  | ( `' r = r /\ A. c e. ( mVT ` t ) A. w e. ( ~P ( mUV ` t ) i^i Fin ) E. v
  e. ( ( mUV ` t ) " { c } ) w C_ ( r " { v } ) ) } ) $.
  $}

  ${
    $d t v $.
    $( Define the syntax typecode function for the model universe.
       (Contributed by Mario Carneiro, 14-Jul-2016.) $)
    df-musyn $a |- mUSyn = ( t e. _V |-> ( v e. ( mUV ` t ) |-> <. ( ( mSyn ` t
      )
  ` ( 1st ` v ) ) , ( 2nd ` v ) >. ) ) $.
  $}

  ${
    $d a g $.  $d a i $.  $d a m $.  $d a t $.  $d a x $.  $d g i $.
    $d g m $.  $d g t $.  $d g x $.  $d i m $.  $d i t $.  $d i x $.
    $d m t $.  $d m x $.  $d t x $.
    $( Define the interpretation function for a model.  (Contributed by
       Mario Carneiro, 14-Jul-2016.) $)
    df-mitp $a |- mItp = ( t e. _V |-> ( a e. ( mSA ` t ) |-> ( g e. X_ i e. (
      (
  mVars ` t ) ` a ) ( ( mUV ` t ) " { ( ( mType ` t ) ` i ) } ) |-> ( iota x E.
  m e. ( mVL ` t ) ( g = ( m |` ( ( mVars ` t ) ` a ) ) /\ x = ( m ( mEval ` t
  ) a ) ) ) ) ) ) $.
  $}

  ${
    $d m s $.  $d m t $.  $d m v $.  $d m x $.  $d s t $.  $d s v $.
    $d s x $.  $d t v $.  $d t x $.  $d v x $.
    $( Define substitution applied to a valuation.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mvsb $a |- mVSubst = ( t e. _V |-> { <. <. s , m >. , x >. | ( ( s e.
      ran
  ( mSubst ` t ) /\ m e. ( mVL ` t ) ) /\ A. v e. ( mVR ` t ) m dom ( mEval ` t
  ) ( s ` ( ( mVH ` t ) ` v ) ) /\ x = ( v e. ( mVR ` t ) |-> ( m ( mEval ` t )
  ( s ` ( ( mVH ` t ) ` v ) ) ) ) ) } ) $.
  $}

  ${
    $d a d $.  $d a e $.  $d a f $.  $d a h $.  $d a m $.  $d a n $.
    $d a p $.  $d a s $.  $d a t $.  $d a u $.  $d a v $.  $d a x $.
    $d a y $.  $d a z $.  $d d e $.  $d d f $.  $d d h $.  $d d m $.
    $d d n $.  $d d p $.  $d d s $.  $d d t $.  $d d u $.  $d d v $.
    $d d x $.  $d d y $.  $d d z $.  $d e f $.  $d e h $.  $d e m $.
    $d e n $.  $d e p $.  $d e s $.  $d e t $.  $d e u $.  $d e v $.
    $d e x $.  $d e y $.  $d e z $.  $d f h $.  $d f m $.  $d f n $.
    $d f p $.  $d f s $.  $d f t $.  $d f u $.  $d f v $.  $d f x $.
    $d f y $.  $d f z $.  $d h m $.  $d h n $.  $d h p $.  $d h s $.
    $d h t $.  $d h u $.  $d h v $.  $d h x $.  $d h y $.  $d h z $.
    $d m n $.  $d m p $.  $d m s $.  $d m t $.  $d m u $.  $d m v $.
    $d m x $.  $d m y $.  $d m z $.  $d n p $.  $d n s $.  $d n t $.
    $d n u $.  $d n v $.  $d n x $.  $d n y $.  $d n z $.  $d p s $.
    $d p t $.  $d p u $.  $d p v $.  $d p x $.  $d p y $.  $d p z $.
    $d s t $.  $d s u $.  $d s v $.  $d s x $.  $d s y $.  $d s z $.
    $d t u $.  $d t v $.  $d t x $.  $d t y $.  $d t z $.  $d u v $.
    $d u x $.  $d u y $.  $d u z $.  $d v x $.  $d v y $.  $d v z $.
    $d x y $.  $d x z $.  $d y z $.
    $( Define the set of models of a formal system.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mdl $a |- mMdl = { t e. mFS | [. ( mUV ` t ) / u ]. [. ( mEx ` t ) / x
      ].
  [. ( mVL ` t ) / v ]. [. ( mEval ` t ) / n ]. [. ( mFresh ` t ) / f ]. ( ( u
  C_ ( ( mTC ` t ) X. _V ) /\ f e. ( mFRel ` t ) /\ n e. ( u ^pm ( v X. ( mEx `
  t ) ) ) ) /\ A. m e. v ( ( A. e e. x ( n " { <. m , e >. } ) C_ ( u " { ( 1st
  ` e ) } ) /\ A. y e. ( mVR ` t ) <. m , ( ( mVH ` t ) ` y ) >. n ( m ` y ) /\
  A. d A. h A. a ( <. d , h , a >. e. ( mAx ` t ) -> ( ( A. y A. z ( y d z -> (
  m ` y ) f ( m ` z ) ) /\ h C_ ( dom n " { m } ) ) -> m dom n a ) ) ) /\ ( A.
  s e. ran ( mSubst ` t ) A. e e. ( mEx ` t ) A. y ( <. s , m >. ( mVSubst ` t
  ) y -> ( n " { <. m , ( s ` e ) >. } ) = ( n " { <. y , e >. } ) ) /\ A. p e.
  v A. e e. x ( ( m |` ( ( mVars ` t ) ` e ) ) = ( p |` ( ( mVars ` t ) ` e ) )
  -> ( n " { <. m , e >. } ) = ( n " { <. p , e >. } ) ) /\ A. y e. u A. e e. x
  ( ( m " ( ( mVars ` t ) ` e ) ) C_ ( f " { y } ) -> ( n " { <. m , e >. } )
  C_ ( f " { y } ) ) ) ) ) } $.
  $}

  ${
    $d a e $.  $d a f $.  $d a g $.  $d a i $.  $d a m $.  $d a n $.
    $d a t $.  $d a v $.  $d e f $.  $d e g $.  $d e i $.  $d e m $.
    $d e n $.  $d e t $.  $d e v $.  $d f g $.  $d f i $.  $d f m $.
    $d f n $.  $d f t $.  $d f v $.  $d g i $.  $d g m $.  $d g n $.
    $d g t $.  $d g v $.  $d i m $.  $d i n $.  $d i t $.  $d i v $.
    $d m n $.  $d m t $.  $d m v $.  $d n t $.  $d n v $.  $d t v $.
    $( Define a function that produces the evaluation function, given the
       interpretation function for a model.  (Contributed by Mario
       Carneiro, 14-Jul-2016.) $)
    df-mfitp $a |- mFromItp = ( t e. _V |-> ( f e. X_ a e. ( mSA ` t ) ( ( (
      mUV
  ` t ) " { ( ( 1st ` t ) ` a ) } ) ^m X_ i e. ( ( mVars ` t ) ` a ) ( ( mUV `
  t ) " { ( ( mType ` t ) ` i ) } ) ) |-> ( iota_ n e. ( ( mUV ` t ) ^pm ( (
  mVL ` t ) X. ( mEx ` t ) ) ) A. m e. ( mVL ` t ) ( A. v e. ( mVR ` t ) <. m ,
  ( ( mVH ` t ) ` v ) >. n ( m ` v ) /\ A. e A. a A. g ( e ( mST ` t ) <. a , g
  >. -> <. m , e >. n ( f ` ( i e. ( ( mVars ` t ) ` a ) |-> ( m n ( g ` ( (
  mVH ` t ) ` i ) ) ) ) ) ) /\ A. e e. ( mEx ` t ) ( n " { <. m , e >. } ) = (
  ( n " { <. m , ( ( mESyn ` t ) ` e ) >. } ) i^i ( ( mUV ` t ) " { ( 1st ` e )
  } ) ) ) ) ) ) $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Turing machines
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Finite reach of a computation
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d A y $.  $d A z $.  $d I y $.  $d I z $.  $d S y $.  $d S z $.
    $d T y $.  $d T z $.  $d U y $.  $d U z $.  $d ph y $.  $d ph z $.
    $d y z $.
    tmachlem-extapes.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-extapes.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-extapes.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-extapes.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-extapes.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S `
      z
  ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-extapes.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( The class of all tapes is a set.  (Contributed by Ender Ting,
       27-Jul-2026.) $)
    tmachlem-extapes $p |- ( ph -> T e. _V ) $=
    ( cmap co cvv ovex eqeltrdi ) AFGHOPQKGHORS $.
  $}

  ${
    $d A a $.  $d A y $.  $d A z $.  $d I a $.  $d I y $.  $d I z $.
    $d S a $.  $d S y $.  $d S z $.  $d T a $.  $d T y $.  $d T z $.
    $d U a $.  $d U y $.  $d U z $.  $d a ph $.  $d a y $.  $d a z $.
    $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-finscan.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-finscan.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-finscan.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-finscan.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-finscan.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S `
      z
  ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-finscan.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( Execution on any tape only scanned a finite number of cells.
       (Contributed by Ender Ting, 27-Jul-2026.) $)
    tmachlem-finscan $p |- ( ( ph /\ a e. T ) -> ( S ` a ) e. Fin ) $=
    ( cv wcel wa cpw cfn cfv cin ffvelcdmda elin2d ) AIPZFQRHSZTUEEUAAFUFTU
    BUEEMUCUD $.
  $}

  ${
    $d A a $.  $d A y $.  $d A z $.  $d I a $.  $d I y $.  $d I z $.
    $d S a $.  $d S y $.  $d S z $.  $d T a $.  $d T y $.  $d T z $.
    $d U a $.  $d U y $.  $d U z $.  $d a ph $.  $d a y $.  $d a z $.
    $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-agreeself.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-agreeself.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-agreeself.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-agreeself.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-agreeself.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S
      `
  z ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-agreeself.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) =
      (
  S ` z ) ) $.
    $( Any tape belongs to its own agreement set.  (Contributed by Ender
       Ting, 27-Jul-2026.) $)
    tmachlem-agreeself $p |- ( ( ph /\ a e. T ) -> a e. ( A ` a ) ) $=
    ( cv cfv cres wceq cvv wcel wa crab wtru weq wb reseq1 tbtru sylib trud
    simpr elrabd fveq2 reseq2d id reseq12d eqeq12d rabbidv tmachlem-extapes
    cmpt adantr wss ssrab2 a1i ssexd fvmptd4 eleqtrrd ) AIPZFUAZUBZVHCPZVHE
    QZRZVHVLRZSZCFUCZVHBQVJVOUDCVHFCIUEVOVOUDUFVKVHVLUGVOUHUIAVIUKZVJUJULVJ
    DVHVKDPZEQZRZVRVSRZSZCFUCZVPFBTDIUEZWBVOCFWDVTVMWAVNWDVSVLVKVRVHEUMZUNW
    DVRVHVSVLWDUOWEUPUQURABDFWCUTSVINVAVQAVPTUAVIAVPFTABCDEFGHJKLMNOUSVPFVB
    AVOCFVCVDVEVAVFVG $.
  $}

  ${
    $d A a $.  $d A i $.  $d A y $.  $d A z $.  $d I a $.  $d I i $.
    $d I y $.  $d I z $.  $d S a $.  $d S i $.  $d S y $.  $d S z $.
    $d T a $.  $d T i $.  $d T y $.  $d T z $.  $d U a $.  $d U i $.
    $d U y $.  $d U z $.  $d a i $.  $d a ph $.  $d a y $.  $d a z $.
    $d i ph $.  $d i y $.  $d i z $.  $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-agreeprod.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-agreeprod.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-agreeprod.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-agreeprod.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-agreeprod.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S
      `
  z ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-agreeprod.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) =
      (
  S ` z ) ) $.
    $( Agreement set can be written as infinite product of acceptable
       values for tape's cells.  (Contributed by Ender Ting,
       27-Jul-2026.) $)
    tmachlem-agreeprod $p |- ( ( ph /\ a e. T ) -> ( A ` a ) = X_ i e. I if ( i
  e. ( S ` a ) , { ( a ` i ) } , U ) ) $=
    ( wcel wa adantr cfn cv cfv cres wceq crab csn cif cixp cvv weq reseq2d
    fveq2 id reseq12d eqeq12d rabbidv simpr tmachlem-extapes wss ssrab2 a1i
    cmpt ssexd fvmptd4 cmap co ciun wral ad2antrr ifcld ralrimiva ixpssmapg
    snfi syl cun ifssun wf eleq2d biimpd imp ffvelcdmda snssd ssequn1 sylib
    elmapi sseqtrid iunssd mapss syl2an2r sstrd sseqtrrd wfn wi simplr fvex
    wb mpd elsn sylibr iftrued eleqtrrd ex cpw elin1d elpwid sselda eleqtrd
    a1dd cin elsnd impbid wn iffalsed a1d pm2.21d pm2.61dan elmapfn adantlr
    ralbidv2 biantrurd bitr2d elixp fvreseq syl21anc 3bitr4d eqrrabd eqtr4d
    vex ) AJUAZFQZRZYIBUBCUAZYIEUBZUCZYIYMUCZUDZCFUEZHIHUAZYMQZYRYIUBZUFZGU
    GZUHZYKDYIYLDUAZEUBZUCZUUDUUEUCZUDZCFUEZYQFBUIDJUJZUUHYPCFUUJUUFYNUUGYO
    UUJUUEYMYLUUDYIEULZUKUUJUUDYIUUEYMUUJUMUUKUNUOUPABDFUUIVBUDYJOSAYJUQYKY
    QFUIAFUIQYJABCDEFGIKLMNOPURSYQFUSYKYPCFUTVAVCVDYKYPCFUUCYKUUCGIVEVFZFYK
    UUCHIUUBVGZIVEVFZUULYKUUBTQZHIVHUUCUUNUSYKUUOHIYKYRIQZRZYSUUAGTUUATQUUQ
    YTVMVAAGTQZYJUUPKVIVJVKHIUUBTVLVNAUURYJUUMGUSUUNUULUSKYKHIUUBGUUQUUAGVO
    ZUUBGYSUUAGVPUUQUUAGUSUUSGUDUUQYTGYKIGYRYIYKYIUULQZIGYIVQAYJUUTAYJUUTAF
    UULYIMVRVSVTZYIGIWEVNWAWBUUAGWCWDWFWGUUMGITWHWIWJAFUULUDYJMSWKYKYLFQZRZ
    YLIWLZYRYLUBZUUBQZHIVHZRZUVEYTUDZHYMVHZYLUUCQZYPUVCUVJUVGUVHUVCUVIUVFHY
    MIUVCYSYSUVIWMZUUPUVFWMZWPUVCYSRZUVLUVMUVNUVLUVFUUPUVNUVLUVFUVNUVLRZUVE
    UUAUUBUVOUVIUVEUUAQUVOYSUVIUVCYSUVLWNZUVNUVLUQWQUVEYTYRYLWOWRWSUVOYSUUA
    GUVPWTXAXBXHUVNUVMUVIYSUVNUVMUVIUVNUVMRZUVEYTUVQUVEUUBUUAUVQUUPUVFUVNUU
    PUVMUVCYMIYRYKYMIUSZUVBYKYMIYKIXCZTYMAFUVSTXIYIENWAXDXESZXFSUVNUVMUQWQU
    VQYSUUAGUVCYSUVMWNWTXGXJXBXHXKUVCYSXLZRZUVLUVMUWBUVMUVLUWBUUPUVFUWBUUPR
    ZUVEGUUBUWBIGYRYLUVCIGYLVQZUWAUVCYLUULQZUWDYKUVBUWEAUVBUWEWMYJAUVBUWEAF
    UULYLMVRVSZSVTYLGIWEVNSWAUWCYSUUAGUVCUWAUUPWNXMXAXBXNUWBUVMUVLUWBUVMRYS
    UVIUVCUWAUVMWNXOXBXKXPXSUVCUVDUVGAUVBUVDYJAUVBRUWEUVDAUVBUWEUWFVTYLGIXQ
    VNXRZXTYAUVKUVHWPUVCHIUUBYLCYHYBVAUVCUVDYIIWLZUVRYPUVJWPUWGYKUWHUVBYKUU
    TUWHUVAYIGIXQVNSUVTHIYMYLYIYCYDYEYFYG $.
  $}

  ${
    $d A a $.  $d A i $.  $d A y $.  $d A z $.  $d I a $.  $d I i $.
    $d I y $.  $d I z $.  $d S a $.  $d S i $.  $d S y $.  $d S z $.
    $d T a $.  $d T i $.  $d T y $.  $d T z $.  $d U a $.  $d U i $.
    $d U y $.  $d U z $.  $d a i $.  $d a ph $.  $d a y $.  $d a z $.
    $d i ph $.  $d i y $.  $d i z $.  $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-tpitem.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-tpitem.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-tpitem.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-tpitem.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-tpitem.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S ` z
      )
  ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-tpitem.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( Topology lemma.  (Contributed by Ender Ting, 27-Jul-2026.) $)
    tmachlem-tpitem $p |- ( ( ph /\ a e. I ) -> ( ( i e. I |-> ~P U ) ` a ) =
      ~P
  U ) $=
    ( cv wcel wa cvv cpw cmpt eqid weq eqidd simpr cfn pwexd adantr fvmptd3
    ) AJQZIRZSHUKGUAZUMIHIUMUBZTUNUCHJUDUMUEAULUFAUMTRULAGUGKUHUIUJ $.
  $}

  ${
    $d A y $.  $d A z $.  $d I y $.  $d I z $.  $d S y $.  $d S z $.
    $d T y $.  $d T z $.  $d U y $.  $d U z $.  $d ph y $.  $d ph z $.
    $d y z $.
    tmachlem-uassst.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-uassst.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-uassst.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-uassst.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-uassst.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S ` z
      )
  ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-uassst.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( Union of all agreement sets only includes tapes.  (Contributed by
       Ender Ting, 28-Jul-2026.) $)
    tmachlem-uassst $p |- ( ph -> U. ran A C_ T ) $=
    ( crn cuni cv cres cvv wcel wceq crab ciun cmpt unieqd tmachlem-extapes
    cfv rneqd wral adantr wss ssrab2 a1i ssexd ralrimiva dfiun3g syl eqtr4d
    wa iunssd eqsstrd ) ABOZPZDFCQDQZEUGZRVDVERUAZCFUBZUCZFAVCDFVGUDZOZPZVH
    AVBVJABVIMUHUEAVGSTZDFUIVHVKUAAVLDFAVDFTZUSZVGFSAFSTVMABCDEFGHIJKLMNUFU
    JVGFUKVNVFCFULUMZUNUODFVGSUPUQURADFVGFVOUTVA $.
  $}

  ${
    $d A a $.  $d A y $.  $d A z $.  $d I a $.  $d I y $.  $d I z $.
    $d S a $.  $d S y $.  $d S z $.  $d T a $.  $d T y $.  $d T z $.
    $d U a $.  $d U y $.  $d U z $.  $d a ph $.  $d a y $.  $d a z $.
    $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-exlargecover.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-exlargecover.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-exlargecover.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-exlargecover.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-exlargecover.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` (
      S
  ` z ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-exlargecover.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y
      )
  = ( S ` z ) ) $.
    $( Product topology of tapes has an open cover.  (Contributed by Ender
       Ting, 28-Jul-2026.) $)
    tmachlem-exlargecover $p |- ( ph -> U. ran A = T ) $=
    ( va crn cuni tmachlem-uassst cv wcel wa cfv tmachlem-agreeself eqelssd
    elfvunirn syl ) AOBPQZFABCDEFGHIJKLMNRAOSZFTUAUHUHBUBTUHUGTABCDEFGHOIJK
    LMNUCUHUHBUEUFUD $.
  $}

  ${
    $d A a $.  $d A y $.  $d A z $.  $d I a $.  $d I y $.  $d I z $.
    $d S a $.  $d S y $.  $d S z $.  $d T a $.  $d T y $.  $d T z $.
    $d U a $.  $d U y $.  $d U z $.  $d a ph $.  $d a y $.  $d a z $.
    $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-agreesn.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-agreesn.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-agreesn.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-agreesn.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-agreesn.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S `
      z
  ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-agreesn.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( Scans for all tapes of a single agreement set are identical.
       (Contributed by Ender Ting, 28-Jul-2026.) $)
    tmachlem-agreesn $p |- ( ( ph /\ a e. T ) -> ( S " ( A ` a ) ) = { ( S ` a
      )
  } ) $=
    ( cv wcel wa cfv wral cima csn nfv wfun cpw cfn ffund adantr wceq fveq2
    cin weq eqeq2d raleqbidv cbvralvw sylib r19.21bi elsn2 sylibr funimassd
    fvex tmachlem-agreeself cdm wi fdmd eleq2d biimpar funfvima syl2anc mpd
    snssd eqssd ) AIPZFQZRZEVMBSZUAZVMESZUBZVOCVPVSEVOCUCAEUDZVNAFHUEUFUKZE
    MUGUHZVOCPZVPQRWCESZVRUIZWDVSQVOWECVPAWECVPTZIFAWDDPZESZUIZCWGBSZTZDFTW
    FIFTOWKWFDFIDIULZWIWECWJVPWGVMBUJWLWHVRWDWGVMEUJUMUNUOUPUQUQWDVRVMEVAUR
    USUTVOVRVQVOVMVPQZVRVQQZABCDEFGHIJKLMNOVBVOVTVMEVCZQZWMWNVDWBAWPVNAWOFV
    MAFWAEMVEVFVGVPVMEVHVIVJVKVL $.
  $}

  ${
    $d A a $.  $d A b $.  $d A y $.  $d A z $.  $d I a $.  $d I b $.
    $d I y $.  $d I z $.  $d S a $.  $d S b $.  $d S y $.  $d S z $.
    $d T a $.  $d T b $.  $d T y $.  $d T z $.  $d U a $.  $d U b $.
    $d U y $.  $d U z $.  $d a b $.  $d a ph $.  $d a y $.  $d a z $.
    $d b ph $.  $d b y $.  $d b z $.  $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-agreefin.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-agreefin.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-agreefin.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-agreefin.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-agreefin.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S `
      z
  ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-agreefin.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) =
      (
  S ` z ) ) $.
    $( Any agreement set has a finite (singleton) list of possible scans.
       (Contributed by Ender Ting, 28-Jul-2026.) $)
    tmachlem-agreefin $p |- ( ( ph /\ b e. ran A ) -> ( S " b ) e. Fin ) $=
    ( va cv wcel wa wceq crn cfv cima cfn cdm wrex wfun wi cres crab funmpt
    cmpt funeqd mpbiri elrnrexdm syl imp simprr imaeq2d simpll simprl dmeqd
    csn cvv tmachlem-extapes wss ssrab2 a1i ssexd ralrimivw dmmptg ad2antrr
    wral eqtrd eleqtrd tmachlem-agreesn syl2anc snfi eqeltrdi rexlimddv ) A
    IQZBUARZSZWAPQZBUBZTZEWAUCZUDRPBUEZAWBWFPWHUFZABUGZWBWIUHAWJDFCQDQZEUBZ
    UIWKWLUITZCFUJZULZUGDFWNUKABWONUMUNPBWAUOUPUQWCWDWHRZWFSZSZWGWDEUBZVCZU
    DWRWGEWEUCZWTWRWAWEEWCWPWFURUSWRAWDFRXAWTTAWBWQUTWRWDWHFWCWPWFVAAWHFTWB
    WQAWHWOUEZFABWONVBAWNVDRZDFVMXBFTAXCDFAWNFVDABCDEFGHJKLMNOVEWNFVFAWMCFV
    GVHVIVJDFWNVDVKUPVNVLVOABCDEFGHPJKLMNOVPVQVNWSVRVSVT $.
  $}

  ${
    $d A y $.  $d A z $.  $d I y $.  $d I z $.  $d S y $.  $d S z $.
    $d T y $.  $d T z $.  $d U y $.  $d U z $.  $d ph y $.  $d ph z $.
    $d y z $.
    tmachlem-fssscan.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-fssscan.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-fssscan.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-fssscan.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-fssscan.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S `
      z
  ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-fssscan.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( Any scan set is finite.  (Contributed by Ender Ting,
       28-Jul-2026.) $)
    tmachlem-fssscan $p |- ( ph -> ran S C_ Fin ) $=
    ( crn cpw cfn cin frnd inss2 sstrdi ) AEOHPZQRZQAFUCELSUBQTUA $.
  $}

  ${
    $d A a $.  $d A b $.  $d A i $.  $d A y $.  $d A z $.  $d I a $.
    $d I b $.  $d I i $.  $d I y $.  $d I z $.  $d S a $.  $d S b $.
    $d S i $.  $d S y $.  $d S z $.  $d T a $.  $d T b $.  $d T i $.
    $d T y $.  $d T z $.  $d U a $.  $d U b $.  $d U i $.  $d U y $.
    $d U z $.  $d a b $.  $d a i $.  $d a ph $.  $d a y $.  $d a z $.
    $d b i $.  $d b ph $.  $d b y $.  $d b z $.  $d i ph $.  $d i y $.
    $d i z $.  $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-tpopen.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-tpopen.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-tpopen.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-tpopen.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-tpopen.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S ` z
      )
  ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-tpopen.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( Agreement sets are open in the product topology of tapes.
       (Contributed by Ender Ting, 27-Jul-2026.) $)
    tmachlem-tpopen $p |- ( ( ph /\ a e. T ) -> X_ b e. I if ( b e. ( S ` a ) ,
      {
  ( a ` b ) } , U ) e. ( Xt_ ` ( i e. I |-> ~P U ) ) ) $=
    ( cv wcel wa cfv csn cif cpw cmpt cvv adantr ctop cfn distop syl fmpttd
    tmachlem-finscan cmap co eleq2d biimpa elmapi ffvelcdmda snelpwi simpll
    pwidg 3syl ifcld wceq tmachlem-tpitem adantlr eleqtrrd cdif cuni eldifn
    wf wn adantl iffalsed eldifi syl2anc unieqd unipw eqtrdi eqtr4d ptopn )
    AJRZFSZTZIKRZWCEUAZSZWFWCUAZUBZGUCZKHIGUDZUEZUFWGAIUFSWDMUGWEHIWLUHWEWL
    UHSZHRISAWNWDAGUISZWNLGUIUJUKUGUGULABCDEFGIJLMNOPQUMWEWFISZTZWKWLWFWMUA
    ZWQWHWJGWLWQWIGSWJWLSWEIGWFWCWEWCGIUNUOZSZIGWCVLAWDWTAFWSWCNUPUQWCGIURU
    KUSWIGUTUKWQAWOGWLSAWDWPVALGUIVBVCVDAWPWRWLVEZWDABCDEFGHIKLMNOPQVFZVGVH
    WEWFIWGVISZTZWKGWRVJZXDWHWJGXCWHVMWEWFIWGVKVNVOXDXEWLVJGXDWRWLXDAWPXAAW
    DXCVAXCWPWEWFIWGVPVNXBVQVRGVSVTWAWB $.
  $}

  ${
    $d A a $.  $d A b $.  $d A i $.  $d A y $.  $d A z $.  $d I a $.
    $d I b $.  $d I i $.  $d I y $.  $d I z $.  $d S a $.  $d S b $.
    $d S i $.  $d S y $.  $d S z $.  $d T a $.  $d T b $.  $d T i $.
    $d T y $.  $d T z $.  $d U a $.  $d U b $.  $d U i $.  $d U y $.
    $d U z $.  $d a b $.  $d a i $.  $d a ph $.  $d a y $.  $d a z $.
    $d b i $.  $d b ph $.  $d b y $.  $d b z $.  $d i ph $.  $d i y $.
    $d i z $.  $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-tpopen2.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-tpopen2.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-tpopen2.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-tpopen2.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-tpopen2.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S `
      z
  ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-tpopen2.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( Variable-renaming lemma connecting ~ tmachlem-agreeprod and
       ~ tmachlem-tpopen .  (Contributed by Ender Ting, 27-Jul-2026.) $)
    tmachlem-tpopen2 $p |- ( ( ph /\ a e. T ) -> ( A ` a ) e. ( Xt_ ` ( b e. I
  |-> ~P U ) ) ) $=
    ( vi cv wcel cfv wa csn cif cixp cpw tmachlem-agreeprod tmachlem-tpopen
    cmpt cpt eqeltrd ) AIRZFSUAUKBTQHQRZUKETSULUKTUBGUCUDJHGUEUHUITABCDEFGQ
    HIKLMNOPUFABCDEFGJHIQKLMNOPUGUJ $.
  $}

  ${
    $d A i $.  $d A y $.  $d A z $.  $d I i $.  $d I y $.  $d I z $.
    $d S i $.  $d S y $.  $d S z $.  $d T i $.  $d T y $.  $d T z $.
    $d U i $.  $d U y $.  $d U z $.  $d i ph $.  $d i y $.  $d i z $.
    $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-tpbase.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-tpbase.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-tpbase.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-tpbase.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-tpbase.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S ` z
      )
  ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-tpbase.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( The base set of product topology of tapes is the set of tapes.
       (Contributed by Ender Ting, 28-Jul-2026.) $)
    tmachlem-tpbase $p |- ( ph -> U. ( Xt_ ` ( i e. I |-> ~P U ) ) = T ) $=
    ( cvv wcel wceq cfn cmap cpw cuni cixp cmpt cpt cfv ctop wral ralrimivw
    distop syl eqid ptunimpt syl2anc co unipw a1i eqeltrd ixpconstg 3eqtr4d
    oveq1d eqtr3d ) AHIGUAZUBZUCZHIVCUDUEUFZUBZFAIPQZVCUGQZHIUHVEVGRKAVIHIA
    GSQVIJGSUJUKUIHIVFVCPVFULUMUNAVDITUOZGITUOVEFAVDGITVDGRAGUPUQZVAAVHVDSQ
    VEVJRKAVDGSVKJURHIVDPSUSUNLUTVB $.
  $}

  ${
    $d A i $.  $d A y $.  $d A z $.  $d I i $.  $d I y $.  $d I z $.
    $d S i $.  $d S y $.  $d S z $.  $d T i $.  $d T y $.  $d T z $.
    $d U i $.  $d U y $.  $d U z $.  $d i ph $.  $d i y $.  $d i z $.
    $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-tpcomp.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-tpcomp.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-tpcomp.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-tpcomp.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-tpcomp.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S ` z
      )
  ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-tpcomp.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = (
      S
  ` z ) ) $.
    $( Product (discrete) topology of tapes is compact by Tychonoff's
       theorem.  To work for infinite index sets (such as ` ZZ ` for ` I `
       which is the main interpretation), it requires Choice.  (Contributed
       by Ender Ting, 27-Jul-2026.) $)
    tmachlem-tpcomp $p |- ( ph -> ( Xt_ ` ( i e. I |-> ~P U ) ) e. Comp ) $=
    ( cvv wcel ccmp cpw cmpt wf cpt cfv cv discmp sylib adantr fmpttd ptcmp
    cfn syl2anc ) AIPQIRHIGSZTZUAUMUBUCRQKAHIULRAULRQZHUDIQAGUJQUNJGUEUFUGU
    HIUMPUIUK $.
  $}

  ${
    $d A a $.  $d A b $.  $d A i $.  $d A y $.  $d A z $.  $d I a $.
    $d I b $.  $d I i $.  $d I y $.  $d I z $.  $d S a $.  $d S b $.
    $d S i $.  $d S y $.  $d S z $.  $d T a $.  $d T b $.  $d T i $.
    $d T y $.  $d T z $.  $d U a $.  $d U b $.  $d U i $.  $d U y $.
    $d U z $.  $d a b $.  $d a i $.  $d a ph $.  $d a y $.  $d a z $.
    $d b i $.  $d b ph $.  $d b y $.  $d b z $.  $d i ph $.  $d i y $.
    $d i z $.  $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-extpcover.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-extpcover.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-extpcover.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-extpcover.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-extpcover.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S
      `
  z ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-extpcover.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) =
      (
  S ` z ) ) $.
    $( Product topology of tapes admits finite cover.  (Contributed by
       Ender Ting, 28-Jul-2026.) $)
    tmachlem-extpcover $p |- ( ph -> E. a e. ( ~P ran A i^i Fin ) U. ( Xt_ ` (
      i
  e. I |-> ~P U ) ) = U. a ) $=
    ( vb cfv wcel cv cpw cmpt cpt ccmp crn wss cuni cfn cin tmachlem-tpcomp
    wceq wrex wfn wral cres cvv tmachlem-extapes ssrab2 a1i ssexd ralrimivw
    crab nfcv mptfnf sylib fneq1d mpbird tmachlem-tpopen2 ralrimiva syl2anc
    fnfvrnss tmachlem-tpbase tmachlem-exlargecover eqtr4d cmpcov syl3anc
    eqid ) AHIGUAUBUCRZUDSBUEZVRUFZVRUGZVSUGZUKWAJTUGUKJVSUAUHUIULABCDEFGHI
    KLMNOPUJABFUMZQTBRVRSZQFUNVTAWCDFCTDTZERZUOWEWFUOUKZCFVBZUBZFUMZAWHUPSZ
    DFUNWJAWKDFAWHFUPABCDEFGIKLMNOPUQWHFUFAWGCFURUSUTVADFWHDFVCVDVEAFBWIOVF
    VGAWDQFABCDEFGIQHKLMNOPVHVIQFVRBVKVJAWAFWBABCDEFGHIKLMNOPVLABCDEFGIKLMN
    OPVMVNJVSVRWAWAVQVOVP $.
  $}

  ${
    $d A a $.  $d A i $.  $d A y $.  $d A z $.  $d I a $.  $d I i $.
    $d I y $.  $d I z $.  $d S a $.  $d S i $.  $d S y $.  $d S z $.
    $d T a $.  $d T i $.  $d T y $.  $d T z $.  $d U a $.  $d U i $.
    $d U y $.  $d U z $.  $d a i $.  $d a ph $.  $d a y $.  $d a z $.
    $d i ph $.  $d i y $.  $d i z $.  $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-exagreecover.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-exagreecover.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-exagreecover.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-exagreecover.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-exagreecover.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` (
      S
  ` z ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-exagreecover.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y
      )
  = ( S ` z ) ) $.
    $( Particular properties of the finite cover of agreesets.
       (Contributed by Ender Ting, 28-Jul-2026.) $)
    tmachlem-exagreecover $p |- ( ph -> E. a ( a C_ ran A /\ a e. Fin /\ T = U.
      a
  ) ) $=
    ( vi cpw cfn wcel wceq cv crn cin cmpt cpt cfv cuni wa wex wss w3a wrex
    df-rex simprl elin1d elpwid elin2d tmachlem-tpbase adantr simprr eqtr3d
    tmachlem-extpcover sylib 3jca ex eximdv mpd ) AIUAZBUBZQZRUCZSZPHGQUDUE
    UFUGZVHUGZTZUHZIUIZVHVIUJZVHRSZFVNTZUKZIUIAVOIVKULVQABCDEFGPHIJKLMNOVBV
    OIVKUMVCAVPWAIAVPWAAVPUHZVRVSVTWBVHVIWBVJRVHAVLVOUNZUOUPWBVJRVHWCUQWBVM
    FVNAVMFTVPABCDEFGPHJKLMNOURUSAVLVOUTVAVDVEVFVG $.
  $}

  ${
    $d A a $.  $d A i $.  $d A y $.  $d A z $.  $d I a $.  $d I i $.
    $d I y $.  $d I z $.  $d S a $.  $d S i $.  $d S y $.  $d S z $.
    $d T a $.  $d T i $.  $d T y $.  $d T z $.  $d U a $.  $d U i $.
    $d U y $.  $d U z $.  $d a i $.  $d a ph $.  $d a y $.  $d a z $.
    $d i ph $.  $d i y $.  $d i z $.  $d ph y $.  $d ph z $.  $d y z $.
    tmachlem-franscan.h1 $e |- ( ph -> U e. Fin ) $.
    tmachlem-franscan.h2 $e |- ( ph -> I e. _V ) $.
    tmachlem-franscan.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachlem-franscan.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachlem-franscan.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S `
      z
  ) ) = ( z |` ( S ` z ) ) } ) ) $.
    tmachlem-franscan.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) =
      (
  S ` z ) ) $.
    $( There is a finite number of different scan sets.  (Contributed by
       Ender Ting, 28-Jul-2026.) $)
    tmachlem-franscan $p |- ( ph -> ran S e. Fin ) $=
    ( va vi cima crn cfn wcel wfn wceq cpw ffnd fnima tmachlem-exagreecover
    cin syl cv wss cuni w3a wa ciun simpr3 imaeq2d imauni eqtrdi simpr2 wel
    simpll simplr1 simpr sseldd tmachlem-agreefin syl2anc ralrimiva eqeltrd
    wral iunfi exlimddv eqeltrrd ) AEFQZERZSAEFUAVMVNUBAFHUCSUGELUDFEUEUHAO
    UIZBRZUJZVOSTZFVOUKZUBZULZVMSTOABCDEFGHOIJKLMNUFAWAUMZVMPVOEPUIZQZUNZSW
    BVMEVSQWEWBFVSEAVQVRVTUOUPPEVOUQURWBVRWDSTZPVOVIWESTAVQVRVTUSWBWFPVOWBP
    OUTZUMZAWCVPTWFAWAWGVAWHVOVPWCVQVRVTAWGVBWBWGVCVDABCDEFGHPIJKLMNVEVFVGP
    VOWDVJVFVHVKVL $.
  $}

  ${
    $d A y $.  $d A z $.  $d I y $.  $d I z $.  $d S y $.  $d S z $.
    $d T y $.  $d T z $.  $d U y $.  $d U z $.  $d ph y $.  $d ph z $.
    $d y z $.
    tmachfullfin.h1 $e |- ( ph -> U e. Fin ) $.
    tmachfullfin.h2 $e |- ( ph -> I e. _V ) $.
    tmachfullfin.h3 $e |- ( ph -> T = ( U ^m I ) ) $.
    tmachfullfin.h4 $e |- ( ph -> S : T --> ( ~P I i^i Fin ) ) $.
    tmachfullfin.h5 $e |- ( ph -> A = ( z e. T |-> { y e. T | ( y |` ( S ` z )
      )
  = ( z |` ( S ` z ) ) } ) ) $.
    tmachfullfin.h6 $e |- ( ph -> A. z e. T A. y e. ( A ` z ) ( S ` y ) = ( S `
      z
  ) ) $.
    $( Folk theorem.  For any algorithm deterministically processing a
       stream of data (essentially, an infinite tape with cell indices
       ` I ` and finite alphabet ` U ` ), if it terminates on every
       possible input, then it never looks beyond a finite portion
       ` U. ran S ` of the input.

       Termination is expressed here with a weaker condition: that an
       execution may only look at a finite number of cells.  Obviously, a
       program which finishes in a finite number of steps can only scan
       finite set of cells.

       This theorem has many corollaries, such as: any encoding scheme able
       to represent all integers has at least one non-decodable tape (in
       other terms, encoding of the infinity).

       I no longer have the source for this theorem but I believe I first
       read about it on LessWrong.  My gratitude to Grok for suggesting
       that this theorem will require Axiom of Choice, and to DeepSeek for
       suggesting the topology-based proof route.  (Contributed by Ender
       Ting, 28-Jul-2026.) $)
    tmachfullfin $p |- ( ph -> U. ran S e. Fin ) $=
    ( crn cfn wcel wss cuni tmachlem-franscan tmachlem-fssscan syl2anc
    unifi ) AEOZPQUDPRUDSPQABCDEFGHIJKLMNTABCDEFGHIJKLMNUAUDUCUB $.
  $}

$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Recursive functions
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  The Ackermann function
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $( Extend the definition of a class to include iterated functions. $)
    citco $a class IterComp $.
  $}

  ${
    $( Extend the definition of a class to include the Ackermann function
       operator. $)
    cack $a class Ack $.
  $}

  ${
    $d f g $.  $d f i $.  $d f j $.  $d g i $.  $d g j $.  $d i j $.
    $( Define a function (recursively) that returns the n-th iterate of a
       class (usually a function) with regard to composition.  (Contributed
       by Thierry Arnoux, 28-Apr-2024.)  (Revised by AV, 2-May-2024.) $)
    df-itco $a |- IterComp = ( f e. _V |-> seq 0 ( ( g e. _V , j e. _V |-> ( f
      o.
  g ) ) , ( i e. NN0 |-> if ( i = 0 , ( _I |` dom f ) , f ) ) ) ) $.
  $}

  ${
    $d f i $.  $d f j $.  $d f n $.  $d i j $.  $d i n $.  $d j n $.
    $( Define the Ackermann function (recursively).  (Contributed by
       Thierry Arnoux, 28-Apr-2024.)  (Revised by AV, 2-May-2024.) $)
    df-ack $a |- Ack = seq 0 ( ( f e. _V , j e. _V |-> ( n e. NN0 |-> ( ( (
  IterComp ` f ) ` ( n + 1 ) ) ` 1 ) ) ) , ( i e. NN0 |-> if ( i = 0 , ( n e.
  NN0 |-> ( n + 1 ) ) , i ) ) ) $.
  $}

  ${
    $d F f $.  $d F g $.  $d F i $.  $d F j $.  $d f g $.  $d f i $.
    $d f j $.  $d g i $.  $d g j $.  $d i j $.
    $( The value of the function that returns the n-th iterate of a class
       (usually a function) with regard to composition.  (Contributed by
       AV, 2-May-2024.) $)
    itcoval $p |- ( F e. V -> ( IterComp ` F ) = seq 0 ( ( g e. _V , j e. _V
      |->
  ( F o. g ) ) , ( i e. NN0 |-> if ( i = 0 , ( _I |` dom F ) , F ) ) ) ) $=
    ( cbvex4vw.vf wcel cvv cv ccom cmpo cn0 cc0 wceq cid cdm cres cmpt cseq
    cif citco df-itco eqidd coeq1 mpoeq3dv dmeq reseq2d id ifeq12d mpteq2dv
    seqeq123d elex seqex a1i fvmptd3 ) DEGZFDAHHCFIZAIZJZKZBLBIMNZOUQPZQZUQ
    TZRZMSAHHCDURJZKZBLVAODPZQZDTZRZMSZHUAHFABCUBUQDNZUTVGVEVKMMVMMUCVMAHHC
    USVFUQDURUDUEVMBLVDVJVMVAVCVIUQDVMVBVHOUQDUFUGVMUHUIUJUKDEULVLHGUPVGVKM
    UMUNUO $.
  $}

  ${
    $d F g $.  $d F i $.  $d F j $.  $d V i $.  $d g i $.  $d g j $.
    $d i j $.
    $( A function iterated zero times (defined as identity function).
       (Contributed by AV, 2-May-2024.) $)
    itcoval0 $p |- ( F e. V -> ( ( IterComp ` F ) ` 0 ) = ( _I |` dom F ) ) $=
    ( cbvex4vw.vg vj wcel cc0 citco cfv cvv ccom cmpo cn0 wceq cid cdm cres
    vi cv cif cmpt cseq itcoval fveq1d eqidd iftrue adantl 0nn0 a1i resiexd
    0z dmexg fvmptd seq1i eqtrd ) ABEZFAGHZHFCIIDACRJKZQLQRFMZNAOZPZASZTZFU
    AZHUTUOFUPVCCQDABUBUCUOUTUQVBFUJUOQFVAUTLVBIUOVBUDURVAUTMUOURUTAUEUFFLE
    UOUGUHUOUSIABUKUIULUMUN $.
  $}

  ${
    $d F g $.  $d F i $.  $d F j $.  $d V g $.  $d V i $.  $d V j $.
    $d g i $.  $d g j $.  $d i j $.
    $( A function iterated once.  (Contributed by AV, 2-May-2024.) $)
    itcoval1 $p |- ( ( Rel F /\ F e. V ) -> ( ( IterComp ` F ) ` 1 ) = F ) $=
    ( cbvex4vw.vg vj vi wcel c1 cfv cvv cv ccom cn0 wceq cres fveq1d adantl
    cc0 a1i eqtrd eqidd wrel wa citco cmpo cid cdm cif cmpt cseq itcoval co
    nn0uz 0nn0 1e0p1 eqcomd itcoval0 ax1ne0 neii eqeq1 mtbiri iffalsed 1nn0
    simpr fvmptd seqp1d coeq2 dmexg resiexd elex coexg mpdan ovmpod coires1
    ad2antrl resdm adantr eqtrid ) AUAZABFZUBZGAUCHZHZGCIIDACJZKZUDZELEJZQM
    ZUEAUFZNZAUGZUHZQUIZHZAVSWBWMMVRVSGWAWLCEDABUJZOPVTWMWIAWEUKZAVTWIAWEWK
    GQQLULQLFVTUMRUNVSQWLHZWIMVRVSWPQWAHWIVSQWLWAVSWAWLWNUOOABUPSPVTEGWJALW
    KBVTWKTWFGMZWJAMVTWQWGWIAWQWGGQMGQUQURWFGQUSUTVAPGLFVTVBRVRVSVCVDVEVTWO
    AWIKZAVSWOWRMVRVSCWIADIIWDWRWEIVSWETWCWIMWDWRMVSDJAMWCWIAVFVNVSWHIABVGV
    HZABVIVSWIIFWRIFWSAWIBIVJVKVLPVTWRAWHNZAAWHVMVRWTAMVSAVOVPVQSSS $.
  $}

  ${
    $d F g $.  $d F i $.  $d F j $.  $d V g $.  $d V i $.  $d V j $.
    $d g i $.  $d g j $.  $d i j $.
    $( A function iterated twice.  (Contributed by AV, 2-May-2024.) $)
    itcoval2 $p |- ( ( Rel F /\ F e. V ) -> ( ( IterComp ` F ) ` 2 ) = ( F o. F
      )
  ) $=
    ( cbvex4vw.vg vj vi wcel c2 cfv cvv ccom cn0 cc0 wceq fveq1d adantl a1i
    cv c1 eqidd wne wrel wa citco cmpo cid cdm cres cmpt cseq itcoval nn0uz
    cif co 1nn0 df-2 eqcomd itcoval1 eqtrd 2ne0 mpbiri neneqd iffalsed 2nn0
    neeq1 simpr fvmptd seqp1d coeq2 ad2antrl coexg anidms ovmpod 3eqtrd
    elex ) AUAZABFZUBZGAUCHZHZGCIIDACQZJZUDZEKEQZLMZUEAUFUGZAULZUHZLUIZHZAA
    WBUMZAAJZVPVSWIMVOVPGVRWHCEDABUJZNOVQAAWBWGGLRKUKRKFVQUNPUOVQRWHHZRVRHZ
    AVPWMWNMVOVPRWHVRVPVRWHWLUPNOABUQURVQEGWFAKWGBVQWGSWCGMZWFAMVQWOWDWEAWO
    WCLWOWCLTGLTUSWCGLVDUTVAVBOGKFVQVCPVOVPVEVFVGVPWJWKMVOVPCAADIIWAWKWBIVP
    WBSVTAMWAWKMVPDQAMVTAAVHVIABVNZWPVPWKIFAABBVJVKVLOVM $.
  $}

  ${
    $d F g $.  $d F i $.  $d F j $.  $d V g $.  $d V i $.  $d V j $.
    $d g i $.  $d g j $.  $d i j $.
    $( A function iterated three times.  (Contributed by AV,
       2-May-2024.) $)
    itcoval3 $p |- ( ( Rel F /\ F e. V ) -> ( ( IterComp ` F ) ` 3 ) = ( F o. (
      F
  o. F ) ) ) $=
    ( cbvex4vw.vg vj vi wcel c3 cfv cvv ccom cn0 cc0 wceq fveq1d adantl a1i
    cv c2 eqidd wne wrel wa citco cmpo cid cdm cres cmpt cseq itcoval nn0uz
    cif co 2nn0 df-3 eqcomd itcoval2 eqtrd 3ne0 mpbiri neneqd iffalsed 3nn0
    neeq1 simpr fvmptd seqp1d coeq2 coexg anidms elex syldan ovmpod 3eqtrd
    ad2antrl ) AUAZABFZUBZGAUCHZHZGCIIDACQZJZUDZEKEQZLMZUEAUFUGZAULZUHZLUIZ
    HZAAJZAWCUMZAWKJZVQVTWJMVPVQGVSWICEDABUJZNOVRWKAWCWHGLRKUKRKFVRUNPUOVRR
    WIHZRVSHZWKVQWOWPMVPVQRWIVSVQVSWIWNUPNOABUQURVREGWGAKWHBVRWHSWDGMZWGAMV
    RWQWEWFAWQWDLWQWDLTGLTUSWDGLVDUTVAVBOGKFVRVCPVPVQVEVFVGVQWLWMMVPVQCWKAD
    IIWBWMWCIVQWCSWAWKMWBWMMVQDQAMWAWKAVHVOVQWKIFZAABBVIZVJABVKVQWMIFZVQVQW
    RWTWSAWKBIVIVLVJVMOVN $.
  $}

  ${
    $d A n $.
    itcoval0mpt.h1 $e |- F = ( n e. A |-> B ) $.
    $( A mapping iterated zero times (defined as identity function).
       (Contributed by AV, 4-May-2024.) $)
    itcoval0mpt $p |- ( ( A e. V /\ A. n e. A B e. W ) -> ( ( IterComp ` F ) `
      0
  ) = ( n e. A |-> n ) ) $=
    ( wcel wral cc0 citco cfv cid cmpt cdm cres cv fveq2i fveq1i cvv mptexg
    wceq itcoval0 syl eqtrid dmmptg reseq2d mptresid eqtrdi sylan9eq ) AEHZ
    BFHCAIZJDKLZLZMCABNZOZPZCACQNZUKUNJUOKLZLZUQJUMUSDUOKGRSUKUOTHUTUQUBCAB
    EUAUOTUCUDUEULUQMAPURULUPAMCABFUFUGCAUHUIUJ $.
  $}

  ${
    $d F g $.  $d F i $.  $d F j $.  $d G i $.  $d V i $.  $d Y i $.
    $d g i $.  $d g j $.  $d i j $.
    $( The value of the function that returns the n-th iterate of a
       function with regard to composition at a successor.  (Contributed by
       AV, 4-May-2024.) $)
    itcovalsuc $p |- ( ( F e. V /\ Y e. NN0 /\ ( ( IterComp ` F ) ` Y ) = G )
      ->
  ( ( IterComp ` F ) ` ( Y + 1 ) ) = ( G ( g e. _V , j e. _V |-> ( F o. g ) ) F
  ) ) $=
    ( vi wcel cn0 cfv wceq co cvv cv cc0 fveq1d wa adantr wne 3ad2ant2 ccom
    citco w3a caddc cmpo cid cdm cres cif cmpt cseq simp1 itcoval syl nn0uz
    c1 simp2 eqid eqeq1d biimp3a eqidd clt nn0p1gt0 gt0ne0d wb neeq1 adantl
    wbr mpbird neneqd iffalsed peano2nn0 fvmptd seqp1d eqtrd ) CEHZFIHZFCUB
    JZJZDKZUCZFUPUDLZVRJZWBAMMBCANUAUEZGIGNZOKZUFCUGUHZCUIZUJZOUKZJZDCWDLWA
    VPWCWKKVPVQVTULZVPWBVRWJAGBCEUMZPUNWADCWDWIWBOFIUOVPVQVTUQWBURVPVQVTFWJ
    JZDKVPVQQZVSWNDWOFVRWJVPVRWJKVQWMRPUSUTWAGWBWHCIWIEWAWIVAWAWEWBKZQZWFWG
    CWQWEOWQWEOSZWBOSZWAWSWPWAWBVQVPOWBVBVHVTFVCTVDRWPWRWSVEWAWEWBOVFVGVIVJ
    VKVQVPWBIHVTFVLTWLVMVNVO $.
  $}

  ${
    $d F g $.  $d F j $.  $d G g $.  $d G j $.  $d V g $.  $d V j $.
    $d Y g $.  $d Y j $.  $d g j $.
    $( The value of the function that returns the n-th iterate of a
       function with regard to composition at a successor.  (Contributed by
       AV, 4-May-2024.) $)
    itcovalsucov $p |- ( ( F e. V /\ Y e. NN0 /\ ( ( IterComp ` F ) ` Y ) = G )
  -> ( ( IterComp ` F ) ` ( Y + 1 ) ) = ( F o. G ) ) $=
    ( cbvex4vw.vg vj wcel cn0 citco cfv wceq w3a c1 caddc co cvv itcovalsuc
    cv ccom cmpo eqidd coeq2 ad2antrl id fvex eqeltrdi eqcoms 3ad2ant3 elex
    3ad2ant1 wa anim2i 3adant2 coexg syl ovmpod eqtrd ) ACGZDHGZDAIJZJZBKZL
    ZDMNOUTJBAEPPFAERZSZTZOABSZEFABCDQVCEBAFPPVEVGVFPVCVFUAVDBKVEVGKVCFRAKV
    DBAUBUCVBURBPGZUSVHBVABVAKZBVAPVIUDDUTUEUFUGZUHURUSAPGVBACUIUJVCURVHUKZ
    VGPGURVBVKUSVBVHURVJULUMABCPUNUOUPUQ $.
  $}

  ${
    $d A x $.  $d A y $.  $d F x $.  $d F y $.  $d N x $.  $d ph x $.
    $d ph y $.  $d x y $.
    itcovalendof.h1 $e |- ( ph -> A e. V ) $.
    itcovalendof.h2 $e |- ( ph -> F : A --> A ) $.
    itcovalendof.h3 $e |- ( ph -> N e. NN0 ) $.
    $( The n-th iterate of an endofunction is an endofunction.
       (Contributed by AV, 7-May-2024.) $)
    itcovalendof $p |- ( ph -> ( ( IterComp ` F ) ` N ) : A --> A ) $=
    ( vx.wal vy.tru wcel cfv wf cc0 wceq fveq2 feq1d cid mpbird cvv cn0 weq
    citco cv c1 caddc co cdm cres wf1o f1oi f1of mp1i fdmd reseq2d itcoval0
    fexd syl wa ccom ad2antrr simpr fcod eqidd itcovalsucov syl3anc nn0indd
    simplr mpdan ) ADUAKBBDCUCLZLZMZHABBIUDZVJLZMBBNVJLZMZBBJUDZVJLZMZBBVQU
    EUFUGZVJLZMZVLIDJVMNOBBVNVOVMNVJPQIJUBBBVNVRVMVQVJPQVMVTOBBVNWAVMVTVJPQ
    VMDOBBVNVKVMDVJPQAVPBBRCUHZUIZMZAWEBBRBUIZMZBBWFUJWGABUKBBWFULUMABBWDWF
    AWCBRABBCGUNUOQSABBVOWDACTKZVOWDOABBECGFUQZCTUPURQSAVQUAKZUSZVSUSZWBBBC
    VRUTZMWLBBBCVRABBCMWJVSGVAWKVSVBVCWLBBWAWMWLWHWJVRVROWAWMOAWHWJVSWIVAAW
    JVSVHWLVRVDCVRTVQVEVFQSVGVI $.
  $}

  ${
    $d C n $.
    itcovalpclem1.h1 $e |- F = ( n e. NN0 |-> ( n + C ) ) $.
    $( Lemma 1 for ~ itcovalpc : induction basis.  (Contributed by AV,
       4-May-2024.) $)
    itcovalpclem1 $p |- ( C e. NN0 -> ( ( IterComp ` F ) ` 0 ) = ( n e. NN0 |->
      (
  n + ( C x. 0 ) ) ) ) $=
    ( cn0 wcel cc0 citco cfv cv cmpt cmul caddc wral wceq nn0ex ovexd nn0cn
    co cvv rgen itcoval0mpt mp2an wa mul01d adantr oveq2d addridd mpteq2dva
    adantl eqtr2d eqtrid ) AEFZGCHIIZBEBJZKZBEUOAGLSZMSZKETFUOAMSZTFZBENUNU
    POPUTBEUOEFZUOAMQUAEUSBCTTDUBUCUMBEUOURUMVAUDZURUOGMSZUOVBUQGUOMUMUQGOV
    AUMAARUEUFUGVAVCUOOUMVAUOUORUHUJUKUIUL $.
  $}

  ${
    $d C m $.  $d C n $.  $d m n $.  $d m y $.  $d n y $.
    itcovalpclem2.h1 $e |- F = ( n e. NN0 |-> ( n + C ) ) $.
    $( Lemma 2 for ~ itcovalpc : induction step.  (Contributed by AV,
       4-May-2024.) $)
    itcovalpclem2 $p |- ( ( y e. NN0 /\ C e. NN0 ) -> ( ( ( IterComp ` F ) ` y
      )
  = ( n e. NN0 |-> ( n + ( C x. y ) ) ) -> ( ( IterComp ` F ) ` ( y + 1 ) ) = (
  n e. NN0 |-> ( n + ( C x. ( y + 1 ) ) ) ) ) ) $=
    ( vm cv cn0 wcel wa cfv cmul co caddc cmpt wceq c1 cvv simpr nn0cnd a1i
    citco nn0ex mptex eqeltri simpl itcovalsucov mp3an2ani simplr nn0mulcld
    adantr nn0addcld eqidd oveq1 cbvmptv eqtri fmptco addassd nn0cn mulridd
    ccom adantl eqcomd oveq2d 1cnd adddid eqtr4d eqtrd mpteq2dva ex ) AGZHI
    ZBHIZJZVKDUBKZKCHCGZBVKLMZNMZOZPZVKQNMZVOKZCHVPBWALMZNMZOZPVNVTJWBDVSVA
    ZWEDRIVNVLVTVTWBWFPDCHVPBNMZOZRECHWGUCUDUEVLVMUFZVNVTSDVSRVKUGUHVNWFWEP
    VTVNWFCHVRBNMZOWEVNCHHFVRFGZBNMZWJVSDVNVPHIZJZVPVQVNWMSZWNBVKVLVMWMUIZV
    NVLWMWIUKUJZULVNVSUMDFHWLOZPVNDWHWRECHWGFWLVPWKBNUNUOUPUAWKVRBNUNUQVNCH
    WJWDWNWJVPVQBNMZNMZWDWNVPVQBWNVPWOTWNVQWQTWNBWPTURVNWTWDPWMVNWSWCVPNVNW
    SVQBQLMZNMWCVNBXAVQNVNXABVMXABPVLVMBBUSUTVBVCVDVNBVKQVNBVLVMSTVNVKWITVN
    VEVFVGVDUKVHVIVHUKVHVJ $.
  $}

  ${
    $d C n $.  $d C x $.  $d C y $.  $d F x $.  $d F y $.  $d I n $.
    $d I x $.  $d n x $.  $d n y $.  $d x y $.
    itcovalpc.h1 $e |- F = ( n e. NN0 |-> ( n + C ) ) $.
    $( The value of the function that returns the n-th iterate of the "plus
       a constant" function with regard to composition.  (Contributed by
       AV, 4-May-2024.) $)
    itcovalpc $p |- ( ( I e. NN0 /\ C e. NN0 ) -> ( ( IterComp ` F ) ` I ) = (
      n
  e. NN0 |-> ( n + ( C x. I ) ) ) ) $=
    ( vy.tru cn0 wcel cfv cmul co caddc cmpt wceq cc0 fveq2 oveq2d mpteq2dv
    oveq2 eqeq12d vx.wal citco cv c1 itcovalpclem1 itcovalpclem2 ancoms imp
    wa wi nn0indd ) AGHZDGHDCUBIZIZBGBUCZADJKZLKZMZNZULUAUCZUMIZBGUOAUTJKZL
    KZMZNOUMIZBGUOAOJKZLKZMZNFUCZUMIZBGUOAVIJKZLKZMZNZVIUDLKZUMIZBGUOAVOJKZ
    LKZMZNZUSUADFUTONZVAVEVDVHUTOUMPWABGVCVGWAVBVFUOLUTOAJSQRTUTVINZVAVJVDV
    MUTVIUMPWBBGVCVLWBVBVKUOLUTVIAJSQRTUTVONZVAVPVDVSUTVOUMPWCBGVCVRWCVBVQU
    OLUTVOAJSQRTUTDNZVAUNVDURUTDUMPWDBGVCUQWDVBUPUOLUTDAJSQRTABCEUEULVIGHZU
    IVNVTWEULVNVTUJFABCEUFUGUHUKUG $.
  $}

  ${
    $( Lemma 1 for ~ itcovalt2lem2 .  (Contributed by AV, 6-May-2024.) $)
    itcovalt2lem2lem1 $p |- ( ( ( Y e. NN /\ C e. NN0 ) /\ N e. NN0 ) -> ( ( (
      N
  + C ) x. Y ) - C ) e. NN0 ) $=
    ( cn wcel cn0 wa caddc co cmul cle cmin cr adantl adantr simpr ad2antrr
    wbr nn0red mpbid nn0re nn0addcld nnnn0 nn0mulcld nn0ge0 addge02d simpll
    cc0 nnred nn0ge0d c1 nnge1 lemulge11d letrd wb nn0sub syl2anc ) CDEZAFE
    ZGZBFEZGZABAHIZCJIZKRZVDALIFEZVBAVCVDUTAMEZVAUSVGURAUANOVBVCVBBAUTVAPZU
    TUSVAURUSPOZUBZSZVBVDVBVCCVJURCFEUSVACUCQUDZSVBUHBKRZAVCKRVAVMUTBUENVBA
    BVBAVISVBBVHSUFTVBVCCVKVBCURUSVAUGUIVBVCVJUJURUKCKRUSVACULQUMUNVBUSVDFE
    VEVFUOVIVLAVDUPUQT $.
  $}

  ${
    $( Lemma 2 for ~ itcovalt2lem2 .  (Contributed by AV, 7-May-2024.) $)
    itcovalt2lem2lem2 $p |- ( ( ( Y e. NN0 /\ C e. NN0 ) /\ N e. NN0 ) -> ( ( 2
  x. ( ( ( N + C ) x. ( 2 ^ Y ) ) - C ) ) + C ) = ( ( ( N + C ) x. ( 2 ^ ( Y +
  1 ) ) ) - C ) ) $=
    ( cn0 wcel wa c2 caddc cexp cmul cmin 2cnd simpr adantr nn0cnd 2nn0 a1i
    co ad2antrr nn0mulcld c1 nn0addcld cc id nn0expcld mulcld subdid oveq1d
    nn0cn ad2antlr subsubd mul12d wceq mulcomd expp1d eqtr4d eqtrd 2txmxeqx
    oveq2d syl oveq12d 3eqtr2d ) CDEZADEZFZBDEZFZGBAHRZGCIRZJRZAKRJRZAHRGVJ
    JRZGAJRZKRZAHRVLVMAKRZKRVHGCUAHRIRZJRZAKRVGVKVNAHVGGVJAVGLZVGVHVIVGVHVG
    BAVEVFMVEVDVFVCVDMZNZUBZOZVCVIUCEVDVFVCVIVCGCGDEZVCPQVCUDZUEZOZSZUFVDAU
    CEZVCVFAUIZUJUGUHVGVLVMAVGVLVGGVJWCVGPQVGVHVIWAVCVIDEVDVFWESTTOVGVMVEVM
    DEVFVEGAWCVEPQVSTNOVGAVTOUKVGVLVQVOAKVGVLVHGVIJRZJRVQVGGVHVIVRWBWGULVGW
    JVPVHJVCWJVPUMVDVFVCWJVIGJRVPVCGVIVCLZWFUNVCGCWKWDUOUPSUSUQVDVOAUMZVCVF
    VDWHWLWIAURUTUJVAVB $.
  $}

  ${
    $d C m $.  $d C n $.  $d m n $.  $d m y $.  $d n y $.
    itcovalt2lem2.h1 $e |- F = ( n e. NN0 |-> ( ( 2 x. n ) + C ) ) $.
    $( Lemma 2 for ~ itcovalt2 : induction step.  (Contributed by AV,
       7-May-2024.) $)
    itcovalt2lem2 $p |- ( ( y e. NN0 /\ C e. NN0 ) -> ( ( ( IterComp ` F ) ` y
      )
  = ( n e. NN0 |-> ( ( ( n + C ) x. ( 2 ^ y ) ) - C ) ) -> ( ( IterComp ` F ) `
  ( y + 1 ) ) = ( n e. NN0 |-> ( ( ( n + C ) x. ( 2 ^ ( y + 1 ) ) ) - C ) ) ) )
  $=
    ( vm cv cn0 wcel wa cfv caddc co c2 cexp cmul cmin cmpt wceq cvv c1 2nn
    citco ccom nn0ex mptex eqeltri simpl simpr itcovalsucov mp3an2ani cn id
    a1i nnexpcld itcovalt2lem2lem1 sylanl1 eqidd oveq2 oveq1d cbvmptv eqtri
    fmptco itcovalt2lem2lem2 mpteq2dva eqtrd adantr ex ) AGZHIZBHIZJZVIDUCK
    ZKCHCGZBLMZNVIOMZPMBQMZRZSZVIUALMZVMKZCHVONVTOMPMBQMZRZSVLVSJWADVRUDZWC
    DTIVLVJVSVSWAWDSDCHNVNPMZBLMZRZTECHWFUEUFUGVJVKUHVLVSUIDVRTVIUJUKVLWDWC
    SVSVLWDCHNVQPMZBLMZRWCVLCHHFVQNFGZPMZBLMZWIVRDVJVPULIVKVNHIVQHIVJNVINUL
    IVJUBUNVJUMUOBVNVPUPUQVLVRURDFHWLRZSVLDWGWMECHWFFWLVNWJSWEWKBLVNWJNPUSU
    TVAVBUNWJVQSWKWHBLWJVQNPUSUTVCVLCHWIWBBVNVIVDVEVFVGVFVH $.
  $}

  ${
    $d M f $.  $d M i $.  $d M j $.  $d M n $.  $d f i $.  $d f j $.
    $d f n $.  $d i j $.  $d i n $.  $d j n $.
    $( The Ackermann function at a successor of the first argument as a
       mapping of the second argument.  (Contributed by Thierry Arnoux,
       28-Apr-2024.)  (Revised by AV, 4-May-2024.) $)
    ackvalsuc1mpt $p |- ( M e. NN0 -> ( Ack ` ( M + 1 ) ) = ( n e. NN0 |-> ( (
      (
  IterComp ` ( Ack ` M ) ) ` ( n + 1 ) ) ` 1 ) ) ) $=
    ( cbvex4vw.vf vj vi cn0 wcel c1 caddc co cack cfv cvv cv citco cmpt cc0
    wceq fveq1i a1i cmpo cseq df-ack nn0uz id eqid eqcomi eqidd wa nn0p1gt0
    cif wne gt0ne0d adantr wb neeq1 adantl mpbird neneqd iffalsed peano2nn0
    simpr eqtrd fvmptd seqp1d fveq2 fveq1d mpteq2dv fvexd ovexd nn0ex mptex
    ad2antrl ovmpod eqtrid ) BFGZBHIJZKLVQCMMDAFHANHIJZCNZOLZLZLZPZUAZEFENZ
    QRZAFVRPZWEUKZPZQUBZLZAFHVRBKLZOLZLZLZPZVQKWJCEDAUCZSVPWKWLVQWDJWPVPWLV
    QWDWIVQQBFUDVPUEVQUFBWJLWLRVPBWJKKWJWQUGSTVPEVQWHVQFWIFVPWIUHVPWEVQRZUI
    ZWHWEVQWSWFWGWEWSWEQWSWEQULZVQQULZVPXAWRVPVQBUJUMUNWRWTXAUOVPWEVQQUPUQU
    RUSUTVPWRVBVCBVAZXBVDVEVPCWLVQDMMWCWPWDMVPWDUHVSWLRZWCWPRVPDNVQRXCAFWBW
    OXCHWAWNXCVRVTWMVSWLOVFVGVGVHVMVPBKVIVPBHIVJWPMGVPAFWOVKVLTVNVCVO $.
  $}

  ${
    $d M n $.  $d N n $.
    $( The Ackermann function at a successor of the first argument and an
       arbitrary second argument.  (Contributed by Thierry Arnoux,
       28-Apr-2024.)  (Revised by AV, 4-May-2024.) $)
    ackvalsuc1 $p |- ( ( M e. NN0 /\ N e. NN0 ) -> ( ( Ack ` ( M + 1 ) ) ` N )
      =
  ( ( ( IterComp ` ( Ack ` M ) ) ` ( N + 1 ) ) ` 1 ) ) $=
    ( vn cn0 wcel wa c1 cv caddc cack cfv citco cvv cmpt wceq ackvalsuc1mpt
    co adantr fvoveq1 fveq1d adantl simpr fvexd fvmptd ) ADEZBDEZFZCBGCHZGI
    QAJKLKZKZKZGBGIQUIKZKZDAGIQJKZMUEUNCDUKNOUFCAPRUHBOZUKUMOUGUOGUJULUHBGU
    IISTUAUEUFUBUGGULUCUD $.
  $}

  ${
    $d f i $.  $d f j $.  $d f n $.  $d i j $.  $d i n $.  $d j n $.
    $( The Ackermann function at 0.  (Contributed by AV, 2-May-2024.) $)
    ackval0 $p |- ( Ack ` 0 ) = ( n e. NN0 |-> ( n + 1 ) ) $=
    ( cbvex4vw.vf vj vi cc0 cack cfv cvv cn0 c1 cv caddc co citco cmpt cmpo
    wceq cif wcel ax-mp cseq df-ack fveq1i cz 0z seq1 0nn0 eqid nn0ex mptex
    iftrue fvmpt 3eqtri ) EFGEBHHCAIJAKJLMZBKNGGGOPZDIDKZEQZAIUNOZUPRZOZEUA
    ZGZEUTGZUREFVABDCAUBUCEUDSVBVCQUEUOUTEUFTEISVCURQUGDEUSURIUTUQURUPUKUTU
    HAIUNUIUJULTUM $.
  $}

  ${
    $d i n $.
    $( The Ackermann function at 1.  (Contributed by AV, 4-May-2024.) $)
    ackval1 $p |- ( Ack ` 1 ) = ( n e. NN0 |-> ( n + 2 ) ) $=
    ( vi c1 cack cfv cc0 caddc co cn0 cv cmpt c2 wcel wceq cc nn0cn syl a1i
    1nn0 3eqtrd citco 1e0p1 0nn0 ackvalsuc1mpt ax-mp cmul peano2nn0 ackval0
    fveq2i itcovalpc sylancl mullidd oveq2d mpteq2dv eqtrd fveq1d cvv eqidd
    oveq1 adantl ovexd fvmptd 1cnd peano2cn addcomd addassd oveq2i mpteq2ia
    1p1e2 3eqtri ) CDEFCGHZDEZAICAJZCGHZFDEZUAEEZEZKZAIVMLGHZKCVKDUBUIFIMVL
    VRNUCAFUDUEAIVQVSVMIMZVQCBIBJZVNGHZKZECVNGHZVSVTCVPWCVTVPBIWACVNUFHZGHZ
    KZWCVTVNIMZCIMZVPWGNVMUGZSCBVOVNBUHUJUKVTBIWFWBVTWEVNWAGVTVNVTWHVNOMZWJ
    VNPQULUMUNUOUPVTBCWBWDIWCUQVTWCURWACNWBWDNVTWACVNGUSUTWIVTSRVTCVNGVAVBV
    TWDVNCGHVMCCGHZGHZVSVTCVNVTVCZVTVMOMWKVMPZVMVDQVEVTVMCCWOWNWNVFWMVSNVTW
    LLVMGVIVGRTTVHVJ $.
  $}

  ${
    $d i n $.
    $( The Ackermann function at 2.  (Contributed by AV, 4-May-2024.) $)
    ackval2 $p |- ( Ack ` 2 ) = ( n e. NN0 |-> ( ( 2 x. n ) + 3 ) ) $=
    ( vi c2 cack cfv c1 caddc co cn0 cv citco cmpt cmul c3 wcel wceq mulcld
    1nn0 a1i 3eqtrd df-2 ackvalsuc1mpt ax-mp peano2nn0 2nn0 ackval1 sylancl
    fveq2i itcovalpc fveq1d eqidd oveq1 adantl ovexd fvmptd nn0cn 1cnd 2cnd
    cvv cc peano2cn addcomd adddid oveq1d addassd 2t1e2 oveq1i 2p1e3 oveq2d
    id eqtri eqtrd syl mpteq2ia 3eqtri ) CDEFFGHZDEZAIFAJZFGHZFDEZKEEZEZLZA
    ICVRMHZNGHZLCVPDUAUHFIOZVQWCPRAFUBUCAIWBWEVRIOZWBFBIBJZCVSMHZGHZLZEFWIG
    HZWEWGFWAWKWGVSIOCIOWAWKPVRUDUECBVTVSBUFUIUGUJWGBFWJWLIWKUSWGWKUKWHFPWJ
    WLPWGWHFWIGULUMWFWGRSWGFWIGUNUOWGVRUTOZWLWEPVRUPWMWLWIFGHWDCFMHZGHZFGHZ
    WEWMFWIWMUQZWMCVSWMURZVRVAQVBWMWIWOFGWMCVRFWRWMVJZWQVCVDWMWPWDWNFGHZGHW
    EWMWDWNFWMCVRWRWSQWMCFWRWQQWQVEWMWTNWDGWTNPWMWTCFGHNWNCFGVFVGVHVKSVIVLT
    VMTVNVO $.
  $}

  ${
    $d M x $.  $d n y $.  $d x y $.
    $( The Ackermann function at any nonnegative integer is an endofunction
       on the nonnegative integers.  (Contributed by AV, 8-May-2024.) $)
    ackendofnn0 $p |- ( M e. NN0 -> ( Ack ` M ) : NN0 --> NN0 ) $=
    ( vx.wal vy.tru vn cn0 cv cack cfv wf cc0 c1 caddc wceq fveq2 feq1d weq
    co wcel wa cvv peano2nn0 fmpti citco cmpt nn0ex a1i simplr itcovalendof
    ackval0 adantl 1nn0 ffvelcdm sylancl eqid fmptd ackvalsuc1mpt adantr ex
    mpbird nn0ind ) EEBFZGHZIEEJGHZIEECFZGHZIZEEVDKLQZGHZIZEEAGHZIBACVAJMEE
    VBVCVAJGNOBCPEEVBVEVAVDGNOVAVGMEEVBVHVAVGGNOVAAMEEVBVJVAAGNODEEDFZKLQZV
    CDUIVKUAZUBVDERZVFVIVNVFSZVIEEDEKVLVEUCHHZHZUDZIVODEVQEVRVOVKERZSZEEVPI
    KERVQERVTEVEVLTETRVTUEUFVNVFVSUGVSVLERVOVMUJUHUKEEKVPULUMVRUNUOVOEEVHVR
    VNVHVRMVFDVDUPUQOUSURUT $.
  $}

  ${
    $( The Ackermann function at any nonnegative integer is a function on
       the nonnegative integers.  (Contributed by AV, 4-May-2024.)  (Proof
       shortened by AV, 8-May-2024.) $)
    ackfnnn0 $p |- ( M e. NN0 -> ( Ack ` M ) Fn NN0 ) $=
    ( cn0 wcel cack cfv wf wfn ackendofnn0 ffn syl ) ABCBBADEZFKBGAHBBKIJ
    $.
  $}

  ${
    $d M m $.
    $( The Ackermann function at 0 (for the first argument).  This is the
       first equation of P&eacute;ter's definition of the Ackermann
       function.  (Contributed by AV, 4-May-2024.) $)
    ackval0val $p |- ( M e. NN0 -> ( ( Ack ` 0 ) ` M ) = ( M + 1 ) ) $=
    ( vm cn0 wcel cv c1 caddc co cc0 cack cfv cmpt ackval0 a1i oveq1 adantl
    wceq id peano2nn0 fvmptd ) ACDZBABEZFGHZAFGHZCIJKZCUEBCUCLQUABMNUBAQUCU
    DQUAUBAFGOPUARAST $.
  $}

  ${
    $( The Ackermann function at a successor (of the first argument).  This
       is the second equation of P&eacute;ter's definition of the Ackermann
       function.  (Contributed by AV, 4-May-2024.) $)
    ackvalsuc0val $p |- ( M e. NN0 -> ( ( Ack ` ( M + 1 ) ) ` 0 ) = ( ( Ack ` M
      )
  ` 1 ) ) $=
    ( cn0 wcel cc0 c1 caddc cack cfv citco wceq 0nn0 ackvalsuc1 mpan2 0p1e1
    co a1i fveq2d wrel cvv eqtrd wfn wfun ackfnnn0 fnfun 3syl fvex itcoval1
    funrel sylancl fveq1d ) ABCZDAEFOGHHZEDEFOZAGHZIHZHZHZEUNHUKDBCULUQJKAD
    LMUKEUPUNUKUPEUOHZUNUKUMEUOUMEJUKNPQUKUNRZUNSCURUNJUKUNBUAUNUBUSAUCBUNU
    DUNUHUEAGUFUNSUGUITUJT $.
  $}

  ${
    $( The Ackermann function at the successors.  This is the third
       equation of P&eacute;ter's definition of the Ackermann function.
       (Contributed by AV, 8-May-2024.) $)
    ackvalsucsucval $p |- ( ( M e. NN0 /\ N e. NN0 ) -> ( ( Ack ` ( M + 1 ) ) `
      (
  N + 1 ) ) = ( ( Ack ` M ) ` ( ( Ack ` ( M + 1 ) ) ` N ) ) ) $=
    ( cn0 wcel wa c1 caddc co cack cfv citco wceq ackvalsuc1 ccom cvv eqidd
    itcovalsucov syl3anc wfn adantr peano2nn0 sylan2 adantl fveq1d ackfnnn0
    fvexd crn wss nn0ex a1i ackendofnn0 simpr itcovalendof ffnd frnd fneq1d
    wf fnco mpbird 1nn0 fvco2 sylancl eqtrd eqcomd fveq2d 3eqtrd ) ACDZBCDZ
    EZBFGHZAFGHIJZJZFVJFGHAIJZKJZJZJZFVJVNJZJZVMJZBVKJZVMJVHVGVJCDZVLVPLBUA
    ZAVJMUBVIVPFVMVQNZJZVSVIFVOWCVIVMODZWAVQVQLVOWCLVIAIUFZVHWAVGWBUCVIVQPV
    MVQOVJQRUDVIVQCSZFCDWDVSLVIWGVMBVNJZNZCSZVIVMCSZWHCSWHUGCUHWJVGWKVHAUET
    VICCWHVICVMBOCODVIUIUJVGCCVMUQVHAUKTVGVHULZUMZUNVICCWHWMUOCCVMWHURRVICV
    QWIVIWEVHWHWHLVQWILWFWLVIWHPVMWHOBQRUPUSUTCVMVQFVAVBVCVIVRVTVMVIVTVRABM
    VDVEVF $.
  $}

  ${
    $( The Ackermann function at (0,0), (0,1), (0,2).  (Contributed by AV,
       2-May-2024.) $)
    ackval0012 $p |- <. ( ( Ack ` 0 ) ` 0 ) , ( ( Ack ` 0 ) ` 1 ) , ( ( Ack ` 0
      )
  ` 2 ) >. = <. 1 , 2 , 3 >. $=
    ( vn cc0 cack cfv cn0 cv c1 caddc co cmpt wceq c2 cotp c3 ackval0 oveq1
    eqtrdi wcel a1i fvmptd3 0p1e1 0nn0 1nn0 1p1e2 2nn0 2p1e3 oteq123d ax-mp
    3nn0 ) BCDZAEAFZGHIZJKZBUJDZGUJDZLUJDZMGLNMKAOZUMUNGUOLUPNUMABULGEUJEUQ
    UKBKULBGHIGUKBGHPUAQBERUMUBSGERUMUCSZTUMAGULLEUJEUQUKGKULGGHILUKGGHPUDQ
    URLERUMUESZTUMALULNEUJEUQUKLKULLGHINUKLGHPUFQUSNERUMUISTUGUH $.
  $}

  ${
    $( The Ackermann function at (1,0), (1,1), (1,2).  (Contributed by AV,
       4-May-2024.) $)
    ackval1012 $p |- <. ( ( Ack ` 1 ) ` 0 ) , ( ( Ack ` 1 ) ` 1 ) , ( ( Ack ` 1
      )
  ` 2 ) >. = <. 2 , 3 , 4 >. $=
    ( vn c1 cack cfv cn0 cv c2 caddc co cmpt wceq cc0 cotp c3 c4 oveq1 wcel
    eqtrdi a1i fvmptd3 ackval1 addlidi 0nn0 2nn0 1p2e3 1nn0 3nn0 2p2e4 4nn0
    2cn oteq123d ax-mp ) BCDZAEAFZGHIZJKZLUMDZBUMDZGUMDZMGNOMKAUAZUPUQGURNU
    SOUPALUOGEUMEUTUNLKUOLGHIGUNLGHPGUJUBRLEQUPUCSGEQUPUDSZTUPABUONEUMEUTUN
    BKUOBGHINUNBGHPUERBEQUPUFSNEQUPUGSTUPAGUOOEUMEUTUNGKUOGGHIOUNGGHPUHRVAO
    EQUPUISTUKUL $.
  $}

  ${
    $( The Ackermann function at (2,0), (2,1), (2,2).  (Contributed by AV,
       4-May-2024.) $)
    ackval2012 $p |- <. ( ( Ack ` 2 ) ` 0 ) , ( ( Ack ` 2 ) ` 1 ) , ( ( Ack ` 2
      )
  ` 2 ) >. = <. 3 , 5 , 7 >. $=
    ( vn c2 cfv cn0 cmul co c3 caddc cc0 c1 c5 c7 oveq2 oveq1d oveq1i eqtri
    wceq eqtrdi wcel a1i cack cmpt cotp ackval2 2t0e0 3cn addlidi 0nn0 3nn0
    cv fvmptd3 2t1e2 2cn 3p2e5 addcomli 1nn0 5nn0 2t2e4 4p3e7 2nn0 oteq123d
    c4 7nn0 ax-mp ) BUACZADBAUJZEFZGHFZUBQZIVECZJVECZBVECZUCGKLUCQAUDZVIVJG
    VKKVLLVIAIVHGDVEDVMVFIQZVHBIEFZGHFZGVNVGVOGHVFIBEMNVPIGHFGVOIGHUEOGUFUG
    PRIDSVIUHTGDSVIUITUKVIAJVHKDVEDVMVFJQZVHBJEFZGHFZKVQVGVRGHVFJBEMNVSBGHF
    KVRBGHULOGBKUFUMUNUOPRJDSVIUPTKDSVIUQTUKVIABVHLDVEDVMVFBQZVHBBEFZGHFZLV
    TVGWAGHVFBBEMNWBVBGHFLWAVBGHUROUSPRBDSVIUTTLDSVIVCTUKVAVD $.
  $}

  ${
    $d C n $.
    itcovalt2lem1.h1 $e |- F = ( n e. NN0 |-> ( ( 2 x. n ) + C ) ) $.
    $( Lemma 1 for ~ itcovalt2 : induction basis.  (Contributed by AV,
       5-May-2024.) $)
    itcovalt2lem1 $p |- ( C e. NN0 -> ( ( IterComp ` F ) ` 0 ) = ( n e. NN0 |->
      (
  ( ( n + C ) x. ( 2 ^ 0 ) ) - C ) ) ) $=
    ( cn0 wcel cc0 citco cfv cmpt caddc co c2 cmul cvv wa wceq nn0cnd eqtrd
    c1 cv cexp cmin wral nn0ex ovexd rgen itcoval0mpt mp1i simpr simpl 2nn0
    pm3.2i numexp0 a1i oveq2d nn0addcld mulridd mvrraddd eqcomd mpteq2dva )
    AEFZGCHIIZBEBUAZJZBEVDAKLZMGUBLZNLZAUCLZJEOFZMVDNLZAKLZOFZBEUDZPVCVEQVB
    VJVNUEVMBEVDEFZVKAKUFUGUMEVLBCOODUHUIVBBEVDVIVBVOPZVIVDVPVHVDAVPVDVBVOU
    JZRVPAVBVOUKZRVPVHVFTNLVFVPVGTVFNVGTQVPMULUNUOUPVPVFVPVFVPVDAVQVRUQRURS
    USUTVAS $.
  $}

  ${
    $d C n $.  $d C x $.  $d C y $.  $d F x $.  $d F y $.  $d I n $.
    $d I x $.  $d n x $.  $d n y $.  $d x y $.
    itcovalt2.h1 $e |- F = ( n e. NN0 |-> ( ( 2 x. n ) + C ) ) $.
    $( The value of the function that returns the n-th iterate of the
       "times 2 plus a constant" function with regard to composition.
       (Contributed by AV, 7-May-2024.) $)
    itcovalt2 $p |- ( ( I e. NN0 /\ C e. NN0 ) -> ( ( IterComp ` F ) ` I ) = (
      n
  e. NN0 |-> ( ( ( n + C ) x. ( 2 ^ I ) ) - C ) ) ) $=
    ( cn0 cfv co c2 cexp cmul cmin cmpt wceq cc0 fveq2 oveq2 oveq2d oveq1d
    wi vx.wal vy.tru wcel citco caddc mpteq2dv eqeq12d imbi2d itcovalt2lem1
    cv c1 wa pm2.27 adantl itcovalt2lem2 syld ex com23 nn0ind imp ) DFUCAFU
    CZDCUDGZGZBFBUJAUEHZIDJHZKHZALHZMZNZVAUAUJZVBGZBFVDIVJJHZKHZALHZMZNZTVA
    OVBGZBFVDIOJHZKHZALHZMZNZTVAUBUJZVBGZBFVDIWCJHZKHZALHZMZNZTZVAWCUKUEHZV
    BGZBFVDIWKJHZKHZALHZMZNZTVAVITUADUBVJONZVPWBVAWRVKVQVOWAVJOVBPWRBFVNVTW
    RVMVSALWRVLVRVDKVJOIJQRSUFUGUHVJWCNZVPWIVAWSVKWDVOWHVJWCVBPWSBFVNWGWSVM
    WFALWSVLWEVDKVJWCIJQRSUFUGUHVJWKNZVPWQVAWTVKWLVOWPVJWKVBPWTBFVNWOWTVMWN
    ALWTVLWMVDKVJWKIJQRSUFUGUHVJDNZVPVIVAXAVKVCVOVHVJDVBPXABFVNVGXAVMVFALXA
    VLVEVDKVJDIJQRSUFUGUHABCEUIWCFUCZVAWJWQXBVAWJWQTXBVAULWJWIWQVAWJWITXBVA
    WIUMUNUBABCEUOUPUQURUSUT $.
  $}

  ${
    $d i n $.
    $( The Ackermann function at 3.  (Contributed by AV, 7-May-2024.) $)
    ackval3 $p |- ( Ack ` 3 ) = ( n e. NN0 |-> ( ( 2 ^ ( n + 3 ) ) - 3 ) ) $=
    ( vi c3 cack cfv c2 c1 caddc co cn0 cv cmpt cexp cmin wcel wceq cmul c4
    oveq1d a1i citco df-3 fveq2i 2nn0 ackvalsuc1mpt ax-mp peano2nn0 ackval2
    3nn0 itcovalt2 sylancl fveq1d cvv eqidd oveq1 3cn ax1cn addcomli eqtrdi
    3p1e4 adantl 1nn0 ovexd fvmptd sq2 eqcomi 2cnd expaddd nn0cn 1cnd 2p1e3
    add12d oveq2i oveq2d 3eqtr2d 3eqtrd mpteq2ia 3eqtri ) CDEFGHIZDEZAJGAKZ
    GHIZFDEZUAEEZEZLZAJFWACHIZMIZCNIZLCVSDUBUCFJOZVTWFPUDAFUEUFAJWEWIWAJOZW
    EGBJBKZCHIZFWBMIZQIZCNIZLZERWNQIZCNIZWIWKGWDWQWKWBJOCJOWDWQPWAUGZUICBWC
    WBBUHUJUKULWKBGWPWSJWQUMWKWQUNWLGPZWPWSPWKXAWOWRCNXAWMRWNQXAWMGCHIRWLGC
    HUOCGRUPUQUTURUSSSVAGJOWKVBTWKWRCNVCVDWKWRWHCNWKWRFFMIZWNQIFFWBHIZMIWHW
    KRXBWNQRXBPWKXBRVEVFTSWKFFWBWKVGZWTWJWKUDTVHWKXCWGFMWKXCWAVSHIWGWKFWAGX
    DWAVIWKVJVLVSCWAHVKVMUSVNVOSVPVQVR $.
  $}

  ${
    $( The Ackermann function at (3,0), (3,1), (3,2).  (Contributed by AV,
       7-May-2024.) $)
    ackval3012 $p |- <. ( ( Ack ` 3 ) ` 0 ) , ( ( Ack ` 3 ) ` 1 ) , ( ( Ack ` 3
      )
  ` 2 ) >. = <. 5 , ; 1 3 , ; 2 9 >. $=
    ( vn c3 cfv cn0 c2 caddc co cexp cmin wceq cc0 c1 c5 cdc eqtrdi c8 wcel
    3cn a1i c4 cack cv cmpt cotp c9 ackval3 oveq1 addlidi oveq2d oveq1d cu2
    oveq1i 5cn 5p3e8 eqcomi mvrraddi eqtri 0nn0 5nn0 fvmptd3 ax1cn addcomli
    3p1e4 c6 2exp4 1nn0 3nn0 deccl nn0cni eqid 3p3e6 decaddi 2cn 3p2e5 2nn0
    2exp5 9nn0 2p1e3 9p3e12 decaddci oteq123d ax-mp ) BUACZADEAUBZBFGZHGZBI
    GZUCJZKWCCZLWCCZEWCCZUDMLBNZEUENZUDJAUFZWHWIMWJWLWKWMWHAKWGMDWCDWNWDKJZ
    WGEBHGZBIGZMWOWFWPBIWOWEBEHWOWEKBFGBWDKBFUGBRUHOUIUJWQPBIGMWPPBIUKULPMB
    UMRMBFGPUNUOUPUQOKDQWHURSMDQWHUSSUTWHALWGWLDWCDWNWDLJZWGETHGZBIGZWLWRWF
    WSBIWRWETEHWRWELBFGTWDLBFUGBLTRVAVCVBOUIUJWTLVDNZBIGWLWSXABIVEULXAWLBWL
    LBVFVGVHZVIRWLBFGXALBVDWLBVFVGVGWLVJVKVLUOUPUQOLDQWHVFSWLDQWHXBSUTWHAEW
    GWMDWCDWNWDEJZWGEMHGZBIGZWMXCWFXDBIXCWEMEHXCWEEBFGMWDEBFUGBEMRVMVNVBOUI
    UJXEBENZBIGWMXDXFBIVPULXFWMBWMEUEVOVQVHZVIRWMBFGXFEUEEBWMBVOVQVGWMVJVRV
    OVSVTUOUPUQOEDQWHVOSWMDQWHXGSUTWAWB $.
  $}

  ${
    $( The Ackermann function at (4,0).  (Contributed by AV,
       9-May-2024.) $)
    ackval40 $p |- ( ( Ack ` 4 ) ` 0 ) = ; 1 3 $=
    ( cc0 c4 cack cfv c3 c1 caddc co cdc df-4 fveq2i fveq1i wcel wceq ax-mp
    cn0 c2 cotp c5 fvex 3nn0 ackvalsuc0val ackval3012 otth simp2bi 3eqtri
    c9 ) ABCDZDAEFGHZCDZDZFECDZDZFEIZAUHUJBUICJKLEPMUKUMNUAEUBOAULDZUMQULDZ
    RSUNQUGIZRNZUMUNNZUCURUOSNUSUPUQNUOUMSUNUPUQAULTFULTQULTUDUEOUF $.
  $}

  ${
    $( The Ackermann function at (4,1).  (Contributed by AV,
       9-May-2024.) $)
    ackval41a $p |- ( ( Ack ` 4 ) ` 1 ) = ( ( 2 ^ ; 1 6 ) - 3 ) $=
    ( vn c1 c4 cack cfv cc0 caddc co c3 c2 c6 cdc cexp cmin fveq2i cn0 wcel
    wceq 3nn0 eqtri df-4 1e0p1 fveq12i ackvalsucsucval mp2an 3p1e4 ackval40
    0nn0 fveq1i 1nn0 deccl cv oveq1 oveq2d oveq1d eqid 3p3e6 decaddi oveq2i
    oveq1i eqtrdi ackval3 ovex fvmpt ax-mp ) BCDEZEFBGHZIBGHZDEZEZJBKLZMHZI
    NHZBVGVFVICVHDUAOUBUCVJFVIEZIDEZEZVMIPQFPQVJVPRSUHIFUDUEVPBILZVOEZVMVNV
    QVOVNFVFEVQFVIVFVHCDUFOUIUGTOVQPQVRVMRBIUJSUKAVQJAULZIGHZMHZINHZVMPVOVS
    VQRZWBJVQIGHZMHZINHVMWCWAWEINWCVTWDJMVSVQIGUMUNUOWEVLINWDVKJMBIKVQIUJSS
    VQUPUQURUSUTVAAVBVLINVCVDVETTT $.
  $}

  ${
    $( The Ackermann function at (4,2).  (Contributed by AV,
       9-May-2024.) $)
    ackval42 $p |- ( ( Ack ` 4 ) ` 2 ) = ( ( 2 ^ ; ; ; ; 6 5 5 3 6 ) - 3 ) $=
    ( vn c2 c4 cack cfv c1 caddc co c3 cdc cexp cmin fveq2i wcel wceq mp2an
    c6 cn0 cle wbr df-4 df-2 fveq12i 3nn0 1nn0 ackvalsucsucval 3p1e4 fveq1i
    c5 ackval41a eqtri cc 2cn deccl expcl 3cn wa cv cvv ackval3 oveq1 npcan
    6nn0 sylan9eqr oveq2d oveq1d 3re 4re 3lt4 ltleii sq2 breqtrri cr cuz cz
    2re 1le2 nn0zi 1nn 2nn0 c9 2lt9 declei 2z eluz1i mpbir2an leexp2a mp3an
    9re 4nn0 eqeltri nn0rei nn0expcli letri wb nn0sub mpbi a1i ovexd 2exp16
    fvmptd2 oveq2i oveq1i 3eqtri ) BCDEZEFFGHZIFGHZDEZEZFXHEZIDEZEZBQUIJUIJ
    IJQJZKHZILHZBXFXEXHCXGDUAMUBUCIRNZFRNXIXLOUDUEIFUFPXLBFQJZKHZILHZXKEZBX
    RKHZILHZXOXJXSXKXJFXEEXSFXHXEXGCDUGMUHUJUKMXRULNZIULNZXTYBOBULNXQRNYCUM
    FQUEVCUNZBXQUOPUPYCYDUQZAXSBAURZIGHZKHZILHYBRXKUSAUTYFYGXSOZUQZYIYAILYK
    YHXRBKYJYFYHXSIGHXRYGXSIGVAXRIVBVDVEVFXSRNZYFIXRSTZYLIBBKHZSTYNXRSTZYMI
    CYNSICVGVHVIVJVKVLBVMNFBSTXQBVNENZYOVPVQYPXQVONBXQSTXQYEVRFQBVSVCVTBWAV
    PWIWBVJWCBXQWDWEWFBBXQWGWHIYNXRVGYNYNCRVKWJWKWLXRBXQVTYEWMZWLWNPXPXRRNY
    MYLWOUDYQIXRWPPWQWRYFYAILWSXAPYAXNILXRXMBKWTXBXCXDXD $.
  $}

  ${
    $( The Ackermann function at (4,2), expressed with powers of 2.
       (Contributed by AV, 9-May-2024.) $)
    ackval42a $p |- ( ( Ack ` 4 ) ` 2 ) = ( ( 2 ^ ( 2 ^ ( 2 ^ ( 2 ^ 2 ) ) ) ) -
      3
  ) $=
    ( c2 c4 cack cfv c6 c5 cdc c3 cexp co cmin ackval42 c1 sq2 oveq2i 2exp4
    eqtri 2exp16 eqtr2i oveq1i ) ABCDDAEFGFGHGEGZIJZHKJAAAAAIJZIJZIJZIJZHKJ
    LUBUFHKUAUEAIUEAMEGZIJUAUDUGAIUDABIJUGUCBAINOPQORSOTQ $.
  $}

  ${
    $( The Ackermann function at (4,1).  (Contributed by AV,
       9-May-2024.) $)
    ackval41 $p |- ( ( Ack ` 4 ) ` 1 ) = ; ; ; ; 6 5 5 3 3 $=
    ( c1 c4 cack cfv c2 c6 cdc cexp co c3 cmin c5 ackval41a 6nn0 5nn0 deccl
    3nn0 2exp16 3p1e4 3cn eqid decsuc gbpart6 mvrraddi decsubi eqtri ) ABCD
    DEAFGHIZJKIFLGZLGZJGZJGMUJFJUIBGUGJUIJUHLFLNOPOPZQPNQRUIJBUJUKQSUJUAUBF
    JJTTUCUDUEUF $.
  $}

  ${
    $( The Ackermann function at (5,0).  (Contributed by AV,
       9-May-2024.) $)
    ackval50 $p |- ( ( Ack ` 5 ) ` 0 ) = ; ; ; ; 6 5 5 3 3 $=
    ( cc0 c5 cack cfv c4 c1 caddc co c6 cdc c3 df-5 fveq2i fveq1i wcel wceq
    cn0 4nn0 ackvalsuc0val ax-mp ackval41 3eqtri ) ABCDZDAEFGHZCDZDZFECDDZI
    BJBJKJKJAUCUEBUDCLMNEQOUFUGPRESTUAUB $.
  $}

