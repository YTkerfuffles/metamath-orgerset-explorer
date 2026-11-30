$( REPORT CASE: intentionally unsafe proposed definition.
   The original set.mm database is not asserted inconsistent.
   Only the added zz-df-foo axiom is under test.
   Original logical proof dependencies were extracted without altering
   assertions, proofs, hypotheses, scopes, or DV declarations.
   Unused original logical assertions and source comments were removed.
   Original syntax axioms and declarations are retained.
   See REPORT.txt for source provenance and reproduction commands. $)
$c ( $.
$c ) $.
$c -> $.
$c -. $.
$c wff $.
$c |- $.
$c & $.
$c => $.
$v ph $.
$v ps $.
$v ch $.
$v th $.
$v ta $.
$v et $.
$v ze $.
$v si $.
$v rh $.
$v mu $.
$v la $.
$v ka $.
wph $f wff ph $.
wps $f wff ps $.
wch $f wff ch $.
wth $f wff th $.
wta $f wff ta $.
wet $f wff et $.
wze $f wff ze $.
wsi $f wff si $.
wrh $f wff rh $.
wmu $f wff mu $.
wla $f wff la $.
wka $f wff ka $.
${
idi.1 $e |- ph $.
$}
${
a1ii.1 $e |- ph $.
a1ii.2 $e |- ps $.
$}
wn $a wff -. ph $.
wi $a wff ( ph -> ps ) $.
${
min $e |- ph $.
maj $e |- ( ph -> ps ) $.
ax-mp $a |- ps $.
$}
ax-1 $a |- ( ph -> ( ps -> ph ) ) $.
ax-2 $a |- ( ( ph -> ( ps -> ch ) ) -> ( ( ph -> ps ) -> ( ph -> ch ) ) ) $.
ax-3 $a |- ( ( -. ph -> -. ps ) -> ( ps -> ph ) ) $.
${
mp2.1 $e |- ph $.
mp2.2 $e |- ps $.
mp2.3 $e |- ( ph -> ( ps -> ch ) ) $.
mp2 $p |- ch $= ( wi ax-mp ) BCEABCGDFHH $.
$}
${
mp2b.1 $e |- ph $.
mp2b.2 $e |- ( ph -> ps ) $.
mp2b.3 $e |- ( ps -> ch ) $.
$}
${
a1i.1 $e |- ph $.
a1i $p |- ( ps -> ph ) $= ( wi ax-1 ax-mp ) ABADCABEF $.
$}
${
2a1i.1 $e |- ph $.
$}
${
mp1i.1 $e |- ph $.
mp1i.2 $e |- ( ph -> ps ) $.
$}
${
a2i.1 $e |- ( ph -> ( ps -> ch ) ) $.
a2i $p |- ( ( ph -> ps ) -> ( ph -> ch ) ) $= ( wi ax-2 ax-mp ) ABCEEABEACEEDABCFG $.
$}
${
mpd.1 $e |- ( ph -> ps ) $.
mpd.2 $e |- ( ph -> ( ps -> ch ) ) $.
mpd $p |- ( ph -> ch ) $= ( wi a2i ax-mp ) ABFACFDABCEGH $.
$}
${
imim2i.1 $e |- ( ph -> ps ) $.
imim2i $p |- ( ( ch -> ph ) -> ( ch -> ps ) ) $= ( wi a1i a2i ) CABABECDFG $.
$}
${
syl.1 $e |- ( ph -> ps ) $.
syl.2 $e |- ( ps -> ch ) $.
syl $p |- ( ph -> ch ) $= ( wi a1i mpd ) ABCDBCFAEGH $.
$}
${
3syl.1 $e |- ( ph -> ps ) $.
3syl.2 $e |- ( ps -> ch ) $.
3syl.3 $e |- ( ch -> th ) $.
$}
${
4syl.1 $e |- ( ph -> ps ) $.
4syl.2 $e |- ( ps -> ch ) $.
4syl.3 $e |- ( ch -> th ) $.
4syl.4 $e |- ( th -> ta ) $.
$}
${
mpi.1 $e |- ps $.
mpi.2 $e |- ( ph -> ( ps -> ch ) ) $.
mpi $p |- ( ph -> ch ) $= ( a1i mpd ) ABCBADFEG $.
$}
${
mpisyl.1 $e |- ( ph -> ps ) $.
mpisyl.2 $e |- ch $.
mpisyl.3 $e |- ( ps -> ( ch -> th ) ) $.
$}
id $p |- ( ph -> ph ) $= ( wi ax-1 mpd ) AAABZAAACAECD $.
idd $p |- ( ph -> ( ps -> ps ) ) $= ( wi id a1i ) BBCABDE $.
${
a1d.1 $e |- ( ph -> ps ) $.
a1d $p |- ( ph -> ( ch -> ps ) ) $= ( wi ax-1 syl ) ABCBEDBCFG $.
$}
${
2a1d.1 $e |- ( ph -> ps ) $.
$}
${
a1i13.1 $e |- ( ps -> th ) $.
$}
${
a2d.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
a2d $p |- ( ph -> ( ( ps -> ch ) -> ( ps -> th ) ) ) $= ( wi ax-2 syl ) ABCDFFBCFBDFFEBCDGH $.
$}
${
sylcom.1 $e |- ( ph -> ( ps -> ch ) ) $.
sylcom.2 $e |- ( ps -> ( ch -> th ) ) $.
sylcom $p |- ( ph -> ( ps -> th ) ) $= ( wi a2i syl ) ABCGBDGEBCDFHI $.
$}
${
syl5com.1 $e |- ( ph -> ps ) $.
syl5com.2 $e |- ( ch -> ( ps -> th ) ) $.
syl5com $p |- ( ph -> ( ch -> th ) ) $= ( a1d sylcom ) ACBDABCEGFH $.
$}
${
com12.1 $e |- ( ph -> ( ps -> ch ) ) $.
com12 $p |- ( ps -> ( ph -> ch ) ) $= ( id syl5com ) BBACBEDF $.
$}
${
syl11.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl11.2 $e |- ( th -> ph ) $.
$}
${
syl5.1 $e |- ( ph -> ps ) $.
syl5.2 $e |- ( ch -> ( ps -> th ) ) $.
syl5 $p |- ( ch -> ( ph -> th ) ) $= ( syl5com com12 ) ACDABCDEFGH $.
$}
${
syl6.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl6.2 $e |- ( ch -> th ) $.
syl6 $p |- ( ph -> ( ps -> th ) ) $= ( wi a1i sylcom ) ABCDECDGBFHI $.
$}
${
syl56.1 $e |- ( ph -> ps ) $.
syl56.2 $e |- ( ch -> ( ps -> th ) ) $.
syl56.3 $e |- ( th -> ta ) $.
$}
${
syl6com.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl6com.2 $e |- ( ch -> th ) $.
$}
${
mpcom.1 $e |- ( ps -> ph ) $.
mpcom.2 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
syli.1 $e |- ( ps -> ( ph -> ch ) ) $.
syli.2 $e |- ( ch -> ( ph -> th ) ) $.
$}
${
syl2im.1 $e |- ( ph -> ps ) $.
syl2im.2 $e |- ( ch -> th ) $.
syl2im.3 $e |- ( ps -> ( th -> ta ) ) $.
syl2im $p |- ( ph -> ( ch -> ta ) ) $= ( wi syl5 syl ) ABCEIFCDBEGHJK $.
syl2imc $p |- ( ch -> ( ph -> ta ) ) $= ( syl2im com12 ) ACEABCDEFGHIJ $.
$}
pm2.27 $p |- ( ph -> ( ( ph -> ps ) -> ps ) ) $= ( wi id com12 ) ABCZABFDE $.
${
mpdd.1 $e |- ( ph -> ( ps -> ch ) ) $.
mpdd.2 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
mpdd $p |- ( ph -> ( ps -> th ) ) $= ( wi a2d mpd ) ABCGBDGEABCDFHI $.
$}
${
mpid.1 $e |- ( ph -> ch ) $.
mpid.2 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
$}
${
mpdi.1 $e |- ( ps -> ch ) $.
mpdi.2 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
$}
${
mpii.1 $e |- ch $.
mpii.2 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
$}
${
syld.1 $e |- ( ph -> ( ps -> ch ) ) $.
syld.2 $e |- ( ph -> ( ch -> th ) ) $.
syld $p |- ( ph -> ( ps -> th ) ) $= ( wi a1d mpdd ) ABCDEACDGBFHI $.
$}
${
mp2d.1 $e |- ( ph -> ps ) $.
mp2d.2 $e |- ( ph -> ch ) $.
mp2d.3 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
$}
${
a1dd.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
2a1dd.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
pm2.43i.1 $e |- ( ph -> ( ph -> ps ) ) $.
pm2.43i $p |- ( ph -> ps ) $= ( id mpd ) AABADCE $.
$}
${
pm2.43d.1 $e |- ( ph -> ( ps -> ( ps -> ch ) ) ) $.
$}
${
pm2.43a.1 $e |- ( ps -> ( ph -> ( ps -> ch ) ) ) $.
$}
${
pm2.43b.1 $e |- ( ps -> ( ph -> ( ps -> ch ) ) ) $.
$}
${
imim2d.1 $e |- ( ph -> ( ps -> ch ) ) $.
imim2d $p |- ( ph -> ( ( th -> ps ) -> ( th -> ch ) ) ) $= ( wi a1d a2d ) ADBCABCFDEGH $.
$}
imim2 $p |- ( ( ph -> ps ) -> ( ( ch -> ph ) -> ( ch -> ps ) ) ) $= ( wi id imim2d ) ABDZABCGEF $.
${
embantd.1 $e |- ( ph -> ps ) $.
embantd.2 $e |- ( ph -> ( ch -> th ) ) $.
$}
${
3syld.1 $e |- ( ph -> ( ps -> ch ) ) $.
3syld.2 $e |- ( ph -> ( ch -> th ) ) $.
3syld.3 $e |- ( ph -> ( th -> ta ) ) $.
$}
${
sylsyld.1 $e |- ( ph -> ps ) $.
sylsyld.2 $e |- ( ph -> ( ch -> th ) ) $.
sylsyld.3 $e |- ( ps -> ( th -> ta ) ) $.
$}
${
imim12i.1 $e |- ( ph -> ps ) $.
imim12i.2 $e |- ( ch -> th ) $.
$}
${
imim1i.1 $e |- ( ph -> ps ) $.
$}
${
imim3i.1 $e |- ( ph -> ( ps -> ch ) ) $.
imim3i $p |- ( ( th -> ph ) -> ( ( th -> ps ) -> ( th -> ch ) ) ) $= ( wi imim2i a2d ) DAFDBCABCFDEGH $.
$}
${
sylc.1 $e |- ( ph -> ps ) $.
sylc.2 $e |- ( ph -> ch ) $.
sylc.3 $e |- ( ps -> ( ch -> th ) ) $.
sylc $p |- ( ph -> th ) $= ( syl2im pm2.43i ) ADABACDEFGHI $.
$}
${
syl3c.1 $e |- ( ph -> ps ) $.
syl3c.2 $e |- ( ph -> ch ) $.
syl3c.3 $e |- ( ph -> th ) $.
syl3c.4 $e |- ( ps -> ( ch -> ( th -> ta ) ) ) $.
$}
${
syl6mpi.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl6mpi.2 $e |- th $.
syl6mpi.3 $e |- ( ch -> ( th -> ta ) ) $.
$}
${
mpsyl.1 $e |- ph $.
mpsyl.2 $e |- ( ps -> ch ) $.
mpsyl.3 $e |- ( ph -> ( ch -> th ) ) $.
mpsyl $p |- ( ps -> th ) $= ( a1i sylc ) BACDABEHFGI $.
$}
${
mpsylsyld.1 $e |- ph $.
mpsylsyld.2 $e |- ( ps -> ( ch -> th ) ) $.
mpsylsyld.3 $e |- ( ph -> ( th -> ta ) ) $.
$}
${
syl6c.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl6c.2 $e |- ( ph -> ( ps -> th ) ) $.
syl6c.3 $e |- ( ch -> ( th -> ta ) ) $.
syl6c $p |- ( ph -> ( ps -> ta ) ) $= ( wi syl6 mpdd ) ABDEGABCDEIFHJK $.
$}
${
syl6ci.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl6ci.2 $e |- ( ph -> th ) $.
syl6ci.3 $e |- ( ch -> ( th -> ta ) ) $.
$}
${
syldd.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
syldd.2 $e |- ( ph -> ( ps -> ( th -> ta ) ) ) $.
syldd $p |- ( ph -> ( ps -> ( ch -> ta ) ) ) $= ( wi imim2 syl6c ) ABDEHCDHCEHGFDECIJ $.
$}
${
syl5d.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl5d.2 $e |- ( ph -> ( th -> ( ch -> ta ) ) ) $.
syl5d $p |- ( ph -> ( th -> ( ps -> ta ) ) ) $= ( wi a1d syldd ) ADBCEABCHDFIGJ $.
$}
${
syl7.1 $e |- ( ph -> ps ) $.
syl7.2 $e |- ( ch -> ( th -> ( ps -> ta ) ) ) $.
$}
${
syl6d.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
syl6d.2 $e |- ( ph -> ( th -> ta ) ) $.
$}
${
syl8.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
syl8.2 $e |- ( th -> ta ) $.
$}
${
syl9.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl9.2 $e |- ( th -> ( ch -> ta ) ) $.
syl9 $p |- ( ph -> ( th -> ( ps -> ta ) ) ) $= ( wi a1i syl5d ) ABCDEFDCEHHAGIJ $.
$}
${
syl9r.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl9r.2 $e |- ( th -> ( ch -> ta ) ) $.
$}
${
syl10.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl10.2 $e |- ( ph -> ( ps -> ( th -> ta ) ) ) $.
syl10.3 $e |- ( ch -> ( ta -> et ) ) $.
$}
${
a1ddd.1 $e |- ( ph -> ( ps -> ( ch -> ta ) ) ) $.
$}
${
imim12d.1 $e |- ( ph -> ( ps -> ch ) ) $.
imim12d.2 $e |- ( ph -> ( th -> ta ) ) $.
imim12d $p |- ( ph -> ( ( ch -> th ) -> ( ps -> ta ) ) ) $= ( wi imim2d syl5d ) ABCCDHEFADECGIJ $.
$}
${
imim1d.1 $e |- ( ph -> ( ps -> ch ) ) $.
imim1d $p |- ( ph -> ( ( ch -> th ) -> ( ps -> th ) ) ) $= ( idd imim12d ) ABCDDEADFG $.
$}
${
com3.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
com23 $p |- ( ph -> ( ch -> ( ps -> th ) ) ) $= ( wi pm2.27 syl9 ) ABCDFCDECDGH $.
com3r $p |- ( ch -> ( ph -> ( ps -> th ) ) ) $= ( wi com23 com12 ) ACBDFABCDEGH $.
com3l $p |- ( ps -> ( ch -> ( ph -> th ) ) ) $= ( com3r ) CABDABCDEFF $.
$}
${
com4.1 $e |- ( ph -> ( ps -> ( ch -> ( th -> ta ) ) ) ) $.
$}
${
com5.1 $e |- ( ph -> ( ps -> ( ch -> ( th -> ( ta -> et ) ) ) ) ) $.
$}
${
jarri.1 $e |- ( ( ph -> ps ) -> ch ) $.
$}
${
pm2.86d.1 $e |- ( ph -> ( ( ps -> ch ) -> ( ps -> th ) ) ) $.
pm2.86d $p |- ( ph -> ( ps -> ( ch -> th ) ) ) $= ( wi ax-1 syl5 com23 ) ACBDCBCFABDFCBGEHI $.
$}
${
pm2.86i.1 $e |- ( ( ph -> ps ) -> ( ph -> ch ) ) $.
$}
con4 $p |- ( ( -. ph -> -. ps ) -> ( ps -> ph ) ) $= ( ax-3 ) ABC $.
${
con4i.1 $e |- ( -. ph -> -. ps ) $.
con4i $p |- ( ps -> ph ) $= ( wn wi con4 ax-mp ) ADBDEBAECABFG $.
$}
${
con4d.1 $e |- ( ph -> ( -. ps -> -. ch ) ) $.
con4d $p |- ( ph -> ( ch -> ps ) ) $= ( wn wi con4 syl ) ABECEFCBFDBCGH $.
$}
${
mt4.1 $e |- ph $.
mt4.2 $e |- ( -. ps -> -. ph ) $.
mt4 $p |- ps $= ( con4i ax-mp ) ABCBADEF $.
$}
${
mt4d.1 $e |- ( ph -> ps ) $.
mt4d.2 $e |- ( ph -> ( -. ch -> -. ps ) ) $.
mt4d $p |- ( ph -> ch ) $= ( con4d mpd ) ABCDACBEFG $.
$}
${
mt4i.1 $e |- ch $.
mt4i.2 $e |- ( ph -> ( -. ps -> -. ch ) ) $.
$}
${
pm2.21i.1 $e |- -. ph $.
pm2.21i $p |- ( ph -> ps ) $= ( wn a1i con4i ) BAADBDCEF $.
$}
${
pm2.24ii.1 $e |- ph $.
pm2.24ii.2 $e |- -. ph $.
$}
${
pm2.21d.1 $e |- ( ph -> -. ps ) $.
pm2.21d $p |- ( ph -> ( ps -> ch ) ) $= ( wn a1d con4d ) ACBABECEDFG $.
$}
${
pm2.21ddALT.1 $e |- ( ph -> ps ) $.
pm2.21ddALT.2 $e |- ( ph -> -. ps ) $.
$}
pm2.21 $p |- ( -. ph -> ( ph -> ps ) ) $= ( wn id pm2.21d ) ACZABFDE $.
${
jarli.1 $e |- ( ( ph -> ps ) -> ch ) $.
jarli $p |- ( -. ph -> ch ) $= ( wn wi pm2.21 syl ) AEABFCABGDH $.
$}
${
pm2.18d.1 $e |- ( ph -> ( -. ps -> ps ) ) $.
pm2.18d $p |- ( ph -> ps ) $= ( id wn pm2.21 sylcom mt4d ) AABADABEBAEZCBIFGH $.
$}
pm2.18 $p |- ( ( -. ph -> ph ) -> ph ) $= ( wn wi id pm2.18d ) ABACZAFDE $.
${
pm2.18i.1 $e |- ( -. ph -> ph ) $.
pm2.18i $p |- ph $= ( wn wi pm2.18 ax-mp ) ACADABAEF $.
$}
notnotr $p |- ( -. -. ph -> ph ) $= ( wn pm2.18 jarli ) ABAAACD $.
${
notnotri.1 $e |- -. -. ph $.
notnotri $p |- ph $= ( wn pm2.21i mt4 ) ACZCZABFGCBDE $.
$}
${
notnotrd.1 $e |- ( ph -> -. -. ps ) $.
$}
${
con2d.1 $e |- ( ph -> ( ps -> -. ch ) ) $.
con2d $p |- ( ph -> ( ch -> -. ps ) ) $= ( wn notnotr syl5 con4d ) ABEZCIEBACEBFDGH $.
$}
${
mt2d.1 $e |- ( ph -> ch ) $.
mt2d.2 $e |- ( ph -> ( ps -> -. ch ) ) $.
mt2d $p |- ( ph -> -. ps ) $= ( wn con2d mpd ) ACBFDABCEGH $.
$}
${
mt2i.1 $e |- ch $.
mt2i.2 $e |- ( ph -> ( ps -> -. ch ) ) $.
$}
${
nsyl3.1 $e |- ( ph -> -. ps ) $.
nsyl3.2 $e |- ( ch -> ps ) $.
nsyl3 $p |- ( ch -> -. ph ) $= ( wn wi a1i mt2d ) CABEABFGCDHI $.
$}
${
con2i.a $e |- ( ph -> -. ps ) $.
con2i $p |- ( ps -> -. ph ) $= ( id nsyl3 ) ABBCBDE $.
$}
${
nsyl.1 $e |- ( ph -> -. ps ) $.
nsyl.2 $e |- ( ch -> ps ) $.
$}
${
nsyl2.1 $e |- ( ph -> -. ps ) $.
nsyl2.2 $e |- ( -. ch -> ps ) $.
nsyl2 $p |- ( ph -> ch ) $= ( wn nsyl3 con4i ) CAABCFDEGH $.
$}
notnot $p |- ( ph -> -. -. ph ) $= ( wn id con2i ) ABZAECD $.
${
notnoti.1 $e |- ph $.
notnoti $p |- -. -. ph $= ( wn notnot ax-mp ) AACCBADE $.
$}
${
notnotd.1 $e |- ( ph -> ps ) $.
$}
${
con1d.1 $e |- ( ph -> ( -. ps -> ch ) ) $.
con1d $p |- ( ph -> ( -. ch -> ps ) ) $= ( wn notnot syl6 con4d ) ABCEZABECIEDCFGH $.
$}
con1 $p |- ( ( -. ph -> ps ) -> ( -. ps -> ph ) ) $= ( wn wi id con1d ) ACBDZABGEF $.
${
con1i.1 $e |- ( -. ph -> ps ) $.
con1i $p |- ( -. ps -> ph ) $= ( wn id nsyl2 ) BDZBAGECF $.
$}
${
mt3d.1 $e |- ( ph -> -. ch ) $.
mt3d.2 $e |- ( ph -> ( -. ps -> ch ) ) $.
$}
${
mt3i.1 $e |- -. ch $.
mt3i.2 $e |- ( ph -> ( -. ps -> ch ) ) $.
$}
${
pm2.24i.1 $e |- ph $.
$}
${
pm2.24d.1 $e |- ( ph -> ps ) $.
$}
${
con3d.1 $e |- ( ph -> ( ps -> ch ) ) $.
con3d $p |- ( ph -> ( -. ch -> -. ps ) ) $= ( wn notnotr syl5 con1d ) ABEZCIEBACBFDGH $.
$}
${
con3i.a $e |- ( ph -> ps ) $.
$}
${
con3rr3.1 $e |- ( ph -> ( ps -> ch ) ) $.
con3rr3 $p |- ( -. ch -> ( ph -> -. ps ) ) $= ( wn con3d com12 ) ACEBEABCDFG $.
$}
${
nsyld.1 $e |- ( ph -> ( ps -> -. ch ) ) $.
nsyld.2 $e |- ( ph -> ( ta -> ch ) ) $.
$}
${
nsyli.1 $e |- ( ph -> ( ps -> ch ) ) $.
nsyli.2 $e |- ( th -> -. ch ) $.
$}
${
nsyl4.1 $e |- ( ph -> ps ) $.
nsyl4.2 $e |- ( -. ph -> ch ) $.
nsyl4 $p |- ( -. ch -> ps ) $= ( wn con1i syl ) CFABACEGDH $.
$}
pm3.2im $p |- ( ph -> ( ps -> -. ( ph -> -. ps ) ) ) $= ( wn wi pm2.27 con2d ) AABCZDBAGEF $.
${
jc.1 $e |- ( ph -> ps ) $.
jc.2 $e |- ( ph -> ch ) $.
$}
${
jcnd.1 $e |- ( ph -> ps ) $.
jcnd.2 $e |- ( ph -> -. ch ) $.
$}
${
impi.1 $e |- ( ph -> ( ps -> ch ) ) $.
impi $p |- ( -. ( ph -> -. ps ) -> ch ) $= ( wn wi con3rr3 con1i ) CABEFABCDGH $.
$}
${
expi.1 $e |- ( -. ( ph -> -. ps ) -> ch ) $.
expi $p |- ( ph -> ( ps -> ch ) ) $= ( wn wi pm3.2im syl6 ) ABABEFECABGDH $.
$}
simprim $p |- ( -. ( ph -> -. ps ) -> ps ) $= ( idd impi ) ABBABCD $.
simplim $p |- ( -. ( ph -> ps ) -> ph ) $= ( wi pm2.21 con1i ) AABCABDE $.
${
pm2.61d.1 $e |- ( ph -> ( ps -> ch ) ) $.
pm2.61d.2 $e |- ( ph -> ( -. ps -> ch ) ) $.
pm2.61d $p |- ( ph -> ch ) $= ( wn con1d syld pm2.18d ) ACACFBCABCEGDHI $.
$}
${
pm2.61d1.1 $e |- ( ph -> ( ps -> ch ) ) $.
pm2.61d1.2 $e |- ( -. ps -> ch ) $.
pm2.61d1 $p |- ( ph -> ch ) $= ( wn wi a1i pm2.61d ) ABCDBFCGAEHI $.
$}
${
pm2.61d2.1 $e |- ( ph -> ( -. ps -> ch ) ) $.
pm2.61d2.2 $e |- ( ps -> ch ) $.
$}
${
pm2.61i.1 $e |- ( ph -> ps ) $.
pm2.61i.2 $e |- ( -. ph -> ps ) $.
pm2.61i $p |- ps $= ( nsyl4 pm2.18i ) BABBCDEF $.
$}
${
pm2.61ii.1 $e |- ( -. ph -> ( -. ps -> ch ) ) $.
pm2.61ii.2 $e |- ( ph -> ch ) $.
pm2.61ii.3 $e |- ( ps -> ch ) $.
$}
${
pm2.61nii.1 $e |- ( ph -> ( ps -> ch ) ) $.
pm2.61nii.2 $e |- ( -. ph -> ch ) $.
pm2.61nii.3 $e |- ( -. ps -> ch ) $.
$}
${
pm2.61iii.1 $e |- ( -. ph -> ( -. ps -> ( -. ch -> th ) ) ) $.
pm2.61iii.2 $e |- ( ph -> th ) $.
pm2.61iii.3 $e |- ( ps -> th ) $.
pm2.61iii.4 $e |- ( ch -> th ) $.
$}
${
ja.1 $e |- ( -. ph -> ch ) $.
ja.2 $e |- ( ps -> ch ) $.
ja $p |- ( ( ph -> ps ) -> ch ) $= ( wi imim2i pm2.61d1 ) ABFACBCAEGDH $.
$}
${
jad.1 $e |- ( ph -> ( -. ps -> th ) ) $.
jad.2 $e |- ( ph -> ( ch -> th ) ) $.
$}
pm2.01 $p |- ( ( ph -> -. ph ) -> -. ph ) $= ( wn id ja ) AABZEECZFD $.
${
pm2.01i.1 $e |- ( ph -> -. ph ) $.
pm2.01i $p |- -. ph $= ( wn wi pm2.01 ax-mp ) AACZDGBAEF $.
$}
${
pm2.01d.1 $e |- ( ph -> ( ps -> -. ps ) ) $.
$}
${
pm2.65i.1 $e |- ( ph -> ps ) $.
pm2.65i.2 $e |- ( ph -> -. ps ) $.
pm2.65i $p |- -. ph $= ( nsyl3 pm2.01i ) AABADCEF $.
$}
${
pm2.21dd.1 $e |- ( ph -> ps ) $.
pm2.21dd.2 $e |- ( ph -> -. ps ) $.
$}
${
pm2.65d.1 $e |- ( ph -> ( ps -> ch ) ) $.
pm2.65d.2 $e |- ( ph -> ( ps -> -. ch ) ) $.
$}
${
mto.1 $e |- -. ps $.
mto.2 $e |- ( ph -> ps ) $.
mto $p |- -. ph $= ( wn a1i pm2.65i ) ABDBEACFG $.
$}
${
mtod.1 $e |- ( ph -> -. ch ) $.
mtod.2 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
mtoi.1 $e |- -. ch $.
mtoi.2 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
mt2.1 $e |- ps $.
mt2.2 $e |- ( ph -> -. ps ) $.
$}
${
mt3.1 $e |- -. ps $.
mt3.2 $e |- ( -. ph -> ps ) $.
mt3 $p |- ph $= ( wn mto notnotri ) AAEBCDFG $.
$}
$c <-> $.
wb $a wff ( ph <-> ps ) $.
df-bi $a |- -. ( ( ( ph <-> ps ) -> -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) ) -> -. ( -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) -> ( ph <-> ps ) ) ) $.
impbi $p |- ( ( ph -> ps ) -> ( ( ps -> ph ) -> ( ph <-> ps ) ) ) $= ( wi wb wn df-bi simprim ax-mp expi ) ABCZBACZABDZLJKECEZCZMLCZECEOABFNOGHI $.
${
impbii.1 $e |- ( ph -> ps ) $.
impbii.2 $e |- ( ps -> ph ) $.
impbii $p |- ( ph <-> ps ) $= ( wi wb impbi mp2 ) ABEBAEABFCDABGH $.
$}
${
impbidd.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
impbidd.2 $e |- ( ph -> ( ps -> ( th -> ch ) ) ) $.
impbidd $p |- ( ph -> ( ps -> ( ch <-> th ) ) ) $= ( wi wb impbi syl6c ) ABCDGDCGCDHEFCDIJ $.
$}
${
impbid21d.1 $e |- ( ps -> ( ch -> th ) ) $.
impbid21d.2 $e |- ( ph -> ( th -> ch ) ) $.
impbid21d $p |- ( ph -> ( ps -> ( ch <-> th ) ) ) $= ( wi wb impbi syl2imc ) BCDGADCGCDHEFCDIJ $.
$}
${
impbid.1 $e |- ( ph -> ( ps -> ch ) ) $.
impbid.2 $e |- ( ph -> ( ch -> ps ) ) $.
impbid $p |- ( ph -> ( ps <-> ch ) ) $= ( wb impbid21d pm2.43i ) ABCFAABCDEGH $.
$}
dfbi1 $p |- ( ( ph <-> ps ) <-> -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) ) $= ( wb wi wn df-bi impbi con3rr3 mt3 ) ABCZABDBADEDEZCZJKDZKJDZEDABFMNLJKGHI $.
biimp $p |- ( ( ph <-> ps ) -> ( ph -> ps ) ) $= ( wb wi wn df-bi simplim ax-mp syl ) ABCZABDZBADEZDEZKJMDZMJDEZDENABFNOGHKL GI $.
${
biimpi.1 $e |- ( ph <-> ps ) $.
biimpi $p |- ( ph -> ps ) $= ( wb wi biimp ax-mp ) ABDABECABFG $.
$}
${
sylbi.1 $e |- ( ph <-> ps ) $.
sylbi.2 $e |- ( ps -> ch ) $.
sylbi $p |- ( ph -> ch ) $= ( biimpi syl ) ABCABDFEG $.
$}
${
sylib.1 $e |- ( ph -> ps ) $.
sylib.2 $e |- ( ps <-> ch ) $.
sylib $p |- ( ph -> ch ) $= ( biimpi syl ) ABCDBCEFG $.
$}
${
sylbb.1 $e |- ( ph <-> ps ) $.
sylbb.2 $e |- ( ps <-> ch ) $.
sylbb $p |- ( ph -> ch ) $= ( biimpi sylbi ) ABCDBCEFG $.
$}
biimpr $p |- ( ( ph <-> ps ) -> ( ps -> ph ) ) $= ( wb wi wn dfbi1 simprim sylbi ) ABCABDZBADZEDEJABFIJGH $.
bicom1 $p |- ( ( ph <-> ps ) -> ( ps <-> ph ) ) $= ( wb biimpr biimp impbid ) ABCBAABDABEF $.
bicom $p |- ( ( ph <-> ps ) <-> ( ps <-> ph ) ) $= ( wb bicom1 impbii ) ABCBACABDBADE $.
${
bicomd.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bicomd $p |- ( ph -> ( ch <-> ps ) ) $= ( wb bicom sylib ) ABCECBEDBCFG $.
$}
${
bicomi.1 $e |- ( ph <-> ps ) $.
bicomi $p |- ( ps <-> ph ) $= ( wb bicom1 ax-mp ) ABDBADCABEF $.
$}
${
impbid1.1 $e |- ( ph -> ( ps -> ch ) ) $.
impbid1.2 $e |- ( ch -> ps ) $.
impbid1 $p |- ( ph -> ( ps <-> ch ) ) $= ( wi a1i impbid ) ABCDCBFAEGH $.
$}
${
impbid2.1 $e |- ( ps -> ch ) $.
impbid2.2 $e |- ( ph -> ( ch -> ps ) ) $.
$}
${
impcon4bid.1 $e |- ( ph -> ( ps -> ch ) ) $.
impcon4bid.2 $e |- ( ph -> ( -. ps -> -. ch ) ) $.
impcon4bid $p |- ( ph -> ( ps <-> ch ) ) $= ( con4d impbid ) ABCDABCEFG $.
$}
${
biimpri.1 $e |- ( ph <-> ps ) $.
biimpri $p |- ( ps -> ph ) $= ( bicomi biimpi ) BAABCDE $.
$}
${
biimpd.1 $e |- ( ph -> ( ps <-> ch ) ) $.
biimpd $p |- ( ph -> ( ps -> ch ) ) $= ( wb wi biimp syl ) ABCEBCFDBCGH $.
$}
${
mpbi.min $e |- ph $.
mpbi.maj $e |- ( ph <-> ps ) $.
mpbi $p |- ps $= ( biimpi ax-mp ) ABCABDEF $.
$}
${
mpbir.min $e |- ps $.
mpbir.maj $e |- ( ph <-> ps ) $.
mpbir $p |- ph $= ( biimpri ax-mp ) BACABDEF $.
$}
${
mpbid.min $e |- ( ph -> ps ) $.
mpbid.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
mpbii.min $e |- ps $.
mpbii.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
sylibr.1 $e |- ( ph -> ps ) $.
sylibr.2 $e |- ( ch <-> ps ) $.
sylibr $p |- ( ph -> ch ) $= ( biimpri syl ) ABCDCBEFG $.
$}
${
sylbir.1 $e |- ( ps <-> ph ) $.
sylbir.2 $e |- ( ps -> ch ) $.
sylbir $p |- ( ph -> ch ) $= ( biimpri syl ) ABCBADFEG $.
$}
${
sylbbr.1 $e |- ( ph <-> ps ) $.
sylbbr.2 $e |- ( ps <-> ch ) $.
sylbbr $p |- ( ch -> ph ) $= ( biimpri sylibr ) CBABCEFDG $.
$}
${
sylbb1.1 $e |- ( ph <-> ps ) $.
sylbb1.2 $e |- ( ph <-> ch ) $.
$}
${
sylbb2.1 $e |- ( ph <-> ps ) $.
sylbb2.2 $e |- ( ch <-> ps ) $.
$}
${
sylibd.1 $e |- ( ph -> ( ps -> ch ) ) $.
sylibd.2 $e |- ( ph -> ( ch <-> th ) ) $.
$}
${
sylbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
sylbid.2 $e |- ( ph -> ( ch -> th ) ) $.
$}
${
mpbidi.min $e |- ( th -> ( ph -> ps ) ) $.
mpbidi.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
biimtrid.1 $e |- ( ph <-> ps ) $.
biimtrid.2 $e |- ( ch -> ( ps -> th ) ) $.
$}
${
biimtrrid.1 $e |- ( ps <-> ph ) $.
biimtrrid.2 $e |- ( ch -> ( ps -> th ) ) $.
biimtrrid $p |- ( ch -> ( ph -> th ) ) $= ( biimpri syl5 ) ABCDBAEGFH $.
$}
${
imbitrid.1 $e |- ( ph -> ps ) $.
imbitrid.2 $e |- ( ch -> ( ps <-> th ) ) $.
imbitrid $p |- ( ch -> ( ph -> th ) ) $= ( biimpd syl5 ) ABCDECBDFGH $.
$}
${
imbitrrid.1 $e |- ( ph -> th ) $.
imbitrrid.2 $e |- ( ch -> ( ps <-> th ) ) $.
imbitrrid $p |- ( ch -> ( ph -> ps ) ) $= ( bicomd imbitrid ) ADCBECBDFGH $.
$}
${
biimprd.1 $e |- ( ph -> ( ps <-> ch ) ) $.
biimprd $p |- ( ph -> ( ch -> ps ) ) $= ( id imbitrrid ) CBACCEDF $.
$}
${
biimpcd.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
imbitrdi.1 $e |- ( ph -> ( ps -> ch ) ) $.
imbitrdi.2 $e |- ( ch <-> th ) $.
imbitrdi $p |- ( ph -> ( ps -> th ) ) $= ( biimpi syl6 ) ABCDECDFGH $.
$}
${
imbitrrdi.1 $e |- ( ph -> ( ps -> ch ) ) $.
imbitrrdi.2 $e |- ( th <-> ch ) $.
$}
${
biimtrdi.1 $e |- ( ph -> ( ps <-> ch ) ) $.
biimtrdi.2 $e |- ( ch -> th ) $.
$}
${
biimtrrdi.1 $e |- ( ph -> ( ch <-> ps ) ) $.
biimtrrdi.2 $e |- ( ch -> th ) $.
$}
${
syl7bi.1 $e |- ( ph <-> ps ) $.
syl7bi.2 $e |- ( ch -> ( th -> ( ps -> ta ) ) ) $.
$}
${
syl8ib.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
syl8ib.2 $e |- ( th <-> ta ) $.
$}
${
mpbird.min $e |- ( ph -> ch ) $.
mpbird.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
mpbiri.min $e |- ch $.
mpbiri.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
sylibrd.1 $e |- ( ph -> ( ps -> ch ) ) $.
sylibrd.2 $e |- ( ph -> ( th <-> ch ) ) $.
$}
${
sylbird.1 $e |- ( ph -> ( ch <-> ps ) ) $.
sylbird.2 $e |- ( ph -> ( ch -> th ) ) $.
$}
${
2th.1 $e |- ph $.
2th.2 $e |- ps $.
2th $p |- ( ph <-> ps ) $= ( a1i impbii ) ABBADEABCEF $.
$}
${
2thd.1 $e |- ( ph -> ps ) $.
2thd.2 $e |- ( ph -> ch ) $.
$}
monothetic $p |- ( ( ph -> ph ) <-> ( ps -> ps ) ) $= ( wi id 2th ) AACBBCADBDE $.
${
ibi.1 $e |- ( ph -> ( ph <-> ps ) ) $.
$}
${
ibir.1 $e |- ( ph -> ( ps <-> ph ) ) $.
$}
${
ibd.1 $e |- ( ph -> ( ps -> ( ps <-> ch ) ) ) $.
$}
pm5.74 $p |- ( ( ph -> ( ps <-> ch ) ) <-> ( ( ph -> ps ) <-> ( ph -> ch ) ) ) $= ( wb wi biimp imim3i biimpr impbid pm2.86d impbidd impbii ) ABCDZEZABEZACEZ DZNOPMBCABCFGMCBABCHGIQABCQABCOPFJQACBOPHJKL $.
${
pm5.74i.1 $e |- ( ph -> ( ps <-> ch ) ) $.
pm5.74i $p |- ( ( ph -> ps ) <-> ( ph -> ch ) ) $= ( wb wi pm5.74 mpbi ) ABCEFABFACFEDABCGH $.
$}
${
pm5.74ri.1 $e |- ( ( ph -> ps ) <-> ( ph -> ch ) ) $.
pm5.74ri $p |- ( ph -> ( ps <-> ch ) ) $= ( wb wi pm5.74 mpbir ) ABCEFABFACFEDABCGH $.
$}
${
pm5.74d.1 $e |- ( ph -> ( ps -> ( ch <-> th ) ) ) $.
$}
${
pm5.74rd.1 $e |- ( ph -> ( ( ps -> ch ) <-> ( ps -> th ) ) ) $.
$}
${
bitri.1 $e |- ( ph <-> ps ) $.
bitri.2 $e |- ( ps <-> ch ) $.
bitri $p |- ( ph <-> ch ) $= ( sylbb sylbbr impbii ) ACABCDEFABCDEGH $.
$}
${
bitr2i.1 $e |- ( ph <-> ps ) $.
bitr2i.2 $e |- ( ps <-> ch ) $.
$}
${
bitr3i.1 $e |- ( ps <-> ph ) $.
bitr3i.2 $e |- ( ps <-> ch ) $.
$}
${
bitr4i.1 $e |- ( ph <-> ps ) $.
bitr4i.2 $e |- ( ch <-> ps ) $.
bitr4i $p |- ( ph <-> ch ) $= ( bicomi bitri ) ABCDCBEFG $.
$}
${
bitrd.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bitrd.2 $e |- ( ph -> ( ch <-> th ) ) $.
bitrd $p |- ( ph -> ( ps <-> th ) ) $= ( wi pm5.74i bitri pm5.74ri ) ABDABGACGADGABCEHACDFHIJ $.
$}
${
bitr2d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bitr2d.2 $e |- ( ph -> ( ch <-> th ) ) $.
$}
${
bitr3d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bitr3d.2 $e |- ( ph -> ( ps <-> th ) ) $.
$}
${
bitr4d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bitr4d.2 $e |- ( ph -> ( th <-> ch ) ) $.
$}
${
bitrid.1 $e |- ( ph <-> ps ) $.
bitrid.2 $e |- ( ch -> ( ps <-> th ) ) $.
bitrid $p |- ( ch -> ( ph <-> th ) ) $= ( wb a1i bitrd ) CABDABGCEHFI $.
$}
${
bitr2id.1 $e |- ( ph <-> ps ) $.
bitr2id.2 $e |- ( ch -> ( ps <-> th ) ) $.
$}
${
bitr3id.1 $e |- ( ps <-> ph ) $.
bitr3id.2 $e |- ( ch -> ( ps <-> th ) ) $.
bitr3id $p |- ( ch -> ( ph <-> th ) ) $= ( bicomi bitrid ) ABCDBAEGFH $.
$}
${
bitr3di.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bitr3di.2 $e |- ( ps <-> th ) $.
$}
${
bitrdi.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bitrdi.2 $e |- ( ch <-> th ) $.
bitrdi $p |- ( ph -> ( ps <-> th ) ) $= ( wb a1i bitrd ) ABCDECDGAFHI $.
$}
${
bitr2di.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bitr2di.2 $e |- ( ch <-> th ) $.
$}
${
bitr4di.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bitr4di.2 $e |- ( th <-> ch ) $.
$}
${
bitr4id.2 $e |- ( ps <-> ch ) $.
bitr4id.1 $e |- ( ph -> ( th <-> ch ) ) $.
$}
${
3imtr3.1 $e |- ( ph -> ps ) $.
3imtr3.2 $e |- ( ph <-> ch ) $.
3imtr3.3 $e |- ( ps <-> th ) $.
$}
${
3imtr4.1 $e |- ( ph -> ps ) $.
3imtr4.2 $e |- ( ch <-> ph ) $.
3imtr4.3 $e |- ( th <-> ps ) $.
$}
${
3imtr3d.1 $e |- ( ph -> ( ps -> ch ) ) $.
3imtr3d.2 $e |- ( ph -> ( ps <-> th ) ) $.
3imtr3d.3 $e |- ( ph -> ( ch <-> ta ) ) $.
$}
${
3imtr4d.1 $e |- ( ph -> ( ps -> ch ) ) $.
3imtr4d.2 $e |- ( ph -> ( th <-> ps ) ) $.
3imtr4d.3 $e |- ( ph -> ( ta <-> ch ) ) $.
$}
${
3imtr3g.1 $e |- ( ph -> ( ps -> ch ) ) $.
3imtr3g.2 $e |- ( ps <-> th ) $.
3imtr3g.3 $e |- ( ch <-> ta ) $.
3imtr3g $p |- ( ph -> ( th -> ta ) ) $= ( biimtrrid imbitrdi ) ADCEDBACGFIHJ $.
$}
${
3imtr4g.1 $e |- ( ph -> ( ps -> ch ) ) $.
3imtr4g.2 $e |- ( th <-> ps ) $.
3imtr4g.3 $e |- ( ta <-> ch ) $.
$}
${
3bitri.1 $e |- ( ph <-> ps ) $.
3bitri.2 $e |- ( ps <-> ch ) $.
3bitri.3 $e |- ( ch <-> th ) $.
$}
${
3bitr2i.1 $e |- ( ph <-> ps ) $.
3bitr2i.2 $e |- ( ch <-> ps ) $.
3bitr2i.3 $e |- ( ch <-> th ) $.
$}
${
3bitr3i.1 $e |- ( ph <-> ps ) $.
3bitr3i.2 $e |- ( ph <-> ch ) $.
3bitr3i.3 $e |- ( ps <-> th ) $.
$}
${
3bitr4i.1 $e |- ( ph <-> ps ) $.
3bitr4i.2 $e |- ( ch <-> ph ) $.
3bitr4i.3 $e |- ( th <-> ps ) $.
3bitr4i $p |- ( ch <-> th ) $= ( bitr4i bitri ) CADFABDEGHI $.
$}
${
3bitrd.1 $e |- ( ph -> ( ps <-> ch ) ) $.
3bitrd.2 $e |- ( ph -> ( ch <-> th ) ) $.
3bitrd.3 $e |- ( ph -> ( th <-> ta ) ) $.
$}
${
3bitr2d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
3bitr2d.2 $e |- ( ph -> ( th <-> ch ) ) $.
3bitr2d.3 $e |- ( ph -> ( th <-> ta ) ) $.
$}
${
3bitr3d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
3bitr3d.2 $e |- ( ph -> ( ps <-> th ) ) $.
3bitr3d.3 $e |- ( ph -> ( ch <-> ta ) ) $.
$}
${
3bitr4d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
3bitr4d.2 $e |- ( ph -> ( th <-> ps ) ) $.
3bitr4d.3 $e |- ( ph -> ( ta <-> ch ) ) $.
$}
${
3bitr3g.1 $e |- ( ph -> ( ps <-> ch ) ) $.
3bitr3g.2 $e |- ( ps <-> th ) $.
3bitr3g.3 $e |- ( ch <-> ta ) $.
3bitr3g $p |- ( ph -> ( th <-> ta ) ) $= ( bitr3id bitrdi ) ADCEDBACGFIHJ $.
$}
${
3bitr4g.1 $e |- ( ph -> ( ps <-> ch ) ) $.
3bitr4g.2 $e |- ( th <-> ps ) $.
3bitr4g.3 $e |- ( ta <-> ch ) $.
$}
notnotb $p |- ( ph <-> -. -. ph ) $= ( wn notnot notnotr impbii ) AABBACADE $.
${
con4bid.1 $e |- ( ph -> ( -. ps <-> -. ch ) ) $.
con4bid $p |- ( ph -> ( ps <-> ch ) ) $= ( wn biimprd con4d biimpd impcon4bid ) ABCACBABEZCEZDFGAJKDHI $.
$}
${
notbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
notbid $p |- ( ph -> ( -. ps <-> -. ch ) ) $= ( wn notnotb 3bitr3g con4bid ) ABEZCEZABCIEJEDBFCFGH $.
$}
notbi $p |- ( ( ph <-> ps ) <-> ( -. ph <-> -. ps ) ) $= ( wb wn id notbid con4bid impbii ) ABCZADBDCZIABIEFJABJEGH $.
${
notbii.1 $e |- ( ph <-> ps ) $.
notbii $p |- ( -. ph <-> -. ps ) $= ( wb wn notbi mpbi ) ABDAEBEDCABFG $.
$}
${
con4bii.1 $e |- ( -. ph <-> -. ps ) $.
$}
${
mtbi.1 $e |- -. ph $.
mtbi.2 $e |- ( ph <-> ps ) $.
mtbi $p |- -. ps $= ( biimpri mto ) BACABDEF $.
$}
${
mtbir.1 $e |- -. ps $.
mtbir.2 $e |- ( ph <-> ps ) $.
mtbir $p |- -. ph $= ( bicomi mtbi ) BACABDEF $.
$}
${
mtbid.min $e |- ( ph -> -. ps ) $.
mtbid.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
mtbird.min $e |- ( ph -> -. ch ) $.
mtbird.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
mtbii.min $e |- -. ps $.
mtbii.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
mtbiri.min $e |- -. ch $.
mtbiri.maj $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
sylnib.1 $e |- ( ph -> -. ps ) $.
sylnib.2 $e |- ( ps <-> ch ) $.
$}
${
sylnibr.1 $e |- ( ph -> -. ps ) $.
sylnibr.2 $e |- ( ch <-> ps ) $.
$}
${
sylnbi.1 $e |- ( ph <-> ps ) $.
sylnbi.2 $e |- ( -. ps -> ch ) $.
$}
${
sylnbir.1 $e |- ( ps <-> ph ) $.
sylnbir.2 $e |- ( -. ps -> ch ) $.
$}
${
xchnxbi.1 $e |- ( -. ph <-> ps ) $.
xchnxbi.2 $e |- ( ph <-> ch ) $.
$}
${
xchnxbir.1 $e |- ( -. ph <-> ps ) $.
xchnxbir.2 $e |- ( ch <-> ph ) $.
$}
${
xchbinx.1 $e |- ( ph <-> -. ps ) $.
xchbinx.2 $e |- ( ps <-> ch ) $.
xchbinx $p |- ( ph <-> -. ch ) $= ( wn notbii bitri ) ABFCFDBCEGH $.
$}
${
xchbinxr.1 $e |- ( ph <-> -. ps ) $.
xchbinxr.2 $e |- ( ch <-> ps ) $.
xchbinxr $p |- ( ph <-> -. ch ) $= ( bicomi xchbinx ) ABCDCBEFG $.
$}
${
imbi2i.1 $e |- ( ph <-> ps ) $.
$}
${
bibi2i.1 $e |- ( ph <-> ps ) $.
${
bibi12i.2 $e |- ( ch <-> th ) $.
$}
$}
${
imbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
imbi1d $p |- ( ph -> ( ( ps -> th ) <-> ( ch -> th ) ) ) $= ( wi biimprd imim1d biimpd impbid ) ABDFCDFACBDABCEGHABCDABCEIHJ $.
$}
${
imbi12d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
imbi12d.2 $e |- ( ph -> ( th <-> ta ) ) $.
$}
imbi1 $p |- ( ( ph <-> ps ) -> ( ( ph -> ch ) <-> ( ps -> ch ) ) ) $= ( wb id imbi1d ) ABDZABCGEF $.
${
imbi1i.1 $e |- ( ph <-> ps ) $.
imbi1i $p |- ( ( ph -> ch ) <-> ( ps -> ch ) ) $= ( wb wi imbi1 ax-mp ) ABEACFBCFEDABCGH $.
$}
${
imbi12i.1 $e |- ( ph <-> ps ) $.
imbi12i.2 $e |- ( ch <-> th ) $.
$}
${
con2bid.1 $e |- ( ph -> ( ps <-> -. ch ) ) $.
$}
${
con1bid.1 $e |- ( ph -> ( -. ps <-> ch ) ) $.
$}
${
con1bii.1 $e |- ( -. ph <-> ps ) $.
$}
${
con2bii.1 $e |- ( ph <-> -. ps ) $.
con2bii $p |- ( ps <-> -. ph ) $= ( wn notnotb xchbinxr ) BBDABECF $.
$}
con1b $p |- ( ( -. ph -> ps ) <-> ( -. ps -> ph ) ) $= ( wn wi con1 impbii ) ACBDBCADABEBAEF $.
${
a1bi.1 $e |- ph $.
$}
${
mt2bi.1 $e |- ph $.
$}
${
tbt.1 $e |- ph $.
$}
${
nbn.1 $e |- -. ph $.
$}
${
nbn3.1 $e |- ph $.
$}
${
2false.1 $e |- -. ph $.
2false.2 $e |- -. ps $.
$}
${
2falsed.1 $e |- ( ph -> -. ps ) $.
2falsed.2 $e |- ( ph -> -. ch ) $.
$}
${
pm5.21ni.1 $e |- ( ph -> ps ) $.
pm5.21ni.2 $e |- ( ch -> ps ) $.
${
pm5.21nii.3 $e |- ( ps -> ( ph <-> ch ) ) $.
$}
$}
${
pm5.21ndd.1 $e |- ( ph -> ( ch -> ps ) ) $.
pm5.21ndd.2 $e |- ( ph -> ( th -> ps ) ) $.
pm5.21ndd.3 $e |- ( ph -> ( ps -> ( ch <-> th ) ) ) $.
$}
${
bija.1 $e |- ( ph -> ( ps -> ch ) ) $.
bija.2 $e |- ( -. ph -> ( -. ps -> ch ) ) $.
$}
$c /\ $.
wa $a wff ( ph /\ ps ) $.
df-an $a |- ( ( ph /\ ps ) <-> -. ( ph -> -. ps ) ) $.
${
imnani.1 $e |- -. ( ph /\ ps ) $.
$}
${
imp.1 $e |- ( ph -> ( ps -> ch ) ) $.
imp $p |- ( ( ph /\ ps ) -> ch ) $= ( wa wn wi df-an impi sylbi ) ABEABFGFCABHABCDIJ $.
impcom $p |- ( ( ps /\ ph ) -> ch ) $= ( com12 imp ) BACABCDEF $.
$}
${
con3dimp.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
mpnanrd.1 $e |- ( ph -> ps ) $.
mpnanrd.2 $e |- ( ph -> -. ( ps /\ ch ) ) $.
$}
${
impd.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
impd $p |- ( ph -> ( ( ps /\ ch ) -> th ) ) $= ( wa wi com3l imp com12 ) BCFADBCADGABCDEHIJ $.
$}
${
ex.1 $e |- ( ( ph /\ ps ) -> ch ) $.
ex $p |- ( ph -> ( ps -> ch ) ) $= ( wn wi wa df-an sylbir expi ) ABCABEFEABGCABHDIJ $.
expcom $p |- ( ps -> ( ph -> ch ) ) $= ( ex com12 ) ABCABCDEF $.
$}
${
expd.1 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
expdcom $p |- ( ps -> ( ch -> ( ph -> th ) ) ) $= ( wi wa com12 ex ) BCADFABCGDEHI $.
expd $p |- ( ph -> ( ps -> ( ch -> th ) ) ) $= ( expdcom com3r ) BCADABCDEFG $.
$}
${
expcomd.1 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
expcomd $p |- ( ph -> ( ch -> ( ps -> th ) ) ) $= ( expd com23 ) ABCDABCDEFG $.
$}
${
imp31.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
$}
${
exp31.1 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
exp32.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
imp4.1 $e |- ( ph -> ( ps -> ( ch -> ( th -> ta ) ) ) ) $.
$}
${
exp4b.1 $e |- ( ( ph /\ ps ) -> ( ( ch /\ th ) -> ta ) ) $.
$}
${
exp4a.1 $e |- ( ph -> ( ps -> ( ( ch /\ th ) -> ta ) ) ) $.
$}
${
exp4c.1 $e |- ( ph -> ( ( ( ps /\ ch ) /\ th ) -> ta ) ) $.
$}
${
exp4d.1 $e |- ( ph -> ( ( ps /\ ( ch /\ th ) ) -> ta ) ) $.
$}
${
exp41.1 $e |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) -> ta ) $.
$}
${
exp42.1 $e |- ( ( ( ph /\ ( ps /\ ch ) ) /\ th ) -> ta ) $.
$}
${
exp43.1 $e |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) -> ta ) $.
$}
${
exp44.1 $e |- ( ( ph /\ ( ( ps /\ ch ) /\ th ) ) -> ta ) $.
$}
${
exp45.1 $e |- ( ( ph /\ ( ps /\ ( ch /\ th ) ) ) -> ta ) $.
$}
${
imp5.1 $e |- ( ph -> ( ps -> ( ch -> ( th -> ( ta -> et ) ) ) ) ) $.
$}
${
exp5c.1 $e |- ( ph -> ( ( ps /\ ch ) -> ( ( th /\ ta ) -> et ) ) ) $.
$}
${
exp5j.1 $e |- ( ph -> ( ( ( ( ps /\ ch ) /\ th ) /\ ta ) -> et ) ) $.
$}
${
exp5l.1 $e |- ( ph -> ( ( ( ps /\ ch ) /\ ( th /\ ta ) ) -> et ) ) $.
$}
${
exp53.1 $e |- ( ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) /\ ta ) -> et ) $.
$}
${
impancom.1 $e |- ( ( ph /\ ps ) -> ( ch -> th ) ) $.
$}
${
expdimp.1 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
expimpd.1 $e |- ( ( ph /\ ps ) -> ( ch -> th ) ) $.
$}
${
impr.1 $e |- ( ( ph /\ ps ) -> ( ch -> th ) ) $.
$}
${
impl.1 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
expr.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
expl.1 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
ancoms.1 $e |- ( ( ph /\ ps ) -> ch ) $.
ancoms $p |- ( ( ps /\ ph ) -> ch ) $= ( expcom imp ) BACABCDEF $.
$}
pm3.22 $p |- ( ( ph /\ ps ) -> ( ps /\ ph ) ) $= ( wa id ancoms ) BABACZFDE $.
ancom $p |- ( ( ph /\ ps ) <-> ( ps /\ ph ) ) $= ( wa pm3.22 impbii ) ABCBACABDBADE $.
${
ancomd.1 $e |- ( ph -> ( ps /\ ch ) ) $.
$}
${
biancomi.1 $e |- ( ph <-> ( ch /\ ps ) ) $.
biancomi $p |- ( ph <-> ( ps /\ ch ) ) $= ( wa ancom bitr4i ) ACBEBCEDBCFG $.
$}
${
biancomd.1 $e |- ( ph -> ( ps <-> ( th /\ ch ) ) ) $.
$}
${
ancomsd.1 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
ancomsd $p |- ( ph -> ( ( ch /\ ps ) -> th ) ) $= ( expcomd impd ) ACBDABCDEFG $.
$}
${
anasss.1 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
anassrs.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
pm3.2 $p |- ( ph -> ( ps -> ( ph /\ ps ) ) ) $= ( wa id ex ) ABABCZFDE $.
${
pm3.2i.1 $e |- ph $.
pm3.2i.2 $e |- ps $.
$}
pm3.21 $p |- ( ph -> ( ps -> ( ps /\ ph ) ) ) $= ( wa id expcom ) BABACZFDE $.
${
biimpa.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
adantr.1 $e |- ( ph -> ps ) $.
adantr $p |- ( ( ph /\ ch ) -> ps ) $= ( a1d imp ) ACBABCDEF $.
$}
${
adantl.1 $e |- ( ph -> ps ) $.
adantl $p |- ( ( ch /\ ph ) -> ps ) $= ( adantr ancoms ) ACBABCDEF $.
$}
simpl $p |- ( ( ph /\ ps ) -> ph ) $= ( id adantr ) AABACD $.
${
simpli.1 $e |- ( ph /\ ps ) $.
$}
simpr $p |- ( ( ph /\ ps ) -> ps ) $= ( id adantl ) BBABCD $.
${
simpri.1 $e |- ( ph /\ ps ) $.
$}
${
intnan.1 $e |- -. ph $.
$}
${
intnand.1 $e |- ( ph -> -. ps ) $.
$}
${
adantld.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
adantrd.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
simpld.1 $e |- ( ph -> ( ps /\ ch ) ) $.
$}
${
simprd.1 $e |- ( ph -> ( ps /\ ch ) ) $.
$}
${
simplbi.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
$}
${
simprbi.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
$}
${
simplbda.1 $e |- ( ph -> ( ps <-> ( ch /\ th ) ) ) $.
$}
${
simplbi2.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
$}
${
simplbi2com.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
$}
${
birani.1 $e |- ( ph <-> ps ) $.
$}
${
simpl2im.1 $e |- ( ph -> ( ps /\ ch ) ) $.
simpl2im.2 $e |- ( ch -> th ) $.
$}
${
simplbiim.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
simplbiim.2 $e |- ( ch -> th ) $.
$}
${
impel.1 $e |- ( ph -> ( ps -> ch ) ) $.
impel.2 $e |- ( th -> ps ) $.
$}
${
mpan9.1 $e |- ( ph -> ps ) $.
mpan9.2 $e |- ( ch -> ( ps -> th ) ) $.
mpan9 $p |- ( ( ph /\ ch ) -> th ) $= ( syl5 impcom ) CADABCDEFGH $.
$}
${
sylan9.1 $e |- ( ph -> ( ps -> ch ) ) $.
sylan9.2 $e |- ( th -> ( ch -> ta ) ) $.
$}
${
sylan9r.1 $e |- ( ph -> ( ps -> ch ) ) $.
sylan9r.2 $e |- ( th -> ( ch -> ta ) ) $.
$}
${
sylan9bb.1 $e |- ( ph -> ( ps <-> ch ) ) $.
sylan9bb.2 $e |- ( th -> ( ch <-> ta ) ) $.
$}
${
sylan9bbr.1 $e |- ( ph -> ( ps <-> ch ) ) $.
sylan9bbr.2 $e |- ( th -> ( ch <-> ta ) ) $.
$}
${
jca.1 $e |- ( ph -> ps ) $.
jca.2 $e |- ( ph -> ch ) $.
jca $p |- ( ph -> ( ps /\ ch ) ) $= ( wa pm3.2 sylc ) ABCBCFDEBCGH $.
$}
${
jcad.1 $e |- ( ph -> ( ps -> ch ) ) $.
jcad.2 $e |- ( ph -> ( ps -> th ) ) $.
$}
${
jca2.1 $e |- ( ph -> ( ps -> ch ) ) $.
jca2.2 $e |- ( ps -> th ) $.
$}
${
jca31.1 $e |- ( ph -> ps ) $.
jca31.2 $e |- ( ph -> ch ) $.
jca31.3 $e |- ( ph -> th ) $.
$}
${
jcai.1 $e |- ( ph -> ps ) $.
jcai.2 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
jctil.1 $e |- ( ph -> ps ) $.
jctil.2 $e |- ch $.
$}
${
jccir.1 $e |- ( ph -> ps ) $.
jccir.2 $e |- ( ps -> ch ) $.
$}
${
jctl.1 $e |- ps $.
$}
${
jctild.1 $e |- ( ph -> ( ps -> ch ) ) $.
jctild.2 $e |- ( ph -> th ) $.
$}
${
jctird.1 $e |- ( ph -> ( ps -> ch ) ) $.
jctird.2 $e |- ( ph -> th ) $.
$}
iba $p |- ( ph -> ( ps <-> ( ps /\ ph ) ) ) $= ( wa pm3.21 simpl impbid1 ) ABBACABDBAEF $.
${
biantru.1 $e |- ph $.
biantru $p |- ( ps <-> ( ps /\ ph ) ) $= ( wa wb iba ax-mp ) ABBADECABFG $.
$}
${
biantrur.1 $e |- ph $.
biantrur $p |- ( ps <-> ( ph /\ ps ) ) $= ( biantru biancomi ) BABABCDE $.
$}
${
biantrud.1 $e |- ( ph -> ps ) $.
$}
${
bianfi.1 $e |- -. ph $.
$}
${
bianfd.1 $e |- ( ph -> -. ps ) $.
$}
${
baib.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
$}
${
baibd.1 $e |- ( ph -> ( ps <-> ( ch /\ th ) ) ) $.
$}
${
bianabs.1 $e |- ( ph -> ( ps <-> ( ph /\ ch ) ) ) $.
$}
${
ancli.1 $e |- ( ph -> ps ) $.
$}
${
ancri.1 $e |- ( ph -> ps ) $.
$}
${
ancld.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
ancrd.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
impac.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
anc2li.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
anc2ri.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
pm4.71i.1 $e |- ( ph -> ps ) $.
$}
${
pm4.71ri.1 $e |- ( ph -> ps ) $.
$}
${
pm4.71rd.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
pm4.71da.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
anidms.1 $e |- ( ( ph /\ ph ) -> ps ) $.
$}
${
imdistani.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
imdistanri.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
imdistand.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
$}
${
imdistanda.1 $e |- ( ( ph /\ ps ) -> ( ch -> th ) ) $.
$}
${
pm5.32i.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
bianim.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
bianim.2 $e |- ( ch -> ( ps <-> th ) ) $.
$}
${
pm5.32d.1 $e |- ( ph -> ( ps -> ( ch <-> th ) ) ) $.
$}
${
pm5.32da.1 $e |- ( ( ph /\ ps ) -> ( ch <-> th ) ) $.
$}
${
bian1d.1 $e |- ( ph -> ( ps <-> ( ch /\ th ) ) ) $.
$}
${
sylan.1 $e |- ( ph -> ps ) $.
sylan.2 $e |- ( ( ps /\ ch ) -> th ) $.
sylan $p |- ( ( ph /\ ch ) -> th ) $= ( expcom mpan9 ) ABCDEBCDFGH $.
$}
${
sylanb.1 $e |- ( ph <-> ps ) $.
sylanb.2 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
sylanbr.1 $e |- ( ps <-> ph ) $.
sylanbr.2 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
sylanbrc.1 $e |- ( ph -> ps ) $.
sylanbrc.2 $e |- ( ph -> ch ) $.
sylanbrc.3 $e |- ( th <-> ( ps /\ ch ) ) $.
$}
${
syl2anc.1 $e |- ( ph -> ps ) $.
syl2anc.2 $e |- ( ph -> ch ) $.
syl2anc.3 $e |- ( ( ps /\ ch ) -> th ) $.
syl2anc $p |- ( ph -> th ) $= ( ex sylc ) ABCDEFBCDGHI $.
$}
${
syl2anc2.1 $e |- ( ph -> ps ) $.
syl2anc2.2 $e |- ( ps -> ch ) $.
syl2anc2.3 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
sylancl.1 $e |- ( ph -> ps ) $.
sylancl.2 $e |- ch $.
sylancl.3 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
sylancr.1 $e |- ps $.
sylancr.2 $e |- ( ph -> ch ) $.
sylancr.3 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
sylancom.1 $e |- ( ( ph /\ ps ) -> ch ) $.
sylancom.2 $e |- ( ( ch /\ ps ) -> th ) $.
$}
${
sylanblc.1 $e |- ( ph -> ps ) $.
sylanblc.2 $e |- ch $.
sylanblc.3 $e |- ( ( ps /\ ch ) <-> th ) $.
$}
${
sylanblrc.1 $e |- ( ph -> ps ) $.
sylanblrc.2 $e |- ch $.
sylanblrc.3 $e |- ( th <-> ( ps /\ ch ) ) $.
$}
${
syldan.1 $e |- ( ( ph /\ ps ) -> ch ) $.
syldan.2 $e |- ( ( ph /\ ch ) -> th ) $.
syldan $p |- ( ( ph /\ ps ) -> th ) $= ( wa simpl syl2anc ) ABGACDABHEFI $.
$}
${
sylbida.1 $e |- ( ph -> ( ps <-> ch ) ) $.
sylbida.2 $e |- ( ( ph /\ ch ) -> th ) $.
$}
${
sylan2.1 $e |- ( ph -> ch ) $.
sylan2.2 $e |- ( ( ps /\ ch ) -> th ) $.
sylan2 $p |- ( ( ps /\ ph ) -> th ) $= ( adantl syldan ) BACDACBEGFH $.
$}
${
sylan2b.1 $e |- ( ph <-> ch ) $.
sylan2b.2 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
sylan2br.1 $e |- ( ch <-> ph ) $.
sylan2br.2 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
syl2an.1 $e |- ( ph -> ps ) $.
syl2an.2 $e |- ( ta -> ch ) $.
syl2an.3 $e |- ( ( ps /\ ch ) -> th ) $.
syl2an $p |- ( ( ph /\ ta ) -> th ) $= ( sylan sylan2 ) EACDGABCDFHIJ $.
$}
${
syl2anb.1 $e |- ( ph <-> ps ) $.
syl2anb.2 $e |- ( ta <-> ch ) $.
syl2anb.3 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
syl2anbr.1 $e |- ( ps <-> ph ) $.
syl2anbr.2 $e |- ( ch <-> ta ) $.
syl2anbr.3 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
sylancb.1 $e |- ( ph <-> ps ) $.
sylancb.2 $e |- ( ph <-> ch ) $.
sylancb.3 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
sylancbr.1 $e |- ( ps <-> ph ) $.
sylancbr.2 $e |- ( ch <-> ph ) $.
sylancbr.3 $e |- ( ( ps /\ ch ) -> th ) $.
$}
${
syldanl.1 $e |- ( ( ph /\ ps ) -> ch ) $.
syldanl.2 $e |- ( ( ( ph /\ ch ) /\ th ) -> ta ) $.
$}
${
syland.1 $e |- ( ph -> ( ps -> ch ) ) $.
syland.2 $e |- ( ph -> ( ( ch /\ th ) -> ta ) ) $.
syland $p |- ( ph -> ( ( ps /\ th ) -> ta ) ) $= ( wi expd syld impd ) ABDEABCDEHFACDEGIJK $.
$}
${
sylani.1 $e |- ( ph -> ch ) $.
sylani.2 $e |- ( ps -> ( ( ch /\ th ) -> ta ) ) $.
$}
${
sylan2d.1 $e |- ( ph -> ( ps -> ch ) ) $.
sylan2d.2 $e |- ( ph -> ( ( th /\ ch ) -> ta ) ) $.
sylan2d $p |- ( ph -> ( ( th /\ ps ) -> ta ) ) $= ( ancomsd syland ) ABDEABCDEFADCEGHIH $.
$}
${
sylan2i.1 $e |- ( ph -> th ) $.
sylan2i.2 $e |- ( ps -> ( ( ch /\ th ) -> ta ) ) $.
$}
${
syl2ani.1 $e |- ( ph -> ch ) $.
syl2ani.2 $e |- ( et -> th ) $.
syl2ani.3 $e |- ( ps -> ( ( ch /\ th ) -> ta ) ) $.
$}
${
syl2and.1 $e |- ( ph -> ( ps -> ch ) ) $.
syl2and.2 $e |- ( ph -> ( th -> ta ) ) $.
syl2and.3 $e |- ( ph -> ( ( ch /\ ta ) -> et ) ) $.
syl2and $p |- ( ph -> ( ( ps /\ th ) -> et ) ) $= ( sylan2d syland ) ABCDFGADECFHIJK $.
$}
${
anim12d.1 $e |- ( ph -> ( ps -> ch ) ) $.
anim12d.2 $e |- ( ph -> ( th -> ta ) ) $.
$}
${
anim12d1.1 $e |- ( ph -> ( ps -> ch ) ) $.
anim12d1.2 $e |- ( th -> ta ) $.
$}
${
anim1d.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
anim12i.1 $e |- ( ph -> ps ) $.
anim12i.2 $e |- ( ch -> th ) $.
anim12i $p |- ( ( ph /\ ch ) -> ( ps /\ th ) ) $= ( wa id syl2an ) ABDBDGZCEFJHI $.
$}
${
anim1i.1 $e |- ( ph -> ps ) $.
anim2i $p |- ( ( ch /\ ph ) -> ( ch /\ ps ) ) $= ( id anim12i ) CCABCEDF $.
$}
${
anim12ii.1 $e |- ( ph -> ( ps -> ch ) ) $.
anim12ii.2 $e |- ( th -> ( ps -> ta ) ) $.
$}
${
anim12dan.1 $e |- ( ( ph /\ ps ) -> ch ) $.
anim12dan.2 $e |- ( ( ph /\ th ) -> ta ) $.
$}
${
im2an9.1 $e |- ( ph -> ( ps -> ch ) ) $.
im2an9.2 $e |- ( th -> ( ta -> et ) ) $.
$}
${
anbi.1 $e |- ( ph <-> ps ) $.
$}
${
bianbi.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
bianbi.2 $e |- ( ps <-> th ) $.
$}
${
anbi12.1 $e |- ( ph <-> ps ) $.
anbi12.2 $e |- ( ch <-> th ) $.
$}
${
anbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
anbi12d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
anbi12d.2 $e |- ( ph -> ( th <-> ta ) ) $.
$}
${
anbi1cd.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
bi2an9.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bi2an9.2 $e |- ( th -> ( ta <-> et ) ) $.
$}
${
anbiim.1 $e |- ( ph -> ( ch -> th ) ) $.
anbiim.2 $e |- ( ps -> ( th -> ch ) ) $.
$}
${
bianass.1 $e |- ( ph <-> ( ps /\ ch ) ) $.
$}
${
an12s.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
an32s.1 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
anass1rs.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
an4s.1 $e |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) -> ta ) $.
$}
${
an41r3s.1 $e |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) -> ta ) $.
$}
${
anabsan.1 $e |- ( ( ( ph /\ ph ) /\ ps ) -> ch ) $.
$}
${
anabss1.1 $e |- ( ( ( ph /\ ps ) /\ ph ) -> ch ) $.
$}
${
anabss4.1 $e |- ( ( ( ps /\ ph ) /\ ps ) -> ch ) $.
$}
${
anabss5.1 $e |- ( ( ph /\ ( ph /\ ps ) ) -> ch ) $.
$}
${
anabsi5.1 $e |- ( ph -> ( ( ph /\ ps ) -> ch ) ) $.
$}
${
anabsi6.1 $e |- ( ph -> ( ( ps /\ ph ) -> ch ) ) $.
$}
${
anabsi7.1 $e |- ( ps -> ( ( ph /\ ps ) -> ch ) ) $.
$}
${
anabsi8.1 $e |- ( ps -> ( ( ps /\ ph ) -> ch ) ) $.
$}
${
anabss7.1 $e |- ( ( ps /\ ( ph /\ ps ) ) -> ch ) $.
$}
${
anabsan2.1 $e |- ( ( ph /\ ( ps /\ ps ) ) -> ch ) $.
$}
${
anabss3.1 $e |- ( ( ( ph /\ ps ) /\ ps ) -> ch ) $.
$}
${
anandis.1 $e |- ( ( ( ph /\ ps ) /\ ( ph /\ ch ) ) -> ta ) $.
$}
${
anandirs.1 $e |- ( ( ( ph /\ ch ) /\ ( ps /\ ch ) ) -> ta ) $.
$}
${
sylanl1.1 $e |- ( ph -> ps ) $.
sylanl1.2 $e |- ( ( ( ps /\ ch ) /\ th ) -> ta ) $.
$}
${
sylanl2.1 $e |- ( ph -> ch ) $.
sylanl2.2 $e |- ( ( ( ps /\ ch ) /\ th ) -> ta ) $.
$}
${
sylanr1.1 $e |- ( ph -> ch ) $.
sylanr1.2 $e |- ( ( ps /\ ( ch /\ th ) ) -> ta ) $.
$}
${
sylanr2.1 $e |- ( ph -> th ) $.
sylanr2.2 $e |- ( ( ps /\ ( ch /\ th ) ) -> ta ) $.
$}
${
syl6an.1 $e |- ( ph -> ps ) $.
syl6an.2 $e |- ( ph -> ( ch -> th ) ) $.
syl6an.3 $e |- ( ( ps /\ th ) -> ta ) $.
$}
${
syl2an2r.1 $e |- ( ph -> ps ) $.
syl2an2r.2 $e |- ( ( ph /\ ch ) -> th ) $.
syl2an2r.3 $e |- ( ( ps /\ th ) -> ta ) $.
$}
${
syl2an2.1 $e |- ( ph -> ps ) $.
syl2an2.2 $e |- ( ( ch /\ ph ) -> th ) $.
syl2an2.3 $e |- ( ( ps /\ th ) -> ta ) $.
$}
${
mpdan.1 $e |- ( ph -> ps ) $.
mpdan.2 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
mpancom.1 $e |- ( ps -> ph ) $.
mpancom.2 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
mpidan.1 $e |- ( ph -> ch ) $.
mpidan.2 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
mpan.1 $e |- ph $.
mpan.2 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
mpan2.1 $e |- ps $.
mpan2.2 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
mp2an.1 $e |- ph $.
mp2an.2 $e |- ps $.
mp2an.3 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
mp4an.1 $e |- ph $.
mp4an.2 $e |- ps $.
mp4an.3 $e |- ch $.
mp4an.4 $e |- th $.
mp4an.5 $e |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) -> ta ) $.
$}
${
mpan2d.1 $e |- ( ph -> ch ) $.
mpan2d.2 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
mpand.1 $e |- ( ph -> ps ) $.
mpand.2 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
mpani.1 $e |- ps $.
mpani.2 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
mpan2i.1 $e |- ch $.
mpan2i.2 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
mp2ani.1 $e |- ps $.
mp2ani.2 $e |- ch $.
mp2ani.3 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
mp2and.1 $e |- ( ph -> ps ) $.
mp2and.2 $e |- ( ph -> ch ) $.
mp2and.3 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
mpanl1.1 $e |- ph $.
mpanl1.2 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
mpanl2.1 $e |- ps $.
mpanl2.2 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
mpanl12.1 $e |- ph $.
mpanl12.2 $e |- ps $.
mpanl12.3 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
mpanr1.1 $e |- ps $.
mpanr1.2 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
mpanr2.1 $e |- ch $.
mpanr2.2 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
mpanr12.1 $e |- ps $.
mpanr12.2 $e |- ch $.
mpanr12.3 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
mpanlr1.1 $e |- ps $.
mpanlr1.2 $e |- ( ( ( ph /\ ( ps /\ ch ) ) /\ th ) -> ta ) $.
$}
${
mpbirand.1 $e |- ( ph -> ch ) $.
mpbirand.2 $e |- ( ph -> ( ps <-> ( ch /\ th ) ) ) $.
$}
${
mpbiran2d.1 $e |- ( ph -> th ) $.
mpbiran2d.2 $e |- ( ph -> ( ps <-> ( ch /\ th ) ) ) $.
$}
${
mpbiran.1 $e |- ps $.
mpbiran.2 $e |- ( ph <-> ( ps /\ ch ) ) $.
mpbiran $p |- ( ph <-> ch ) $= ( wa biantrur bitr4i ) ABCFCEBCDGH $.
$}
${
mpbiran2.1 $e |- ch $.
mpbiran2.2 $e |- ( ph <-> ( ps /\ ch ) ) $.
$}
${
mpbir2an.1 $e |- ps $.
mpbir2an.2 $e |- ch $.
mpbir2an.maj $e |- ( ph <-> ( ps /\ ch ) ) $.
mpbir2an $p |- ph $= ( mpbiran mpbir ) ACEABCDFGH $.
$}
${
mpbi2and.1 $e |- ( ph -> ps ) $.
mpbi2and.2 $e |- ( ph -> ch ) $.
mpbi2and.3 $e |- ( ph -> ( ( ps /\ ch ) <-> th ) ) $.
$}
${
mpbir2and.1 $e |- ( ph -> ch ) $.
mpbir2and.2 $e |- ( ph -> th ) $.
mpbir2and.3 $e |- ( ph -> ( ps <-> ( ch /\ th ) ) ) $.
$}
${
adant2.1 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
adantl2.1 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
adantr2.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
ad2ant.1 $e |- ( ph -> ps ) $.
$}
${
ad2ant2.1 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
adantl3r.1 $e |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) -> ta ) $.
$}
${
ad4ant2.1 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
adantl4r.1 $e |- ( ( ( ( ( ph /\ si ) /\ rh ) /\ mu ) /\ la ) -> ka ) $.
$}
${
ad5ant2.1 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
adantl5r.1 $e |- ( ( ( ( ( ( ph /\ ze ) /\ si ) /\ rh ) /\ mu ) /\ la ) -> ka ) $.
$}
${
adantl6r.1 $e |- ( ( ( ( ( ( ( ph /\ et ) /\ ze ) /\ si ) /\ rh ) /\ mu ) /\ la ) -> ka ) $.
$}
${
simplld.1 $e |- ( ph -> ( ( ps /\ ch ) /\ th ) ) $.
$}
${
simplrd.1 $e |- ( ph -> ( ( ps /\ ch ) /\ th ) ) $.
$}
${
simprld.1 $e |- ( ph -> ( ps /\ ( ch /\ th ) ) ) $.
$}
${
simprrd.1 $e |- ( ph -> ( ps /\ ( ch /\ th ) ) ) $.
$}
${
pm2.01da.1 $e |- ( ( ph /\ ps ) -> -. ps ) $.
$}
${
pm2.18da.1 $e |- ( ( ph /\ -. ps ) -> ps ) $.
$}
${
impbida.1 $e |- ( ( ph /\ ps ) -> ch ) $.
impbida.2 $e |- ( ( ph /\ ch ) -> ps ) $.
$}
${
pm5.21nd.1 $e |- ( ( ph /\ ps ) -> th ) $.
pm5.21nd.2 $e |- ( ( ph /\ ch ) -> th ) $.
pm5.21nd.3 $e |- ( th -> ( ps <-> ch ) ) $.
$}
${
pm5.74da.1 $e |- ( ( ph /\ ps ) -> ( ch <-> th ) ) $.
$}
${
exbiri.1 $e |- ( ( ph /\ ps ) -> ( ch <-> th ) ) $.
$}
${
pm2.61ian.1 $e |- ( ( ph /\ ps ) -> ch ) $.
pm2.61ian.2 $e |- ( ( -. ph /\ ps ) -> ch ) $.
$}
${
pm2.61dan.1 $e |- ( ( ph /\ ps ) -> ch ) $.
pm2.61dan.2 $e |- ( ( ph /\ -. ps ) -> ch ) $.
$}
${
pm2.61ddan.1 $e |- ( ( ph /\ ps ) -> th ) $.
pm2.61ddan.2 $e |- ( ( ph /\ ch ) -> th ) $.
pm2.61ddan.3 $e |- ( ( ph /\ ( -. ps /\ -. ch ) ) -> th ) $.
$}
${
pm2.61dda.1 $e |- ( ( ph /\ -. ps ) -> th ) $.
pm2.61dda.2 $e |- ( ( ph /\ -. ch ) -> th ) $.
pm2.61dda.3 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
mtand.1 $e |- ( ph -> -. ch ) $.
mtand.2 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
pm2.65da.1 $e |- ( ( ph /\ ps ) -> ch ) $.
pm2.65da.2 $e |- ( ( ph /\ ps ) -> -. ch ) $.
$}
${
condan.1 $e |- ( ( ph /\ -. ps ) -> ch ) $.
condan.2 $e |- ( ( ph /\ -. ps ) -> -. ch ) $.
$}
${
biadani.1 $e |- ( ph -> ps ) $.
biadanii.2 $e |- ( ps -> ( ph <-> ch ) ) $.
$}
${
biadanid.1 $e |- ( ( ph /\ ps ) -> ch ) $.
biadanid.2 $e |- ( ( ph /\ ch ) -> ( ps <-> th ) ) $.
$}
${
syl12anc.1 $e |- ( ph -> ps ) $.
syl12anc.2 $e |- ( ph -> ch ) $.
syl12anc.3 $e |- ( ph -> th ) $.
${
syl12anc.4 $e |- ( ( ps /\ ( ch /\ th ) ) -> ta ) $.
$}
${
syl21anc.4 $e |- ( ( ( ps /\ ch ) /\ th ) -> ta ) $.
$}
${
syl22anc.4 $e |- ( ph -> ta ) $.
syl22anc.5 $e |- ( ( ( ps /\ ch ) /\ ( th /\ ta ) ) -> et ) $.
$}
$}
${
bibiad.1 $e |- ( ( ph /\ ps ) -> th ) $.
bibiad.2 $e |- ( ( ph /\ ch ) -> th ) $.
bibiad.3 $e |- ( ( ph /\ th ) -> ( ps <-> ch ) ) $.
$}
${
syl1111anc.1 $e |- ( ph -> ps ) $.
syl1111anc.2 $e |- ( ph -> ch ) $.
syl1111anc.3 $e |- ( ph -> th ) $.
syl1111anc.4 $e |- ( ph -> ta ) $.
syl1111anc.5 $e |- ( ( ( ( ps /\ ch ) /\ th ) /\ ta ) -> et ) $.
$}
${
syldbl2.1 $e |- ( ( ph /\ ps ) -> ( ps -> th ) ) $.
$}
${
mpsyl4anc.1 $e |- ph $.
mpsyl4anc.2 $e |- ps $.
mpsyl4anc.3 $e |- ch $.
mpsyl4anc.4 $e |- ( th -> ta ) $.
mpsyl4anc.5 $e |- ( ( ( ( ph /\ ps ) /\ ch ) /\ ta ) -> et ) $.
$}
${
a2and.1 $e |- ( ph -> ( ( ps /\ rh ) -> ( ta -> th ) ) ) $.
a2and.2 $e |- ( ph -> ( ( ps /\ rh ) -> ch ) ) $.
$}
${
animpimp2impd.1 $e |- ( ( ps /\ ph ) -> ( ch -> ( th -> et ) ) ) $.
animpimp2impd.2 $e |- ( ( ps /\ ( ph /\ th ) ) -> ( et -> ta ) ) $.
$}
$c \/ $.
wo $a wff ( ph \/ ps ) $.
df-or $a |- ( ( ph \/ ps ) <-> ( -. ph -> ps ) ) $.
pm2.54 $p |- ( ( -. ph -> ps ) -> ( ph \/ ps ) ) $= ( wo wn wi df-or biimpri ) ABCADBEABFG $.
${
imori.1 $e |- ( ph -> ps ) $.
$}
${
imorri.1 $e |- ( -. ph \/ ps ) $.
$}
${
jaoi.1 $e |- ( ph -> ps ) $.
jaoi.2 $e |- ( ch -> ps ) $.
$}
${
jao1i.1 $e |- ( ps -> ( ch -> ph ) ) $.
$}
${
jaod.1 $e |- ( ph -> ( ps -> ch ) ) $.
jaod.2 $e |- ( ph -> ( th -> ch ) ) $.
jaod.3 $e |- ( ph -> ( ps \/ th ) ) $.
$}
${
ori.1 $e |- ( ph \/ ps ) $.
$}
${
orri.1 $e |- ( -. ph -> ps ) $.
$}
${
orrd.1 $e |- ( ph -> ( -. ps -> ch ) ) $.
orrd $p |- ( ph -> ( ps \/ ch ) ) $= ( wn wi wo pm2.54 syl ) ABECFBCGDBCHI $.
$}
${
ord.1 $e |- ( ph -> ( ps \/ ch ) ) $.
$}
${
orci.1 $e |- ph $.
$}
olc $p |- ( ph -> ( ps \/ ph ) ) $= ( wn ax-1 orrd ) ABAABCDE $.
${
orcomd.1 $e |- ( ph -> ( ps \/ ch ) ) $.
$}
${
orcoms.1 $e |- ( ( ph \/ ps ) -> ch ) $.
$}
${
orcd.1 $e |- ( ph -> ps ) $.
$}
${
orcs.1 $e |- ( ( ph \/ ps ) -> ch ) $.
$}
${
olcs.1 $e |- ( ( ph \/ ps ) -> ch ) $.
$}
${
olcnd.1 $e |- ( ph -> ( ps \/ ch ) ) $.
olcnd.2 $e |- ( ph -> -. ch ) $.
$}
${
orcnd.1 $e |- ( ph -> ( ps \/ ch ) ) $.
orcnd.2 $e |- ( ph -> -. ps ) $.
$}
${
mtord.1 $e |- ( ph -> -. ch ) $.
mtord.2 $e |- ( ph -> -. th ) $.
mtord.3 $e |- ( ph -> ( ps -> ( ch \/ th ) ) ) $.
$}
${
pm3.2ni.1 $e |- -. ph $.
pm3.2ni.2 $e |- -. ps $.
$}
pm2.07 $p |- ( ph -> ( ph \/ ph ) ) $= ( olc ) AAB $.
${
orim12i.1 $e |- ( ph -> ps ) $.
orim12i.2 $e |- ( ch -> th ) $.
$}
${
orim1i.1 $e |- ( ph -> ps ) $.
$}
${
orim12dALT.1 $e |- ( ph -> ( ps -> ch ) ) $.
orim12dALT.2 $e |- ( ph -> ( th -> ta ) ) $.
$}
${
orbi2i.1 $e |- ( ph <-> ps ) $.
$}
${
orbi12i.1 $e |- ( ph <-> ps ) $.
orbi12i.2 $e |- ( ch <-> th ) $.
$}
${
bid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
bi12d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bi12d.2 $e |- ( ph -> ( th <-> ta ) ) $.
$}
${
biorfi.1 $e |- -. ph $.
$}
${
jaao.1 $e |- ( ph -> ( ps -> ch ) ) $.
jaao.2 $e |- ( th -> ( ta -> ch ) ) $.
$}
${
jaoian.1 $e |- ( ( ph /\ ps ) -> ch ) $.
jaoian.2 $e |- ( ( th /\ ps ) -> ch ) $.
$}
${
jaodan.1 $e |- ( ( ph /\ ps ) -> ch ) $.
jaodan.2 $e |- ( ( ph /\ th ) -> ch ) $.
jaodan.3 $e |- ( ph -> ( ps \/ th ) ) $.
$}
${
orim12d.1 $e |- ( ph -> ( ps -> ch ) ) $.
orim12d.2 $e |- ( ph -> ( th -> ta ) ) $.
$}
${
orim12da.1 $e |- ( ( ph /\ ps ) -> th ) $.
orim12da.2 $e |- ( ( ph /\ ch ) -> ta ) $.
orim12da.3 $e |- ( ph -> ( ps \/ ch ) ) $.
$}
${
orim1d.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
orcanai.1 $e |- ( ph -> ( ps \/ ch ) ) $.
$}
${
orsild.1 $e |- ( ph -> -. ( ps \/ ch ) ) $.
$}
${
niabn.1 $e |- ph $.
$}
${
ninba.1 $e |- ph $.
$}
${
ecase2d.1 $e |- ( ph -> ps ) $.
ecase2d.2 $e |- ( ph -> -. ( ps /\ ch ) ) $.
ecase2d.3 $e |- ( ph -> -. ( ps /\ th ) ) $.
ecase2d.4 $e |- ( ph -> ( ta \/ ( ch \/ th ) ) ) $.
$}
${
ecase3.1 $e |- ( ph -> ch ) $.
ecase3.2 $e |- ( ps -> ch ) $.
ecase3.3 $e |- ( -. ( ph \/ ps ) -> ch ) $.
$}
${
ecase.1 $e |- ( -. ph -> ch ) $.
ecase.2 $e |- ( -. ps -> ch ) $.
ecase.3 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
ecase3d.1 $e |- ( ph -> ( ps -> th ) ) $.
ecase3d.2 $e |- ( ph -> ( ch -> th ) ) $.
ecase3d.3 $e |- ( ph -> ( -. ( ps \/ ch ) -> th ) ) $.
$}
${
ecased.1 $e |- ( ph -> ( -. ps -> th ) ) $.
ecased.2 $e |- ( ph -> ( -. ch -> th ) ) $.
ecased.3 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
ecase3ad.1 $e |- ( ph -> ( ps -> th ) ) $.
ecase3ad.2 $e |- ( ph -> ( ch -> th ) ) $.
ecase3ad.3 $e |- ( ph -> ( ( -. ps /\ -. ch ) -> th ) ) $.
$}
${
ccase.1 $e |- ( ( ph /\ ps ) -> ta ) $.
ccase.2 $e |- ( ( ch /\ ps ) -> ta ) $.
ccase.3 $e |- ( ( ph /\ th ) -> ta ) $.
ccase.4 $e |- ( ( ch /\ th ) -> ta ) $.
$}
${
ccased.1 $e |- ( ph -> ( ( ps /\ ch ) -> et ) ) $.
ccased.2 $e |- ( ph -> ( ( th /\ ch ) -> et ) ) $.
ccased.3 $e |- ( ph -> ( ( ps /\ ta ) -> et ) ) $.
ccased.4 $e |- ( ph -> ( ( th /\ ta ) -> et ) ) $.
$}
${
ccase2.1 $e |- ( ( ph /\ ps ) -> ta ) $.
ccase2.2 $e |- ( ch -> ta ) $.
ccase2.3 $e |- ( th -> ta ) $.
$}
${
4cases.1 $e |- ( ( ph /\ ps ) -> ch ) $.
4cases.2 $e |- ( ( ph /\ -. ps ) -> ch ) $.
4cases.3 $e |- ( ( -. ph /\ ps ) -> ch ) $.
4cases.4 $e |- ( ( -. ph /\ -. ps ) -> ch ) $.
$}
${
4casesdan.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
4casesdan.2 $e |- ( ( ph /\ ( ps /\ -. ch ) ) -> th ) $.
4casesdan.3 $e |- ( ( ph /\ ( -. ps /\ ch ) ) -> th ) $.
4casesdan.4 $e |- ( ( ph /\ ( -. ps /\ -. ch ) ) -> th ) $.
$}
${
cases.1 $e |- ( ph -> ( ps <-> ch ) ) $.
cases.2 $e |- ( -. ph -> ( ps <-> th ) ) $.
$}
${
prlem1.1 $e |- ( ph -> ( et <-> ch ) ) $.
prlem1.2 $e |- ( ps -> -. th ) $.
$}
${
oplem1.1 $e |- ( ph -> ( ps \/ ch ) ) $.
oplem1.2 $e |- ( ph -> ( th \/ ta ) ) $.
oplem1.3 $e |- ( ps <-> th ) $.
oplem1.4 $e |- ( ch -> ( th <-> ta ) ) $.
$}
${
jaoi2.1 $e |- ( ( ph \/ ( -. ph /\ ch ) ) -> ps ) $.
$}
${
jaoi3.1 $e |- ( ph -> ps ) $.
jaoi3.2 $e |- ( ( -. ph /\ ch ) -> ps ) $.
$}
$c , $.
$c if- $.
wif $a wff if- ( ph , ps , ch ) $.
${
casesifp.1 $e |- ( ph -> ( ps <-> ch ) ) $.
casesifp.2 $e |- ( -. ph -> ( ps <-> th ) ) $.
$}
${
ifpbi123d.1 $e |- ( ph -> ( ps <-> ta ) ) $.
ifpbi123d.2 $e |- ( ph -> ( ch <-> et ) ) $.
ifpbi123d.3 $e |- ( ph -> ( th <-> ze ) ) $.
$}
${
ifpbi23d.1 $e |- ( ph -> ( ch <-> et ) ) $.
ifpbi23d.2 $e |- ( ph -> ( th <-> ze ) ) $.
$}
${
ifpimpda.1 $e |- ( ( ph /\ ps ) -> ch ) $.
ifpimpda.2 $e |- ( ( ph /\ -. ps ) -> th ) $.
$}
${
1fpid3.1 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
elimh.1 $e |- ( ( if- ( ch , ph , ps ) <-> ph ) -> ( ta <-> ch ) ) $.
elimh.2 $e |- ( ( if- ( ch , ph , ps ) <-> ps ) -> ( ta <-> th ) ) $.
elimh.3 $e |- th $.
$}
${
dedt.1 $e |- ( ( if- ( ch , ph , ps ) <-> ph ) -> ( ta <-> th ) ) $.
dedt.2 $e |- ta $.
$}
w3o $a wff ( ph \/ ps \/ ch ) $.
w3a $a wff ( ph /\ ps /\ ch ) $.
${
3impa.1 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
3imp.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
$}
${
3impb.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
bi23imp13.1 $e |- ( ph -> ( ps <-> ( ch -> th ) ) ) $.
$}
${
3impib.1 $e |- ( ph -> ( ( ps /\ ch ) -> th ) ) $.
$}
${
3impia.1 $e |- ( ( ph /\ ps ) -> ( ch -> th ) ) $.
$}
${
3exp.1 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
3jca.1 $e |- ( ph -> ps ) $.
3jca.2 $e |- ( ph -> ch ) $.
3jca.3 $e |- ( ph -> th ) $.
$}
${
3jcad.1 $e |- ( ph -> ( ps -> ch ) ) $.
3jcad.2 $e |- ( ph -> ( ps -> th ) ) $.
3jcad.3 $e |- ( ph -> ( ps -> ta ) ) $.
$}
${
3adant.1 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
3ad2ant.1 $e |- ( ph -> ch ) $.
$}
${
3simp1i.1 $e |- ( ph /\ ps /\ ch ) $.
$}
${
3simp1d.1 $e |- ( ph -> ( ps /\ ch /\ th ) ) $.
$}
${
3simp1bi.1 $e |- ( ph <-> ( ps /\ ch /\ th ) ) $.
$}
${
3anim123i.1 $e |- ( ph -> ps ) $.
3anim123i.2 $e |- ( ch -> th ) $.
3anim123i.3 $e |- ( ta -> et ) $.
$}
${
3animi.1 $e |- ( ph -> ps ) $.
$}
${
bi3.1 $e |- ( ph <-> ps ) $.
bi3.2 $e |- ( ch <-> th ) $.
bi3.3 $e |- ( ta <-> et ) $.
$}
${
3anbi1i.1 $e |- ( ph <-> ps ) $.
$}
${
syl3an.1 $e |- ( ph -> ps ) $.
syl3an.2 $e |- ( ch -> th ) $.
syl3an.3 $e |- ( ta -> et ) $.
syl3an.4 $e |- ( ( ps /\ th /\ et ) -> ze ) $.
$}
${
syl3anb.1 $e |- ( ph <-> ps ) $.
syl3anb.2 $e |- ( ch <-> th ) $.
syl3anb.3 $e |- ( ta <-> et ) $.
syl3anb.4 $e |- ( ( ps /\ th /\ et ) -> ze ) $.
$}
${
syl3anbr.1 $e |- ( ps <-> ph ) $.
syl3anbr.2 $e |- ( th <-> ch ) $.
syl3anbr.3 $e |- ( et <-> ta ) $.
syl3anbr.4 $e |- ( ( ps /\ th /\ et ) -> ze ) $.
$}
${
syl3an1.1 $e |- ( ph -> ps ) $.
syl3an1.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syl3an2.1 $e |- ( ph -> ch ) $.
syl3an2.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syl3an3.1 $e |- ( ph -> th ) $.
syl3an3.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syl3an132.1 $e |- ( ph -> ps ) $.
syl3an132.2 $e |- ( ( ch /\ th ) -> ta ) $.
syl3an132.3 $e |- ( ( ps /\ ta ) -> et ) $.
$}
${
3adantl.1 $e |- ( ( ( ph /\ ps ) /\ ch ) -> th ) $.
$}
${
3adantr.1 $e |- ( ( ph /\ ( ps /\ ch ) ) -> th ) $.
$}
${
ad4ant3.1 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
3ad2antl.1 $e |- ( ( ph /\ ch ) -> th ) $.
$}
${
3anibar.1 $e |- ( ( ph /\ ps /\ ch ) -> ( th <-> ( ch /\ ta ) ) ) $.
$}
${
3mixi.1 $e |- ph $.
$}
${
3mixd.1 $e |- ( ph -> ps ) $.
$}
${
3pm3.2i.1 $e |- ph $.
3pm3.2i.2 $e |- ps $.
3pm3.2i.3 $e |- ch $.
$}
${
mpbir3an.1 $e |- ps $.
mpbir3an.2 $e |- ch $.
mpbir3an.3 $e |- th $.
mpbir3an.4 $e |- ( ph <-> ( ps /\ ch /\ th ) ) $.
$}
${
mpbir3and.1 $e |- ( ph -> ch ) $.
mpbir3and.2 $e |- ( ph -> th ) $.
mpbir3and.3 $e |- ( ph -> ta ) $.
mpbir3and.4 $e |- ( ph -> ( ps <-> ( ch /\ th /\ ta ) ) ) $.
$}
${
syl3anbrc.1 $e |- ( ph -> ps ) $.
syl3anbrc.2 $e |- ( ph -> ch ) $.
syl3anbrc.3 $e |- ( ph -> th ) $.
syl3anbrc.4 $e |- ( ta <-> ( ps /\ ch /\ th ) ) $.
$}
${
syl21anbrc.1 $e |- ( ph -> ps ) $.
syl21anbrc.2 $e |- ( ph -> ch ) $.
syl21anbrc.3 $e |- ( ph -> th ) $.
syl21anbrc.4 $e |- ( ta <-> ( ( ps /\ ch ) /\ th ) ) $.
$}
${
3imp3i2an.1 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
3imp3i2an.2 $e |- ( ( ph /\ ch ) -> ta ) $.
3imp3i2an.3 $e |- ( ( th /\ ta ) -> et ) $.
$}
${
ex3.1 $e |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) -> ta ) $.
$}
${
3imp1.1 $e |- ( ph -> ( ps -> ( ch -> ( th -> ta ) ) ) ) $.
$}
${
3impdi.1 $e |- ( ( ( ph /\ ps ) /\ ( ph /\ ch ) ) -> th ) $.
$}
${
3impdir.1 $e |- ( ( ( ph /\ ps ) /\ ( ch /\ ps ) ) -> th ) $.
$}
${
3exp1.1 $e |- ( ( ( ph /\ ps /\ ch ) /\ th ) -> ta ) $.
$}
${
3expd.1 $e |- ( ph -> ( ( ps /\ ch /\ th ) -> ta ) ) $.
$}
${
3exp2.1 $e |- ( ( ph /\ ( ps /\ ch /\ th ) ) -> ta ) $.
$}
${
exp5o.1 $e |- ( ( ph /\ ps /\ ch ) -> ( ( th /\ ta ) -> et ) ) $.
$}
${
exp516.1 $e |- ( ( ( ph /\ ( ps /\ ch /\ th ) ) /\ ta ) -> et ) $.
$}
${
exp520.1 $e |- ( ( ( ph /\ ps /\ ch ) /\ ( th /\ ta ) ) -> et ) $.
$}
${
3an1rs.1 $e |- ( ( ( ph /\ ps /\ ch ) /\ th ) -> ta ) $.
$}
${
3anasss.1 $e |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) -> ta ) $.
$}
${
3anassrs.1 $e |- ( ( ph /\ ( ps /\ ch /\ th ) ) -> ta ) $.
$}
${
ad5ant.1 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
ad5ant2345.1 $e |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) -> ta ) $.
$}
${
syl3anc.1 $e |- ( ph -> ps ) $.
syl3anc.2 $e |- ( ph -> ch ) $.
syl3anc.3 $e |- ( ph -> th ) $.
${
syl3anc.4 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
syl3Xanc.4 $e |- ( ph -> ta ) $.
${
syl13anc.5 $e |- ( ( ps /\ ( ch /\ th /\ ta ) ) -> et ) $.
$}
${
syl31anc.5 $e |- ( ( ( ps /\ ch /\ th ) /\ ta ) -> et ) $.
$}
${
syl112anc.5 $e |- ( ( ps /\ ch /\ ( th /\ ta ) ) -> et ) $.
$}
${
syl121anc.5 $e |- ( ( ps /\ ( ch /\ th ) /\ ta ) -> et ) $.
$}
${
syl211anc.5 $e |- ( ( ( ps /\ ch ) /\ th /\ ta ) -> et ) $.
$}
syl23anc.5 $e |- ( ph -> et ) $.
${
syl23anc.6 $e |- ( ( ( ps /\ ch ) /\ ( th /\ ta /\ et ) ) -> ze ) $.
$}
${
syl32anc.6 $e |- ( ( ( ps /\ ch /\ th ) /\ ( ta /\ et ) ) -> ze ) $.
$}
${
syl122anc.6 $e |- ( ( ps /\ ( ch /\ th ) /\ ( ta /\ et ) ) -> ze ) $.
$}
${
syl212anc.6 $e |- ( ( ( ps /\ ch ) /\ th /\ ( ta /\ et ) ) -> ze ) $.
$}
${
syl221anc.6 $e |- ( ( ( ps /\ ch ) /\ ( th /\ ta ) /\ et ) -> ze ) $.
$}
${
syl113anc.6 $e |- ( ( ps /\ ch /\ ( th /\ ta /\ et ) ) -> ze ) $.
$}
${
syl131anc.6 $e |- ( ( ps /\ ( ch /\ th /\ ta ) /\ et ) -> ze ) $.
$}
${
syl311anc.6 $e |- ( ( ( ps /\ ch /\ th ) /\ ta /\ et ) -> ze ) $.
$}
syl33anc.6 $e |- ( ph -> ze ) $.
${
syl33anc.7 $e |- ( ( ( ps /\ ch /\ th ) /\ ( ta /\ et /\ ze ) ) -> si ) $.
$}
${
syl222anc.7 $e |- ( ( ( ps /\ ch ) /\ ( th /\ ta ) /\ ( et /\ ze ) ) -> si ) $.
$}
${
syl123anc.7 $e |- ( ( ps /\ ( ch /\ th ) /\ ( ta /\ et /\ ze ) ) -> si ) $.
$}
${
syl132anc.7 $e |- ( ( ps /\ ( ch /\ th /\ ta ) /\ ( et /\ ze ) ) -> si ) $.
$}
${
syl213anc.7 $e |- ( ( ( ps /\ ch ) /\ th /\ ( ta /\ et /\ ze ) ) -> si ) $.
$}
${
syl231anc.7 $e |- ( ( ( ps /\ ch ) /\ ( th /\ ta /\ et ) /\ ze ) -> si ) $.
$}
${
syl312anc.7 $e |- ( ( ( ps /\ ch /\ th ) /\ ta /\ ( et /\ ze ) ) -> si ) $.
$}
${
syl321anc.7 $e |- ( ( ( ps /\ ch /\ th ) /\ ( ta /\ et ) /\ ze ) -> si ) $.
$}
syl133anc.7 $e |- ( ph -> si ) $.
${
syl133anc.8 $e |- ( ( ps /\ ( ch /\ th /\ ta ) /\ ( et /\ ze /\ si ) ) -> rh ) $.
$}
${
syl313anc.8 $e |- ( ( ( ps /\ ch /\ th ) /\ ta /\ ( et /\ ze /\ si ) ) -> rh ) $.
$}
${
syl331anc.8 $e |- ( ( ( ps /\ ch /\ th ) /\ ( ta /\ et /\ ze ) /\ si ) -> rh ) $.
$}
${
syl223anc.8 $e |- ( ( ( ps /\ ch ) /\ ( th /\ ta ) /\ ( et /\ ze /\ si ) ) -> rh ) $.
$}
${
syl232anc.8 $e |- ( ( ( ps /\ ch ) /\ ( th /\ ta /\ et ) /\ ( ze /\ si ) ) -> rh ) $.
$}
${
syl322anc.8 $e |- ( ( ( ps /\ ch /\ th ) /\ ( ta /\ et ) /\ ( ze /\ si ) ) -> rh ) $.
$}
syl233anc.8 $e |- ( ph -> rh ) $.
${
syl233anc.9 $e |- ( ( ( ps /\ ch ) /\ ( th /\ ta /\ et ) /\ ( ze /\ si /\ rh ) ) -> mu ) $.
$}
${
syl323anc.9 $e |- ( ( ( ps /\ ch /\ th ) /\ ( ta /\ et ) /\ ( ze /\ si /\ rh ) ) -> mu ) $.
$}
${
syl332anc.9 $e |- ( ( ( ps /\ ch /\ th ) /\ ( ta /\ et /\ ze ) /\ ( si /\ rh ) ) -> mu ) $.
$}
syl333anc.9 $e |- ( ph -> mu ) $.
${
syl333anc.10 $e |- ( ( ( ps /\ ch /\ th ) /\ ( ta /\ et /\ ze ) /\ ( si /\ rh /\ mu ) ) -> la ) $.
$}
$}
${
syl3an1b.1 $e |- ( ph <-> ps ) $.
syl3an1b.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syl3an2b.1 $e |- ( ph <-> ch ) $.
syl3an2b.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syl3an3b.1 $e |- ( ph <-> th ) $.
syl3an3b.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syl3an1br.1 $e |- ( ps <-> ph ) $.
syl3an1br.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syl3an2br.1 $e |- ( ch <-> ph ) $.
syl3an2br.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syl3an3br.1 $e |- ( th <-> ph ) $.
syl3an3br.2 $e |- ( ( ps /\ ch /\ th ) -> ta ) $.
$}
${
syld3an3.1 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
syld3an3.2 $e |- ( ( ph /\ ps /\ th ) -> ta ) $.
$}
${
syld3an1.1 $e |- ( ( ch /\ ps /\ th ) -> ph ) $.
syld3an1.2 $e |- ( ( ph /\ ps /\ th ) -> ta ) $.
$}
${
syld3an2.1 $e |- ( ( ph /\ ch /\ th ) -> ps ) $.
syld3an2.2 $e |- ( ( ph /\ ps /\ th ) -> ta ) $.
$}
${
syl3anl1.1 $e |- ( ph -> ps ) $.
syl3anl1.2 $e |- ( ( ( ps /\ ch /\ th ) /\ ta ) -> et ) $.
$}
${
syl3anl2.1 $e |- ( ph -> ch ) $.
syl3anl2.2 $e |- ( ( ( ps /\ ch /\ th ) /\ ta ) -> et ) $.
$}
${
syl3anl3.1 $e |- ( ph -> th ) $.
syl3anl3.2 $e |- ( ( ( ps /\ ch /\ th ) /\ ta ) -> et ) $.
$}
${
syl3anl.1 $e |- ( ph -> ps ) $.
syl3anl.2 $e |- ( ch -> th ) $.
syl3anl.3 $e |- ( ta -> et ) $.
syl3anl.4 $e |- ( ( ( ps /\ th /\ et ) /\ ze ) -> si ) $.
$}
${
syl3anr1.1 $e |- ( ph -> ps ) $.
syl3anr1.2 $e |- ( ( ch /\ ( ps /\ th /\ ta ) ) -> et ) $.
$}
${
syl3anr2.1 $e |- ( ph -> th ) $.
syl3anr2.2 $e |- ( ( ch /\ ( ps /\ th /\ ta ) ) -> et ) $.
$}
${
syl3anr3.1 $e |- ( ph -> ta ) $.
syl3anr3.2 $e |- ( ( ch /\ ( ps /\ th /\ ta ) ) -> et ) $.
$}
${
3anidm12.1 $e |- ( ( ph /\ ph /\ ps ) -> ch ) $.
$}
${
3anidm13.1 $e |- ( ( ph /\ ps /\ ph ) -> ch ) $.
$}
${
3anidm23.1 $e |- ( ( ph /\ ps /\ ps ) -> ch ) $.
$}
${
syl2an3an.1 $e |- ( ph -> ps ) $.
syl2an3an.2 $e |- ( ph -> ch ) $.
syl2an3an.3 $e |- ( th -> ta ) $.
syl2an3an.4 $e |- ( ( ps /\ ch /\ ta ) -> et ) $.
$}
${
syl2an23an.1 $e |- ( ph -> ps ) $.
syl2an23an.2 $e |- ( ph -> ch ) $.
syl2an23an.3 $e |- ( ( th /\ ph ) -> ta ) $.
syl2an23an.4 $e |- ( ( ps /\ ch /\ ta ) -> et ) $.
$}
${
3ori.1 $e |- ( ph \/ ps \/ ch ) $.
$}
${
3jaoi.1 $e |- ( ph -> ps ) $.
3jaoi.2 $e |- ( ch -> ps ) $.
3jaoi.3 $e |- ( th -> ps ) $.
$}
${
3jaod.1 $e |- ( ph -> ( ps -> ch ) ) $.
3jaod.2 $e |- ( ph -> ( th -> ch ) ) $.
3jaod.3 $e |- ( ph -> ( ta -> ch ) ) $.
$}
${
3jaoian.1 $e |- ( ( ph /\ ps ) -> ch ) $.
3jaoian.2 $e |- ( ( th /\ ps ) -> ch ) $.
3jaoian.3 $e |- ( ( ta /\ ps ) -> ch ) $.
$}
${
3jaodan.1 $e |- ( ( ph /\ ps ) -> ch ) $.
3jaodan.2 $e |- ( ( ph /\ th ) -> ch ) $.
3jaodan.3 $e |- ( ( ph /\ ta ) -> ch ) $.
$}
${
mpjao3dan.1 $e |- ( ( ph /\ ps ) -> ch ) $.
mpjao3dan.2 $e |- ( ( ph /\ th ) -> ch ) $.
mpjao3dan.3 $e |- ( ( ph /\ ta ) -> ch ) $.
mpjao3dan.4 $e |- ( ph -> ( ps \/ th \/ ta ) ) $.
$}
${
3jaao.1 $e |- ( ph -> ( ps -> ch ) ) $.
3jaao.2 $e |- ( th -> ( ta -> ch ) ) $.
3jaao.3 $e |- ( et -> ( ze -> ch ) ) $.
$}
${
syl3an9b.1 $e |- ( ph -> ( ps <-> ch ) ) $.
syl3an9b.2 $e |- ( th -> ( ch <-> ta ) ) $.
syl3an9b.3 $e |- ( et -> ( ta <-> ze ) ) $.
$}
${
bi3d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
bi3d.2 $e |- ( ph -> ( th <-> ta ) ) $.
bi3d.3 $e |- ( ph -> ( et <-> ze ) ) $.
$}
${
3anbi12d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
3anbi12d.2 $e |- ( ph -> ( th <-> ta ) ) $.
$}
${
3anbi1d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
3anim123d.1 $e |- ( ph -> ( ps -> ch ) ) $.
3anim123d.2 $e |- ( ph -> ( th -> ta ) ) $.
3anim123d.3 $e |- ( ph -> ( et -> ze ) ) $.
$}
${
3orim123da.1 $e |- ( ph -> ( ps \/ th \/ et ) ) $.
3orim123da.2 $e |- ( ( ph /\ ps ) -> ch ) $.
3orim123da.3 $e |- ( ( ph /\ th ) -> ta ) $.
3orim123da.4 $e |- ( ( ph /\ et ) -> ze ) $.
$}
${
mp3an1.1 $e |- ph $.
mp3an1.2 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mp3an2.1 $e |- ps $.
mp3an2.2 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mp3an3.1 $e |- ch $.
mp3an3.2 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mp3an12.1 $e |- ph $.
mp3an12.2 $e |- ps $.
mp3an12.3 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mp3an13.1 $e |- ph $.
mp3an13.2 $e |- ch $.
mp3an13.3 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mp3an23.1 $e |- ps $.
mp3an23.2 $e |- ch $.
mp3an23.3 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mp3an1i.1 $e |- ps $.
mp3an1i.2 $e |- ( ph -> ( ( ps /\ ch /\ th ) -> ta ) ) $.
$}
${
mp3anl1.1 $e |- ph $.
mp3anl1.2 $e |- ( ( ( ph /\ ps /\ ch ) /\ th ) -> ta ) $.
$}
${
mp3anl2.1 $e |- ps $.
mp3anl2.2 $e |- ( ( ( ph /\ ps /\ ch ) /\ th ) -> ta ) $.
$}
${
mp3anl3.1 $e |- ch $.
mp3anl3.2 $e |- ( ( ( ph /\ ps /\ ch ) /\ th ) -> ta ) $.
$}
${
mp3anr1.1 $e |- ps $.
mp3anr1.2 $e |- ( ( ph /\ ( ps /\ ch /\ th ) ) -> ta ) $.
$}
${
mp3anr2.1 $e |- ch $.
mp3anr2.2 $e |- ( ( ph /\ ( ps /\ ch /\ th ) ) -> ta ) $.
$}
${
mp3anr3.1 $e |- th $.
mp3anr3.2 $e |- ( ( ph /\ ( ps /\ ch /\ th ) ) -> ta ) $.
$}
${
mp3an.1 $e |- ph $.
mp3an.2 $e |- ps $.
mp3an.3 $e |- ch $.
mp3an.4 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mpd3an3.2 $e |- ( ( ph /\ ps ) -> ch ) $.
mpd3an3.3 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mpd3an23.1 $e |- ( ph -> ps ) $.
mpd3an23.2 $e |- ( ph -> ch ) $.
mpd3an23.3 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
mp3and.1 $e |- ( ph -> ps ) $.
mp3and.2 $e |- ( ph -> ch ) $.
mp3and.3 $e |- ( ph -> th ) $.
mp3and.4 $e |- ( ph -> ( ( ps /\ ch /\ th ) -> ta ) ) $.
$}
${
mp3an12i.1 $e |- ph $.
mp3an12i.2 $e |- ps $.
mp3an12i.3 $e |- ( ch -> th ) $.
mp3an12i.4 $e |- ( ( ph /\ ps /\ th ) -> ta ) $.
$}
${
mp3an2i.1 $e |- ph $.
mp3an2i.2 $e |- ( ps -> ch ) $.
mp3an2i.3 $e |- ( ps -> th ) $.
mp3an2i.4 $e |- ( ( ph /\ ch /\ th ) -> ta ) $.
$}
${
mp3an3an.1 $e |- ph $.
mp3an3an.2 $e |- ( ps -> ch ) $.
mp3an3an.3 $e |- ( th -> ta ) $.
mp3an3an.4 $e |- ( ( ph /\ ch /\ ta ) -> et ) $.
$}
${
mp3an2ani.1 $e |- ph $.
mp3an2ani.2 $e |- ( ps -> ch ) $.
mp3an2ani.3 $e |- ( ( ps /\ th ) -> ta ) $.
mp3an2ani.4 $e |- ( ( ph /\ ch /\ ta ) -> et ) $.
$}
${
biimp3a.1 $e |- ( ( ph /\ ps ) -> ( ch <-> th ) ) $.
$}
${
3anandis.1 $e |- ( ( ( ph /\ ps ) /\ ( ph /\ ch ) /\ ( ph /\ th ) ) -> ta ) $.
$}
${
3anandirs.1 $e |- ( ( ( ph /\ th ) /\ ( ps /\ th ) /\ ( ch /\ th ) ) -> ta ) $.
$}
${
ecase13d.1 $e |- ( ph -> -. ch ) $.
ecase13d.2 $e |- ( ph -> -. th ) $.
ecase13d.3 $e |- ( ph -> ( ch \/ ps \/ th ) ) $.
$}
${
ecase23d.1 $e |- ( ph -> -. ch ) $.
ecase23d.2 $e |- ( ph -> -. th ) $.
ecase23d.3 $e |- ( ph -> ( ps \/ ch \/ th ) ) $.
$}
${
ecase33d.1 $e |- ( ph -> -. ps ) $.
ecase33d.2 $e |- ( ph -> -. ch ) $.
ecase33d.3 $e |- ( ph -> ( ps \/ ch \/ th ) ) $.
$}
${
3ecase.1 $e |- ( -. ph -> th ) $.
3ecase.2 $e |- ( -. ps -> th ) $.
3ecase.3 $e |- ( -. ch -> th ) $.
3ecase.4 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
3biorfd.1 $e |- ( ph -> -. th ) $.
3biorfd.2 $e |- ( ph -> -. ch ) $.
$}
${
3biantd.1 $e |- ( ph -> th ) $.
$}
${
intn3and.1 $e |- ( ph -> -. ps ) $.
$}
${
3pm3.2ni.1 $e |- -. ph $.
3pm3.2ni.2 $e |- -. ps $.
3pm3.2ni.3 $e |- -. ch $.
$}
${
an42ds.1 $e |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) -> ta ) $.
$}
$c -/\ $.
wnan $a wff ( ph -/\ ps ) $.
${
nanbii.1 $e |- ( ph <-> ps ) $.
nanbi12i.2 $e |- ( ch <-> th ) $.
$}
${
nanbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
nanbi12d.2 $e |- ( ph -> ( th <-> ta ) ) $.
$}
$c \/_ $.
wxo $a wff ( ph \/_ ps ) $.
${
xorbi12.1 $e |- ( ph <-> ps ) $.
xorbi12.2 $e |- ( ch <-> th ) $.
$}
${
xor12d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
xor12d.2 $e |- ( ph -> ( th <-> ta ) ) $.
$}
$c -\/ $.
wnor $a wff ( ph -\/ ps ) $.
$c A. $.
$c setvar $.
${
$v x $.
vx.wal $f setvar x $.
wal $a wff A. x ph $.
$}
$c class $.
${
$v x $.
vx.cv $f setvar x $.
cv $a class x $.
$}
$c = $.
${
$v A $.
$v B $.
cA.wceq $f class A $.
cB.wceq $f class B $.
wceq $a wff A = B $.
$}
$c T. $.
wtru $a wff T. $.
${
$v x $.
$v y $.
vx.tru $f setvar x $.
vy.tru $f setvar y $.
trujust $p |- ( ( A. x x = x -> A. x x = x ) <-> ( A. y y = y -> A. y y = y ) ) $= ( cv wceq wal monothetic ) ACZGDAEBCZHDBEF $.
df-tru $a |- ( T. <-> ( A. x x = x -> A. x x = x ) ) $.
tru $p |- T. $= ( vx.tru wtru cv wceq wal wi id df-tru mpbir ) BACZJDAEZKFKGAHI $.
$}
${
mptru.1 $e |- ( T. -> ph ) $.
$}
${
bitru.1 $e |- ph $.
$}
$c F. $.
wfal $a wff F. $.
df-fal $a |- ( F. <-> -. T. ) $.
fal $p |- -. F. $= ( wfal wtru wn tru notnoti df-fal mtbir ) ABCBDEFG $.
${
bifal.1 $e |- -. ph $.
$}
${
inegd.1 $e |- ( ( ph /\ ps ) -> F. ) $.
$}
${
efald.1 $e |- ( ( ph /\ -. ps ) -> F. ) $.
$}
${
pm2.21fal.1 $e |- ( ph -> ps ) $.
pm2.21fal.2 $e |- ( ph -> -. ps ) $.
$}
$c hadd $.
whad $a wff hadd ( ph , ps , ch ) $.
${
hadbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
hadbid.2 $e |- ( ph -> ( th <-> ta ) ) $.
hadbid.3 $e |- ( ph -> ( et <-> ze ) ) $.
$}
${
hadbii.1 $e |- ( ph <-> ps ) $.
hadbii.2 $e |- ( ch <-> th ) $.
hadbii.3 $e |- ( ta <-> et ) $.
$}
$c cadd $.
wcad $a wff cadd ( ph , ps , ch ) $.
${
cadbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
cadbid.2 $e |- ( ph -> ( th <-> ta ) ) $.
cadbid.3 $e |- ( ph -> ( et <-> ze ) ) $.
$}
${
cadbii.1 $e |- ( ph <-> ps ) $.
cadbii.2 $e |- ( ch <-> th ) $.
cadbii.3 $e |- ( ta <-> et ) $.
$}
${
luklem1.1 $e |- ( ph -> ps ) $.
luklem1.2 $e |- ( ps -> ch ) $.
$}
${
nic-jmin $e |- ph $.
nic-jmaj $e |- ( ph -/\ ( ch -/\ ps ) ) $.
$}
${
nic-imp.1 $e |- ( ph -/\ ( ch -/\ ps ) ) $.
$}
${
nic-idlem2.1 $e |- ( et -/\ ( ( ph -/\ ( ch -/\ ps ) ) -/\ th ) ) $.
$}
${
nic-isw1.1 $e |- ( th -/\ ph ) $.
$}
${
nic-isw2.1 $e |- ( ps -/\ ( th -/\ ph ) ) $.
$}
${
nic-iimp1.1 $e |- ( ph -/\ ( ch -/\ ps ) ) $.
nic-iimp1.2 $e |- ( th -/\ ch ) $.
$}
${
nic-iimp2.1 $e |- ( ( ph -/\ ps ) -/\ ( ch -/\ ch ) ) $.
nic-iimp2.2 $e |- ( th -/\ ph ) $.
$}
${
nic-idel.1 $e |- ( ph -/\ ( ch -/\ ps ) ) $.
$}
${
nic-ich.1 $e |- ( ph -/\ ( ps -/\ ps ) ) $.
nic-ich.2 $e |- ( ps -/\ ( ch -/\ ch ) ) $.
$}
${
nic-idbl.1 $e |- ( ph -/\ ( ps -/\ ps ) ) $.
$}
${
nic-bi1.1 $e |- ( ( ph -/\ ps ) -/\ ( ( ph -/\ ph ) -/\ ( ps -/\ ps ) ) ) $.
$}
${
nic-bi2.1 $e |- ( ( ph -/\ ps ) -/\ ( ( ph -/\ ph ) -/\ ( ps -/\ ps ) ) ) $.
$}
${
nic-smin $e |- ph $.
nic-smaj $e |- ( ph -> ps ) $.
$}
${
tbwsyl.1 $e |- ( ph -> ps ) $.
tbwsyl.2 $e |- ( ps -> ch ) $.
$}
${
anmp.min $e |- ph $.
anmp.maj $e |- ( -. ph \/ ps ) $.
$}
${
rbsyl.1 $e |- ( -. ps \/ ch ) $.
rbsyl.2 $e |- ( ph \/ ps ) $.
$}
${
rblem1.1 $e |- ( -. ph \/ ps ) $.
rblem1.2 $e |- ( -. ch \/ th ) $.
$}
${
rblem4.1 $e |- ( -. ph \/ th ) $.
rblem4.2 $e |- ( -. ps \/ ta ) $.
rblem4.3 $e |- ( -. ch \/ et ) $.
$}
${
rblem6.1 $e |- -. ( -. ( -. ph \/ ps ) \/ -. ( -. ps \/ ph ) ) $.
$}
${
rblem7.1 $e |- -. ( -. ( -. ph \/ ps ) \/ -. ( -. ps \/ ph ) ) $.
$}
${
re1axmp.min $e |- ph $.
re1axmp.maj $e |- ( ph -> ps ) $.
$}
${
mptnan.min $e |- ph $.
mptnan.maj $e |- -. ( ph /\ ps ) $.
$}
${
mptxor.min $e |- ph $.
mptxor.maj $e |- ( ph \/_ ps ) $.
$}
${
mtpor.min $e |- -. ph $.
mtpor.max $e |- ( ph \/ ps ) $.
$}
${
mtpxor.min $e |- -. ph $.
mtpxor.maj $e |- ( ph \/_ ps ) $.
$}
${
stoic1.1 $e |- ( ( ph /\ ps ) -> th ) $.
$}
${
stoic2a.1 $e |- ( ( ph /\ ps ) -> ch ) $.
stoic2a.2 $e |- ( ( ph /\ ch ) -> th ) $.
$}
${
stoic2b.1 $e |- ( ( ph /\ ps ) -> ch ) $.
stoic2b.2 $e |- ( ( ph /\ ps /\ ch ) -> th ) $.
$}
${
stoic3.1 $e |- ( ( ph /\ ps ) -> ch ) $.
stoic3.2 $e |- ( ( ch /\ th ) -> ta ) $.
$}
${
stoic4a.1 $e |- ( ( ph /\ ps ) -> ch ) $.
stoic4a.2 $e |- ( ( ch /\ ph /\ th ) -> ta ) $.
$}
${
stoic4b.1 $e |- ( ( ph /\ ps ) -> ch ) $.
stoic4b.2 $e |- ( ( ( ch /\ ph /\ ps ) /\ th ) -> ta ) $.
$}
$v x $.
$v y $.
$v z $.
$v w $.
$v v $.
$v u $.
$v t $.
vx $f setvar x $.
vy $f setvar y $.
vz $f setvar z $.
vw $f setvar w $.
vv $f setvar v $.
vu $f setvar u $.
vt $f setvar t $.
$c E. $.
wex $a wff E. x ph $.
df-ex $a |- ( E. x ph <-> -. A. x -. ph ) $.
alnex $p |- ( A. x -. ph <-> -. E. x ph ) $= ( wex wn wal df-ex con2bii ) ABCADBEABFG $.
eximal $p |- ( ( E. x ph -> ps ) <-> ( -. ps -> A. x -. ph ) ) $= ( wex wi wn wal df-ex imbi1i con1b bitri ) ACDZBEAFCGZFZBEBFMELNBACHIMBJK $.
$c F/ $.
wnf $a wff F/ x ph $.
${
nfi.1 $e |- ( E. x ph -> A. x ph ) $.
$}
${
nfri.1 $e |- F/ x ph $.
$}
${
nfd.1 $e |- ( ph -> ( E. x ps -> A. x ps ) ) $.
$}
${
nfrd.1 $e |- ( ph -> F/ x ps ) $.
$}
${
ax-gen.1 $e |- ph $.
ax-gen $a |- A. x ph $.
$}
${
gen2.1 $e |- ph $.
$}
${
mpg.1 $e |- ( A. x ph -> ps ) $.
mpg.2 $e |- ph $.
mpg $p |- ps $= ( wal ax-gen ax-mp ) ACFBACEGDH $.
$}
${
mpgbi.1 $e |- ( A. x ph <-> ps ) $.
mpgbi.2 $e |- ph $.
$}
${
mpgbir.1 $e |- ( ph <-> A. x ps ) $.
mpgbir.2 $e |- ps $.
$}
${
nex.1 $e |- -. ph $.
$}
${
nfth.1 $e |- ph $.
$}
${
nfnth.1 $e |- -. ph $.
$}
${
hbth.1 $e |- ph $.
$}
${
sptruw.1 $e |- ph $.
$}
ax-4 $a |- ( A. x ( ph -> ps ) -> ( A. x ph -> A. x ps ) ) $.
alim $p |- ( A. x ( ph -> ps ) -> ( A. x ph -> A. x ps ) ) $= ( ax-4 ) ABCD $.
${
alimi.1 $e |- ( ph -> ps ) $.
$}
al2im $p |- ( A. x ( ph -> ( ps -> ch ) ) -> ( A. x ph -> ( A. x ps -> A. x ch ) ) ) $= ( wi wal alim syl6 ) ABCEZEDFADFIDFBDFCDFEAIDGBCDGH $.
${
al2imi.1 $e |- ( ph -> ( ps -> ch ) ) $.
al2imi $p |- ( A. x ph -> ( A. x ps -> A. x ch ) ) $= ( wi wal al2im mpg ) ABCFFADGBDGCDGFFDABCDHEI $.
$}
${
alanimi.1 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
alimdh.1 $e |- ( ph -> A. x ph ) $.
alimdh.2 $e |- ( ph -> ( ps -> ch ) ) $.
$}
albi $p |- ( A. x ( ph <-> ps ) -> ( A. x ph <-> A. x ps ) ) $= ( wb wal biimp al2imi biimpr impbid ) ABDZCEACEBCEJABCABFGJBACABHGI $.
${
albii.1 $e |- ( ph <-> ps ) $.
albii $p |- ( A. x ph <-> A. x ps ) $= ( wb wal albi mpg ) ABEACFBCFECABCGDH $.
$}
${
sylg.1 $e |- ( ph -> A. x ps ) $.
sylg.2 $e |- ( ps -> ch ) $.
$}
${
alrimih.1 $e |- ( ph -> A. x ph ) $.
alrimih.2 $e |- ( ph -> ps ) $.
$}
${
hbxfrbi.1 $e |- ( ph <-> ps ) $.
hbxfrbi.2 $e |- ( ps -> A. x ps ) $.
$}
alex $p |- ( A. x ph <-> -. E. x -. ph ) $= ( wal wn wex notnotb albii alnex bitri ) ABCADZDZBCJBEDAKBAFGJBHI $.
exnal $p |- ( E. x -. ph <-> -. A. x ph ) $= ( wal wn wex alex con2bii ) ABCADBEABFG $.
${
aleximi.1 $e |- ( ph -> ( ps -> ch ) ) $.
aleximi $p |- ( A. x ph -> ( E. x ps -> E. x ch ) ) $= ( wal wex wn con3d al2imi alnex 3imtr3g con4d ) ADFZCDGZBDGZNCHZDFBHZDFOH PHAQRDABCEIJCDKBDKLM $.
$}
${
alexbii.1 $e |- ( ph -> ( ps <-> ch ) ) $.
alexbii $p |- ( A. x ph -> ( E. x ps <-> E. x ch ) ) $= ( wal wex biimpd aleximi biimprd impbid ) ADFBDGCDGABCDABCEHIACBDABCEJIK $.
$}
exim $p |- ( A. x ( ph -> ps ) -> ( E. x ph -> E. x ps ) ) $= ( wi id aleximi ) ABDZABCGEF $.
${
eximi.1 $e |- ( ph -> ps ) $.
eximi $p |- ( E. x ph -> E. x ps ) $= ( wi wex exim mpg ) ABEACFBCFECABCGDH $.
2eximi $p |- ( E. x E. y ph -> E. x E. y ps ) $= ( wex eximi ) ADFBDFCABDEGG $.
$}
${
eximii.1 $e |- E. x ph $.
eximii.2 $e |- ( ph -> ps ) $.
eximii $p |- E. x ps $= ( wex eximi ax-mp ) ACFBCFDABCEGH $.
$}
exbi $p |- ( A. x ( ph <-> ps ) -> ( E. x ph <-> E. x ps ) ) $= ( wb id alexbii ) ABDZABCGEF $.
${
exbii.1 $e |- ( ph <-> ps ) $.
exbii $p |- ( E. x ph <-> E. x ps ) $= ( wb wex exbi mpg ) ABEACFBCFECABCGDH $.
$}
${
2exbii.1 $e |- ( ph <-> ps ) $.
$}
${
3exbii.1 $e |- ( ph <-> ps ) $.
$}
${
nfbii.1 $e |- ( ph <-> ps ) $.
${
nfxfr.2 $e |- F/ x ps $.
$}
${
nfxfrd.2 $e |- ( ch -> F/ x ps ) $.
$}
$}
${
nfn.1 $e |- F/ x ph $.
$}
${
nfnd.1 $e |- ( ph -> F/ x ps ) $.
$}
exancom $p |- ( E. x ( ph /\ ps ) <-> E. x ( ps /\ ph ) ) $= ( wa ancom exbii ) ABDBADCABEF $.
${
exan.1 $e |- E. x ph $.
exan.2 $e |- ps $.
$}
${
alrimdh.1 $e |- ( ph -> A. x ph ) $.
alrimdh.2 $e |- ( ps -> A. x ps ) $.
alrimdh.3 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
eximdh.1 $e |- ( ph -> A. x ph ) $.
eximdh.2 $e |- ( ph -> ( ps -> ch ) ) $.
eximdh $p |- ( ph -> ( E. x ps -> E. x ch ) ) $= ( wal wex wi aleximi syl ) AADGBDHCDHIEABCDFJK $.
$}
${
nexdh.1 $e |- ( ph -> A. x ph ) $.
nexdh.2 $e |- ( ph -> -. ps ) $.
$}
${
albidh.1 $e |- ( ph -> A. x ph ) $.
albidh.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
exbidh.1 $e |- ( ph -> A. x ph ) $.
exbidh.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
exsimpl $p |- ( E. x ( ph /\ ps ) -> E. x ph ) $= ( wa simpl eximi ) ABDACABEF $.
exsimpr $p |- ( E. x ( ph /\ ps ) -> E. x ps ) $= ( wa simpr eximi ) ABDBCABEF $.
${
hban.1 $e |- ( ph -> A. x ph ) $.
hban.2 $e |- ( ps -> A. x ps ) $.
hb3an.3 $e |- ( ch -> A. x ch ) $.
$}
${
19.35i.1 $e |- E. x ( ph -> ps ) $.
$}
${
19.35ri.1 $e |- ( A. x ph -> E. x ps ) $.
$}
19.40 $p |- ( E. x ( ph /\ ps ) -> ( E. x ph /\ E. x ps ) ) $= ( wa wex exsimpl exsimpr jca ) ABDCEACEBCEABCFABCGH $.
${
nfimd.1 $e |- ( ph -> F/ x ps ) $.
nfimd.2 $e |- ( ph -> F/ x ch ) $.
$}
${
nfim.1 $e |- F/ x ph $.
nfim.2 $e |- F/ x ps $.
$}
${
nfand.1 $e |- ( ph -> F/ x ps ) $.
nfand.2 $e |- ( ph -> F/ x ch ) $.
nfand.3 $e |- ( ph -> F/ x th ) $.
$}
${
nfan.1 $e |- F/ x ph $.
nfan.2 $e |- F/ x ps $.
nfan.3 $e |- F/ x ch $.
$}
${
nfbid.1 $e |- ( ph -> F/ x ps ) $.
nfbid.2 $e |- ( ph -> F/ x ch ) $.
$}
${
nf.1 $e |- F/ x ph $.
nf.2 $e |- F/ x ps $.
nf.3 $e |- F/ x ch $.
$}
${
$d x ph $.
ax-5 $a |- ( ph -> A. x ph ) $.
$}
${
$d x ps $.
$}
${
$d x ph $.
ax5e $p |- ( E. x ph -> ph ) $= ( wex wi wn wal ax-5 eximal mpbir ) ABCADAEZJBFDJBGAABHI $.
$}
${
$d x ph $.
$}
${
$d x ph $.
$}
${
$d x ps $.
$}
${
$d x ph $.
alimdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
eximdv $p |- ( ph -> ( E. x ps -> E. x ch ) ) $= ( ax-5 eximdh ) ABCDADFEG $.
$}
${
$d x ph $.
$d y ph $.
2alimdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
albidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
$d y ph $.
2albidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
$d y ph $.
$d z ph $.
3exbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
$d y ph $.
$d z ph $.
$d w ph $.
4exbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
alrimiv.1 $e |- ( ph -> ps ) $.
$}
${
$d x ph $.
$d y ph $.
alrimivv.1 $e |- ( ph -> ps ) $.
$}
${
$d x ph $.
$d x ps $.
alrimdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ps $.
exlimiv.1 $e |- ( ph -> ps ) $.
exlimiv $p |- ( E. x ph -> ps ) $= ( wex eximi ax5e syl ) ACEBCEBABCDFBCGH $.
exlimiiv.2 $e |- E. x ph $.
exlimiiv $p |- ps $= ( wex exlimiv ax-mp ) ACFBEABCDGH $.
$}
${
$d x ps $.
$d y ps $.
exlimivv.1 $e |- ( ph -> ps ) $.
exlimivv $p |- ( E. x E. y ph -> ps ) $= ( wex exlimiv ) ADFBCABDEGG $.
$}
${
$d x ch $.
$d x ph $.
exlimdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ch $.
$d x ph $.
$d y ch $.
$d y ph $.
exlimdvv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ch $.
$d x ph $.
exlimddv.1 $e |- ( ph -> E. x ps ) $.
exlimddv.2 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
${
$d x ph $.
nexdv.1 $e |- ( ph -> -. ps ) $.
$}
${
$d x ph $.
$d y ph $.
$}
${
$d x ph $.
$}
${
$d x ph $.
$}
${
$d x ps $.
$}
${
$d x ps $.
$}
${
$d x ps $.
$d y ps $.
$}
${
$d ph y $.
$d ps x $.
$d x y $.
$}
${
$d x ps $.
$}
${
$d x ps $.
19.36iv.1 $e |- E. x ( ph -> ps ) $.
$}
${
$d x ph $.
$}
${
$d x ph $.
19.37iv.1 $e |- E. x ( ph -> ps ) $.
$}
${
$d x ps $.
19.41v $p |- ( E. x ( ph /\ ps ) <-> ( E. x ph /\ ps ) ) $= ( wa wex 19.40 ax5e anim2i syl pm3.21 eximdv impcom impbii ) ABDZCEZACEZB DZOPBCEZDQABCFRBPBCGHIBPOBANCBAJKLM $.
$}
${
$d x ps $.
$d y ps $.
$}
${
$d x ps $.
$d y ps $.
$d z ps $.
$}
${
$d w ps $.
$d x ps $.
$d y ps $.
$d z ps $.
$}
${
$d x ph $.
19.42v $p |- ( E. x ( ph /\ ps ) <-> ( ph /\ E. x ps ) ) $= ( wa wex 19.41v exancom ancom 3bitr4i ) BADCEBCEZADABDCEAJDBACFABCGAJHI $.
$}
${
$d y ph $.
exdistr $p |- ( E. x E. y ( ph /\ ps ) <-> E. x ( ph /\ E. y ps ) ) $= ( wa wex 19.42v exbii ) ABEDFABDFECABDGH $.
$}
${
$d y ph $.
$d x ps $.
$d x y $.
exdistrv $p |- ( E. x E. y ( ph /\ ps ) <-> ( E. x ph /\ E. y ps ) ) $= ( wa wex exdistr 19.41v bitri ) ABEDFCFABDFZECFACFJEABCDGAJCHI $.
$}
${
$d w ph $.
$d z ph $.
$d y ps $.
$d x ps $.
$d w y $.
$d y z $.
$d w x $.
$d x z $.
$}
${
$d x ph $.
$d y ph $.
$}
${
$d y ph $.
$d z ph $.
$}
${
$d x ph $.
$d y ph $.
$d z ph $.
$}
${
$d y ph $.
$d z ph $.
$d z ps $.
$}
${
$d y ph $.
$d z ph $.
$d w ph $.
$d z ps $.
$d w ps $.
$d w ch $.
$}
weq $p wff x = y $= ( cv wceq ) ACBCD $.
${
speimfw.2 $e |- ( x = y -> ( ph -> ps ) ) $.
speimfw $p |- ( -. A. x -. x = y -> ( A. x ph -> E. x ps ) ) $= ( weq wn wal wex df-ex biimpri com12 aleximi syl5com ) CDFZGCHGZOCIZACHBC IQPOCJKAOBCOABELMN $.
$}
${
spimfw.1 $e |- ( -. ps -> A. x -. ps ) $.
spimfw.2 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
ax12i.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
ax12i.2 $e |- ( ps -> A. x ps ) $.
$}
ax-6 $a |- -. A. x -. x = y $.
${
$d x y $.
ax6v $p |- -. A. x -. x = y $= ( ax-6 ) ABC $.
$}
${
$d x y $.
ax6ev $p |- E. x x = y $= ( weq wex wn wal ax6v df-ex mpbir ) ABCZADJEAFEABGJAHI $.
$}
${
$d x y $.
spimw.1 $e |- ( -. ps -> A. x -. ps ) $.
spimw.2 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x y $.
spimew.1 $e |- ( ph -> A. x ph ) $.
spimew.2 $e |- ( x = y -> ( ph -> ps ) ) $.
spimew $p |- ( ph -> E. x ps ) $= ( weq wn wal wex ax6v speimfw mpsyl ) CDGHCIHAACIBCJCDKEABCDFLM $.
$}
${
$d x y $.
speiv.1 $e |- ( x = y -> ( ps -> ph ) ) $.
speiv.2 $e |- ps $.
$}
${
$d x y $.
speivw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
speivw.2 $e |- ps $.
$}
${
$d x y $.
exgen.1 $e |- ph $.
$}
${
19.2d.1 $e |- ( ph -> A. x ps ) $.
$}
${
19.8w.1 $e |- ( ph -> A. x ph ) $.
$}
${
$d x y $.
$d y ph $.
spnfw.1 $e |- ( -. ph -> A. x -. ph ) $.
$}
${
spfalw.1 $e |- -. ph $.
$}
${
$d x ph $.
$}
${
$d x y $.
$d x ph $.
spimevw.1 $e |- ( x = y -> ( ph -> ps ) ) $.
spimevw $p |- ( ph -> E. x ps ) $= ( ax-5 spimew ) ABCDACFEG $.
$}
${
$d x y $.
$d x ps $.
spimvw.1 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x y ps $.
spsv.1 $e |- ( ph -> ps ) $.
$}
${
$d x y $.
$d x ps $.
spvv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d x ps $.
chvarvv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
chvarvv.2 $e |- ph $.
$}
${
$d x ps $.
$}
${
$d x ps $.
$d y ph $.
$d x y $.
$}
${
$d x ps $.
$}
${
$d x ph $.
$}
${
$d x ph $.
$}
${
$d x ps $.
$}
${
$d x ph $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
$d x y $.
$d y ph $.
$}
${
$d x y $.
$d x ph $.
$}
${
$d x y $.
$d x ps $.
equsalvw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
cbvaliw.1 $e |- ( A. x ph -> A. y A. x ph ) $.
cbvaliw.2 $e |- ( -. ps -> A. x -. ps ) $.
cbvaliw.3 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x y $.
$d x ps $.
$d y ph $.
cbvalivw.1 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
ax-7 $a |- ( x = y -> ( x = z -> y = z ) ) $.
${
$d x y $.
ax7v $p |- ( x = y -> ( x = z -> y = z ) ) $= ( ax-7 ) ABCD $.
$}
${
$d x y $.
$d x z $.
ax7v1 $p |- ( x = y -> ( x = z -> y = z ) ) $= ( ax7v ) ABCD $.
$}
${
$d x y $.
$d y z $.
ax7v2 $p |- ( x = y -> ( x = z -> y = z ) ) $= ( ax7v ) ABCD $.
$}
${
$d x y $.
equid $p |- x = x $= ( vy weq ax7v1 pm2.43i ax6ev exlimiiv ) BACZAACZBHIBAADEBAFG $.
$}
${
$d x y $.
equcomiv $p |- ( x = y -> y = x ) $= ( weq equid ax7v2 mpi ) ABCAACBACADABAEF $.
$}
${
$d x y $.
ax6evr $p |- E. x y = x $= ( weq ax6ev equcomiv eximii ) ABCBACAABDABEF $.
$}
${
$d t x $.
$d t y $.
$d t z $.
ax7 $p |- ( x = y -> ( x = z -> y = z ) ) $= ( vt weq wa wi ax7v2 ax7v1 imp a1i syl2and ax6evr exlimiiv ex ) ABEZACEZB CEZADEZPQFRGDSPDBEZQDCEZRADBHADCHTUAFRGSTUARDBCIJKLDAMNO $.
$}
equcomi $p |- ( x = y -> y = x ) $= ( weq equid ax7 mpi ) ABCAACBACADABAEF $.
${
equcomd.1 $e |- ( ph -> x = y ) $.
$}
${
equcoms.1 $e |- ( x = y -> ph ) $.
equcoms $p |- ( y = x -> ph ) $= ( weq equcomi syl ) CBEBCEACBFDG $.
$}
equtr $p |- ( x = y -> ( y = z -> x = z ) ) $= ( weq wi ax7 equcoms ) BCDACDEBABACFG $.
equtrr $p |- ( x = y -> ( z = x -> z = y ) ) $= ( weq equtr com12 ) CADABDCBDCABEF $.
equeuclr $p |- ( x = z -> ( y = z -> y = x ) ) $= ( weq wi equtrr equcoms ) BCDBADECACABFG $.
stdpc6 $p |- A. x x = x $= ( weq equid ax-gen ) AABAACD $.
${
$d x z $.
$d y z $.
$}
${
$d x y $.
spfw.1 $e |- ( -. ps -> A. x -. ps ) $.
spfw.2 $e |- ( A. x ph -> A. y A. x ph ) $.
spfw.3 $e |- ( -. ph -> A. y -. ph ) $.
spfw.4 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d x ps $.
$d y ph $.
spw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
cbvalw.1 $e |- ( A. x ph -> A. y A. x ph ) $.
cbvalw.2 $e |- ( -. ps -> A. x -. ps ) $.
cbvalw.3 $e |- ( A. y ps -> A. x A. y ps ) $.
cbvalw.4 $e |- ( -. ph -> A. y -. ph ) $.
cbvalw.5 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d x ps $.
$d y ph $.
cbvalvw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d ps y $.
$d ch x $.
$d ph x y $.
cbvaldvaw.1 $e |- ( ( ph /\ x = y ) -> ( ps <-> ch ) ) $.
$}
${
$d w z ph $.
$d x y ps $.
$d w x y z $.
cbval2vw.1 $e |- ( ( x = z /\ y = w ) -> ( ph <-> ps ) ) $.
$}
${
$v f $.
$v g $.
cbvex4vw.vf $f setvar f $.
cbvex4vw.vg $f setvar g $.
$d w z ch $.
$d u v ph $.
$d x y ps $.
$d f g ps $.
$d f g w z $.
$d u v w x y z $.
cbvex4vw.1 $e |- ( ( x = v /\ y = u ) -> ( ph <-> ps ) ) $.
cbvex4vw.2 $e |- ( ( z = f /\ w = g ) -> ( ps <-> ch ) ) $.
$}
${
$d y z $.
$d x y $.
$d z ph $.
$d y ps $.
alcomimw.1 $e |- ( y = z -> ( ph <-> ps ) ) $.
$}
${
$d ph z $.
$d ps x $.
$d x y $.
$d x z $.
excomimw.1 $e |- ( x = z -> ( ph <-> ps ) ) $.
$}
${
$d ph z $.
$d ph w $.
$d ps x $.
$d ch y $.
$d x y $.
$d y z $.
$d w x $.
alcomw.1 $e |- ( x = w -> ( ph <-> ps ) ) $.
alcomw.2 $e |- ( y = z -> ( ph <-> ch ) ) $.
$}
${
$d ph z $.
$d ph w $.
$d ps x $.
$d ch y $.
$d x y $.
$d y z $.
$d w x $.
excomw.1 $e |- ( x = w -> ( ph <-> ps ) ) $.
excomw.2 $e |- ( y = z -> ( ph <-> ch ) ) $.
$}
${
$d x y $.
hbn1fw.1 $e |- ( A. x ph -> A. y A. x ph ) $.
hbn1fw.2 $e |- ( -. ps -> A. x -. ps ) $.
hbn1fw.3 $e |- ( A. y ps -> A. x A. y ps ) $.
hbn1fw.4 $e |- ( -. ph -> A. y -. ph ) $.
hbn1fw.5 $e |- ( -. A. y ps -> A. x -. A. y ps ) $.
hbn1fw.6 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d y ph $.
$d x ps $.
$d x y $.
hbn1w.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x z $.
$d x y $.
$d z ph $.
$d x ps $.
hbalw.1 $e |- ( x = z -> ( ph <-> ps ) ) $.
hbalw.2 $e |- ( ph -> A. x ph ) $.
$}
${
$d x y $.
$d ps x $.
$d ph y $.
19.8aw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d ps x $.
$d ph y $.
exexw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y z $.
$}
${
$d x y t $.
$d y z t $.
$}
${
$d x y z $.
$}
${
$d x y u $.
$d z t u $.
$}
${
$d x y $.
$d u z $.
$d u t $.
$}
${
$d x y $.
$d v w z $.
$}
${
$v s $.
$d w s z $.
v.vs $f setvar s $.
$d x y $.
$d w s $.
$}
${
$d x y $.
$}
${
$d u v $.
$}
${
$d t u $.
$d v w z $.
$}
${
$d x y $.
$}
${
$d x y z $.
$d t y z $.
$d ph y z $.
$}
$c [ $.
$c / $.
$c ] $.
wsb $a wff [ y / x ] ph $.
${
$d x y z $.
$d t y z $.
$d ph y z $.
sbjust.1 $e |- ( A. y ( y = t -> A. x ( x = y -> ph ) ) <-> A. z ( z = t -> A. x ( x = z -> ph ) ) ) $.
$}
${
$d y z x $.
$d y z t $.
$d y z ph $.
$}
${
sbtlem.1 $e |- ph $.
$}
${
$d x y z $.
$d t y z $.
$d ph y z $.
sbt.1 $e |- ph $.
$}
${
$d y x $.
$d y t $.
$d y ph $.
$}
${
sbtALT.1 $e |- ph $.
$}
${
$d y z $.
$d x z $.
$d ph z $.
$d ps z $.
$}
${
sbimi.1 $e |- ( ph -> ps ) $.
$}
${
sb2imi.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
sbbii.1 $e |- ( ph <-> ps ) $.
$}
${
$d x ph $.
sbimdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
sbbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d y x $.
$d y t $.
$d y ph $.
$}
${
$d u x $.
$d u y $.
$d u z $.
$d u ph $.
$}
${
$d y x t $.
$d y ph $.
$}
${
$d x y z $.
$d w y $.
$}
${
$d x y $.
$}
${
$d x ph $.
$}
${
$d ph x $.
$d ph z $.
$}
${
pm11.07.1 $e |- ph $.
$}
${
$d x ph $.
$}
${
$d x y $.
$d x ph $.
$}
${
$d t x $.
sbbiiev.1 $e |- ( x = t -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d x ps $.
sbievw.is $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x ph $.
$d x ch $.
$d x y $.
sbiedvw.1 $e |- ( ( ph /\ x = y ) -> ( ps <-> ch ) ) $.
$}
${
$d x y ps $.
$d x y t $.
$d u y $.
2sbievw.1 $e |- ( ( x = t /\ y = u ) -> ( ph <-> ps ) ) $.
$}
${
$d y z $.
$}
${
$d x w $.
$d w y $.
$d w ph $.
$d w ps $.
$d x ch $.
sbievw2.1 $e |- ( x = w -> ( ph <-> ch ) ) $.
sbievw2.2 $e |- ( w = y -> ( ch <-> ps ) ) $.
$}
${
$d x z w $.
$d z ph w $.
$d y w $.
$}
${
$d x y $.
$d ph y $.
$d ps x $.
cbvsbv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d v w ph $.
$d v w x $.
$d v w y $.
$}
${
$d t u v ph $.
$d t u v x $.
$d t u v y $.
$d w ph $.
$d w x $.
$d w y $.
$d t w $.
$}
${
$d x w z $.
$d y w $.
$}
${
$d x y $.
$}
$c e. $.
${
$v A $.
$v B $.
wcel.cA $f class A $.
wcel.cB $f class B $.
wcel $a wff A e. B $.
$}
wel $p wff x e. y $= ( cv wcel ) ACBCD $.
${
$d x y $.
$}
${
$d x y $.
$d x z $.
$}
${
$d x y $.
$d y z $.
$}
${
$d t x $.
$d t y $.
$d t z $.
$}
${
$d w x z $.
$d w y $.
$}
${
$d x z $.
$d y z $.
$}
ax-9 $a |- ( x = y -> ( z e. x -> z e. y ) ) $.
${
$d x y $.
ax9v $p |- ( x = y -> ( z e. x -> z e. y ) ) $= ( ax-9 ) ABCD $.
$}
${
$d x y $.
$d x z $.
ax9v1 $p |- ( x = y -> ( z e. x -> z e. y ) ) $= ( ax9v ) ABCD $.
$}
${
$d x y $.
$d y z $.
$}
${
$d t x $.
$d t y $.
$d t z $.
$}
${
$d x z $.
$d y z $.
$}
${
$d w x z $.
$d w y $.
$}
${
$d x y $.
$}
${
$d y ph $.
$d x ps $.
$d x y $.
ax10w.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d y z $.
$d x y $.
$d z ph $.
$d y ps $.
ax11w.1 $e |- ( y = z -> ( ph <-> ps ) ) $.
$}
${
$d x ps $.
ax12wlemw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d y z $.
$d x ps $.
$d z ph $.
$d y ch $.
ax12w.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
ax12w.2 $e |- ( y = z -> ( ph <-> ch ) ) $.
$}
${
$d x y z w v $.
$}
${
$d x y $.
$d x z $.
$}
${
nf5di.1 $e |- ( ph -> F/ x ph ) $.
$}
${
nf5i.1 $e |- ( ph -> A. x ph ) $.
$}
${
nf5dh.1 $e |- ( ph -> A. x ph ) $.
nf5dh.2 $e |- ( ph -> ( ps -> A. x ps ) ) $.
$}
${
$d x ph $.
nf5dv.1 $e |- ( ph -> ( ps -> A. x ps ) ) $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
alcoms.1 $e |- ( A. x A. y ph -> ps ) $.
$}
${
hbal.1 $e |- ( ph -> A. x ph ) $.
$}
${
hbald.1 $e |- ( ph -> A. y ph ) $.
hbald.2 $e |- ( ph -> ( ps -> A. x ps ) ) $.
$}
${
$d w x y $.
$d w x z $.
$d w ph $.
$}
${
$d x z $.
$d y z $.
sbalv.1 $e |- ( [ y / x ] ph <-> ps ) $.
$}
${
$d x z w $.
$d y z w $.
$d ph w $.
hbsbw.1 $e |- ( ph -> A. z ph ) $.
$}
${
$d x z $.
$d u v x w $.
$d u v y z $.
$d u v ph $.
$}
${
nfexhe.1 $e |- ( E. x ph -> ph ) $.
$}
${
$d x y $.
$d y ph $.
$}
${
$d x y z $.
$d z ph $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
$d x y $.
$d y ph $.
$}
${
19.8ad.1 $e |- ( ph -> ps ) $.
$}
${
spi.1 $e |- A. x ph $.
$}
${
sps.1 $e |- ( ph -> ps ) $.
$}
${
spsd.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
19.21bi.1 $e |- ( ph -> A. x ps ) $.
$}
${
19.21bbi.1 $e |- ( ph -> A. x A. y ps ) $.
$}
${
19.23bi.1 $e |- ( E. x ph -> ps ) $.
$}
${
nexr.1 $e |- -. E. x ph $.
$}
${
nf5ri.1 $e |- F/ x ph $.
$}
${
nf5rd.1 $e |- ( ph -> F/ x ps ) $.
$}
${
$d x y $.
spimedv.1 $e |- ( ch -> F/ x ph ) $.
spimedv.2 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x y $.
spimefv.1 $e |- F/ x ph $.
spimefv.2 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
nfim1.1 $e |- F/ x ph $.
nfim1.2 $e |- ( ph -> F/ x ps ) $.
$}
${
19.3.1 $e |- F/ x ph $.
$}
${
19.9d.1 $e |- ( ps -> F/ x ph ) $.
$}
${
19.9.1 $e |- F/ x ph $.
$}
${
19.21.1 $e |- F/ x ph $.
$}
${
stdpc5.1 $e |- F/ x ph $.
$}
${
19.21-2.1 $e |- F/ x ph $.
19.21-2.2 $e |- F/ y ph $.
$}
${
19.23.1 $e |- F/ x ps $.
$}
${
alimd.1 $e |- F/ x ph $.
alimd.2 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
alrimi.1 $e |- F/ x ph $.
alrimi.2 $e |- ( ph -> ps ) $.
$}
${
alrimdd.1 $e |- F/ x ph $.
alrimdd.2 $e |- ( ph -> F/ x ps ) $.
alrimdd.3 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
alrimd.1 $e |- F/ x ph $.
alrimd.2 $e |- F/ x ps $.
alrimd.3 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
eximd.1 $e |- F/ x ph $.
eximd.2 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
exlimi.1 $e |- F/ x ps $.
exlimi.2 $e |- ( ph -> ps ) $.
$}
${
exlimd.1 $e |- F/ x ph $.
exlimd.2 $e |- F/ x ch $.
exlimd.3 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
exlimdd.1 $e |- F/ x ph $.
exlimdd.2 $e |- F/ x ch $.
exlimdd.3 $e |- ( ph -> E. x ps ) $.
${
exlimimdd.4 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
exlimdd.4 $e |- ( ( ph /\ ps ) -> ch ) $.
$}
$}
${
nexd.1 $e |- F/ x ph $.
nexd.2 $e |- ( ph -> -. ps ) $.
$}
${
albid.1 $e |- F/ x ph $.
albid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
19.16.1 $e |- F/ x ph $.
$}
${
19.17.1 $e |- F/ x ps $.
$}
${
19.27.1 $e |- F/ x ps $.
$}
${
19.28.1 $e |- F/ x ph $.
$}
${
19.19.1 $e |- F/ x ph $.
$}
${
19.36.1 $e |- F/ x ps $.
19.36i.2 $e |- E. x ( ph -> ps ) $.
$}
${
19.37.1 $e |- F/ x ph $.
$}
${
19.32.1 $e |- F/ x ph $.
$}
${
19.31.1 $e |- F/ x ps $.
$}
${
19.41.1 $e |- F/ x ps $.
$}
${
19.42.1 $e |- F/ x ph $.
$}
${
19.44.1 $e |- F/ x ps $.
$}
${
19.45.1 $e |- F/ x ph $.
$}
${
$d x y $.
spimfv.nf $e |- F/ x ps $.
spimfv.1 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x y $.
chvarfv.nf $e |- F/ x ps $.
chvarfv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
chvarfv.2 $e |- ph $.
$}
${
$d x y $.
$d y ph $.
cbv3v2.nf $e |- F/ x ps $.
cbv3v2.1 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x t $.
$}
${
$d x t $.
$}
${
sbimd.1 $e |- F/ x ph $.
sbimd.2 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
sbbid.1 $e |- F/ x ph $.
sbbid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
2sbbid.1 $e |- F/ y ph $.
$}
${
$d y x $.
$d y t $.
$d y ph $.
$}
${
$d y x $.
$d y t $.
$d y ph $.
$}
${
$d x y $.
$d x ph $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
$d t x $.
$d x ph $.
$}
${
$d w x y $.
$d w z $.
$d w ph $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
$d x y $.
equsalv.nf $e |- F/ x ps $.
equsalv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
sbf.1 $e |- F/ x ph $.
$}
${
sbh.1 $e |- ( ph -> A. x ph ) $.
$}
${
$d x y $.
$}
${
nfs1f.1 $e |- F/ x ph $.
$}
${
$d x y $.
$}
${
$d x y z $.
$d w y $.
$}
${
$d y t $.
$d y x $.
$d y ph $.
$}
${
$d y t $.
$d y x $.
$d y ph $.
$}
${
$d x y $.
$d x z $.
$}
${
nf5d.1 $e |- F/ x ph $.
nf5d.2 $e |- ( ph -> ( ps -> A. x ps ) ) $.
$}
${
nf5diOLD.1 $e |- ( ph -> F/ x ph ) $.
$}
${
19.9h.1 $e |- ( ph -> A. x ph ) $.
$}
${
19.21h.1 $e |- ( ph -> A. x ph ) $.
$}
${
19.23h.1 $e |- ( ps -> A. x ps ) $.
$}
${
exlimih.1 $e |- ( ps -> A. x ps ) $.
exlimih.2 $e |- ( ph -> ps ) $.
$}
${
exlimdh.1 $e |- ( ph -> A. x ph ) $.
exlimdh.2 $e |- ( ch -> A. x ch ) $.
exlimdh.3 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x y $.
equsalhw.1 $e |- ( ps -> A. x ps ) $.
equsalhw.2 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
hbn.1 $e |- ( ph -> A. x ph ) $.
$}
${
hbnd.1 $e |- ( ph -> A. x ph ) $.
hbnd.2 $e |- ( ph -> ( ps -> A. x ps ) ) $.
$}
${
hbim1.1 $e |- ( ph -> A. x ph ) $.
hbim1.2 $e |- ( ph -> ( ps -> A. x ps ) ) $.
$}
${
hbimd.1 $e |- ( ph -> A. x ph ) $.
hbimd.2 $e |- ( ph -> ( ps -> A. x ps ) ) $.
hbimd.3 $e |- ( ph -> ( ch -> A. x ch ) ) $.
$}
${
hbim.1 $e |- ( ph -> A. x ph ) $.
hbim.2 $e |- ( ps -> A. x ps ) $.
$}
${
hbOLD.1 $e |- ( ph -> A. x ph ) $.
hbOLD.2 $e |- ( ps -> A. x ps ) $.
hbOLD.3 $e |- ( ch -> A. x ch ) $.
$}
${
$d t x $.
$d t y $.
$d ps t $.
$d ph t $.
sbrim.1 $e |- F/ x ph $.
$}
${
sblim.1 $e |- F/ x ps $.
$}
${
sblbis.1 $e |- ( [ y / x ] ph <-> ps ) $.
$}
${
sbrbis.1 $e |- ( [ y / x ] ph <-> ps ) $.
$}
${
sbrbif.1 $e |- F/ x ch $.
sbrbif.2 $e |- ( [ y / x ] ph <-> ps ) $.
$}
${
$d x y $.
$d x z $.
$}
${
$d x y $.
sbiev.1 $e |- F/ x ps $.
sbiev.2 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
sbiedw.1 $e |- F/ x ph $.
sbiedw.2 $e |- ( ph -> F/ x ch ) $.
sbiedw.3 $e |- ( ph -> ( x = y -> ( ps <-> ch ) ) ) $.
$}
${
axc4i.1 $e |- ( A. x ph -> ps ) $.
$}
${
nfal.1 $e |- F/ x ph $.
$}
${
nfex.1 $e |- F/ x ph $.
$}
${
hbex.1 $e |- ( ph -> A. x ph ) $.
$}
${
nfnf.1 $e |- F/ x ph $.
$}
${
nfald.1 $e |- F/ y ph $.
nfald.2 $e |- ( ph -> F/ x ps ) $.
$}
${
$d w x z $.
$d w y z $.
$d w ph $.
nfsbv.nf $e |- F/ z ph $.
$}
${
$d x z $.
$d y z $.
sbco2v.1 $e |- F/ z ph $.
$}
${
aaan.1 $e |- F/ y ph $.
aaan.2 $e |- F/ x ps $.
$}
${
eeor.1 $e |- F/ y ph $.
eeor.2 $e |- F/ x ps $.
$}
${
$d x y $.
cbv3v.nf1 $e |- F/ y ph $.
cbv3v.nf2 $e |- F/ x ps $.
cbv3v.1 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x y $.
cbv1v.1 $e |- F/ x ph $.
cbv1v.2 $e |- F/ y ph $.
cbv1v.3 $e |- ( ph -> F/ y ps ) $.
cbv1v.4 $e |- ( ph -> F/ x ch ) $.
cbv1v.5 $e |- ( ph -> ( x = y -> ( ps -> ch ) ) ) $.
$}
${
$d x y $.
cbv2w.1 $e |- F/ x ph $.
cbv2w.2 $e |- F/ y ph $.
cbv2w.3 $e |- ( ph -> F/ y ps ) $.
cbv2w.4 $e |- ( ph -> F/ x ch ) $.
cbv2w.5 $e |- ( ph -> ( x = y -> ( ps <-> ch ) ) ) $.
$}
${
$d x ph $.
$d x ch $.
$d x y $.
cbvaldw.1 $e |- F/ y ph $.
cbvaldw.2 $e |- ( ph -> F/ y ps ) $.
cbvaldw.3 $e |- ( ph -> ( x = y -> ( ps <-> ch ) ) ) $.
$}
${
$d x y $.
cbv3hv.nf1 $e |- ( ph -> A. y ph ) $.
cbv3hv.nf2 $e |- ( ps -> A. x ps ) $.
cbv3hv.1 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x y $.
cbvalv1.nf1 $e |- F/ y ph $.
cbvalv1.nf2 $e |- F/ x ps $.
cbvalv1.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y z w $.
cbval2v.1 $e |- F/ z ph $.
cbval2v.2 $e |- F/ w ph $.
cbval2v.3 $e |- F/ x ps $.
cbval2v.4 $e |- F/ y ps $.
cbval2v.5 $e |- ( ( x = z /\ y = w ) -> ( ph <-> ps ) ) $.
$}
${
$d x z $.
$d y z $.
dvelimhw.1 $e |- ( ph -> A. x ph ) $.
dvelimhw.2 $e |- ( ps -> A. z ps ) $.
dvelimhw.3 $e |- ( z = y -> ( ph <-> ps ) ) $.
dvelimhw.4 $e |- ( -. A. x x = y -> ( y = z -> A. x y = z ) ) $.
$}
${
$d ph y $.
$d ps x $.
$}
${
$d x ps $.
$d y ph $.
$}
${
eean.1 $e |- F/ y ph $.
eean.2 $e |- F/ x ps $.
$}
${
$d y ph $.
$d x ps $.
$}
${
$d y ph $.
$d z ph $.
$d x ps $.
$d z ps $.
$d x ch $.
$d y ch $.
$}
${
$d z ph $.
$d w ph $.
$d x ps $.
$d y ps $.
$}
${
$d ph y $.
$d x y $.
$}
${
$d x y $.
sb8f.nf $e |- F/ y ph $.
$}
${
$d z x $.
$d z w y $.
2sb8ef.1 $e |- F/ w ph $.
2sb8ef.2 $e |- F/ z ph $.
$}
${
$d x y $.
sb6rfv.nf $e |- F/ y ph $.
$}
${
$d x y z $.
$d y z ph $.
$}
${
$d x y $.
$d y ph $.
$}
${
$d x y z $.
$d y w $.
$d z w ph $.
$}
${
$d y x $.
sbbib.y $e |- F/ y ph $.
sbbib.x $e |- F/ x ps $.
$}
${
$d x ps $.
$d y ph $.
$d x y $.
$}
${
$d x y w $.
$d ph w $.
$d ps w $.
$d w z $.
cbvsbvf.1 $e |- F/ y ph $.
cbvsbvf.2 $e |- F/ x ps $.
cbvsbvf.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x z $.
$d y z $.
$}
${
$d x y $.
dral1v.1 $e |- ( A. x x = y -> ( ph <-> ps ) ) $.
$}
${
$d x z $.
$d y z $.
$}
${
$d x z w $.
$d y w $.
$}
${
$d x w $.
$d z w $.
$d y w $.
$}
${
$d w x z $.
$d w y $.
$}
${
$d x z $.
$}
${
$d x z $.
$}
${
$d x z $.
$}
${
$d x z $.
$}
${
$d x w $.
$d y w $.
$d z w $.
$}
${
$d y w $.
$d x w $.
$}
${
spim.1 $e |- F/ x ps $.
spim.2 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
spimed.1 $e |- ( ch -> F/ x ph ) $.
spimed.2 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
spime.1 $e |- F/ x ph $.
spime.2 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x ps $.
spimv.1 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x ph $.
spimev.1 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
$d x ps $.
spv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
spei.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
spei.2 $e |- ps $.
$}
${
chvar.1 $e |- F/ x ps $.
chvar.2 $e |- ( x = y -> ( ph <-> ps ) ) $.
chvar.3 $e |- ph $.
$}
${
$d x ps $.
chvarv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
chvarv.2 $e |- ph $.
$}
${
cbv3.1 $e |- F/ y ph $.
cbv3.2 $e |- F/ x ps $.
cbv3.3 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
cbval.1 $e |- F/ y ph $.
cbval.2 $e |- F/ x ps $.
cbval.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d y ph $.
$d x ps $.
cbvalv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
cbv1.1 $e |- F/ x ph $.
cbv1.2 $e |- F/ y ph $.
cbv1.3 $e |- ( ph -> F/ y ps ) $.
cbv1.4 $e |- ( ph -> F/ x ch ) $.
cbv1.5 $e |- ( ph -> ( x = y -> ( ps -> ch ) ) ) $.
$}
${
cbv2.1 $e |- F/ x ph $.
cbv2.2 $e |- F/ y ph $.
cbv2.3 $e |- ( ph -> F/ y ps ) $.
cbv2.4 $e |- ( ph -> F/ x ch ) $.
cbv2.5 $e |- ( ph -> ( x = y -> ( ps <-> ch ) ) ) $.
$}
${
cbv3h.1 $e |- ( ph -> A. y ph ) $.
cbv3h.2 $e |- ( ps -> A. x ps ) $.
cbv3h.3 $e |- ( x = y -> ( ph -> ps ) ) $.
$}
${
cbv1h.1 $e |- ( ph -> ( ps -> A. y ps ) ) $.
cbv1h.2 $e |- ( ph -> ( ch -> A. x ch ) ) $.
cbv1h.3 $e |- ( ph -> ( x = y -> ( ps -> ch ) ) ) $.
$}
${
cbv2h.1 $e |- ( ph -> ( ps -> A. y ps ) ) $.
cbv2h.2 $e |- ( ph -> ( ch -> A. x ch ) ) $.
cbv2h.3 $e |- ( ph -> ( x = y -> ( ps <-> ch ) ) ) $.
$}
${
$d x ph $.
$d x ch $.
cbvald.1 $e |- F/ y ph $.
cbvald.2 $e |- ( ph -> F/ y ps ) $.
cbvald.3 $e |- ( ph -> ( x = y -> ( ps <-> ch ) ) ) $.
$}
${
$d ps y $.
$d ch x $.
$d ph x $.
$d ph y $.
cbvaldva.1 $e |- ( ( ph /\ x = y ) -> ( ps <-> ch ) ) $.
$}
${
$d y x $.
$d y z $.
$d w x $.
$d w z $.
cbval2.1 $e |- F/ z ph $.
cbval2.2 $e |- F/ w ph $.
cbval2.3 $e |- F/ x ps $.
cbval2.4 $e |- F/ y ps $.
cbval2.5 $e |- ( ( x = z /\ y = w ) -> ( ph <-> ps ) ) $.
$}
${
$d z w ph $.
$d x y ps $.
$d x w $.
$d z y $.
cbval2vv.1 $e |- ( ( x = z /\ y = w ) -> ( ph <-> ps ) ) $.
$}
${
$v f $.
$v g $.
cbvex4v.vf $f setvar f $.
cbvex4v.vg $f setvar g $.
$d w z ch $.
$d u v ph $.
$d x y ps $.
$d f g ps $.
$d f w $.
$d g z $.
$d u v w z $.
$d u w x z $.
$d v w y z $.
$d w x y z $.
cbvex4v.1 $e |- ( ( x = v /\ y = u ) -> ( ph <-> ps ) ) $.
cbvex4v.2 $e |- ( ( z = f /\ w = g ) -> ( ps <-> ch ) ) $.
$}
${
equsal.1 $e |- F/ x ps $.
equsal.2 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
equsalh.1 $e |- ( ps -> A. x ps ) $.
equsalh.2 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x z $.
$d y z $.
$d z ph $.
$}
${
$d x z $.
$d y z $.
$}
${
aecoms.1 $e |- ( A. x x = y -> ph ) $.
$}
${
naecoms.1 $e |- ( -. A. x x = y -> ph ) $.
$}
${
hbnaes.1 $e |- ( A. z -. A. x x = y -> ph ) $.
$}
${
$d x y z $.
$d z ph $.
axc16i.1 $e |- ( x = z -> ( ph <-> ps ) ) $.
axc16i.2 $e |- ( ps -> A. x ps ) $.
$}
${
$d x y $.
$}
${
dral1.1 $e |- ( A. x x = y -> ( ph <-> ps ) ) $.
$}
${
nfald2.1 $e |- F/ y ph $.
nfald2.2 $e |- ( ( ph /\ -. A. x x = y ) -> F/ x ps ) $.
$}
${
exdistrf.1 $e |- ( -. A. x x = y -> F/ y ph ) $.
$}
${
dvelimf.1 $e |- F/ x ph $.
dvelimf.2 $e |- F/ z ps $.
dvelimf.3 $e |- ( z = y -> ( ph <-> ps ) ) $.
$}
${
dvelimdf.1 $e |- F/ x ph $.
dvelimdf.2 $e |- F/ z ph $.
dvelimdf.3 $e |- ( ph -> F/ x ps ) $.
dvelimdf.4 $e |- ( ph -> F/ z ch ) $.
dvelimdf.5 $e |- ( ph -> ( z = y -> ( ps <-> ch ) ) ) $.
$}
${
dvelimh.1 $e |- ( ph -> A. x ph ) $.
dvelimh.2 $e |- ( ps -> A. z ps ) $.
dvelimh.3 $e |- ( z = y -> ( ph <-> ps ) ) $.
$}
${
$d z ps $.
dvelim.1 $e |- ( ph -> A. x ph ) $.
dvelim.2 $e |- ( z = y -> ( ph <-> ps ) ) $.
$}
${
$d x ph $.
$d z ps $.
dvelimv.1 $e |- ( z = y -> ( ph <-> ps ) ) $.
$}
${
$d z ps $.
dvelimnf.1 $e |- F/ x ph $.
dvelimnf.2 $e |- ( z = y -> ( ph <-> ps ) ) $.
$}
${
$d w x z $.
$d w y $.
$}
${
equs45f.1 $e |- F/ y ph $.
$}
${
$d w z x $.
$d w y $.
$}
${
$d w y $.
$d w z $.
$d w x $.
$}
${
sb6x.1 $e |- F/ x ph $.
$}
${
sb5rf.1 $e |- F/ y ph $.
$}
${
$d x y $.
$}
${
$d w z $.
$}
${
$d w z $.
2sb5rf.1 $e |- F/ z ph $.
2sb5rf.2 $e |- F/ w ph $.
$}
${
$d x y ph $.
$}
${
$d y x $.
$d y t $.
$d y ph $.
$}
${
hbsb3.1 $e |- ( ph -> A. y ph ) $.
$}
${
nfs1.1 $e |- F/ y ph $.
$}
${
$d x y z $.
$d z ph $.
$}
${
$d x y $.
$}
${
$d v y $.
$}
${
sb6f.1 $e |- F/ y ph $.
$}
${
nfsb4.1 $e |- F/ z ph $.
$}
${
sbie.1 $e |- F/ x ps $.
sbie.2 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
sbied.1 $e |- F/ x ph $.
sbied.2 $e |- ( ph -> F/ x ch ) $.
sbied.3 $e |- ( ph -> ( x = y -> ( ps <-> ch ) ) ) $.
$}
${
$d x ph $.
$d x ch $.
sbiedv.1 $e |- ( ( ph /\ x = y ) -> ( ps <-> ch ) ) $.
$}
${
$d x y ps $.
$d t y $.
2sbiev.1 $e |- ( ( x = t /\ y = u ) -> ( ph <-> ps ) ) $.
$}
${
sbid2.1 $e |- F/ x ph $.
$}
${
$d x ph $.
$}
${
sbco2.1 $e |- F/ z ph $.
$}
${
sbco2d.1 $e |- F/ x ph $.
sbco2d.2 $e |- F/ z ph $.
sbco2d.3 $e |- ( ph -> F/ z ps ) $.
$}
${
sbtrt.nf $e |- F/ y ph $.
$}
${
sbtr.nf $e |- F/ y ph $.
sbtr.1 $e |- [ y / x ] ph $.
$}
${
sb8.1 $e |- F/ y ph $.
$}
${
$d y ph $.
$}
${
$d y z $.
nfsbd.1 $e |- F/ x ph $.
nfsbd.2 $e |- ( ph -> F/ z ps ) $.
$}
${
$d y z $.
nfsb.1 $e |- F/ z ph $.
$}
${
$d y z $.
hbsb.1 $e |- ( ph -> A. z ph ) $.
$}
${
$d y z $.
sb7f.1 $e |- F/ z ph $.
$}
${
$d y z $.
sb7h.1 $e |- ( ph -> A. z ph ) $.
$}
${
$d x y $.
sb10f.1 $e |- F/ x ph $.
$}
${
$d x y $.
$}
${
$d z x $.
$}
${
$d z w ph $.
$}
${
$d x y $.
$d y ph $.
$}
$c E* $.
wmo $a wff E* x ph $.
${
$d x y z $.
$d ph y z $.
$}
${
$d x y z $.
$d ph y z $.
mojust.1 $e |- ( E. y A. x ( ph -> x = y ) <-> E. z A. x ( ph -> x = z ) ) $.
$}
${
$d x y z $.
$d ph y z $.
$}
${
$d x y $.
$d ph y $.
$}
${
$d x y $.
$d y ph $.
$d y ps $.
$}
${
$d x y $.
$d y ph $.
$d y ps $.
moimi.1 $e |- ( ph -> ps ) $.
$}
${
$d x ph $.
moimdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
mobii.1 $e |- ( ps <-> ch ) $.
$}
${
$d x ph $.
mobidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
mobid.1 $e |- F/ x ph $.
mobid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
moani.1 $e |- E* x ph $.
$}
${
$d x y $.
$d ph y $.
$}
${
$d x z $.
$d y z $.
$d z ph $.
$d z ps $.
nfmod2.1 $e |- F/ y ph $.
nfmod2.2 $e |- ( ( ph /\ -. A. x x = y ) -> F/ x ps ) $.
$}
${
$d x y z $.
$d ph z $.
$d ps z $.
nfmodv.1 $e |- F/ y ph $.
nfmodv.2 $e |- ( ph -> F/ x ps ) $.
$}
${
$d x y $.
nfmov.1 $e |- F/ x ph $.
$}
${
nfmod.1 $e |- F/ y ph $.
nfmod.2 $e |- ( ph -> F/ x ps ) $.
$}
${
nfmo.1 $e |- F/ x ph $.
$}
${
$d x y z $.
$d ph z $.
mof.1 $e |- F/ y ph $.
$}
${
$d x y z $.
$d ph z $.
mo3.nf $e |- F/ y ph $.
$}
${
$d x y $.
mo.nf $e |- F/ y ph $.
$}
${
$d x y $.
$d y z ph $.
$d x z ps $.
mo4.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d y ph $.
mo4f.1 $e |- F/ x ps $.
mo4f.2 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
$c E! $.
weu $a wff E! x ph $.
${
$d x y $.
$d ph y $.
$}
${
$d w x y $.
$d x z $.
$d y ph $.
$d w z ph $.
$}
${
$d x y z $.
$d y z ph $.
$}
${
$d x y z $.
$d ph z $.
euf.1 $e |- F/ y ph $.
$}
${
eumoi.1 $e |- E! x ph $.
$}
${
eubii.1 $e |- ( ph <-> ps ) $.
$}
${
$d x ph $.
eubidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
eubid.1 $e |- F/ x ph $.
eubid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x y $.
$d y ph $.
$}
${
nfeud2.1 $e |- F/ y ph $.
nfeud2.2 $e |- ( ( ph /\ -. A. x x = y ) -> F/ x ps ) $.
$}
${
$d x y $.
nfeudw.1 $e |- F/ y ph $.
nfeudw.2 $e |- ( ph -> F/ x ps ) $.
$}
${
nfeud.1 $e |- F/ y ph $.
nfeud.2 $e |- ( ph -> F/ x ps ) $.
$}
${
$d x y $.
nfeuw.1 $e |- F/ x ph $.
$}
${
nfeu.1 $e |- F/ x ph $.
$}
${
$d x y $.
$d y ph $.
$}
${
$d x y z $.
$}
${
$d w y z $.
$d ph z w $.
$d w x z $.
sb8eulem.nfsb $e |- F/ y [ w / x ] ph $.
$}
${
$d w x y $.
$d ph w $.
sb8euv.nf $e |- F/ y ph $.
$}
${
$d w y $.
$d ph w $.
$d w x $.
sb8eu.1 $e |- F/ y ph $.
$}
${
$d x y $.
$d x z ps $.
$d y z ph $.
cbvmovw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y z $.
$d ph z $.
$d ps z $.
cbvmow.1 $e |- F/ y ph $.
cbvmow.2 $e |- F/ x ps $.
cbvmow.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
cbvmo.1 $e |- F/ y ph $.
cbvmo.2 $e |- F/ x ps $.
cbvmo.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d x ps $.
$d y ph $.
cbveuvw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
cbveuw.1 $e |- F/ y ph $.
cbveuw.2 $e |- F/ x ps $.
cbveuw.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
cbveu.1 $e |- F/ y ph $.
cbveu.2 $e |- F/ x ps $.
cbveu.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
eu2.nf $e |- F/ y ph $.
$}
${
$d x y $.
eu1.nf $e |- F/ y ph $.
$}
${
euor.nf $e |- F/ x ph $.
$}
${
$d x ph $.
$}
${
$d w x z $.
$d w y z $.
$d w ph $.
$}
${
$d x y $.
$d y ph $.
$d x ps $.
eu4.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
moanimlem.1 $e |- ( ph -> ( E* x ps <-> E* x ( ph /\ ps ) ) ) $.
moanimlem.2 $e |- ( E. x ( ph /\ ps ) -> ph ) $.
$}
${
$d x ph $.
$}
${
moanim.1 $e |- F/ x ph $.
$}
${
$d x ph $.
$}
${
$d x y $.
$d y ph $.
$d y ps $.
$}
${
moexexlem.1 $e |- F/ y ph $.
moexexlem.2 $e |- F/ y E* x ph $.
moexexlem.3 $e |- F/ x E* y E. x ( ph /\ ps ) $.
$}
${
$d x y $.
$d y ph $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
moexex.1 $e |- F/ y ph $.
$}
${
$d y ph $.
$}
${
$d x y z w $.
$d z w ph $.
$}
${
$d x y z w $.
$d z w ph $.
$}
${
$d z w ph $.
$d x y ps $.
$d x y z w $.
2mos.1 $e |- ( ( x = z /\ y = w ) -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$}
${
$d x y z w $.
$d z w ph $.
$}
${
$d x y z w $.
$d z w ph $.
$}
${
$d x y $.
$}
${
barbara.maj $e |- A. x ( ph -> ps ) $.
barbara.min $e |- A. x ( ch -> ph ) $.
$}
${
celarent.maj $e |- A. x ( ph -> -. ps ) $.
celarent.min $e |- A. x ( ch -> ph ) $.
$}
${
darii.maj $e |- A. x ( ph -> ps ) $.
darii.min $e |- E. x ( ch /\ ph ) $.
$}
${
ferio.maj $e |- A. x ( ph -> -. ps ) $.
ferio.min $e |- E. x ( ch /\ ph ) $.
$}
${
barbarilem.min $e |- E. x ph $.
barbarilem.maj $e |- A. x ( ph -> ps ) $.
$}
${
barbari.maj $e |- A. x ( ph -> ps ) $.
barbari.min $e |- A. x ( ch -> ph ) $.
barbari.e $e |- E. x ch $.
$}
${
celaront.maj $e |- A. x ( ph -> -. ps ) $.
celaront.min $e |- A. x ( ch -> ph ) $.
celaront.e $e |- E. x ch $.
$}
${
cesare.maj $e |- A. x ( ph -> -. ps ) $.
cesare.min $e |- A. x ( ch -> ps ) $.
$}
${
camestres.maj $e |- A. x ( ph -> ps ) $.
camestres.min $e |- A. x ( ch -> -. ps ) $.
$}
${
festino.maj $e |- A. x ( ph -> -. ps ) $.
festino.min $e |- E. x ( ch /\ ps ) $.
$}
${
baroco.maj $e |- A. x ( ph -> ps ) $.
baroco.min $e |- E. x ( ch /\ -. ps ) $.
$}
${
cesaro.maj $e |- A. x ( ph -> -. ps ) $.
cesaro.min $e |- A. x ( ch -> ps ) $.
cesaro.e $e |- E. x ch $.
$}
${
camestros.maj $e |- A. x ( ph -> ps ) $.
camestros.min $e |- A. x ( ch -> -. ps ) $.
camestros.e $e |- E. x ch $.
$}
${
datisi.maj $e |- A. x ( ph -> ps ) $.
datisi.min $e |- E. x ( ph /\ ch ) $.
$}
${
disamis.maj $e |- E. x ( ph /\ ps ) $.
disamis.min $e |- A. x ( ph -> ch ) $.
$}
${
ferison.maj $e |- A. x ( ph -> -. ps ) $.
ferison.min $e |- E. x ( ph /\ ch ) $.
$}
${
bocardo.maj $e |- E. x ( ph /\ -. ps ) $.
bocardo.min $e |- A. x ( ph -> ch ) $.
$}
${
darapti.maj $e |- A. x ( ph -> ps ) $.
darapti.min $e |- A. x ( ph -> ch ) $.
darapti.e $e |- E. x ph $.
$}
${
felapton.maj $e |- A. x ( ph -> -. ps ) $.
felapton.min $e |- A. x ( ph -> ch ) $.
felapton.e $e |- E. x ph $.
$}
${
calemes.maj $e |- A. x ( ph -> ps ) $.
calemes.min $e |- A. x ( ps -> -. ch ) $.
$}
${
dimatis.maj $e |- E. x ( ph /\ ps ) $.
dimatis.min $e |- A. x ( ps -> ch ) $.
$}
${
fresison.maj $e |- A. x ( ph -> -. ps ) $.
fresison.min $e |- E. x ( ps /\ ch ) $.
$}
${
calemos.maj $e |- A. x ( ph -> ps ) $.
calemos.min $e |- A. x ( ps -> -. ch ) $.
calemos.e $e |- E. x ch $.
$}
${
fesapo.maj $e |- A. x ( ph -> -. ps ) $.
fesapo.min $e |- A. x ( ps -> ch ) $.
fesapo.e $e |- E. x ps $.
$}
${
bamalip.maj $e |- A. x ( ph -> ps ) $.
bamalip.min $e |- A. x ( ps -> ch ) $.
bamalip.e $e |- E. x ph $.
$}
${
$d x y z $.
$}
${
$d z x w $.
$d z y w $.
$d z x $.
$d z y $.
$}
${
$d x y z $.
$d ph z $.
axextmo.1 $e |- F/ x ph $.
$}
${
$d x y $.
$}
$c { $.
$c | $.
$c } $.
cab $a class { x | ph } $.
${
$d x z $.
$d y z $.
$d ph z $.
$}
${
vexw.1 $e |- ph $.
$}
${
$d x y $.
$}
${
$d x y $.
$d x z $.
hbab.1 $e |- ( ph -> A. x ph ) $.
$}
${
$d x z $.
hbabg.1 $e |- ( ph -> A. x ph ) $.
$}
${
$d x y $.
$d x z $.
nfsab.1 $e |- F/ x ph $.
$}
${
$d x z $.
nfsabg.1 $e |- F/ x ph $.
$}
$v ./\ $.
$v .\/ $.
$v .<_ $.
$v .< $.
$v .+ $.
$v .- $.
$v .X. $.
$v ./ $.
$v .^ $.
$v .0. $.
$v .1. $.
$v .|| $.
$v .~ $.
$v ._|_ $.
$v .+^ $.
$v .+b $.
$v .(+) $.
$v .* $.
$v .x. $.
$v .xb $.
$v ., $.
$v .(x) $.
$v .o. $.
$v .0b $.
$v A $.
$v B $.
$v C $.
$v D $.
$v P $.
$v Q $.
$v R $.
$v S $.
$v T $.
$v U $.
cA $f class A $.
cB $f class B $.
cC $f class C $.
c.pa $f class .|| $.
cD $f class D $.
c.dv $f class ./ $.
cP $f class P $.
c.pl $f class .+ $.
c.pd $f class .+^ $.
c.pb $f class .+b $.
c.po $f class .(+) $.
cQ $f class Q $.
c.sm $f class .~ $.
cR $f class R $.
cS $f class S $.
c.lt $f class .< $.
c.xb $f class .xb $.
cT $f class T $.
c.x $f class .x. $.
c.xp $f class .X. $.
c.xo $f class .(x) $.
cU $f class U $.
c.1 $f class .1. $.
$v e $.
$v f $.
$v g $.
$v h $.
$v i $.
$v j $.
$v k $.
$v m $.
$v n $.
$v o $.
$v E $.
$v F $.
$v G $.
$v H $.
$v I $.
$v J $.
$v K $.
$v L $.
$v M $.
$v N $.
$v V $.
$v W $.
$v X $.
$v Y $.
$v Z $.
$v O $.
$v s $.
$v r $.
$v q $.
$v p $.
$v a $.
$v b $.
$v c $.
$v d $.
$v l $.
ve $f setvar e $.
vf $f setvar f $.
vg $f setvar g $.
vh $f setvar h $.
vi $f setvar i $.
vj $f setvar j $.
vk $f setvar k $.
vm $f setvar m $.
vn $f setvar n $.
vo $f setvar o $.
cE $f class E $.
c.ex $f class .^ $.
cF $f class F $.
cG $f class G $.
cH $f class H $.
c.xi $f class ., $.
cI $f class I $.
c.as $f class .* $.
cJ $f class J $.
c.or $f class .\/ $.
cK $f class K $.
cL $f class L $.
c.le $f class .<_ $.
cM $f class M $.
c.an $f class ./\ $.
c.mi $f class .- $.
cN $f class N $.
c.pe $f class ._|_ $.
cO $f class O $.
cV $f class V $.
cW $f class W $.
cX $f class X $.
cY $f class Y $.
c.0 $f class .0. $.
c.0b $f class .0b $.
c.op $f class .o. $.
cZ $f class Z $.
vs $f setvar s $.
vr $f setvar r $.
vq $f setvar q $.
vp $f setvar p $.
va $f setvar a $.
vb $f setvar b $.
vc $f setvar c $.
vd $f setvar d $.
vl $f setvar l $.
${
$d x y z t u v A $.
$d x y z t u v B $.
df-cleq.1 $e |- ( y = z <-> A. u ( u e. y <-> u e. z ) ) $.
df-cleq.2 $e |- ( t = t <-> A. v ( v e. t <-> v e. t ) ) $.
$}
${
$d x y z t u v A $.
$d x y z t u v B $.
$}
${
$d x y z $.
$}
${
$d t x $.
$d t y $.
$d t z $.
$}
${
$d A x $.
$d B x $.
$}
${
$d x A $.
$d x B $.
eqriv.1 $e |- ( x e. A <-> x e. B ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
eqrdv.1 $e |- ( ph -> ( x e. A <-> x e. B ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
eqrdav.1 $e |- ( ( ph /\ x e. A ) -> x e. C ) $.
eqrdav.2 $e |- ( ( ph /\ x e. B ) -> x e. C ) $.
eqrdav.3 $e |- ( ( ph /\ x e. C ) -> ( x e. A <-> x e. B ) ) $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$d x ph $.
eqeq1d.1 $e |- ( ph -> A = B ) $.
$}
${
eqeq1i.1 $e |- A = B $.
$}
${
eqcomd.1 $e |- ( ph -> A = B ) $.
$}
${
eqcoms.1 $e |- ( A = B -> ph ) $.
$}
${
eqcomi.1 $e |- A = B $.
$}
${
neqcomd.1 $e |- ( ph -> -. A = B ) $.
$}
${
eqeq2d.1 $e |- ( ph -> A = B ) $.
$}
${
eqeq2i.1 $e |- A = B $.
$}
${
eqeqan12d.1 $e |- ( ph -> A = B ) $.
eqeqan12d.2 $e |- ( ps -> C = D ) $.
$}
${
eqeqan12rd.1 $e |- ( ph -> A = B ) $.
eqeqan12rd.2 $e |- ( ps -> C = D ) $.
$}
${
eqeq12d.1 $e |- ( ph -> A = B ) $.
eqeq12d.2 $e |- ( ph -> C = D ) $.
$}
${
eqeq12i.1 $e |- A = B $.
eqeq12i.2 $e |- C = D $.
$}
${
eqeqan12dALT.1 $e |- ( ph -> A = B ) $.
eqeqan12dALT.2 $e |- ( ps -> C = D ) $.
$}
${
eqtri.1 $e |- A = B $.
eqtri.2 $e |- B = C $.
$}
${
eqtr2i.1 $e |- A = B $.
eqtr2i.2 $e |- B = C $.
$}
${
eqtr3i.1 $e |- A = B $.
eqtr3i.2 $e |- A = C $.
$}
${
eqtr4i.1 $e |- A = B $.
eqtr4i.2 $e |- C = B $.
$}
${
3eqtri.1 $e |- A = B $.
3eqtri.2 $e |- B = C $.
3eqtri.3 $e |- C = D $.
$}
${
3eqtr2i.1 $e |- A = B $.
3eqtr2i.2 $e |- C = B $.
3eqtr2i.3 $e |- C = D $.
$}
${
3eqtr3i.1 $e |- A = B $.
3eqtr3i.2 $e |- A = C $.
3eqtr3i.3 $e |- B = D $.
$}
${
3eqtr4i.1 $e |- A = B $.
3eqtr4i.2 $e |- C = A $.
3eqtr4i.3 $e |- D = B $.
$}
${
eqtrd.1 $e |- ( ph -> A = B ) $.
eqtrd.2 $e |- ( ph -> B = C ) $.
$}
${
eqtr2d.1 $e |- ( ph -> A = B ) $.
eqtr2d.2 $e |- ( ph -> B = C ) $.
$}
${
eqtr3d.1 $e |- ( ph -> A = B ) $.
eqtr3d.2 $e |- ( ph -> A = C ) $.
$}
${
eqtr4d.1 $e |- ( ph -> A = B ) $.
eqtr4d.2 $e |- ( ph -> C = B ) $.
$}
${
3eqtrd.1 $e |- ( ph -> A = B ) $.
3eqtrd.2 $e |- ( ph -> B = C ) $.
3eqtrd.3 $e |- ( ph -> C = D ) $.
$}
${
3eqtr2d.1 $e |- ( ph -> A = B ) $.
3eqtr2d.2 $e |- ( ph -> C = B ) $.
3eqtr2d.3 $e |- ( ph -> C = D ) $.
$}
${
3eqtr3d.1 $e |- ( ph -> A = B ) $.
3eqtr3d.2 $e |- ( ph -> A = C ) $.
3eqtr3d.3 $e |- ( ph -> B = D ) $.
$}
${
3eqtr4d.1 $e |- ( ph -> A = B ) $.
3eqtr4d.2 $e |- ( ph -> C = A ) $.
3eqtr4d.3 $e |- ( ph -> D = B ) $.
$}
${
eqtrid.1 $e |- A = B $.
eqtrid.2 $e |- ( ph -> B = C ) $.
$}
${
eqtr2id.1 $e |- A = B $.
eqtr2id.2 $e |- ( ph -> B = C ) $.
$}
${
eqtr3id.1 $e |- B = A $.
eqtr3id.2 $e |- ( ph -> B = C ) $.
$}
${
eqtr3di.1 $e |- ( ph -> A = B ) $.
eqtr3di.2 $e |- A = C $.
$}
${
eqtrdi.1 $e |- ( ph -> A = B ) $.
eqtrdi.2 $e |- B = C $.
$}
${
eqtr2di.1 $e |- ( ph -> A = B ) $.
eqtr2di.2 $e |- B = C $.
$}
${
eqtr4di.1 $e |- ( ph -> A = B ) $.
eqtr4di.2 $e |- C = B $.
$}
${
eqtr4id.2 $e |- A = B $.
eqtr4id.1 $e |- ( ph -> C = B ) $.
$}
${
sylan9eq.1 $e |- ( ph -> A = B ) $.
sylan9eq.2 $e |- ( ps -> B = C ) $.
$}
${
sylan9req.1 $e |- ( ph -> B = A ) $.
sylan9req.2 $e |- ( ps -> B = C ) $.
$}
${
sylan9eqr.1 $e |- ( ph -> A = B ) $.
sylan9eqr.2 $e |- ( ps -> B = C ) $.
$}
${
3eqtr3g.1 $e |- ( ph -> A = B ) $.
3eqtr3g.2 $e |- A = C $.
3eqtr3g.3 $e |- B = D $.
$}
${
3eqtr3a.1 $e |- A = B $.
3eqtr3a.2 $e |- ( ph -> A = C ) $.
3eqtr3a.3 $e |- ( ph -> B = D ) $.
$}
${
3eqtr4g.1 $e |- ( ph -> A = B ) $.
3eqtr4g.2 $e |- C = A $.
3eqtr4g.3 $e |- D = B $.
$}
${
3eqtr4a.1 $e |- A = B $.
3eqtr4a.2 $e |- ( ph -> C = A ) $.
3eqtr4a.3 $e |- ( ph -> D = B ) $.
$}
${
eq2tri.1 $e |- ( A = C -> D = F ) $.
eq2tri.2 $e |- ( B = D -> C = G ) $.
$}
${
$d x z A $.
$d y A $.
$d y z $.
$}
${
$d ph y $.
$d ps y $.
$d x y $.
$}
${
$d x ph $.
abbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
abbii.1 $e |- ( ph <-> ps ) $.
$}
${
abbid.1 $e |- F/ x ph $.
abbid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d ph y $.
$d ps y $.
$d x y $.
$}
${
$d y z ph $.
$d x z ps $.
$d x y $.
cbvabv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y z $.
$d ph z $.
$d ps z $.
cbvabw.1 $e |- F/ y ph $.
cbvabw.2 $e |- F/ x ps $.
cbvabw.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x z $.
$d y z $.
$d ph z $.
$d ps z $.
cbvab.1 $e |- F/ y ph $.
cbvab.2 $e |- F/ x ps $.
cbvab.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d y A $.
$d ph y $.
$d ps x $.
eqabbw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y z t u v A $.
$d x y z t u v B $.
df-clel.1 $e |- ( y e. z <-> E. u ( u = y /\ u e. z ) ) $.
df-clel.2 $e |- ( t e. t <-> E. v ( v = t /\ v e. t ) ) $.
$}
${
$d x y z t u v A $.
$d x y z t u v B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d x y $.
$}
${
$d x z A $.
$d y z A $.
$}
${
$d A x $.
$d V x $.
issetlem.1 $e |- x e. V $.
$}
${
$d A x $.
$d V x $.
$}
${
$d A x z $.
$d V z $.
$}
${
$d z x $.
$d z y $.
$d z A $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$d x ph $.
eleq1d.1 $e |- ( ph -> A = B ) $.
$}
${
eleq1i.1 $e |- A = B $.
${
eleq12i.2 $e |- C = D $.
$}
$}
${
eleq12d.1 $e |- ( ph -> A = B ) $.
eleq12d.2 $e |- ( ph -> C = D ) $.
$}
${
eqeltri.1 $e |- A = B $.
eqeltri.2 $e |- B e. C $.
$}
${
eqeltrri.1 $e |- A = B $.
eqeltrri.2 $e |- A e. C $.
$}
${
eleqtri.1 $e |- A e. B $.
eleqtri.2 $e |- B = C $.
$}
${
eleqtrri.1 $e |- A e. B $.
eleqtrri.2 $e |- C = B $.
$}
${
eqeltrd.1 $e |- ( ph -> A = B ) $.
eqeltrd.2 $e |- ( ph -> B e. C ) $.
$}
${
eqeltrrd.1 $e |- ( ph -> A = B ) $.
eqeltrrd.2 $e |- ( ph -> A e. C ) $.
$}
${
eleqtrd.1 $e |- ( ph -> A e. B ) $.
eleqtrd.2 $e |- ( ph -> B = C ) $.
$}
${
eleqtrrd.1 $e |- ( ph -> A e. B ) $.
eleqtrrd.2 $e |- ( ph -> C = B ) $.
$}
${
eqeltrid.1 $e |- A = B $.
eqeltrid.2 $e |- ( ph -> B e. C ) $.
$}
${
eqeltrrid.1 $e |- B = A $.
eqeltrrid.2 $e |- ( ph -> B e. C ) $.
$}
${
eleqtrid.1 $e |- A e. B $.
eleqtrid.2 $e |- ( ph -> B = C ) $.
$}
${
eleqtrrid.1 $e |- A e. B $.
eleqtrrid.2 $e |- ( ph -> C = B ) $.
$}
${
eqeltrdi.1 $e |- ( ph -> A = B ) $.
eqeltrdi.2 $e |- B e. C $.
$}
${
eqeltrrdi.1 $e |- ( ph -> B = A ) $.
eqeltrrdi.2 $e |- B e. C $.
$}
${
eleqtrdi.1 $e |- ( ph -> A e. B ) $.
eleqtrdi.2 $e |- B = C $.
$}
${
eleqtrrdi.1 $e |- ( ph -> A e. B ) $.
eleqtrrdi.2 $e |- C = B $.
$}
${
3eltr3i.1 $e |- A e. B $.
3eltr3i.2 $e |- A = C $.
3eltr3i.3 $e |- B = D $.
$}
${
3eltr4i.1 $e |- A e. B $.
3eltr4i.2 $e |- C = A $.
3eltr4i.3 $e |- D = B $.
$}
${
3eltr3d.1 $e |- ( ph -> A e. B ) $.
3eltr3d.2 $e |- ( ph -> A = C ) $.
3eltr3d.3 $e |- ( ph -> B = D ) $.
$}
${
3eltr4d.1 $e |- ( ph -> A e. B ) $.
3eltr4d.2 $e |- ( ph -> C = A ) $.
3eltr4d.3 $e |- ( ph -> D = B ) $.
$}
${
3eltr3g.1 $e |- ( ph -> A e. B ) $.
3eltr3g.2 $e |- A = C $.
3eltr3g.3 $e |- B = D $.
$}
${
3eltr4g.1 $e |- ( ph -> A e. B ) $.
3eltr4g.2 $e |- C = A $.
3eltr4g.3 $e |- D = B $.
$}
${
eleq2s.1 $e |- ( A e. B -> ph ) $.
eleq2s.2 $e |- C = B $.
$}
${
eqneltri.1 $e |- A = B $.
eqneltri.2 $e |- -. B e. C $.
$}
${
eqneltrd.1 $e |- ( ph -> A = B ) $.
eqneltrd.2 $e |- ( ph -> -. B e. C ) $.
$}
${
eqneltrrd.1 $e |- ( ph -> A = B ) $.
eqneltrrd.2 $e |- ( ph -> -. A e. C ) $.
$}
${
neleqtrd.1 $e |- ( ph -> -. C e. A ) $.
neleqtrd.2 $e |- ( ph -> A = B ) $.
$}
${
neleqtrrd.1 $e |- ( ph -> -. C e. B ) $.
neleqtrrd.2 $e |- ( ph -> A = B ) $.
$}
${
$d w x A $.
$d w y $.
$}
${
$d w x A $.
$d w y $.
$}
${
$d w x z A $.
$d w y z $.
$}
${
$d y A $.
$d y B $.
$d x y $.
cleqh.1 $e |- ( y e. A -> A. x y e. A ) $.
cleqh.2 $e |- ( y e. B -> A. x y e. B ) $.
$}
${
hbxfr.1 $e |- A = B $.
hbxfr.2 $e |- ( y e. B -> A. x y e. B ) $.
$}
${
$d y A $.
$d x z $.
$d x y $.
hblem.1 $e |- ( y e. A -> A. x y e. A ) $.
$}
${
$d y A $.
$d x z $.
hblemg.1 $e |- ( y e. A -> A. x y e. A ) $.
$}
${
$d x y A $.
$d ph x y $.
$d ps y $.
eqabdv.1 $e |- ( ph -> ( x e. A <-> ps ) ) $.
$}
${
$d x A $.
$d ph x $.
eqabcdv.1 $e |- ( ph -> ( ps <-> x e. A ) ) $.
$}
${
$d x A $.
eqabi.1 $e |- ( x e. A <-> ph ) $.
$}
${
$d x A $.
$}
${
$d x A $.
$}
${
$d x A y $.
$d ph y $.
$}
${
$d x A $.
$}
${
eqabrd.1 $e |- ( ph -> A = { x | ps } ) $.
$}
${
eqabri.1 $e |- A = { x | ph } $.
$}
${
eqabcri.1 $e |- { x | ph } = A $.
$}
${
$d x A y $.
$d ph y $.
$}
${
$d y A $.
$d y ph $.
$d x y $.
$}
${
$d z A $.
$d z x $.
$d z y $.
$}
$c F/_ $.
wnfc $a wff F/_ x A $.
${
$d x y z $.
$d y z A $.
$}
${
$d x y $.
$d y A $.
${
nfci.1 $e |- F/ x y e. A $.
$}
${
nfcii.1 $e |- ( y e. A -> A. x y e. A ) $.
$}
$}
${
$d x y z $.
$d z A $.
$}
${
$d x y $.
$d y A $.
$}
${
$d x y $.
nfcri.1 $e |- F/_ x A $.
$}
${
$d x y $.
$d y A $.
nfcd.1 $e |- F/ y ph $.
nfcd.2 $e |- ( ph -> F/ x y e. A ) $.
$}
${
$d x y $.
nfcrd.1 $e |- ( ph -> F/_ x A ) $.
$}
${
$d x y $.
nfcrii.1 $e |- F/_ x A $.
$}
${
$d x y $.
$d A y $.
$d B y $.
$d ph y $.
nfceqdf.1 $e |- F/ x ph $.
nfceqdf.2 $e |- ( ph -> A = B ) $.
$}
${
$d x y $.
$d A y $.
$d B y $.
nfceqi.1 $e |- A = B $.
$}
${
nfcxfr.1 $e |- A = B $.
${
nfcxfr.2 $e |- F/_ x B $.
$}
${
nfcxfrd.2 $e |- ( ph -> F/_ x B ) $.
$}
$}
${
$d x y A $.
$}
${
$d x y $.
$d y A $.
$d y ph $.
$}
${
$d w x $.
$d w A $.
$d x y $.
clelsb1fw.1 $e |- F/_ x A $.
$}
${
$d w x $.
$d w A $.
$d w y $.
clelsb1f.1 $e |- F/_ x A $.
$}
${
$d x y z $.
$d z ph $.
nfab.1 $e |- F/ x ph $.
$}
${
$d x z $.
$d y z $.
$d z ph $.
nfabg.1 $e |- F/ x ph $.
$}
${
$d x y z $.
$d ph z $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y ph $.
nfeqd.1 $e |- ( ph -> F/_ x A ) $.
nfeqd.2 $e |- ( ph -> F/_ x B ) $.
$}
${
$d x z $.
$d y z $.
$d z A $.
$d z B $.
nfnfc.1 $e |- F/_ x A $.
nfeq.2 $e |- F/_ x B $.
$}
${
$d x B $.
nfeq1.1 $e |- F/_ x A $.
$}
${
$d x A $.
nfeq2.1 $e |- F/_ x B $.
$}
${
$d w x $.
$d w y $.
$d w z $.
$d w A $.
$d w B $.
drnfc1.1 $e |- ( A. x x = y -> A = B ) $.
$}
${
$d x y z $.
$d z ph $.
$d z ps $.
nfabdw.1 $e |- F/ y ph $.
nfabdw.2 $e |- ( ph -> F/ x ps ) $.
$}
${
$d x z $.
$d y z $.
$d z ph $.
$d z ps $.
nfabd.1 $e |- F/ y ph $.
nfabd.2 $e |- ( ph -> F/ x ps ) $.
$}
${
nfabd2.1 $e |- F/ y ph $.
nfabd2.2 $e |- ( ( ph /\ -. A. x x = y ) -> F/ x ps ) $.
$}
${
$d w x $.
$d w y $.
$d w z $.
$d w A $.
$d w B $.
$d w ph $.
dvelimdc.1 $e |- F/ x ph $.
dvelimdc.2 $e |- F/ z ph $.
dvelimdc.3 $e |- ( ph -> F/_ x A ) $.
dvelimdc.4 $e |- ( ph -> F/_ z B ) $.
dvelimdc.5 $e |- ( ph -> ( z = y -> A = B ) ) $.
$}
${
dvelimc.1 $e |- F/_ x A $.
dvelimc.2 $e |- F/_ z B $.
dvelimc.3 $e |- ( z = y -> A = B ) $.
$}
${
$d x w z $.
$d y w z $.
$}
${
$d y A $.
$d y B $.
$d x y $.
cleqf.1 $e |- F/_ x A $.
cleqf.2 $e |- F/_ x B $.
$}
${
eqabf.0 $e |- F/_ x A $.
$}
${
abid2f.1 $e |- F/_ x A $.
$}
${
$d v A $.
$d x z v $.
$d y z v $.
$d v ph $.
sbabel.1 $e |- F/_ x A $.
$}
$c =/= $.
wne $a wff A =/= B $.
${
neii.1 $e |- A =/= B $.
$}
${
neir.1 $e |- -. A = B $.
$}
${
neneqd.1 $e |- ( ph -> A =/= B ) $.
$}
${
neqned.1 $e |- ( ph -> -. A = B ) $.
$}
${
necon3ad.1 $e |- ( ph -> ( ps -> A = B ) ) $.
$}
${
necon3bd.1 $e |- ( ph -> ( A = B -> ps ) ) $.
$}
${
necon2ad.1 $e |- ( ph -> ( A = B -> -. ps ) ) $.
$}
${
necon2bd.1 $e |- ( ph -> ( ps -> A =/= B ) ) $.
$}
${
necon1ad.1 $e |- ( ph -> ( -. ps -> A = B ) ) $.
$}
${
necon1bd.1 $e |- ( ph -> ( A =/= B -> ps ) ) $.
$}
${
necon4ad.1 $e |- ( ph -> ( A =/= B -> -. ps ) ) $.
$}
${
necon4bd.1 $e |- ( ph -> ( -. ps -> A =/= B ) ) $.
$}
${
necon3d.1 $e |- ( ph -> ( A = B -> C = D ) ) $.
$}
${
necon1d.1 $e |- ( ph -> ( A =/= B -> C = D ) ) $.
$}
${
necon2d.1 $e |- ( ph -> ( A = B -> C =/= D ) ) $.
$}
${
necon4d.1 $e |- ( ph -> ( A =/= B -> C =/= D ) ) $.
$}
${
necon3ai.1 $e |- ( ph -> A = B ) $.
$}
${
necon3bi.1 $e |- ( A = B -> ph ) $.
$}
${
necon1ai.1 $e |- ( -. ph -> A = B ) $.
$}
${
necon1bi.1 $e |- ( A =/= B -> ph ) $.
$}
${
necon2ai.1 $e |- ( A = B -> -. ph ) $.
$}
${
necon2bi.1 $e |- ( ph -> A =/= B ) $.
$}
${
necon4ai.1 $e |- ( A =/= B -> -. ph ) $.
$}
${
necon3i.1 $e |- ( A = B -> C = D ) $.
$}
${
necon1i.1 $e |- ( A =/= B -> C = D ) $.
$}
${
necon2i.1 $e |- ( A = B -> C =/= D ) $.
$}
${
necon4i.1 $e |- ( A =/= B -> C =/= D ) $.
$}
${
necon3abid.1 $e |- ( ph -> ( A = B <-> ps ) ) $.
$}
${
necon3bbid.1 $e |- ( ph -> ( ps <-> A = B ) ) $.
$}
${
necon1abid.1 $e |- ( ph -> ( -. ps <-> A = B ) ) $.
$}
${
necon1bbid.1 $e |- ( ph -> ( A =/= B <-> ps ) ) $.
$}
${
necon4abid.1 $e |- ( ph -> ( A =/= B <-> -. ps ) ) $.
$}
${
necon4bbid.1 $e |- ( ph -> ( -. ps <-> A =/= B ) ) $.
$}
${
necon2abid.1 $e |- ( ph -> ( A = B <-> -. ps ) ) $.
$}
${
necon2bbid.1 $e |- ( ph -> ( ps <-> A =/= B ) ) $.
$}
${
necon3bid.1 $e |- ( ph -> ( A = B <-> C = D ) ) $.
$}
${
necon4bid.1 $e |- ( ph -> ( A =/= B <-> C =/= D ) ) $.
$}
${
necon3abii.1 $e |- ( A = B <-> ph ) $.
$}
${
necon3bbii.1 $e |- ( ph <-> A = B ) $.
$}
${
necon1abii.1 $e |- ( -. ph <-> A = B ) $.
$}
${
necon1bbii.1 $e |- ( A =/= B <-> ph ) $.
$}
${
necon2abii.1 $e |- ( A = B <-> -. ph ) $.
$}
${
necon2bbii.1 $e |- ( ph <-> A =/= B ) $.
$}
${
necon3bii.1 $e |- ( A = B <-> C = D ) $.
$}
${
necomi.1 $e |- A =/= B $.
$}
${
necomd.1 $e |- ( ph -> A =/= B ) $.
$}
${
nesymi.1 $e |- A =/= B $.
$}
${
nesymir.1 $e |- -. A = B $.
$}
${
neeq1d.1 $e |- ( ph -> A = B ) $.
neeq12d.2 $e |- ( ph -> C = D ) $.
$}
${
neeq1i.1 $e |- A = B $.
neeq12i.2 $e |- C = D $.
$}
${
eqnetrd.1 $e |- ( ph -> A = B ) $.
eqnetrd.2 $e |- ( ph -> B =/= C ) $.
$}
${
eqnetrrd.1 $e |- ( ph -> A = B ) $.
eqnetrrd.2 $e |- ( ph -> A =/= C ) $.
$}
${
neeqtrd.1 $e |- ( ph -> A =/= B ) $.
neeqtrd.2 $e |- ( ph -> B = C ) $.
$}
${
eqnetr.1 $e |- A = B $.
eqnetr.2 $e |- B =/= C $.
$}
${
eqnetrr.1 $e |- A = B $.
eqnetrr.2 $e |- A =/= C $.
$}
${
neeqtr.1 $e |- A =/= B $.
neeqtr.2 $e |- B = C $.
$}
${
neeqtrr.1 $e |- A =/= B $.
neeqtrr.2 $e |- C = B $.
$}
${
neeqtrrd.1 $e |- ( ph -> A =/= B ) $.
neeqtrrd.2 $e |- ( ph -> C = B ) $.
$}
${
eqnetrrid.1 $e |- B = A $.
eqnetrrid.2 $e |- ( ph -> B =/= C ) $.
$}
${
3netr3d.1 $e |- ( ph -> A =/= B ) $.
3netr3d.2 $e |- ( ph -> A = C ) $.
3netr3d.3 $e |- ( ph -> B = D ) $.
$}
${
3netr4d.1 $e |- ( ph -> A =/= B ) $.
3netr4d.2 $e |- ( ph -> C = A ) $.
3netr4d.3 $e |- ( ph -> D = B ) $.
$}
${
3netr3g.1 $e |- ( ph -> A =/= B ) $.
3netr3g.2 $e |- A = C $.
3netr3g.3 $e |- B = D $.
$}
${
3netr4g.1 $e |- ( ph -> A =/= B ) $.
3netr4g.2 $e |- C = A $.
3netr4g.3 $e |- D = B $.
$}
${
pm2.61ine.1 $e |- ( A = B -> ph ) $.
pm2.61ine.2 $e |- ( A =/= B -> ph ) $.
$}
${
pm2.21ddne.1 $e |- ( ph -> A = B ) $.
pm2.21ddne.2 $e |- ( ph -> A =/= B ) $.
$}
${
pm2.61ne.1 $e |- ( A = B -> ( ps <-> ch ) ) $.
pm2.61ne.2 $e |- ( ( ph /\ A =/= B ) -> ps ) $.
pm2.61ne.3 $e |- ( ph -> ch ) $.
$}
${
pm2.61dne.1 $e |- ( ph -> ( A = B -> ps ) ) $.
pm2.61dne.2 $e |- ( ph -> ( A =/= B -> ps ) ) $.
$}
${
pm2.61dane.1 $e |- ( ( ph /\ A = B ) -> ps ) $.
pm2.61dane.2 $e |- ( ( ph /\ A =/= B ) -> ps ) $.
$}
${
pm2.61da2ne.1 $e |- ( ( ph /\ A = B ) -> ps ) $.
pm2.61da2ne.2 $e |- ( ( ph /\ C = D ) -> ps ) $.
pm2.61da2ne.3 $e |- ( ( ph /\ ( A =/= B /\ C =/= D ) ) -> ps ) $.
$}
${
pm2.61da3ne.1 $e |- ( ( ph /\ A = B ) -> ps ) $.
pm2.61da3ne.2 $e |- ( ( ph /\ C = D ) -> ps ) $.
pm2.61da3ne.3 $e |- ( ( ph /\ E = F ) -> ps ) $.
pm2.61da3ne.4 $e |- ( ( ph /\ ( A =/= B /\ C =/= D /\ E =/= F ) ) -> ps ) $.
$}
${
pm2.61iine.1 $e |- ( ( A =/= C /\ B =/= D ) -> ph ) $.
pm2.61iine.2 $e |- ( A = C -> ph ) $.
pm2.61iine.3 $e |- ( B = D -> ph ) $.
$}
${
mteqand.1 $e |- ( ph -> C =/= D ) $.
mteqand.2 $e |- ( ( ph /\ A = B ) -> C = D ) $.
$}
${
nemtbir.1 $e |- A =/= B $.
nemtbir.2 $e |- ( ph <-> A = B ) $.
$}
${
elnelneqd.1 $e |- ( ph -> C e. A ) $.
elnelneqd.2 $e |- ( ph -> -. C e. B ) $.
$}
${
elnelneq2d.1 $e |- ( ph -> A e. C ) $.
elnelneq2d.2 $e |- ( ph -> -. B e. C ) $.
$}
${
nfne.1 $e |- F/_ x A $.
nfne.2 $e |- F/_ x B $.
$}
${
nfned.1 $e |- ( ph -> F/_ x A ) $.
nfned.2 $e |- ( ph -> F/_ x B ) $.
$}
$c e/ $.
wnel $a wff A e/ B $.
${
neli.1 $e |- A e/ B $.
$}
${
nelir.1 $e |- -. A e. B $.
$}
${
nelcon3d.1 $e |- ( ph -> ( A e. B -> C e. D ) ) $.
$}
${
neleq12d.1 $e |- ( ph -> A = B ) $.
neleq12d.2 $e |- ( ph -> C = D ) $.
$}
${
nfnel.1 $e |- F/_ x A $.
nfnel.2 $e |- F/_ x B $.
$}
${
nfneld.1 $e |- ( ph -> F/_ x A ) $.
nfneld.2 $e |- ( ph -> F/_ x B ) $.
$}
${
pm2.61danel.1 $e |- ( ( ph /\ A e. B ) -> ps ) $.
pm2.61danel.2 $e |- ( ( ph /\ A e/ B ) -> ps ) $.
$}
wral $a wff A. x e. A ph $.
${
rgen.1 $e |- ( x e. A -> ph ) $.
$}
${
rgenw.1 $e |- ph $.
$}
${
mprg.1 $e |- ( A. x e. A ph -> ps ) $.
mprg.2 $e |- ( x e. A -> ph ) $.
$}
${
mprgbir.1 $e |- ( ph <-> A. x e. A ps ) $.
mprgbir.2 $e |- ( x e. A -> ps ) $.
$}
${
ralrid.1 $e |- ( ph -> A. x ( x e. A -> ps ) ) $.
$}
wrex $a wff E. x e. A ph $.
${
nrex.1 $e |- ( x e. A -> -. ps ) $.
$}
${
ralimi2.1 $e |- ( ( x e. A -> ph ) -> ( x e. B -> ps ) ) $.
$}
${
reximi2.1 $e |- ( ( x e. A /\ ph ) -> ( x e. B /\ ps ) ) $.
$}
${
ralimia.1 $e |- ( x e. A -> ( ph -> ps ) ) $.
$}
${
ralimiaa.1 $e |- ( ( x e. A /\ ph ) -> ps ) $.
$}
${
ralimi.1 $e |- ( ph -> ps ) $.
$}
${
ral2imi.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
ralbii2.1 $e |- ( ( x e. A -> ph ) <-> ( x e. B -> ps ) ) $.
$}
${
rexbii2.1 $e |- ( ( x e. A /\ ph ) <-> ( x e. B /\ ps ) ) $.
$}
${
ralbiia.1 $e |- ( x e. A -> ( ph <-> ps ) ) $.
$}
${
rexbiia.1 $e |- ( x e. A -> ( ph <-> ps ) ) $.
$}
${
ralbii.1 $e |- ( ph <-> ps ) $.
$}
${
rexbii.1 $e |- ( ph <-> ps ) $.
$}
${
ralrexbid.1 $e |- ( ph -> ( ps <-> th ) ) $.
$}
${
r19.29imd.1 $e |- ( ph -> E. x e. A ps ) $.
r19.29imd.2 $e |- ( ph -> A. x e. A ( ps -> ch ) ) $.
$}
${
2ralimi.1 $e |- ( ph -> ps ) $.
$}
${
2ralbii.1 $e |- ( ph <-> ps ) $.
$}
${
2rexbii.1 $e |- ( ph <-> ps ) $.
$}
${
3ralbii.1 $e |- ( ph <-> ps ) $.
$}
${
4ralbii.1 $e |- ( ph <-> ps ) $.
$}
${
r19.29d2r.1 $e |- ( ph -> A. x e. A A. y e. B ps ) $.
r19.29d2r.2 $e |- ( ph -> E. x e. A E. y e. B ch ) $.
$}
${
r2allem.1 $e |- ( A. y ( x e. A -> ( y e. B -> ph ) ) <-> ( x e. A -> A. y ( y e. B -> ph ) ) ) $.
$}
${
r2exlem.1 $e |- ( A. x e. A A. y e. B -. ph <-> A. x A. y ( ( x e. A /\ y e. B ) -> -. ph ) ) $.
$}
${
hbralrimi.1 $e |- ( ph -> A. x ph ) $.
hbralrimi.2 $e |- ( ph -> ( x e. A -> ps ) ) $.
$}
${
$d x ph $.
ralrimiv.1 $e |- ( ph -> ( x e. A -> ps ) ) $.
$}
${
$d x ph $.
ralrimiva.1 $e |- ( ( ph /\ x e. A ) -> ps ) $.
$}
${
$d x ps $.
rexlimiva.1 $e |- ( ( x e. A /\ ph ) -> ps ) $.
$}
${
$d x ps $.
rexlimiv.1 $e |- ( x e. A -> ( ph -> ps ) ) $.
$}
${
$d x ph $.
nrexdv.1 $e |- ( ( ph /\ x e. A ) -> -. ps ) $.
$}
${
$d x ph $.
ralrimivw.1 $e |- ( ph -> ps ) $.
$}
${
$d x ps $.
rexlimivw.1 $e |- ( ph -> ps ) $.
$}
${
$d x ph $.
$d x ps $.
ralrimdv.1 $e |- ( ph -> ( ps -> ( x e. A -> ch ) ) ) $.
$}
${
$d x ph $.
$d x ch $.
rexlimdv.1 $e |- ( ph -> ( x e. A -> ( ps -> ch ) ) ) $.
$}
${
$d x ph $.
$d x ps $.
ralrimdva.1 $e |- ( ( ph /\ x e. A ) -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
$d x ch $.
rexlimdva.1 $e |- ( ( ph /\ x e. A ) -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
$d x ch $.
rexlimdvaa.1 $e |- ( ( ph /\ ( x e. A /\ ps ) ) -> ch ) $.
$}
${
$d ch x $.
$d ph x $.
rexlimdva2.1 $e |- ( ( ( ph /\ x e. A ) /\ ps ) -> ch ) $.
$}
${
$d x ph $.
$d x ch $.
rexlimdv3a.1 $e |- ( ( ph /\ x e. A /\ ps ) -> ch ) $.
$}
${
$d x ph $.
$d x ch $.
rexlimdvw.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
$d x ch $.
rexlimddv.1 $e |- ( ph -> E. x e. A ps ) $.
rexlimddv.2 $e |- ( ( ph /\ ( x e. A /\ ps ) ) -> ch ) $.
$}
${
$d ch x $.
$d ph x $.
r19.29a.1 $e |- ( ( ( ph /\ x e. A ) /\ ps ) -> ch ) $.
r19.29a.2 $e |- ( ph -> E. x e. A ps ) $.
$}
${
$d x ph $.
ralimdv2.1 $e |- ( ph -> ( ( x e. A -> ps ) -> ( x e. B -> ch ) ) ) $.
$}
${
$d x ph $.
reximdv2.1 $e |- ( ph -> ( ( x e. A /\ ps ) -> ( x e. B /\ ch ) ) ) $.
$}
${
$d x ph $.
reximdvai.1 $e |- ( ph -> ( x e. A -> ( ps -> ch ) ) ) $.
$}
${
$d x ph $.
ralimdva.1 $e |- ( ( ph /\ x e. A ) -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
ralimdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
reximddva.1 $e |- ( ( ph /\ ( x e. A /\ ps ) ) -> ch ) $.
reximddva.2 $e |- ( ph -> E. x e. A ps ) $.
$}
${
$d ph x $.
reximddv3.1 $e |- ( ( ( ph /\ x e. A ) /\ ps ) -> ch ) $.
reximddv3.2 $e |- ( ph -> E. x e. A ps ) $.
$}
${
$d x ph $.
reximssdv.1 $e |- ( ph -> E. x e. B ps ) $.
reximssdv.2 $e |- ( ( ph /\ ( x e. B /\ ps ) ) -> x e. A ) $.
reximssdv.3 $e |- ( ( ph /\ ( x e. B /\ ps ) ) -> ch ) $.
$}
${
$d x ph $.
ralbidv2.1 $e |- ( ph -> ( ( x e. A -> ps ) <-> ( x e. B -> ch ) ) ) $.
$}
${
$d x ph $.
rexbidv2.1 $e |- ( ph -> ( ( x e. A /\ ps ) <-> ( x e. B /\ ch ) ) ) $.
$}
${
$d x ph $.
ralbidva.1 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
ralbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
$}
${
$d x ps $.
$}
${
$d x ps $.
$}
${
$d x ph $.
$}
${
$d x ph $.
$}
${
$d x ps $.
$}
${
$d x y $.
$d y A $.
$}
${
$d x y z $.
$d y z A $.
$d z B $.
$}
${
$d x y $.
$d y A $.
rgen2.1 $e |- ( ( x e. A /\ y e. B ) -> ph ) $.
$}
${
$d x y ph $.
$d y A $.
ralrimivv.1 $e |- ( ph -> ( ( x e. A /\ y e. B ) -> ps ) ) $.
$}
${
$d x y ps $.
$d y A $.
rexlimivv.1 $e |- ( ( x e. A /\ y e. B ) -> ( ph -> ps ) ) $.
$}
${
$d ph x y $.
$d A y $.
ralrimivva.1 $e |- ( ( ph /\ ( x e. A /\ y e. B ) ) -> ps ) $.
$}
${
$d x y ph $.
$d x y ps $.
$d y A $.
ralrimdvv.1 $e |- ( ph -> ( ps -> ( ( x e. A /\ y e. B ) -> ch ) ) ) $.
$}
${
$d y z A $.
$d z B $.
$d x y z $.
rgen3.1 $e |- ( ( x e. A /\ y e. B /\ z e. C ) -> ph ) $.
$}
${
$d ph x y z $.
$d A y z $.
$d B z $.
ralrimivvva.1 $e |- ( ( ph /\ ( x e. A /\ y e. B /\ z e. C ) ) -> ps ) $.
$}
${
$d y A $.
$d x y ph $.
ralimdvva.1 $e |- ( ( ph /\ ( x e. A /\ y e. B ) ) -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
$d y ph $.
ralimdvv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d y A $.
$d x y ph $.
ralimdvvOLD.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
$d y ph $.
$d z ph $.
$d w ph $.
ralimd4v.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d y z w A $.
$d z w B $.
$d w C $.
$d x y z w ph $.
ralimd4vOLD.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x ph $.
$d y ph $.
$d z ph $.
$d w ph $.
$d p ph $.
$d q ph $.
ralim6dv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d y z w A $.
$d z w B $.
$d w C $.
$d q E $.
$d x y z w ph $.
$d p q ph $.
ralim6dvOLD.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x y ph $.
$d x y ps $.
$d y A $.
ralrimdvva.1 $e |- ( ( ph /\ ( x e. A /\ y e. B ) ) -> ( ps -> ch ) ) $.
$}
${
$d x y ph $.
$d x y ch $.
$d y A $.
rexlimdvv.1 $e |- ( ph -> ( ( x e. A /\ y e. B ) -> ( ps -> ch ) ) ) $.
$}
${
$d x y ph $.
$d x y ch $.
$d y A $.
rexlimdvva.1 $e |- ( ( ph /\ ( x e. A /\ y e. B ) ) -> ( ps -> ch ) ) $.
$}
${
$d ph x y z $.
$d ch x y z $.
$d A y z $.
$d B z $.
rexlimdvvva.1 $e |- ( ( ph /\ ( x e. A /\ y e. B /\ z e. C ) ) -> ( ps -> ch ) ) $.
$}
${
$d A y $.
$d ph x y $.
reximddv2.1 $e |- ( ( ( ( ph /\ x e. A ) /\ y e. B ) /\ ps ) -> ch ) $.
reximddv2.2 $e |- ( ph -> E. x e. A E. y e. B ps ) $.
$}
${
$d y A $.
$d x y ch $.
$d x y ph $.
r19.29vva.1 $e |- ( ( ( ( ph /\ x e. A ) /\ y e. B ) /\ ps ) -> ch ) $.
r19.29vva.2 $e |- ( ph -> E. x e. A E. y e. B ps ) $.
$}
${
$d x y $.
$d y A $.
2rexbiia.1 $e |- ( ( x e. A /\ y e. B ) -> ( ph <-> ps ) ) $.
$}
${
$d x y ph $.
$d y A $.
2ralbidva.1 $e |- ( ( ph /\ ( x e. A /\ y e. B ) ) -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
$d y ph $.
2ralbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d ph x $.
$d ph y $.
$d ph z $.
3ralbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d ph x $.
$d ph y $.
$d ph z $.
$d ph w $.
4ralbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d ph t $.
$d ph u $.
$d ph w $.
$d ph x $.
$d ph y $.
$d ph z $.
6ralbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ps $.
$d y ps $.
$}
${
$d y A $.
$d x y $.
reeanlem.1 $e |- ( E. x E. y ( ( x e. A /\ ph ) /\ ( y e. B /\ ps ) ) <-> ( E. x ( x e. A /\ ph ) /\ E. y ( y e. B /\ ps ) ) ) $.
$}
${
$d y ph $.
$d x ps $.
$d x y $.
$d y A $.
$d x B $.
$}
${
$d ph y z $.
$d ps x z $.
$d ch x y $.
$d A y $.
$d B x z $.
$d C x y $.
$}
${
$d ph y $.
$d ps x $.
$d B x $.
$d x y $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x y A $.
$d x ps $.
$d y ph $.
rspw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d y ph $.
$d x ps $.
cbvralvw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d ps y $.
$d ch x $.
$d A x y $.
$d x ph y $.
cbvraldva.1 $e |- ( ( ph /\ x = y ) -> ( ps <-> ch ) ) $.
$}
${
$d x z $.
$d w y $.
$d x A $.
$d z A $.
$d x y B $.
$d z y B $.
$d w B $.
$d z ph $.
$d y ps $.
$d x ch $.
$d w ch $.
cbvral2vw.1 $e |- ( x = z -> ( ph <-> ch ) ) $.
cbvral2vw.2 $e |- ( y = w -> ( ch <-> ps ) ) $.
$}
${
$d x z $.
$d w y $.
$d A x $.
$d A z $.
$d B w $.
$d B x y $.
$d B z y $.
$d ch w $.
$d ch x $.
$d ph z $.
$d ps y $.
cbvrex2vw.1 $e |- ( x = z -> ( ph <-> ch ) ) $.
cbvrex2vw.2 $e |- ( y = w -> ( ch <-> ps ) ) $.
$}
${
$d w ph $.
$d z ps $.
$d x ch $.
$d v ch $.
$d y th $.
$d u th $.
$d x A $.
$d u z $.
$d w A $.
$d x y B $.
$d w y B $.
$d v B $.
$d x y z C $.
$d w x $.
$d w y z C $.
$d v z C $.
$d z y C $.
$d z C $.
$d u C $.
$d v y $.
cbvral3vw.1 $e |- ( x = w -> ( ph <-> ch ) ) $.
cbvral3vw.2 $e |- ( y = v -> ( ch <-> th ) ) $.
cbvral3vw.3 $e |- ( z = u -> ( th <-> ps ) ) $.
$}
${
$d a x A $.
$d a x y B $.
$d b y B $.
$d a x C $.
$d b y C $.
$d c z C $.
$d a x y z w D $.
$d b y z w D $.
$d c z w D $.
$d d w D $.
$d a ph $.
$d b ch $.
$d c th $.
$d x ch $.
$d d ta $.
$d w ps $.
$d z ta $.
$d y th $.
cbvral4vw.1 $e |- ( x = a -> ( ph <-> ch ) ) $.
cbvral4vw.2 $e |- ( y = b -> ( ch <-> th ) ) $.
cbvral4vw.3 $e |- ( z = c -> ( th <-> ta ) ) $.
cbvral4vw.4 $e |- ( w = d -> ( ta <-> ps ) ) $.
$}
${
$d A a x $.
$d et w $.
$d th y $.
$d ps q $.
$d c th $.
$d d ta $.
$d p ze $.
$d ch x $.
$d e et $.
$d b ch $.
$d a ph $.
$d f ze $.
$d E c $.
$d E e $.
$d E d $.
$d E b z $.
$d D c $.
$d D a x $.
$d D b y z $.
$d B a x $.
$d B b y $.
$d C a x $.
$d F e p q $.
$d F a q x z $.
$d F b p q w y $.
$d F c p q w z $.
$d F d p q $.
$d ta z $.
$d C c $.
$d E a p w x y $.
$d F f q $.
$d C b y z $.
$d D d w $.
cbvral6vw.1 $e |- ( x = a -> ( ph <-> ch ) ) $.
cbvral6vw.2 $e |- ( y = b -> ( ch <-> th ) ) $.
cbvral6vw.3 $e |- ( z = c -> ( th <-> ta ) ) $.
cbvral6vw.4 $e |- ( w = d -> ( ta <-> et ) ) $.
cbvral6vw.5 $e |- ( p = e -> ( et <-> ze ) ) $.
cbvral6vw.6 $e |- ( q = f -> ( ze <-> ps ) ) $.
$}
${
$d A a x $.
$d F a q w x y z $.
$d f ze $.
$d r rh $.
$d h rh $.
$d G g r $.
$d q si $.
$d G d $.
$d et w $.
$d e et $.
$d th y $.
$d H c s $.
$d H h s $.
$d G e $.
$d ta z $.
$d ps s $.
$d d ta $.
$d G c r $.
$d F c q $.
$d c th $.
$d F d $.
$d F b $.
$d G b w z $.
$d F e p $.
$d a ph $.
$d G f $.
$d F f $.
$d p ze $.
$d b ch $.
$d B b $.
$d C c $.
$d C b $.
$d E a x $.
$d E c p $.
$d E b y z $.
$d E e $.
$d H b p q r s z $.
$d g si $.
$d H d q r s $.
$d G a p q x y z $.
$d B a x y $.
$d C a x y z $.
$d D a x $.
$d D b y $.
$d H f q r s $.
$d E d p w $.
$d D c w z $.
$d H a r s w x y $.
$d D d $.
$d H e q r s $.
$d H g s $.
$d ch x $.
cbvral8vw.1 $e |- ( x = a -> ( ph <-> ch ) ) $.
cbvral8vw.2 $e |- ( y = b -> ( ch <-> th ) ) $.
cbvral8vw.3 $e |- ( z = c -> ( th <-> ta ) ) $.
cbvral8vw.4 $e |- ( w = d -> ( ta <-> et ) ) $.
cbvral8vw.5 $e |- ( p = e -> ( et <-> ze ) ) $.
cbvral8vw.6 $e |- ( q = f -> ( ze <-> si ) ) $.
cbvral8vw.7 $e |- ( r = g -> ( si <-> rh ) ) $.
cbvral8vw.8 $e |- ( s = h -> ( rh <-> ps ) ) $.
$}
${
rspec.1 $e |- A. x e. A ph $.
$}
${
r19.21bi.1 $e |- ( ph -> A. x e. A ps ) $.
$}
${
r19.21be.1 $e |- ( ph -> A. x e. A ps ) $.
$}
${
r19.21.1 $e |- F/ x ph $.
$}
${
r19.23.1 $e |- F/ x ps $.
$}
${
ralrimi.1 $e |- F/ x ph $.
ralrimi.2 $e |- ( ph -> ( x e. A -> ps ) ) $.
$}
${
ralrimia.1 $e |- F/ x ph $.
ralrimia.2 $e |- ( ( ph /\ x e. A ) -> ps ) $.
$}
${
rexlimi.1 $e |- F/ x ps $.
rexlimi.2 $e |- ( x e. A -> ( ph -> ps ) ) $.
$}
${
ralimdaa.1 $e |- F/ x ph $.
ralimdaa.2 $e |- ( ( ph /\ x e. A ) -> ( ps -> ch ) ) $.
$}
${
reximdai.1 $e |- F/ x ph $.
reximdai.2 $e |- ( ph -> ( x e. A -> ( ps -> ch ) ) ) $.
$}
${
r19.37.1 $e |- F/ x ph $.
$}
${
r19.41.1 $e |- F/ x ps $.
$}
${
ralrimd.1 $e |- F/ x ph $.
ralrimd.2 $e |- F/ x ps $.
ralrimd.3 $e |- ( ph -> ( ps -> ( x e. A -> ch ) ) ) $.
$}
${
rexlimd2.1 $e |- F/ x ph $.
rexlimd2.2 $e |- ( ph -> F/ x ch ) $.
rexlimd2.3 $e |- ( ph -> ( x e. A -> ( ps -> ch ) ) ) $.
$}
${
rexlimd.1 $e |- F/ x ph $.
rexlimd.2 $e |- F/ x ch $.
rexlimd.3 $e |- ( ph -> ( x e. A -> ( ps -> ch ) ) ) $.
$}
${
r19.29af2.p $e |- F/ x ph $.
r19.29af2.c $e |- F/ x ch $.
r19.29af2.1 $e |- ( ( ( ph /\ x e. A ) /\ ps ) -> ch ) $.
r19.29af2.2 $e |- ( ph -> E. x e. A ps ) $.
$}
${
$d x ch $.
r19.29af.0 $e |- F/ x ph $.
r19.29af.1 $e |- ( ( ( ph /\ x e. A ) /\ ps ) -> ch ) $.
r19.29af.2 $e |- ( ph -> E. x e. A ps ) $.
$}
${
reximd2a.1 $e |- F/ x ph $.
reximd2a.2 $e |- ( ( ( ph /\ x e. A ) /\ ps ) -> x e. B ) $.
reximd2a.3 $e |- ( ( ( ph /\ x e. A ) /\ ps ) -> ch ) $.
reximd2a.4 $e |- ( ph -> E. x e. A ps ) $.
$}
${
ralbida.1 $e |- F/ x ph $.
ralbida.2 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
rexbida.1 $e |- F/ x ph $.
rexbida.2 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
ralbid.1 $e |- F/ x ph $.
ralbid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
rexbid.1 $e |- F/ x ph $.
rexbid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
rexbidvALT.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
rexbidvaALT.1 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
rspec2.1 $e |- A. x e. A A. y e. B ph $.
$}
${
rspec3.1 $e |- A. x e. A A. y e. B A. z e. C ph $.
$}
${
$d x y $.
r2alf.1 $e |- F/_ y A $.
$}
${
$d x y $.
r2exf.1 $e |- F/_ y A $.
$}
${
$d x y $.
$d y A $.
2ralbida.1 $e |- F/ x ph $.
2ralbida.2 $e |- F/ y ph $.
2ralbida.3 $e |- ( ( ph /\ ( x e. A /\ y e. B ) ) -> ( ps <-> ch ) ) $.
$}
${
$d x y $.
$d y A $.
$d x B $.
$}
${
$d x A $.
$d x y $.
$d x ph $.
$}
${
$d z A $.
$d z B $.
$d x C $.
$d y C $.
$d x z $.
$d y z $.
$}
${
$d y z A $.
$d x z B $.
$d x y C $.
$}
${
$d w z A $.
$d w z B $.
$d w x C $.
$d w y C $.
$d x z D $.
$d y z D $.
$}
${
$d A x $.
$d A y $.
$d B x $.
$d B y $.
$d w x $.
$d w y $.
$d x z $.
$d y z $.
$}
${
$d A y $.
$d x y $.
$}
${
$d x y $.
ralcomf.1 $e |- F/_ y A $.
ralcomf.2 $e |- F/_ x B $.
$}
${
$d x y $.
cbvralfw.1 $e |- F/_ x A $.
cbvralfw.2 $e |- F/_ y A $.
cbvralfw.3 $e |- F/ y ph $.
cbvralfw.4 $e |- F/ x ps $.
cbvralfw.5 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
cbvrexfw.1 $e |- F/_ x A $.
cbvrexfw.2 $e |- F/_ y A $.
cbvrexfw.3 $e |- F/ y ph $.
cbvrexfw.4 $e |- F/ x ps $.
cbvrexfw.5 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
cbvralw.1 $e |- F/ y ph $.
cbvralw.2 $e |- F/ x ps $.
cbvralw.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
hbral.1 $e |- ( y e. A -> A. x y e. A ) $.
hbral.2 $e |- ( ph -> A. x ph ) $.
$}
${
$d x y $.
nfraldw.1 $e |- F/ y ph $.
nfraldw.2 $e |- ( ph -> F/_ x A ) $.
nfraldw.3 $e |- ( ph -> F/ x ps ) $.
$}
${
$d x y $.
nfralw.1 $e |- F/_ x A $.
nfralw.2 $e |- F/ x ph $.
$}
${
$d x y $.
$d y A $.
$d x B $.
$}
${
$d y A $.
$d x B $.
$d x y $.
reean.1 $e |- F/ y ph $.
reean.2 $e |- F/ x ps $.
$}
${
$d x y A $.
$d y ph $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x $.
raleq1i.1 $e |- A = B $.
$}
${
$d x A $.
$d x B $.
raleqdv.1 $e |- ( ph -> A = B ) $.
$}
${
$d A x $.
$d B x $.
raleqtrdv.1 $e |- ( ph -> A. x e. A ps ) $.
raleqtrdv.2 $e |- ( ph -> A = B ) $.
$}
${
$d A x $.
$d B x $.
rexeqtrdv.1 $e |- ( ph -> E. x e. A ps ) $.
rexeqtrdv.2 $e |- ( ph -> A = B ) $.
$}
${
$d A x $.
$d B x $.
raleqtrrdv.1 $e |- ( ph -> A. x e. A ps ) $.
raleqtrrdv.2 $e |- ( ph -> B = A ) $.
$}
${
$d A x $.
$d B x $.
rexeqtrrdv.1 $e |- ( ph -> E. x e. A ps ) $.
rexeqtrrdv.2 $e |- ( ph -> B = A ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
raleqbidva.1 $e |- ( ph -> A = B ) $.
raleqbidva.2 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
$d ph x $.
$d A x $.
$d B x $.
raleqbidvv.1 $e |- ( ph -> A = B ) $.
raleqbidvv.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x A $.
$d x B $.
raleqbi1dv.1 $e |- ( A = B -> ( ph <-> ps ) ) $.
$}
${
$d A x $.
$d B x $.
$}
${
raleqbii.1 $e |- A = B $.
raleqbii.2 $e |- ( ps <-> ch ) $.
$}
${
rexeqbii.1 $e |- A = B $.
rexeqbii.2 $e |- ( ps <-> ch ) $.
$}
${
$d x ph $.
raleqbidv.1 $e |- ( ph -> A = B ) $.
raleqbidv.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d A y $.
$d ps y $.
$d B x $.
$d ch x $.
$d x ph y $.
cbvraldva2.1 $e |- ( ( ph /\ x = y ) -> ( ps <-> ch ) ) $.
cbvraldva2.2 $e |- ( ( ph /\ x = y ) -> A = B ) $.
$}
${
$d x y z $.
$d x z ps $.
$d y z ph $.
sbralie.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
raleqf.1 $e |- F/_ x A $.
raleqf.2 $e |- F/_ x B $.
$}
${
raleqbid.0 $e |- F/ x ph $.
raleqbid.1 $e |- F/_ x A $.
raleqbid.2 $e |- F/_ x B $.
raleqbid.3 $e |- ( ph -> A = B ) $.
raleqbid.4 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x z $.
$d y z $.
$d z A $.
$d z ps $.
$d z ph $.
cbvralf.1 $e |- F/_ x A $.
cbvralf.2 $e |- F/_ y A $.
cbvralf.3 $e |- F/ y ph $.
cbvralf.4 $e |- F/ x ps $.
cbvralf.5 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d y A $.
cbvral.1 $e |- F/ y ph $.
cbvral.2 $e |- F/ x ps $.
cbvral.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d y A $.
$d y ph $.
$d x ps $.
cbvralv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d z x A $.
$d y A $.
$d z y ph $.
$}
${
$d x A $.
$d z A $.
$d x y B $.
$d z y B $.
$d w B $.
$d z ph $.
$d y ps $.
$d x ch $.
$d w ch $.
cbvral2v.1 $e |- ( x = z -> ( ph <-> ch ) ) $.
cbvral2v.2 $e |- ( y = w -> ( ch <-> ps ) ) $.
$}
${
$d w ph $.
$d z ps $.
$d x ch $.
$d v ch $.
$d y th $.
$d u th $.
$d x A $.
$d w A $.
$d x y B $.
$d w y B $.
$d v B $.
$d x y z C $.
$d w y z C $.
$d v z C $.
$d z y C $.
$d z C $.
$d u C $.
cbvral3v.1 $e |- ( x = w -> ( ph <-> ch ) ) $.
cbvral3v.2 $e |- ( y = v -> ( ch <-> th ) ) $.
cbvral3v.3 $e |- ( z = u -> ( th <-> ps ) ) $.
$}
${
$d y z A $.
$d x z $.
rgen2a.1 $e |- ( ( x e. A /\ y e. A ) -> ph ) $.
$}
${
nfrald.1 $e |- F/ y ph $.
nfrald.2 $e |- ( ph -> F/_ x A ) $.
nfrald.3 $e |- ( ph -> F/ x ps ) $.
$}
${
nfral.1 $e |- F/_ x A $.
nfral.2 $e |- F/ x ph $.
$}
${
$d A y $.
$}
${
$d y A $.
$d x A $.
$}
wreu $a wff E! x e. A ph $.
wrmo $a wff E* x e. A ph $.
${
rmobiia.1 $e |- ( x e. A -> ( ph <-> ps ) ) $.
$}
${
rmobii.1 $e |- ( ph <-> ps ) $.
$}
${
$d x ph $.
rmobidva.1 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
rmobidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d ph x $.
reueubd.1 $e |- ( ( ph /\ ps ) -> x e. V ) $.
$}
${
$d x y A $.
$}
${
$d x y A $.
$d y ph $.
$d x ps $.
cbvrmovw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
rmobida.1 $e |- F/ x ph $.
rmobida.2 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
$d x y A $.
cbvrmow.1 $e |- F/ y ph $.
cbvrmow.2 $e |- F/ x ps $.
cbvrmow.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d A x y $.
cbvreuw.1 $e |- F/ y ph $.
cbvreuw.2 $e |- F/ x ps $.
cbvreuw.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
nfrmow.1 $e |- F/_ x A $.
nfrmow.2 $e |- F/ x ph $.
$}
${
$d z x A $.
$d z x B $.
$d ph z $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
rmoeqd.1 $e |- ( A = B -> ( ph <-> ps ) ) $.
$}
${
$d A x $.
$d B x $.
reueqdv.1 $e |- ( ph -> A = B ) $.
$}
${
$d ph x $.
reueqbidv.1 $e |- ( ph -> A = B ) $.
reueqbidv.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
rmoeq1f.1 $e |- F/_ x A $.
rmoeq1f.2 $e |- F/_ x B $.
$}
${
$d x z A $.
$d y z A $.
$d z ph $.
$d z ps $.
cbvrmo.1 $e |- F/ y ph $.
cbvrmo.2 $e |- F/ x ps $.
cbvrmo.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d y A $.
$d y ph $.
$d x ps $.
cbvrmov.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
nfrmod.1 $e |- F/ y ph $.
nfrmod.2 $e |- ( ph -> F/_ x A ) $.
nfrmod.3 $e |- ( ph -> F/ x ps ) $.
$}
${
nfrmo.1 $e |- F/_ x A $.
nfrmo.2 $e |- F/ x ph $.
$}
crab $a class { x e. A | ph } $.
${
$d x ph $.
rabbidva2.1 $e |- ( ph -> ( ( x e. A /\ ps ) <-> ( x e. B /\ ch ) ) ) $.
$}
${
rabbia2.1 $e |- ( ( x e. A /\ ps ) <-> ( x e. B /\ ch ) ) $.
$}
${
rabbiia.1 $e |- ( x e. A -> ( ph <-> ps ) ) $.
$}
${
rabbii.1 $e |- ( ph <-> ps ) $.
$}
${
$d x ph $.
rabbidva.1 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
rabbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
rabbieq.1 $e |- B = { x e. A | ph } $.
rabbieq.2 $e |- ( ph <-> ps ) $.
$}
${
$d x y A $.
$d y ph $.
$d x ps $.
cbvrabv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x ph $.
rabeqcda.1 $e |- ( ( ph /\ x e. A ) -> ps ) $.
$}
${
$d A x $.
rabeqc.1 $e |- ( x e. A -> ph ) $.
$}
${
rabeqi.1 $e |- A = B $.
$}
${
$d x A $.
$d x B $.
rabeqdv.1 $e |- ( ph -> A = B ) $.
$}
${
$d ph x $.
rabeqbidva.1 $e |- ( ph -> A = B ) $.
rabeqbidva.2 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
$d ph x $.
rabeqbidv.1 $e |- ( ph -> A = B ) $.
rabeqbidv.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x y $.
$d A y $.
$d ch y $.
rabrabi.1 $e |- ( x = y -> ( ch <-> ph ) ) $.
$}
${
reqabi.1 $e |- A = { x e. B | ph } $.
$}
${
rabbida4.nf $e |- F/ x ph $.
rabbida4.1 $e |- ( ph -> ( ( x e. A /\ ps ) <-> ( x e. B /\ ch ) ) ) $.
$}
${
rabbida.n $e |- F/ x ph $.
rabbida.1 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
rabbid.n $e |- F/ x ph $.
rabbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
rabeqd.nf $e |- F/ x ph $.
rabeqd.1 $e |- ( ph -> A = B ) $.
$}
${
rabeqbida.nf $e |- F/ x ph $.
rabeqbida.1 $e |- ( ph -> A = B ) $.
rabeqbida.2 $e |- ( ( ph /\ x e. A ) -> ( ps <-> ch ) ) $.
$}
${
rabid2f.1 $e |- F/_ x A $.
$}
${
$d x A $.
$}
${
rabeqf.1 $e |- F/_ x A $.
rabeqf.2 $e |- F/_ x B $.
$}
${
$d x y $.
cbvrabw.1 $e |- F/_ x A $.
cbvrabw.2 $e |- F/_ y A $.
cbvrabw.3 $e |- F/ y ph $.
cbvrabw.4 $e |- F/ x ps $.
cbvrabw.5 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
nfrabw.1 $e |- F/ x ph $.
nfrabw.2 $e |- F/_ x A $.
$}
${
$d x z $.
$d y z $.
$d z A $.
nfrab.1 $e |- F/ x ph $.
nfrab.2 $e |- F/_ x A $.
$}
${
$d x z $.
$d y z $.
$d A z $.
$d ph z $.
$d ps z $.
cbvrab.1 $e |- F/_ x A $.
cbvrab.2 $e |- F/_ y A $.
cbvrab.3 $e |- F/ y ph $.
cbvrab.4 $e |- F/ x ps $.
cbvrab.5 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
$c _V $.
cvv $a class _V $.
${
$d z x $.
$d z y $.
$}
${
elv.1 $e |- ( x e. _V -> ph ) $.
$}
${
elvd.1 $e |- ( ( ph /\ x e. _V ) -> ps ) $.
$}
${
el2v.1 $e |- ( ( x e. _V /\ y e. _V ) -> ph ) $.
$}
${
el3v.1 $e |- ( ( x e. _V /\ y e. _V /\ z e. _V ) -> ph ) $.
$}
${
el3v3.1 $e |- ( ( ph /\ ps /\ z e. _V ) -> th ) $.
$}
${
$d x A $.
$}
${
eqvf.1 $e |- F/_ x A $.
$}
${
$d y x $.
$d y ph $.
$}
${
$d y x $.
$d y ph $.
$}
${
$d x A $.
$}
${
$d A y $.
$d x y $.
$}
${
$d A y $.
$d x y $.
$}
${
issetf.1 $e |- F/_ x A $.
$}
${
$d x A $.
isseti.1 $e |- A e. _V $.
$}
${
$d x A $.
issetri.1 $e |- E. x x = A $.
$}
${
$d x A $.
$d x B $.
$}
${
elexi.1 $e |- A e. B $.
$}
${
elexd.1 $e |- ( ph -> A e. V ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d x A $.
$d x B $.
$d x y $.
$d x ph $.
rexcom4b.1 $e |- B e. _V $.
$}
${
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
ceqsalg.1 $e |- F/ x ps $.
ceqsalg.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
ceqsal.1 $e |- F/ x ps $.
ceqsal.2 $e |- A e. _V $.
ceqsal.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x ps $.
ceqsalv.1 $e |- A e. _V $.
ceqsalv.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
ceqsralv.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x ps $.
gencl.1 $e |- ( th <-> E. x ( ch /\ A = B ) ) $.
gencl.2 $e |- ( A = B -> ( ph <-> ps ) ) $.
gencl.3 $e |- ( ch -> ph ) $.
$}
${
$d x y $.
$d x R $.
$d x ps $.
$d y C $.
$d y S $.
$d y ch $.
2gencl.1 $e |- ( C e. S <-> E. x e. R A = C ) $.
2gencl.2 $e |- ( D e. S <-> E. y e. R B = D ) $.
2gencl.3 $e |- ( A = C -> ( ph <-> ps ) ) $.
2gencl.4 $e |- ( B = D -> ( ps <-> ch ) ) $.
2gencl.5 $e |- ( ( x e. R /\ y e. R ) -> ph ) $.
$}
${
$d x y z $.
$d y z D $.
$d z F $.
$d x y R $.
$d y z S $.
$d x ps $.
$d y ch $.
$d z th $.
3gencl.1 $e |- ( D e. S <-> E. x e. R A = D ) $.
3gencl.2 $e |- ( F e. S <-> E. y e. R B = F ) $.
3gencl.3 $e |- ( G e. S <-> E. z e. R C = G ) $.
3gencl.4 $e |- ( A = D -> ( ph <-> ps ) ) $.
3gencl.5 $e |- ( B = F -> ( ps <-> ch ) ) $.
3gencl.6 $e |- ( C = G -> ( ch <-> th ) ) $.
3gencl.7 $e |- ( ( x e. R /\ y e. R /\ z e. R ) -> ph ) $.
$}
${
$d x A $.
$d x ps $.
cgsexg.1 $e |- ( x = A -> ch ) $.
cgsexg.2 $e |- ( ch -> ( ph <-> ps ) ) $.
$}
${
$d x y ps $.
$d x y A $.
$d x y B $.
cgsex2g.1 $e |- ( ( x = A /\ y = B ) -> ch ) $.
cgsex2g.2 $e |- ( ch -> ( ph <-> ps ) ) $.
$}
${
$d x y z w A $.
$d x y z w B $.
$d x y z w C $.
$d x y z w D $.
$d x y z w ps $.
cgsex4g.1 $e |- ( ( ( x = A /\ y = B ) /\ ( z = C /\ w = D ) ) -> ch ) $.
cgsex4g.2 $e |- ( ch -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
ceqsex.1 $e |- F/ x ps $.
ceqsex.2 $e |- A e. _V $.
ceqsex.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x ps $.
ceqsexv.1 $e |- A e. _V $.
ceqsexv.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
ceqsexv2d.1 $e |- A e. _V $.
ceqsexv2d.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
ceqsexv2d.3 $e |- ps $.
$}
${
$d x y A $.
$d x y B $.
ceqsex2.1 $e |- F/ x ps $.
ceqsex2.2 $e |- F/ y ch $.
ceqsex2.3 $e |- A e. _V $.
ceqsex2.4 $e |- B e. _V $.
ceqsex2.5 $e |- ( x = A -> ( ph <-> ps ) ) $.
ceqsex2.6 $e |- ( y = B -> ( ps <-> ch ) ) $.
$}
${
$d x y A $.
$d x y B $.
$d x ps $.
$d y ch $.
ceqsex2v.1 $e |- A e. _V $.
ceqsex2v.2 $e |- B e. _V $.
ceqsex2v.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
ceqsex2v.4 $e |- ( y = B -> ( ps <-> ch ) ) $.
$}
${
$d x y z A $.
$d x y z B $.
$d x y z C $.
$d x ps $.
$d y ch $.
$d z th $.
ceqsex3v.1 $e |- A e. _V $.
ceqsex3v.2 $e |- B e. _V $.
ceqsex3v.3 $e |- C e. _V $.
ceqsex3v.4 $e |- ( x = A -> ( ph <-> ps ) ) $.
ceqsex3v.5 $e |- ( y = B -> ( ps <-> ch ) ) $.
ceqsex3v.6 $e |- ( z = C -> ( ch <-> th ) ) $.
$}
${
$d x y z w A $.
$d x y z w B $.
$d x y z w C $.
$d x y z w D $.
$d x ps $.
$d y ch $.
$d z th $.
$d w ta $.
ceqsex4v.1 $e |- A e. _V $.
ceqsex4v.2 $e |- B e. _V $.
ceqsex4v.3 $e |- C e. _V $.
ceqsex4v.4 $e |- D e. _V $.
ceqsex4v.7 $e |- ( x = A -> ( ph <-> ps ) ) $.
ceqsex4v.8 $e |- ( y = B -> ( ps <-> ch ) ) $.
ceqsex4v.9 $e |- ( z = C -> ( ch <-> th ) ) $.
ceqsex4v.10 $e |- ( w = D -> ( th <-> ta ) ) $.
$}
${
$d x y z w v u A $.
$d x y z w v u B $.
$d x y z w v u C $.
$d x y z w v u D $.
$d x y z w v u E $.
$d x y z w v u F $.
$d x ps $.
$d y ch $.
$d z th $.
$d w ta $.
$d v et $.
$d u ze $.
ceqsex6v.1 $e |- A e. _V $.
ceqsex6v.2 $e |- B e. _V $.
ceqsex6v.3 $e |- C e. _V $.
ceqsex6v.4 $e |- D e. _V $.
ceqsex6v.5 $e |- E e. _V $.
ceqsex6v.6 $e |- F e. _V $.
ceqsex6v.7 $e |- ( x = A -> ( ph <-> ps ) ) $.
ceqsex6v.8 $e |- ( y = B -> ( ps <-> ch ) ) $.
ceqsex6v.9 $e |- ( z = C -> ( ch <-> th ) ) $.
ceqsex6v.10 $e |- ( w = D -> ( th <-> ta ) ) $.
ceqsex6v.11 $e |- ( v = E -> ( ta <-> et ) ) $.
ceqsex6v.12 $e |- ( u = F -> ( et <-> ze ) ) $.
$}
${
$d x y z w v u t s A $.
$d x y z w v u t s B $.
$d x y z w v u t s C $.
$d x y z w v u t s D $.
$d x y z w v u t s E $.
$d x y z w v u t s F $.
$d x y z w v u t s G $.
$d x y z w v u t s H $.
$d x ps $.
$d y ch $.
$d z th $.
$d w ta $.
$d v et $.
$d u ze $.
$d t si $.
$d s rh $.
ceqsex8v.1 $e |- A e. _V $.
ceqsex8v.2 $e |- B e. _V $.
ceqsex8v.3 $e |- C e. _V $.
ceqsex8v.4 $e |- D e. _V $.
ceqsex8v.5 $e |- E e. _V $.
ceqsex8v.6 $e |- F e. _V $.
ceqsex8v.7 $e |- G e. _V $.
ceqsex8v.8 $e |- H e. _V $.
ceqsex8v.9 $e |- ( x = A -> ( ph <-> ps ) ) $.
ceqsex8v.10 $e |- ( y = B -> ( ps <-> ch ) ) $.
ceqsex8v.11 $e |- ( z = C -> ( ch <-> th ) ) $.
ceqsex8v.12 $e |- ( w = D -> ( th <-> ta ) ) $.
ceqsex8v.13 $e |- ( v = E -> ( ta <-> et ) ) $.
ceqsex8v.14 $e |- ( u = F -> ( et <-> ze ) ) $.
ceqsex8v.15 $e |- ( t = G -> ( ze <-> si ) ) $.
ceqsex8v.16 $e |- ( s = H -> ( si <-> rh ) ) $.
$}
${
$d x ps $.
$d y ph $.
$d x th $.
$d y ch $.
$d y A $.
gencbvex.1 $e |- A e. _V $.
gencbvex.2 $e |- ( A = y -> ( ph <-> ps ) ) $.
gencbvex.3 $e |- ( A = y -> ( ch <-> th ) ) $.
gencbvex.4 $e |- ( th <-> E. x ( ch /\ A = y ) ) $.
$}
${
$d x ps $.
$d y ph $.
$d x th $.
$d y ch $.
$d y A $.
gencbvex2.1 $e |- A e. _V $.
gencbvex2.2 $e |- ( A = y -> ( ph <-> ps ) ) $.
gencbvex2.3 $e |- ( A = y -> ( ch <-> th ) ) $.
gencbvex2.4 $e |- ( th -> E. x ( ch /\ A = y ) ) $.
$}
${
$d x ps $.
$d y ph $.
$d x th $.
$d y ch $.
$d y A $.
gencbval.1 $e |- A e. _V $.
gencbval.2 $e |- ( A = y -> ( ph <-> ps ) ) $.
gencbval.3 $e |- ( A = y -> ( ch <-> th ) ) $.
gencbval.4 $e |- ( th <-> E. x ( ch /\ A = y ) ) $.
$}
${
$d A x $.
$d x y $.
sbhypf.1 $e |- F/ x ps $.
sbhypf.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d A y $.
$d V y $.
$d x y $.
$d ph y $.
$d ps y $.
$}
${
spcimgfi1.1 $e |- F/ x ps $.
spcimgfi1.2 $e |- F/_ x A $.
$}
${
spcimgf.1 $e |- F/_ x A $.
spcimgf.2 $e |- F/ x ps $.
${
spcimgf.3 $e |- ( x = A -> ( ph -> ps ) ) $.
$}
spcimegf.3 $e |- ( x = A -> ( ps -> ph ) ) $.
$}
${
$}
${
$d x A $.
$d x ph $.
vtocleg.1 $e |- ( x = A -> ph ) $.
$}
${
$d x A $.
$d x ps $.
vtoclg.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtoclg.2 $e |- ph $.
$}
${
$d x A $.
$d x ph $.
vtocle.1 $e |- A e. _V $.
vtocle.2 $e |- ( x = A -> ph ) $.
$}
${
$d x A $.
$d x ch $.
$d x th $.
vtoclbg.1 $e |- ( x = A -> ( ph <-> ch ) ) $.
vtoclbg.2 $e |- ( x = A -> ( ps <-> th ) ) $.
vtoclbg.3 $e |- ( ph <-> ps ) $.
$}
${
$d x A $.
$d x ps $.
vtocl.1 $e |- A e. _V $.
vtocl.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl.3 $e |- ph $.
$}
${
vtocld.1 $e |- ( ph -> A e. V ) $.
vtocld.2 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
vtocld.3 $e |- ( ph -> ps ) $.
${
vtocldf.4 $e |- F/ x ph $.
vtocldf.5 $e |- ( ph -> F/_ x A ) $.
vtocldf.6 $e |- ( ph -> F/ x ch ) $.
$}
$d x A $.
$d x ph $.
$d x ch $.
$}
${
$d A x $.
$d B x y $.
$d ch x y $.
$d ph x y $.
vtocl2d.a $e |- ( ph -> A e. V ) $.
vtocl2d.b $e |- ( ph -> B e. W ) $.
vtocl2d.1 $e |- ( ( x = A /\ y = B ) -> ( ps <-> ch ) ) $.
vtocl2d.3 $e |- ( ph -> ps ) $.
$}
${
$d x A $.
vtoclef.1 $e |- F/ x ph $.
vtoclef.2 $e |- A e. _V $.
vtoclef.3 $e |- ( x = A -> ph ) $.
$}
${
$d x A $.
vtoclf.1 $e |- F/ x ps $.
vtoclf.2 $e |- A e. _V $.
vtoclf.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtoclf.4 $e |- ph $.
$}
${
$d x A $.
$d x y B $.
$d x y ps $.
vtocl2.1 $e |- A e. _V $.
vtocl2.2 $e |- B e. _V $.
vtocl2.3 $e |- ( ( x = A /\ y = B ) -> ( ph <-> ps ) ) $.
vtocl2.4 $e |- ph $.
$}
${
$d x A $.
$d x y B $.
$d x y z C $.
$d x y z ps $.
vtocl3.1 $e |- A e. _V $.
vtocl3.2 $e |- B e. _V $.
vtocl3.3 $e |- C e. _V $.
vtocl3.4 $e |- ( ( x = A /\ y = B /\ z = C ) -> ( ph <-> ps ) ) $.
vtocl3.5 $e |- ph $.
$}
${
$d x A $.
$d x ch $.
$d x th $.
vtoclb.1 $e |- A e. _V $.
vtoclb.2 $e |- ( x = A -> ( ph <-> ch ) ) $.
vtoclb.3 $e |- ( x = A -> ( ps <-> th ) ) $.
vtoclb.4 $e |- ( ph <-> ps ) $.
$}
${
vtoclgf.1 $e |- F/_ x A $.
vtoclgf.2 $e |- F/ x ps $.
vtoclgf.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtoclgf.4 $e |- ph $.
$}
${
$d x A $.
vtoclg1f.nf $e |- F/ x ps $.
vtoclg1f.maj $e |- ( x = A -> ( ph <-> ps ) ) $.
vtoclg1f.min $e |- ph $.
$}
${
vtocl2gf.1 $e |- F/_ x A $.
vtocl2gf.2 $e |- F/_ y A $.
vtocl2gf.3 $e |- F/_ y B $.
vtocl2gf.4 $e |- F/ x ps $.
vtocl2gf.5 $e |- F/ y ch $.
vtocl2gf.6 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl2gf.7 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl2gf.8 $e |- ph $.
$}
${
vtocl3gf.a $e |- F/_ x A $.
vtocl3gf.b $e |- F/_ y A $.
vtocl3gf.c $e |- F/_ z A $.
vtocl3gf.d $e |- F/_ y B $.
vtocl3gf.e $e |- F/_ z B $.
vtocl3gf.f $e |- F/_ z C $.
vtocl3gf.1 $e |- F/ x ps $.
vtocl3gf.2 $e |- F/ y ch $.
vtocl3gf.3 $e |- F/ z th $.
vtocl3gf.4 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl3gf.5 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl3gf.6 $e |- ( z = C -> ( ch <-> th ) ) $.
vtocl3gf.7 $e |- ph $.
$}
${
$d x A $.
$d y A $.
$d y B $.
$d x ps $.
$d y ch $.
vtocl2g.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl2g.2 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl2g.3 $e |- ph $.
$}
${
$d x A $.
$d y A $.
$d z A $.
$d y B $.
$d z B $.
$d z C $.
$d x ps $.
$d y ch $.
$d z th $.
vtocl3g.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl3g.2 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl3g.3 $e |- ( z = C -> ( ch <-> th ) ) $.
vtocl3g.4 $e |- ph $.
$}
${
$d x B $.
vtoclgaf.1 $e |- F/_ x A $.
vtoclgaf.2 $e |- F/ x ps $.
vtoclgaf.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtoclgaf.4 $e |- ( x e. B -> ph ) $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
vtoclga.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtoclga.2 $e |- ( x e. B -> ph ) $.
$}
${
$d x y A $.
$d y B $.
$d x y C $.
$d x y D $.
$d x ps $.
$d y ch $.
vtocl2ga.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl2ga.2 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl2ga.3 $e |- ( ( x e. C /\ y e. D ) -> ph ) $.
$}
${
$d x y C $.
$d x y D $.
vtocl2gaf.a $e |- F/_ x A $.
vtocl2gaf.b $e |- F/_ y A $.
vtocl2gaf.c $e |- F/_ y B $.
vtocl2gaf.1 $e |- F/ x ps $.
vtocl2gaf.2 $e |- F/ y ch $.
vtocl2gaf.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl2gaf.4 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl2gaf.5 $e |- ( ( x e. C /\ y e. D ) -> ph ) $.
$}
${
$d x y z R $.
$d x y z S $.
$d x y z T $.
vtocl3gaf.a $e |- F/_ x A $.
vtocl3gaf.b $e |- F/_ y A $.
vtocl3gaf.c $e |- F/_ z A $.
vtocl3gaf.d $e |- F/_ y B $.
vtocl3gaf.e $e |- F/_ z B $.
vtocl3gaf.f $e |- F/_ z C $.
vtocl3gaf.1 $e |- F/ x ps $.
vtocl3gaf.2 $e |- F/ y ch $.
vtocl3gaf.3 $e |- F/ z th $.
vtocl3gaf.4 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl3gaf.5 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl3gaf.6 $e |- ( z = C -> ( ch <-> th ) ) $.
vtocl3gaf.7 $e |- ( ( x e. R /\ y e. S /\ z e. T ) -> ph ) $.
$}
${
$d x y z A $.
$d y z B $.
$d z C $.
$d x y z D $.
$d x y z R $.
$d x y z S $.
$d x ps $.
$d y ch $.
$d z th $.
vtocl3ga.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl3ga.2 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl3ga.3 $e |- ( z = C -> ( ch <-> th ) ) $.
vtocl3ga.4 $e |- ( ( x e. D /\ y e. R /\ z e. S ) -> ph ) $.
$}
${
$d A x $.
$d A y $.
$d B y $.
$d ps x $.
$d ch y $.
$d C z $.
$d C w $.
$d D w $.
$d A z $.
$d Q z $.
$d B z $.
$d R z $.
$d rh z $.
$d A w $.
$d Q w $.
$d B w $.
$d R w $.
$d th w $.
vtocl4g.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl4g.2 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl4g.3 $e |- ( z = C -> ( ch <-> rh ) ) $.
vtocl4g.4 $e |- ( w = D -> ( rh <-> th ) ) $.
vtocl4g.5 $e |- ph $.
$}
${
$d w x y z A $.
$d w y z B $.
$d w z C $.
$d w D $.
$d w x y z R $.
$d w x y z S $.
$d w x y z T $.
$d w x y z Q $.
$d x ps $.
$d z rh $.
$d w th $.
$d y ch $.
vtocl4ga.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtocl4ga.2 $e |- ( y = B -> ( ps <-> ch ) ) $.
vtocl4ga.3 $e |- ( z = C -> ( ch <-> rh ) ) $.
vtocl4ga.4 $e |- ( w = D -> ( rh <-> th ) ) $.
vtocl4ga.5 $e |- ( ( ( x e. Q /\ y e. R ) /\ ( z e. S /\ w e. T ) ) -> ph ) $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
vtoclri.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
vtoclri.2 $e |- A. x e. B ph $.
$}
${
spcgf.1 $e |- F/_ x A $.
spcgf.2 $e |- F/ x ps $.
spcgf.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x ph $.
$d x ch $.
spcimdv.1 $e |- ( ph -> A e. B ) $.
${
spcimdv.2 $e |- ( ( ph /\ x = A ) -> ( ps -> ch ) ) $.
$}
${
spcdv.2 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
$}
spcimedv.2 $e |- ( ( ph /\ x = A ) -> ( ch -> ps ) ) $.
$}
${
$d x ps $.
$d x A $.
spcgv.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d X x $.
$d ch x $.
spcedv.1 $e |- ( ph -> X e. V ) $.
spcedv.2 $e |- ( ph -> ch ) $.
spcedv.3 $e |- ( x = X -> ( ps <-> ch ) ) $.
$}
${
$d x y A $.
$d x y B $.
$d x y ps $.
spc2egv.1 $e |- ( ( x = A /\ y = B ) -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d x y B $.
$d x y ph $.
spc2ed.x $e |- F/ x ch $.
spc2ed.y $e |- F/ y ch $.
spc2ed.1 $e |- ( ( ph /\ ( x = A /\ y = B ) ) -> ( ps <-> ch ) ) $.
$}
${
$d x y z A $.
$d x y z B $.
$d x y z C $.
$d x y z ps $.
spc3egv.1 $e |- ( ( x = A /\ y = B /\ z = C ) -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x ps $.
spcv.1 $e |- A e. _V $.
spcv.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d x y B $.
$d x y ps $.
spc2ev.1 $e |- A e. _V $.
spc2ev.2 $e |- B e. _V $.
spc2ev.3 $e |- ( ( x = A /\ y = B ) -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x B $.
rspct.1 $e |- F/ x ps $.
$}
${
$d x A $.
$d x B $.
rspcdf.1 $e |- F/ x ph $.
rspcdf.2 $e |- F/ x ch $.
rspcdf.3 $e |- ( ph -> A e. B ) $.
rspcdf.4 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
$}
${
$d x A $.
$d x B $.
rspc.1 $e |- F/ x ps $.
rspc.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
$d x ch $.
rspcimdv.1 $e |- ( ph -> A e. B ) $.
${
rspcimdv.2 $e |- ( ( ph /\ x = A ) -> ( ps -> ch ) ) $.
$}
rspcimedv.2 $e |- ( ( ph /\ x = A ) -> ( ch -> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
$d x ch $.
rspcdv.1 $e |- ( ph -> A e. B ) $.
rspcdv.2 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
rspcebdv.1 $e |- ( ( ph /\ ps ) -> x = A ) $.
$}
${
$d A x $.
$d B x $.
$d ch x $.
$d ph x $.
rspcdv2.1 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
rspcdv2.2 $e |- ( ph -> A e. B ) $.
rspcdv2.3 $e |- ( ph -> A. x e. B ps ) $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
rspcv.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d A x $.
$d C x $.
$d ch x $.
rspcdva.1 $e |- ( x = C -> ( ps <-> ch ) ) $.
rspcdva.2 $e |- ( ph -> A. x e. A ps ) $.
rspcdva.3 $e |- ( ph -> C e. A ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
$d x ch $.
rspcedvd.1 $e |- ( ph -> A e. B ) $.
rspcedvd.2 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
rspcedvd.3 $e |- ( ph -> ch ) $.
$}
${
$d A x $.
$d B x $.
$d ch x $.
rspcedvdw.s $e |- ( x = A -> ( ps <-> ch ) ) $.
rspcedvdw.1 $e |- ( ph -> A e. B ) $.
rspcedvdw.2 $e |- ( ph -> ch ) $.
$}
${
$d A x $.
$d B x $.
$d ch x $.
$d ph x $.
$d th x $.
rspceb2dv.1 $e |- ( ( ph /\ x e. B ) -> ( ps -> ch ) ) $.
rspceb2dv.2 $e |- ( ( ph /\ ch ) -> A e. B ) $.
rspceb2dv.3 $e |- ( ( ph /\ ch ) -> th ) $.
rspceb2dv.4 $e |- ( x = A -> ( ps <-> th ) ) $.
$}
${
$d x ph $.
$d x B $.
$d x A $.
rspcime.1 $e |- ( ( ph /\ x = A ) -> ps ) $.
rspcime.2 $e |- ( ph -> A e. B ) $.
$}
${
$d x y A $.
$d x B $.
$d x C $.
$d x ps $.
$d x ch $.
rspceaimv.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
rspcedeqvd.1 $e |- ( ph -> A e. B ) $.
rspcedeqvd.2 $e |- ( ( ph /\ x = A ) -> C = D ) $.
$}
${
$d x y A $.
$d y B $.
$d x C $.
$d x y D $.
rspc2.1 $e |- F/ x ch $.
rspc2.2 $e |- F/ y ps $.
rspc2.3 $e |- ( x = A -> ( ph <-> ch ) ) $.
rspc2.4 $e |- ( y = B -> ( ch <-> ps ) ) $.
$}
${
$d x y A $.
$d x y B $.
$d x y V $.
$d x y W $.
$d x y ps $.
rspc2gv.1 $e |- ( ( x = A /\ y = B ) -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d y B $.
$d x C $.
$d x y D $.
$d x ch $.
$d y ps $.
rspc2v.1 $e |- ( x = A -> ( ph <-> ch ) ) $.
rspc2v.2 $e |- ( y = B -> ( ch <-> ps ) ) $.
$}
${
$d A x y $.
$d B y $.
$d X x $.
$d Y x y $.
$d ch x $.
$d th y $.
2rspcedvdw.1 $e |- ( x = A -> ( ps <-> ch ) ) $.
2rspcedvdw.2 $e |- ( y = B -> ( ch <-> th ) ) $.
2rspcedvdw.a $e |- ( ph -> A e. X ) $.
2rspcedvdw.b $e |- ( ph -> B e. Y ) $.
2rspcedvdw.3 $e |- ( ph -> th ) $.
$}
${
$d x y A $.
$d y B $.
$d x C $.
$d x y D $.
$d y ch $.
$d x th $.
rspc2dv.1 $e |- ( x = A -> ( ps <-> th ) ) $.
rspc2dv.2 $e |- ( y = B -> ( th <-> ch ) ) $.
rspc2dv.3 $e |- ( ph -> A. x e. C A. y e. D ps ) $.
rspc2dv.4 $e |- ( ph -> A e. C ) $.
rspc2dv.5 $e |- ( ph -> B e. D ) $.
$}
${
$d z ps $.
$d x ch $.
$d y th $.
$d x y z A $.
$d y z B $.
$d z C $.
$d x R $.
$d x y S $.
$d x y z T $.
rspc3v.1 $e |- ( x = A -> ( ph <-> ch ) ) $.
rspc3v.2 $e |- ( y = B -> ( ch <-> th ) ) $.
rspc3v.3 $e |- ( z = C -> ( th <-> ps ) ) $.
$}
${
$d ch x $.
$d th y $.
$d ta z $.
$d A x y z $.
$d B y z $.
$d C z $.
$d X x $.
$d Y x y $.
$d Z x y z $.
3rspcedvdw.1 $e |- ( x = A -> ( ps <-> ch ) ) $.
3rspcedvdw.2 $e |- ( y = B -> ( ch <-> th ) ) $.
3rspcedvdw.3 $e |- ( z = C -> ( th <-> ta ) ) $.
3rspcedvdw.a $e |- ( ph -> A e. X ) $.
3rspcedvdw.b $e |- ( ph -> B e. Y ) $.
3rspcedvdw.c $e |- ( ph -> C e. Z ) $.
3rspcedvdw.4 $e |- ( ph -> ta ) $.
$}
${
$d x y z A $.
$d y z B $.
$d z C $.
$d x D $.
$d x y E $.
$d x y z F $.
$d z ch $.
$d y ta $.
$d x th $.
rspc3dv.1 $e |- ( x = A -> ( ps <-> th ) ) $.
rspc3dv.2 $e |- ( y = B -> ( th <-> ta ) ) $.
rspc3dv.3 $e |- ( z = C -> ( ta <-> ch ) ) $.
rspc3dv.4 $e |- ( ph -> A. x e. D A. y e. E A. z e. F ps ) $.
rspc3dv.5 $e |- ( ph -> A e. D ) $.
rspc3dv.6 $e |- ( ph -> B e. E ) $.
rspc3dv.7 $e |- ( ph -> C e. F ) $.
$}
${
$d A w x y z $.
$d B w y z $.
$d C w z $.
$d D w $.
$d R x $.
$d S x y $.
$d T x y z $.
$d U w x y z $.
$d ch x $.
$d ps w $.
$d ta z $.
$d th y $.
rspc4v.1 $e |- ( x = A -> ( ph <-> ch ) ) $.
rspc4v.2 $e |- ( y = B -> ( ch <-> th ) ) $.
rspc4v.3 $e |- ( z = C -> ( th <-> ta ) ) $.
rspc4v.4 $e |- ( w = D -> ( ta <-> ps ) ) $.
$}
${
$d A x y z w p q $.
$d B y z w p q $.
$d C z w p q $.
$d D w p q $.
$d E p q $.
$d F q $.
$d R x $.
$d S x y $.
$d T x y z $.
$d U x y z w $.
$d V x y z w p $.
$d W x y z w p q $.
$d ch x $.
$d th y $.
$d ta z $.
$d et w $.
$d ze p $.
$d ps q $.
rspc6v.1 $e |- ( x = A -> ( ph <-> ch ) ) $.
rspc6v.2 $e |- ( y = B -> ( ch <-> th ) ) $.
rspc6v.3 $e |- ( z = C -> ( th <-> ta ) ) $.
rspc6v.4 $e |- ( w = D -> ( ta <-> et ) ) $.
rspc6v.5 $e |- ( p = E -> ( et <-> ze ) ) $.
rspc6v.6 $e |- ( q = F -> ( ze <-> ps ) ) $.
$}
${
$d A p q r s w x y z $.
$d B p q r s w y z $.
$d C p q r s w z $.
$d D p q r s w $.
$d E p q r s $.
$d F q r s $.
$d G r s $.
$d H s $.
$d R x $.
$d S x y $.
$d T x y z $.
$d U w x y z $.
$d V p w x y z $.
$d W p q w x y z $.
$d X p q r w x y z $.
$d Y p q r s w x y z $.
$d ch x $.
$d th y $.
$d ta z $.
$d et w $.
$d ze p $.
$d si q $.
$d rh r $.
$d ps s $.
rspc8v.1 $e |- ( x = A -> ( ph <-> ch ) ) $.
rspc8v.2 $e |- ( y = B -> ( ch <-> th ) ) $.
rspc8v.3 $e |- ( z = C -> ( th <-> ta ) ) $.
rspc8v.4 $e |- ( w = D -> ( ta <-> et ) ) $.
rspc8v.5 $e |- ( p = E -> ( et <-> ze ) ) $.
rspc8v.6 $e |- ( q = F -> ( ze <-> si ) ) $.
rspc8v.7 $e |- ( r = G -> ( si <-> rh ) ) $.
rspc8v.8 $e |- ( s = H -> ( rh <-> ps ) ) $.
$}
${
$d A x $.
$d B x $.
$d D x $.
$d E x $.
rspceeqv.1 $e |- ( x = A -> C = D ) $.
$}
${
$d ph x z $.
$d ph x y $.
$d ps y $.
$d ps z $.
$d A x $.
$d C x $.
$d D x $.
$d ch x $.
ralxpxfr2d.a $e |- A e. _V $.
ralxpxfr2d.b $e |- ( ph -> ( x e. B <-> E. y e. C E. z e. D x = A ) ) $.
ralxpxfr2d.c $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
$}
${
$d A x z $.
$d Y x z $.
$d ph x $.
$d ps z $.
$d th z $.
rexraleqim.1 $e |- ( x = z -> ( ps <-> ph ) ) $.
rexraleqim.2 $e |- ( z = Y -> ( ph <-> th ) ) $.
$}
${
$d x A $.
$d x B $.
eqvinc.1 $e |- A e. _V $.
$}
${
$d A y $.
$d B y $.
$d x y $.
eqvincf.1 $e |- F/_ x A $.
eqvincf.2 $e |- F/_ x B $.
eqvincf.3 $e |- A e. _V $.
$}
${
$d x y A $.
$d y ph $.
$}
${
$d x A $.
$}
${
$d x A $.
ceqsexg.1 $e |- F/ x ps $.
ceqsexg.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x ps $.
ceqsexgv.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
ceqsrexv.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d x y B $.
$d x C $.
$d x y D $.
$d x ps $.
$d y ch $.
ceqsrex2v.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
ceqsrex2v.2 $e |- ( y = B -> ( ps <-> ch ) ) $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
clel2.1 $e |- A e. _V $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
clel3.1 $e |- B e. _V $.
$}
${
$d A x $.
$d B x $.
$}
${
$d x A $.
$d x B $.
clel4.1 $e |- B e. _V $.
$}
${
$d A x $.
$d X x $.
$}
${
$d y A z $.
$d y B z $.
$}
${
$d y A $.
$d x y $.
$d y ph $.
$}
${
$d A x y $.
$d ph y $.
$}
${
$d x ph $.
$d x ch $.
$d x A $.
elabd2.ex $e |- ( ph -> A e. V ) $.
elabd2.eq $e |- ( ph -> B = { x | ps } ) $.
elabd2.is $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
$d x ch $.
$d x A $.
elabd3.ex $e |- ( ph -> A e. V ) $.
elabd3.is $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
$}
${
$d x A $.
$d x ps $.
$}
${
elabgf.1 $e |- F/_ x A $.
elabgf.2 $e |- F/ x ps $.
elabgf.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
elabf.1 $e |- F/ x ps $.
elabf.2 $e |- A e. _V $.
elabf.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x ps $.
$d x A $.
elabg.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d A y $.
$d x y $.
$d ph y $.
$d ch y $.
$d ps x $.
elabgw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
elabgw.2 $e |- ( y = A -> ( ps <-> ch ) ) $.
elab2gw.3 $e |- B = { x | ph } $.
$}
${
$d x ps $.
$d x A $.
elab.1 $e |- A e. _V $.
elab.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x ps $.
$d x A $.
elab2g.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
elab2g.2 $e |- B = { x | ph } $.
$}
${
$d A x $.
$d ch x $.
elabd.1 $e |- ( ph -> A e. V ) $.
elabd.2 $e |- ( ph -> ch ) $.
elabd.3 $e |- ( x = A -> ( ps <-> ch ) ) $.
$}
${
$d x ps $.
$d x A $.
elab2.1 $e |- A e. _V $.
elab2.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
elab2.3 $e |- B = { x | ph } $.
$}
${
$d x ps $.
$d x A $.
elab4g.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
elab4g.2 $e |- B = { x | ph } $.
$}
${
elab3gf.1 $e |- F/_ x A $.
elab3gf.2 $e |- F/ x ps $.
elab3gf.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x ps $.
$d x A $.
elab3g.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x ps $.
$d x A $.
elab3.1 $e |- ( ps -> A e. V ) $.
elab3.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d A y $.
$d V x y $.
$d ph y $.
$}
${
elrabf.1 $e |- F/_ x A $.
elrabf.2 $e |- F/_ x B $.
elrabf.3 $e |- F/ x ps $.
elrabf.4 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d A y $.
rabtru.1 $e |- F/_ x A $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
$}
${
$d x ps $.
$d x A $.
$d x B $.
elrab.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d A x $.
$d B x $.
$d ch x $.
elrabd.1 $e |- ( x = A -> ( ps <-> ch ) ) $.
elrabd.2 $e |- ( ph -> A e. B ) $.
elrabd.3 $e |- ( ph -> ch ) $.
$}
${
$d A x $.
$d B x $.
$d ch x $.
elrabrd.1 $e |- ( x = A -> ( ps <-> ch ) ) $.
elrabrd.2 $e |- ( ph -> A e. { x e. B | ps } ) $.
$}
${
$d x ps $.
$d x A $.
$d x B $.
elrab2.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
elrab2.2 $e |- C = { x e. B | ph } $.
$}
${
$d A y $.
$d B x y $.
$d ph y $.
$d ch y $.
$d ps x $.
elrab2w.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
elrab2w.2 $e |- ( y = A -> ( ps <-> ch ) ) $.
elrab2w.3 $e |- C = { x e. B | ph } $.
$}
${
$d x y $.
$d y A $.
$d y ps $.
ralab.1 $e |- ( y = x -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d x A $.
$d x ch $.
$d x ph $.
$d y ps $.
ralab2.1 $e |- ( x = y -> ( ps <-> ch ) ) $.
$}
${
$d A y $.
$d ph y $.
$d x y $.
reurab.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x z $.
$d A z $.
$}
${
$d x z $.
$d z A $.
dedhb.1 $e |- ( A = { z | A. x z e. A } -> ( ph <-> ps ) ) $.
dedhb.2 $e |- ps $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
nelrdva.1 $e |- ( ( ph /\ x e. A ) -> x =/= B ) $.
$}
${
$d y ph $.
$d x y ps $.
$d x y A $.
eqeu.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$}
${
$d x A $.
$}
${
$d x A $.
eueqi.1 $e |- A e. _V $.
$}
${
$d x ph $.
$d x A $.
$d x B $.
eueq2.1 $e |- A e. _V $.
eueq2.2 $e |- B e. _V $.
$}
${
$d x ph $.
$d x ps $.
$d x A $.
$d x B $.
$d x C $.
eueq3.1 $e |- A e. _V $.
eueq3.2 $e |- B e. _V $.
eueq3.3 $e |- C e. _V $.
eueq3.4 $e |- -. ( ph /\ ps ) $.
$}
${
$d x y ph $.
$d x y ps $.
$d x y A $.
$d x y B $.
$d x y C $.
moeq3.1 $e |- B e. _V $.
moeq3.2 $e |- C e. _V $.
moeq3.3 $e |- -. ( ph /\ ps ) $.
$}
${
$d x y A $.
mosub.1 $e |- E* x ph $.
$}
${
$d x y z A $.
$d y z ph $.
$}
${
$d x y A $.
$d y ph $.
$d x y ps $.
moi2.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ch $.
$d x ps $.
moi.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
moi.2 $e |- ( x = B -> ( ph <-> ch ) ) $.
$}
${
$d B x $.
$d A x $.
$d ps x $.
morex.1 $e |- B e. _V $.
morex.2 $e |- ( x = B -> ( ph <-> ps ) ) $.
$}
${
$d x ph $.
$d x A $.
$d x y $.
euxfr2w.1 $e |- A e. _V $.
euxfr2w.2 $e |- E* y x = A $.
$}
${
$d x ps $.
$d y ph $.
$d x A $.
$d x y $.
euxfrw.1 $e |- A e. _V $.
euxfrw.2 $e |- E! y x = A $.
euxfrw.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x ph $.
$d x A $.
euxfr2.1 $e |- A e. _V $.
euxfr2.2 $e |- E* y x = A $.
$}
${
$d x ps $.
$d y ph $.
$d x A $.
euxfr.1 $e |- A e. _V $.
euxfr.2 $e |- E! y x = A $.
euxfr.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d y z w ph $.
$d x z ps $.
$d y z w A $.
$d x z B $.
$d x y w $.
euind.1 $e |- B e. _V $.
euind.2 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d x y B $.
$d y ph $.
$d x ps $.
eqreu.1 $e |- ( x = B -> ( ph <-> ps ) ) $.
$}
${
$d x y z A $.
$d y z ph $.
$d x z ps $.
rmo4.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
rmo3f.1 $e |- F/_ x A $.
rmo3f.2 $e |- F/_ y A $.
rmo3f.3 $e |- F/ y ph $.
$}
${
$d x y $.
$d y ph $.
rmo4f.1 $e |- F/_ x A $.
rmo4f.2 $e |- F/_ y A $.
rmo4f.3 $e |- F/ x ps $.
rmo4f.4 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d A x y $.
$d B x y $.
$d C x y $.
$d ch x y $.
$d ps y $.
$d th x y $.
reu2eqd.1 $e |- ( x = B -> ( ps <-> ch ) ) $.
reu2eqd.2 $e |- ( x = C -> ( ps <-> th ) ) $.
reu2eqd.3 $e |- ( ph -> E! x e. A ps ) $.
reu2eqd.4 $e |- ( ph -> B e. A ) $.
reu2eqd.5 $e |- ( ph -> C e. A ) $.
reu2eqd.6 $e |- ( ph -> ch ) $.
reu2eqd.7 $e |- ( ph -> th ) $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$}
${
rmoimia.1 $e |- ( x e. A -> ( ph -> ps ) ) $.
$}
${
rmoimi.1 $e |- ( ph -> ps ) $.
$}
${
rmoimi2.1 $e |- A. x ( ( x e. A /\ ph ) -> ( x e. B /\ ps ) ) $.
$}
${
$d x y $.
$d y A $.
$d x B $.
$}
${
$d x y $.
$d y A $.
$d x B $.
$}
${
$d x y ph $.
$d x ps $.
$d x A $.
$d x y B $.
$d x y C $.
reuxfrd.1 $e |- ( ( ph /\ y e. C ) -> A e. B ) $.
reuxfrd.2 $e |- ( ( ph /\ x e. B ) -> E* y e. C x = A ) $.
$}
${
$d x ph $.
$d x A $.
$d x y B $.
$d x y C $.
reuxfr.1 $e |- ( y e. C -> A e. B ) $.
reuxfr.2 $e |- ( x e. B -> E* y e. C x = A ) $.
$}
${
$d x y ph $.
$d y ps $.
$d x ch $.
$d x A $.
$d x y B $.
$d x y C $.
reuxfr1d.1 $e |- ( ( ph /\ y e. C ) -> A e. B ) $.
reuxfr1d.2 $e |- ( ( ph /\ x e. B ) -> E! y e. C x = A ) $.
reuxfr1d.3 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
$}
${
$d x y ph $.
$d y ps $.
$d x ch $.
$d x A $.
$d x y B $.
$d x y C $.
reuxfr1ds.1 $e |- ( ( ph /\ y e. C ) -> A e. B ) $.
reuxfr1ds.2 $e |- ( ( ph /\ x e. B ) -> E! y e. C x = A ) $.
reuxfr1ds.3 $e |- ( x = A -> ( ps <-> ch ) ) $.
$}
${
$d x ps $.
$d y ph $.
$d x A $.
$d x y B $.
$d x y C $.
reuxfr1.1 $e |- ( y e. C -> A e. B ) $.
reuxfr1.2 $e |- ( x e. B -> E! y e. C x = A ) $.
reuxfr1.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d w y z A $.
$d x z B $.
$d w x y z C $.
$d w y z ph $.
$d x z ps $.
reuind.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
reuind.2 $e |- ( x = y -> A = B ) $.
$}
${
$d y A $.
$d x B $.
$d x y $.
$}
${
$d y A $.
$d x y $.
$}
${
$d w y z A $.
$d w x z B $.
$d x y $.
$d ph w $.
$d ph z $.
$d x A $.
$d y B $.
$}
${
$d y A $.
$d x y $.
$d x B $.
$}
$c CondEq $.
wcdeq $a wff CondEq ( x = y -> ph ) $.
${
cdeqi.1 $e |- ( x = y -> ph ) $.
$}
${
cdeqri.1 $e |- CondEq ( x = y -> ph ) $.
$}
${
cdeqth.1 $e |- ph $.
$}
${
cdeqnot.1 $e |- CondEq ( x = y -> ( ph <-> ps ) ) $.
${
$d x z $.
$d y z $.
$}
${
$d x ps $.
$d y ph $.
$}
cdeqim.1 $e |- CondEq ( x = y -> ( ch <-> th ) ) $.
$}
${
cdeqeq.1 $e |- CondEq ( x = y -> A = B ) $.
cdeqeq.2 $e |- CondEq ( x = y -> C = D ) $.
$}
${
$d x ps $.
nfcdeq.1 $e |- F/ x ph $.
nfcdeq.2 $e |- CondEq ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x z B $.
$d y z $.
$d z A $.
nfccdeq.1 $e |- F/_ x A $.
nfccdeq.2 $e |- CondEq ( x = y -> A = B ) $.
$}
${
$d x y A $.
$}
${
$d x y z $.
$}
$c [. $.
$c ]. $.
wsbc $a wff [. A / x ]. ph $.
${
sbceq1d.1 $e |- ( ph -> A = B ) $.
sbceq1dd.2 $e |- ( ph -> [. A / x ]. ps ) $.
$}
${
$d x ph $.
sbceqbid.1 $e |- ( ph -> A = B ) $.
sbceqbid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d y A $.
$d y ph $.
$d x y $.
$}
${
$d x y A $.
$d y ph $.
$}
${
$d ph y $.
$d A y $.
$d x y $.
spsbcd.1 $e |- ( ph -> A e. V ) $.
spsbcd.2 $e |- ( ph -> A. x ps ) $.
$}
${
sbcth.1 $e |- ph $.
$}
${
$d x ph $.
sbcthdv.1 $e |- ( ph -> ps ) $.
$}
${
nfsbc1d.2 $e |- ( ph -> F/_ x A ) $.
$}
${
nfsbc1.1 $e |- F/_ x A $.
$}
${
$d x A $.
$}
${
$d x y $.
nfsbcdw.1 $e |- F/ y ph $.
nfsbcdw.2 $e |- ( ph -> F/_ x A ) $.
nfsbcdw.3 $e |- ( ph -> F/ x ps ) $.
$}
${
$d x y $.
nfsbcw.1 $e |- F/_ x A $.
nfsbcw.2 $e |- F/ x ph $.
$}
${
$d x z $.
$d z A $.
$d y z ph $.
$d x y $.
$}
${
nfsbcd.1 $e |- F/ y ph $.
nfsbcd.2 $e |- ( ph -> F/_ x A ) $.
nfsbcd.3 $e |- ( ph -> F/ x ps ) $.
$}
${
nfsbc.1 $e |- F/_ x A $.
nfsbc.2 $e |- F/ x ph $.
$}
${
$d x z $.
$d z A $.
$d y z ph $.
$}
${
$d x y $.
$d y ph $.
$d A y $.
sbcco2.1 $e |- ( x = y -> A = B ) $.
$}
${
$d x y A $.
$d y ph $.
$}
${
$d x A $.
$}
${
$d x A $.
sbc6.1 $e |- A e. _V $.
$}
${
$d y A $.
$d y ph $.
$d x y $.
$}
${
$d x y $.
cbvsbcw.1 $e |- F/ y ph $.
cbvsbcw.2 $e |- F/ x ps $.
cbvsbcw.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d y ph $.
$d x ps $.
$d x y $.
cbvsbcvw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
cbvsbc.1 $e |- F/ y ph $.
cbvsbc.2 $e |- F/ x ps $.
cbvsbc.3 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d y ph $.
$d x ps $.
cbvsbcv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$}
${
$d x A $.
sbciegf.1 $e |- F/ x ps $.
sbciegf.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x ps $.
sbcieg.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x y $.
$d A y $.
$d ch y $.
$d ph y $.
$d ps x $.
sbcie2g.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
sbcie2g.2 $e |- ( y = A -> ( ps <-> ch ) ) $.
$}
${
$d x A $.
$d x ps $.
sbcie.1 $e |- A e. _V $.
sbcie.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
sbcied.1 $e |- ( ph -> A e. V ) $.
sbcied.2 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
${
sbciedf.3 $e |- F/ x ph $.
sbciedf.4 $e |- ( ph -> F/ x ch ) $.
$}
$d x ph $.
$d x ch $.
$}
${
$d x A $.
$d x ph $.
$d x ch $.
sbcied2.1 $e |- ( ph -> A e. V ) $.
sbcied2.2 $e |- ( ph -> A = B ) $.
sbcied2.3 $e |- ( ( ph /\ x = B ) -> ( ps <-> ch ) ) $.
$}
${
$d y A $.
$d y B $.
$d y ph $.
$d x y $.
elrabsf.1 $e |- F/_ x B $.
$}
${
$d x y B $.
$d y A $.
$}
${
$d x y $.
$d y A $.
$d y ph $.
$d y ps $.
$}
${
$d ph y $.
$d ps y $.
$d x y $.
$d A y $.
$}
${
sbcbid.1 $e |- F/ x ph $.
sbcbid.2 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x ph $.
sbcbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
sbcbii.1 $e |- ( ph <-> ps ) $.
$}
${
$d x z A $.
$d x y z $.
$d z ph $.
$}
${
$d x B $.
$d x A $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x B $.
$}
${
$d y A $.
$d x y B $.
$}
${
$d y B $.
$d x y A $.
$}
${
$d x y ph $.
$d A y $.
$d y ps $.
$d y ch $.
sbcimdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
$d x y $.
$d y A $.
$d y ph $.
$}
${
sbcgf.1 $e |- F/ x ph $.
$}
${
$d x y ph $.
$d A y $.
$d V y $.
$}
${
sbcgfi.1 $e |- A e. _V $.
sbcgfi.2 $e |- F/ x ph $.
$}
${
$d x y A $.
$d y B $.
$d x V $.
$d y W $.
sbc2iegf.1 $e |- F/ x ps $.
sbc2iegf.2 $e |- F/ y ps $.
sbc2iegf.3 $e |- F/ x B e. W $.
sbc2iegf.4 $e |- ( ( x = A /\ y = B ) -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d y B $.
$d x y ps $.
sbc2ie.1 $e |- A e. _V $.
sbc2ie.2 $e |- B e. _V $.
sbc2ie.3 $e |- ( ( x = A /\ y = B ) -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d y B $.
$d x y ph $.
$d x y ch $.
sbc2iedv.1 $e |- A e. _V $.
sbc2iedv.2 $e |- B e. _V $.
sbc2iedv.3 $e |- ( ph -> ( ( x = A /\ y = B ) -> ( ps <-> ch ) ) ) $.
$}
${
$d x y z A $.
$d y z B $.
$d z C $.
$d x y z ps $.
sbc3ie.1 $e |- A e. _V $.
sbc3ie.2 $e |- B e. _V $.
sbc3ie.3 $e |- C e. _V $.
sbc3ie.4 $e |- ( ( x = A /\ y = B /\ z = C ) -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d w y z A $.
$d w x z B $.
$d w z ph $.
$d x y $.
$}
${
$d x y z $.
$d A z $.
$d B x z $.
$d V z $.
$d ph z $.
$}
${
$d y z A $.
$d x B $.
$d x y z $.
$d ph z $.
$d B z $.
$}
${
$d w x y A $.
$d w ph $.
$d w ps $.
$d y ch $.
reu8nf.1 $e |- F/ x ps $.
reu8nf.2 $e |- F/ x ch $.
reu8nf.3 $e |- ( x = w -> ( ph <-> ch ) ) $.
reu8nf.4 $e |- ( w = y -> ( ch <-> ps ) ) $.
$}
${
$d y w A $.
$d w B $.
$d w ph $.
$d x y $.
$d w x $.
sbcabel.1 $e |- F/_ x B $.
$}
${
$d y A $.
$d x y B $.
$d y ph $.
spesbcd.1 $e |- ( ph -> [. A / x ]. ps ) $.
$}
${
$d x B $.
sbcth2.1 $e |- ( x e. B -> ph ) $.
$}
${
$d x ph $.
$}
${
ra4.1 $e |- F/ x ph $.
$}
${
$d x y $.
$d y A $.
rmo2.1 $e |- F/ y ph $.
$d x A $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$d x ps $.
$d x ch $.
rmoi.b $e |- ( x = B -> ( ph <-> ps ) ) $.
rmoi.c $e |- ( x = C -> ( ph <-> ch ) ) $.
$}
${
$d A x y $.
$d X x $.
$d Y x $.
$d ch x $.
$d th x $.
nrmod.1 $e |- ( x = X -> ( ps <-> ch ) ) $.
nrmod.2 $e |- ( x = Y -> ( ps <-> th ) ) $.
nrmod.x $e |- ( ph -> X e. A ) $.
nrmod.y $e |- ( ph -> Y e. A ) $.
nrmod.3 $e |- ( ph -> ch ) $.
nrmod.4 $e |- ( ph -> th ) $.
nrmod.5 $e |- ( ph -> X =/= Y ) $.
$}
${
$d A x $.
$d B x $.
$d ch x $.
rmoi2.1 $e |- ( x = B -> ( ps <-> ch ) ) $.
rmoi2.2 $e |- ( ph -> B e. A ) $.
rmoi2.3 $e |- ( ph -> E* x e. A ps ) $.
rmoi2.4 $e |- ( ph -> x e. A ) $.
rmoi2.5 $e |- ( ph -> ps ) $.
rmoi2.6 $e |- ( ph -> ch ) $.
$}
${
$d x y $.
$d y A $.
$d y ph $.
$d y ps $.
rmoanim.1 $e |- F/ x ph $.
$}
${
$d x y $.
$d y A $.
$d x B $.
$}
$c [_ $.
$c ]_ $.
csb $a class [_ A / x ]_ B $.
${
$d y A $.
$d y B $.
$d x y $.
$}
${
$d x y A $.
$d y B $.
$d x y $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y C $.
$}
${
csbeq1d.1 $e |- ( ph -> A = B ) $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y C $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y C $.
$d y ph $.
csbeq2d.1 $e |- F/ x ph $.
csbeq2d.2 $e |- ( ph -> B = C ) $.
$}
${
$d x y ph $.
$d A y $.
$d B y $.
$d C y $.
csbeq2dv.1 $e |- ( ph -> B = C ) $.
$}
${
csbeq2i.1 $e |- B = C $.
$}
${
$d x ph $.
csbeq12dv.1 $e |- ( ph -> A = C ) $.
csbeq12dv.2 $e |- ( ph -> B = D ) $.
$}
${
$d x y z $.
$d z A $.
$d z C $.
$d z D $.
cbvcsbw.1 $e |- F/_ y C $.
cbvcsbw.2 $e |- F/_ x D $.
cbvcsbw.3 $e |- ( x = y -> C = D ) $.
$}
${
$d x z $.
$d y z $.
$d z A $.
$d z C $.
$d z D $.
cbvcsb.1 $e |- F/_ y C $.
cbvcsb.2 $e |- F/_ x D $.
cbvcsb.3 $e |- ( x = y -> C = D ) $.
$}
${
$d x y z $.
$d y z B $.
$d x z C $.
$d A z $.
cbvcsbv.1 $e |- ( x = y -> B = C ) $.
$}
${
$d x y $.
$d y A $.
$}
${
$d z A $.
$d x y z $.
$d y z B $.
$}
${
$d z A $.
$d y z B $.
$d x z $.
$}
${
$d y A $.
$d y B $.
$d y V $.
$d x y $.
$}
${
csbconstgf.1 $e |- F/_ x B $.
$}
${
$d B x y z $.
$d A y $.
$}
${
$d x y $.
$d y A $.
$d y B $.
csbgfi.1 $e |- A e. _V $.
csbgfi.2 $e |- F/_ x B $.
$}
${
$d x y $.
csbconstgi.1 $e |- A e. _V $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y ph $.
nfcsb1d.1 $e |- ( ph -> F/_ x A ) $.
$}
${
nfcsb1.1 $e |- F/_ x A $.
$}
${
$d x A $.
$}
${
$d x z $.
$d y z $.
$d z A $.
$d z B $.
$d z ph $.
nfcsbd.1 $e |- F/ y ph $.
nfcsbd.2 $e |- ( ph -> F/_ x A ) $.
nfcsbd.3 $e |- ( ph -> F/_ x B ) $.
$}
${
$d x y z $.
$d A z $.
$d B z $.
nfcsbw.1 $e |- F/_ x A $.
nfcsbw.2 $e |- F/_ x B $.
$}
${
nfcsb.1 $e |- F/_ x A $.
nfcsb.2 $e |- F/_ x B $.
$}
${
$d x y $.
csbhypf.1 $e |- F/_ x A $.
csbhypf.2 $e |- F/_ x C $.
csbhypf.3 $e |- ( x = A -> B = C ) $.
$}
${
$d x A $.
csbiedf.1 $e |- F/ x ph $.
csbiedf.2 $e |- ( ph -> F/_ x C ) $.
csbiedf.3 $e |- ( ph -> A e. V ) $.
csbiedf.4 $e |- ( ( ph /\ x = A ) -> B = C ) $.
$}
${
$d x A $.
csbieb.1 $e |- A e. _V $.
csbieb.2 $e |- F/_ x C $.
$}
${
$d a x A $.
$d a B $.
$d a C $.
csbiebg.2 $e |- F/_ x C $.
$}
${
$d x A $.
csbiegf.1 $e |- ( A e. V -> F/_ x C ) $.
csbiegf.2 $e |- ( x = A -> B = C ) $.
$}
${
$d x A $.
csbief.1 $e |- A e. _V $.
csbief.2 $e |- F/_ x C $.
csbief.3 $e |- ( x = A -> B = C ) $.
$}
${
$d x y A $.
$d x y C $.
$d B y $.
csbie.1 $e |- A e. _V $.
csbie.2 $e |- ( x = A -> B = C ) $.
$}
${
$d x y z A $.
$d B y z $.
$d x y z C $.
$d x z ph $.
csbied.1 $e |- ( ph -> A e. V ) $.
csbied.2 $e |- ( ( ph /\ x = A ) -> B = C ) $.
$}
${
$d x A $.
$d x ph $.
$d x D $.
csbied2.1 $e |- ( ph -> A e. V ) $.
csbied2.2 $e |- ( ph -> A = B ) $.
csbied2.3 $e |- ( ( ph /\ x = B ) -> C = D ) $.
$}
${
$d x y A $.
$d x y B $.
$d x y D $.
csbie2t.1 $e |- A e. _V $.
csbie2t.2 $e |- B e. _V $.
csbie2.3 $e |- ( ( x = A /\ y = B ) -> C = D ) $.
$}
${
$d x y z $.
$d A y z $.
$d B y z $.
$d C x $.
$d D y z $.
$d V z $.
csbie2g.1 $e |- ( x = y -> B = C ) $.
csbie2g.2 $e |- ( y = A -> C = D ) $.
$}
${
$d x y z $.
$d A z $.
$d B z $.
$d ph z $.
$d ps z $.
cbvrabcsfw.1 $e |- F/_ y A $.
cbvrabcsfw.2 $e |- F/_ x B $.
cbvrabcsfw.3 $e |- F/ y ph $.
cbvrabcsfw.4 $e |- F/ x ps $.
cbvrabcsfw.5 $e |- ( x = y -> A = B ) $.
cbvrabcsfw.6 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x v z $.
$d y v z $.
$d A v z $.
$d B v z $.
$d ph v z $.
$d ps v z $.
cbvralcsf.1 $e |- F/_ y A $.
cbvralcsf.2 $e |- F/_ x B $.
cbvralcsf.3 $e |- F/ y ph $.
cbvralcsf.4 $e |- F/ x ps $.
cbvralcsf.5 $e |- ( x = y -> A = B ) $.
cbvralcsf.6 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d A y $.
$d ps y $.
$d B x $.
$d ch x $.
cbvralv2.1 $e |- ( x = y -> ( ps <-> ch ) ) $.
cbvralv2.2 $e |- ( x = y -> A = B ) $.
$}
${
$d A x y $.
$d B y $.
$d C x $.
$d D y $.
$d E x $.
$d ph x $.
$d ch x $.
$d ps y $.
rspc2vd.a $e |- ( x = A -> ( th <-> ch ) ) $.
rspc2vd.b $e |- ( y = B -> ( ch <-> ps ) ) $.
rspc2vd.c $e |- ( ph -> A e. C ) $.
rspc2vd.d $e |- ( ( ph /\ x = A ) -> D = E ) $.
rspc2vd.e $e |- ( ph -> B e. E ) $.
$}
$c C_ $.
wss $a wff A C_ B $.
${
$d A x $.
$d B x $.
$}
${
$d x A $.
$d x B $.
$}
${
$d z A $.
$d z B $.
$d x z $.
dfssf.1 $e |- F/_ x A $.
dfssf.2 $e |- F/_ x B $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
sseli.1 $e |- A C_ B $.
${
sselii.2 $e |- C e. A $.
$}
${
sselid.2 $e |- ( ph -> C e. A ) $.
$}
$}
${
sseld.1 $e |- ( ph -> A C_ B ) $.
${
sseldd.2 $e |- ( ph -> C e. A ) $.
$}
$}
${
ssneld.1 $e |- ( ph -> A C_ B ) $.
ssneldd.2 $e |- ( ph -> -. C e. B ) $.
$}
${
$d x A $.
$d x B $.
ssriv.1 $e |- ( x e. A -> x e. B ) $.
$}
${
ssrd.0 $e |- F/ x ph $.
ssrd.1 $e |- F/_ x A $.
ssrd.2 $e |- F/_ x B $.
ssrd.3 $e |- ( ph -> ( x e. A -> x e. B ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
ssrdv.1 $e |- ( ph -> ( x e. A -> x e. B ) ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
sstri.1 $e |- A C_ B $.
sstri.2 $e |- B C_ C $.
$}
${
sstrd.1 $e |- ( ph -> A C_ B ) $.
sstrd.2 $e |- ( ph -> B C_ C ) $.
$}
${
sstrid.1 $e |- A C_ B $.
sstrid.2 $e |- ( ph -> B C_ C ) $.
$}
${
sstrdi.1 $e |- ( ph -> A C_ B ) $.
sstrdi.2 $e |- B C_ C $.
$}
${
sylan9ss.1 $e |- ( ph -> A C_ B ) $.
sylan9ss.2 $e |- ( ps -> B C_ C ) $.
$}
${
sylan9ssr.1 $e |- ( ph -> A C_ B ) $.
sylan9ssr.2 $e |- ( ps -> B C_ C ) $.
$}
${
$d x A $.
$d x B $.
$}
${
eqssi.1 $e |- A C_ B $.
eqssi.2 $e |- B C_ A $.
$}
${
eqssd.1 $e |- ( ph -> A C_ B ) $.
eqssd.2 $e |- ( ph -> B C_ A ) $.
$}
${
eqrd.0 $e |- F/ x ph $.
eqrd.1 $e |- F/_ x A $.
eqrd.2 $e |- F/_ x B $.
eqrd.3 $e |- ( ph -> ( x e. A <-> x e. B ) ) $.
$}
${
eqri.1 $e |- F/_ x A $.
eqri.2 $e |- F/_ x B $.
eqri.3 $e |- ( x e. A <-> x e. B ) $.
$}
${
$d A x $.
$d B x $.
$d ph x $.
eqelssd.1 $e |- ( ph -> A C_ B ) $.
eqelssd.2 $e |- ( ( ph /\ x e. B ) -> x e. A ) $.
$}
${
$d A x $.
$}
${
$d A x $.
$}
${
sseq1i.1 $e |- A = B $.
${
sseq12i.2 $e |- C = D $.
$}
$}
${
sseq1d.1 $e |- ( ph -> A = B ) $.
${
sseq12d.2 $e |- ( ph -> C = D ) $.
$}
$}
${
eqsstrd.1 $e |- ( ph -> A = B ) $.
eqsstrd.2 $e |- ( ph -> B C_ C ) $.
$}
${
eqsstrrd.1 $e |- ( ph -> B = A ) $.
eqsstrrd.2 $e |- ( ph -> B C_ C ) $.
$}
${
sseqtrd.1 $e |- ( ph -> A C_ B ) $.
sseqtrd.2 $e |- ( ph -> B = C ) $.
$}
${
sseqtrrd.1 $e |- ( ph -> A C_ B ) $.
sseqtrrd.2 $e |- ( ph -> C = B ) $.
$}
${
eqsstrid.1 $e |- A = B $.
eqsstrid.2 $e |- ( ph -> B C_ C ) $.
$}
${
eqsstrrid.1 $e |- B = A $.
eqsstrrid.2 $e |- ( ph -> B C_ C ) $.
$}
${
sseqtrdi.1 $e |- ( ph -> A C_ B ) $.
sseqtrdi.2 $e |- B = C $.
$}
${
sseqtrrdi.1 $e |- ( ph -> A C_ B ) $.
sseqtrrdi.2 $e |- C = B $.
$}
${
sseqtrid.1 $e |- B C_ A $.
sseqtrid.2 $e |- ( ph -> A = C ) $.
$}
${
sseqtrrid.1 $e |- B C_ A $.
sseqtrrid.2 $e |- ( ph -> C = A ) $.
$}
${
eqsstrdi.1 $e |- ( ph -> A = B ) $.
eqsstrdi.2 $e |- B C_ C $.
$}
${
eqsstrrdi.1 $e |- ( ph -> B = A ) $.
eqsstrrdi.2 $e |- B C_ C $.
$}
${
eqsstr.1 $e |- A = B $.
eqsstr.2 $e |- B C_ C $.
$}
${
eqsstr3.1 $e |- B = A $.
eqsstr3.2 $e |- B C_ C $.
$}
${
sseqtr.1 $e |- A C_ B $.
sseqtr.2 $e |- B = C $.
$}
${
sseqtrri.1 $e |- A C_ B $.
sseqtrri.2 $e |- C = B $.
$}
${
3sstr3.1 $e |- A C_ B $.
3sstr3.2 $e |- A = C $.
3sstr3.3 $e |- B = D $.
$}
${
3sstr4.1 $e |- A C_ B $.
3sstr4.2 $e |- C = A $.
3sstr4.3 $e |- D = B $.
$}
${
3sstr3g.1 $e |- ( ph -> A C_ B ) $.
3sstr3g.2 $e |- A = C $.
3sstr3g.3 $e |- B = D $.
$}
${
3sstr4g.1 $e |- ( ph -> A C_ B ) $.
3sstr4g.2 $e |- C = A $.
3sstr4g.3 $e |- D = B $.
$}
${
3sstr3d.1 $e |- ( ph -> A C_ B ) $.
3sstr3d.2 $e |- ( ph -> A = C ) $.
3sstr3d.3 $e |- ( ph -> B = D ) $.
$}
${
3sstr4d.1 $e |- ( ph -> A C_ B ) $.
3sstr4d.2 $e |- ( ph -> C = A ) $.
3sstr4d.3 $e |- ( ph -> D = B ) $.
$}
${
eqimssd.1 $e |- ( ph -> A = B ) $.
$}
${
eqimssi.1 $e |- A = B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x $.
$}
${
ssrexf.1 $e |- F/_ x A $.
ssrexf.2 $e |- F/_ x B $.
$}
${
$d x A $.
$d x B $.
$d y A $.
$d y B $.
$}
${
$d A x $.
$d B x $.
$}
${
$d x t $.
$d ph t $.
$d ps t $.
$}
${
$d x A $.
$}
${
$d x y ph $.
$d y ch $.
$d y ps $.
ss2abdv.1 $e |- ( ph -> ( ps -> ch ) ) $.
$}
${
ss2abi.1 $e |- ( ph -> ps ) $.
$}
${
$d x ph $.
$d x A $.
abssdv.1 $e |- ( ph -> ( ps -> x e. A ) ) $.
$}
${
$d x A $.
abssi.1 $e |- ( ph -> x e. A ) $.
$}
${
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
ss2rabd.1 $e |- ( ph -> A. x e. A ( ps -> ch ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
ssrabdv.1 $e |- ( ph -> B C_ A ) $.
ssrabdv.2 $e |- ( ( ph /\ x e. B ) -> ps ) $.
$}
${
$d x B $.
$d x ph $.
rabssdv.1 $e |- ( ( ph /\ x e. A /\ ps ) -> x e. B ) $.
$}
${
$d x ph $.
ss2rabdv.1 $e |- ( ( ph /\ x e. A ) -> ( ps -> ch ) ) $.
$}
${
ss2rabi.1 $e |- ( x e. A -> ( ph -> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$d A x y $.
$d ph y $.
$}
${
$d x A $.
$d x B $.
$d x ph $.
rabss3d.1 $e |- ( ( ph /\ ( x e. A /\ ps ) ) -> x e. B ) $.
$}
${
$d A x $.
ssrab3.1 $e |- B = { x e. A | ph } $.
$}
${
$d A x $.
$d B x $.
$d ph x $.
rabssrabd.1 $e |- ( ph -> A C_ B ) $.
rabssrabd.2 $e |- ( ( ph /\ ps /\ x e. A ) -> ch ) $.
$}
${
$d V x $.
$}
${
$d B x $.
$d ph x $.
eqrrabd.1 $e |- ( ph -> B C_ A ) $.
eqrrabd.2 $e |- ( ( ph /\ x e. A ) -> ( x e. B <-> ps ) ) $.
$}
${
$d x y $.
$d y z A $.
$d y z B $.
$d x z C $.
$}
$c C. $.
wpss $a wff A C. B $.
${
psseq1i.1 $e |- A = B $.
${
psseq12i.2 $e |- C = D $.
$}
$}
${
psseq1d.1 $e |- ( ph -> A = B ) $.
${
psseq12d.2 $e |- ( ph -> C = D ) $.
$}
$}
${
pssssd.1 $e |- ( ph -> A C. B ) $.
$}
${
psstrd.1 $e |- ( ph -> A C. B ) $.
psstrd.2 $e |- ( ph -> B C. C ) $.
$}
${
sspsstrd.1 $e |- ( ph -> A C_ B ) $.
sspsstrd.2 $e |- ( ph -> B C. C ) $.
$}
${
psssstrd.1 $e |- ( ph -> A C. B ) $.
psssstrd.2 $e |- ( ph -> B C_ C ) $.
$}
${
ssnelpssd.1 $e |- ( ph -> A C_ B ) $.
ssnelpssd.2 $e |- ( ph -> C e. B ) $.
ssnelpssd.3 $e |- ( ph -> -. C e. A ) $.
$}
${
$d A x $.
$d B x $.
$}
$c \ $.
cdif $a class ( A \ B ) $.
${
$d x A $.
$d x B $.
$d y A $.
$d y B $.
$d z x $.
$d z y $.
$d z A $.
$d z B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
eldifd.1 $e |- ( ph -> A e. B ) $.
eldifd.2 $e |- ( ph -> -. A e. C ) $.
$}
${
eldifad.1 $e |- ( ph -> A e. ( B \ C ) ) $.
$}
${
eldifbd.1 $e |- ( ph -> A e. ( B \ C ) ) $.
$}
${
$d A x $.
$d B x y $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
difeq1i.1 $e |- A = B $.
${
difeq12i.2 $e |- C = D $.
$}
$}
${
difeq1d.1 $e |- ( ph -> A = B ) $.
$}
${
difeq12d.1 $e |- ( ph -> A = B ) $.
difeq12d.2 $e |- ( ph -> C = D ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
difeqri.1 $e |- ( ( x e. A /\ -. x e. B ) <-> x e. C ) $.
$}
${
$d x y $.
$d y A $.
$d y B $.
nfdif.1 $e |- F/_ x A $.
nfdif.2 $e |- F/_ x B $.
$}
${
$d x A $.
$d x B $.
$}
${
difss2d.1 $e |- ( ph -> A C_ ( B \ C ) ) $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
ssdifd.1 $e |- ( ph -> A C_ B ) $.
ssdif2d.2 $e |- ( ph -> C C_ D ) $.
$}
$c i^i $.
cin $a class ( A i^i B ) $.
${
$d x A $.
$d x B $.
$d y A $.
$d y B $.
$d z x $.
$d z y $.
$d z A $.
$d z B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
$d x y A $.
$d x y B $.
$}
${
elini.1 $e |- A e. B $.
elini.2 $e |- A e. C $.
$}
${
elind.1 $e |- ( ph -> X e. A ) $.
elind.2 $e |- ( ph -> X e. B ) $.
$}
${
elin2.x $e |- X = ( B i^i C ) $.
$}
${
elin1d.1 $e |- ( ph -> X e. ( A i^i B ) ) $.
$}
${
elin3.x $e |- X = ( ( B i^i C ) i^i D ) $.
$}
${
$d A x $.
$d B x $.
$}
${
ineqcomi.1 $e |- ( A i^i B ) = C $.
$}
${
$d x A $.
$d x B $.
$d x C $.
ineqri.1 $e |- ( ( x e. A /\ x e. B ) <-> x e. C ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
ineq1i.1 $e |- A = B $.
${
ineq12i.2 $e |- C = D $.
$}
$}
${
ineq1d.1 $e |- ( ph -> A = B ) $.
${
ineq12d.2 $e |- ( ph -> C = D ) $.
$}
${
ineqan12d.2 $e |- ( ps -> C = D ) $.
$}
$}
${
$d x y $.
$d y A $.
$d y B $.
nfin.1 $e |- F/_ x A $.
nfin.2 $e |- F/_ x B $.
$}
${
$d x ph $.
$d x A $.
$d x B $.
rabbi2dva.1 $e |- ( ( ph /\ x e. A ) -> ( x e. B <-> ps ) ) $.
$}
${
$d x A $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
ssini.1 $e |- A C_ B $.
ssini.2 $e |- A C_ C $.
$}
${
ssind.1 $e |- ( ph -> A C_ B ) $.
ssind.2 $e |- ( ph -> A C_ C ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
ssrind.1 $e |- ( ph -> A C_ B ) $.
$}
${
ssinss1d.1 $e |- ( ph -> A C_ C ) $.
$}
${
$d x A $.
$d x B $.
$}
$c u. $.
cun $a class ( A u. B ) $.
${
$d x A $.
$d x B $.
$d y A $.
$d y B $.
$d z x $.
$d z y $.
$d z A $.
$d z B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
$d x A $.
$d x B $.
$d x C $.
uneqri.1 $e |- ( ( x e. A \/ x e. B ) <-> x e. C ) $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$}
${
equncomi.1 $e |- A = ( B u. C ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
uneq1i.1 $e |- A = B $.
${
uneq12i.2 $e |- C = D $.
$}
$}
${
uneq1d.1 $e |- ( ph -> A = B ) $.
${
uneq12d.2 $e |- ( ph -> C = D ) $.
$}
$}
${
$d x y $.
$d y A $.
$d y B $.
nfun.1 $e |- F/_ x A $.
nfun.2 $e |- F/_ x B $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
unssi.1 $e |- A C_ C $.
unssi.2 $e |- B C_ C $.
$}
${
unssd.1 $e |- ( ph -> A C_ C ) $.
unssd.2 $e |- ( ph -> B C_ C ) $.
$}
${
unssad.1 $e |- ( ph -> ( A u. B ) C_ C ) $.
$}
$c /_\ $.
csymdif $a class ( A /_\ B ) $.
${
nfsymdif.1 $e |- F/_ x A $.
nfsymdif.2 $e |- F/_ x B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
difsymssdifssd.1 $e |- ( ph -> ( A /_\ B ) C_ C ) $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x y $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
$d x y $.
$d ph y $.
$d ps y $.
$d ch x $.
$d th x $.
unabw.1 $e |- ( x = y -> ( ph <-> ch ) ) $.
unabw.2 $e |- ( x = y -> ( ps <-> th ) ) $.
$}
${
$d x y $.
$d ph y $.
$d ps y $.
$}
${
$}
${
$d x y $.
$d y ph $.
$d x ps $.
notabw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x $.
$}
$c (/) $.
c0 $a class (/) $.
${
$d A x $.
$}
${
ne0d.1 $e |- ( ph -> B e. A ) $.
$}
${
n0ii.1 $e |- A e. B $.
$}
${
$d x y $.
$}
${
eq0f.1 $e |- F/_ x A $.
$}
${
$d x A $.
$d x y $.
$}
${
$d A x $.
$d ph x $.
$d ps x $.
n0limd.1 $e |- ( ph -> A =/= (/) ) $.
n0limd.2 $e |- ( ( ph /\ x e. A ) -> ps ) $.
$}
${
$d x A $.
nel0.1 $e |- -. x e. A $.
$}
${
$d x A $.
$d x ph $.
reximdva0.1 $e |- ( ( ph /\ x e. A ) -> ps ) $.
$}
${
$d A x $.
$d ph x $.
$}
${
$d A x $.
$d B x $.
$}
${
$d A x $.
$}
${
$d x A $.
$d x y $.
$}
${
$d x A $.
$d x u $.
$}
${
$d x y A $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
inn0f.1 $e |- F/_ x A $.
inn0f.2 $e |- F/_ x B $.
$}
${
$d A x $.
$d B x $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d A x $.
$}
${
$d x y $.
$d ph y $.
$d ps x $.
ab0w.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y ph $.
$}
${
$d x ph $.
$}
${
$d x y A $.
$d x ps $.
$d y ph $.
rabeq0w.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d A x $.
$}
${
$d A s $.
elneldisj.e $e |- E = { s e. A | B e. C } $.
elneldisj.n $e |- N = { s e. A | B e/ C } $.
$}
${
$d x A $.
$}
${
$d A x $.
$}
${
abf.1 $e |- -. ph $.
$}
${
$d x A $.
$d x ph $.
eq0rdv.1 $e |- ( ph -> -. x e. A ) $.
$}
${
$d x A $.
$d x ph $.
eq0rdvALT.1 $e |- ( ph -> -. x e. A ) $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$}
${
$d x y z $.
$d y z A $.
$d y z B $.
$d y z C $.
$}
${
sbceqi.1 $e |- A e. _V $.
sbceqi.2 $e |- [_ A / x ]_ B = D $.
sbceqi.3 $e |- [_ A / x ]_ C = E $.
$}
${
$d x C $.
$}
${
$d x B $.
$}
${
$d y z A $.
$d x z B $.
$d z C $.
$d x y $.
$}
${
$d x y z $.
$d z A $.
$d z B $.
$d ph z $.
$}
${
$d x y z $.
$d z A $.
$d z B $.
$d z C $.
$}
${
$d x y $.
$d x ph $.
$}
${
$d x y $.
$d x C $.
$}
${
$d x A $.
$d x ph $.
$d x C $.
$d x y $.
sbcco3gw.1 $e |- ( x = A -> B = C ) $.
$}
${
$d x z $.
$d y z $.
$d z A $.
$d z B $.
$d z C $.
$d z ph $.
$d x ph $.
$d x C $.
$}
${
$d x A $.
$d x ph $.
$d x C $.
$d x D $.
sbcco3g.1 $e |- ( x = A -> B = C ) $.
$}
${
$d x y $.
$d y C $.
$}
${
$d x A $.
$}
${
$d y z A $.
$d x y z $.
$}
${
csbvargi.1 $e |- A e. _V $.
$}
${
$d x y $.
$}
${
$d x B $.
$d x D $.
$}
${
$d w x y z $.
$d w y z A $.
$}
${
$d y z A $.
$d z ph $.
$d x y z $.
$}
${
$d A y $.
$d B y $.
$d C y $.
$d x y $.
$}
${
$d A y $.
$d B y $.
$d C y $.
$d x y $.
$}
${
$d x y $.
$d A y $.
$d B y $.
$d D y $.
$d ph y $.
csbie2df.p $e |- F/ x ph $.
csbie2df.c $e |- ( ph -> F/_ x C ) $.
csbie2df.d $e |- ( ph -> F/_ x D ) $.
csbie2df.a $e |- ( ph -> A e. V ) $.
csbie2df.1 $e |- ( ( ph /\ x = y ) -> B = C ) $.
csbie2df.2 $e |- ( ( ph /\ y = A ) -> C = D ) $.
$}
${
$d A x y $.
$d B x y $.
$d X x y $.
$d ph y $.
$d ch x y $.
$d ps x y $.
2nreu.a $e |- ( x = A -> ( ph <-> ps ) ) $.
2nreu.b $e |- ( x = B -> ( ph <-> ch ) ) $.
$}
${
$d x y A $.
$d x y B $.
$d x y C $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d V x $.
$}
${
$d x A $.
$d x B $.
$}
${
srcmpltd.1 $e |- ( ph -> ( C e. A -> ps ) ) $.
srcmpltd.2 $e |- ( ph -> ( C e. ( B \ A ) -> ps ) ) $.
$}
${
prsrcmpltd.1 $e |- ( ph -> ( ( C e. A /\ D e. A ) -> ps ) ) $.
prsrcmpltd.2 $e |- ( ph -> ( ( C e. A /\ D e. ( B \ A ) ) -> ps ) ) $.
prsrcmpltd.3 $e |- ( ph -> ( ( C e. ( B \ A ) /\ D e. A ) -> ps ) ) $.
prsrcmpltd.4 $e |- ( ph -> ( ( C e. ( B \ A ) /\ D e. ( B \ A ) ) -> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d A x $.
$d B x $.
raldifeq.1 $e |- ( ph -> A C_ B ) $.
raldifeq.2 $e |- ( ph -> A. x e. ( B \ A ) ps ) $.
$}
${
$d x A $.
ralf0.1 $e |- -. ph $.
$}
${
$d x A $.
$}
${
$d x A $.
r19.3rz.1 $e |- F/ x ph $.
$}
${
$d x A $.
$d x ph $.
$}
${
$d x A $.
$d x ps $.
$}
${
$d x A $.
r19.27z.1 $e |- F/ x ps $.
$}
${
$d x A $.
$d x ps $.
$}
${
$d A x $.
$}
${
$d x y A $.
$d ph y $.
$d ps x $.
ralidmw.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
$}
${
$d x y A $.
raaan.1 $e |- F/ y ph $.
raaan.2 $e |- F/ x ps $.
$}
${
$d y ph $.
$d x ps $.
$d x y A $.
$}
${
$d z y $.
$d z x A $.
$}
${
$d A y $.
$d B y $.
$d C y $.
$d V y $.
$d x y $.
$}
${
$d x y $.
$d x A $.
$d x y B $.
raaan2.1 $e |- F/ y ph $.
raaan2.2 $e |- F/ x ps $.
$}
${
$d z w ph $.
$d w x y z A $.
$d w x y z B $.
$}
${
$d A y $.
$d B y $.
$d C y $.
$d x y $.
$}
$c if $.
cif $a class if ( ph , A , B ) $.
${
$d x ph $.
$d x A $.
$d x B $.
$}
${
$d x y ph $.
$d x y A $.
$d x y B $.
$d x C $.
$}
${
iftruei.1 $e |- ph $.
$}
${
iftrued.1 $e |- ( ph -> ch ) $.
$}
${
$d x ph $.
$d x A $.
$d x B $.
$}
${
iffalsei.1 $e |- -. ph $.
$}
${
iffalsed.1 $e |- ( ph -> -. ch ) $.
$}
${
ifsb.1 $e |- ( if ( ph , A , B ) = A -> C = D ) $.
ifsb.2 $e |- ( if ( ph , A , B ) = B -> C = E ) $.
$}
${
$d y A $.
$d y B $.
$d x y z ph $.
dfif3.1 $e |- C = { x | ph } $.
$}
${
$d A x $.
$d B x $.
$d ph x $.
$}
${
ifeq1d.1 $e |- ( ph -> A = B ) $.
ifeq12d.2 $e |- ( ph -> C = D ) $.
$}
${
ifbid.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
ifbieq1d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
ifbieq1d.2 $e |- ( ph -> A = B ) $.
$}
${
ifbieq2i.1 $e |- ( ph <-> ps ) $.
ifbieq2i.2 $e |- A = B $.
$}
${
ifbieq2d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
ifbieq2d.2 $e |- ( ph -> A = B ) $.
$}
${
ifbieq12i.1 $e |- ( ph <-> ps ) $.
ifbieq12i.2 $e |- A = C $.
ifbieq12i.3 $e |- B = D $.
$}
${
ifbieq12d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
ifbieq12d.2 $e |- ( ph -> A = C ) $.
ifbieq12d.3 $e |- ( ph -> B = D ) $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y ph $.
$d y ps $.
nfifd.2 $e |- ( ph -> F/ x ps ) $.
nfifd.3 $e |- ( ph -> F/_ x A ) $.
nfifd.4 $e |- ( ph -> F/_ x B ) $.
$}
${
nfif.1 $e |- F/ x ph $.
nfif.2 $e |- F/_ x A $.
nfif.3 $e |- F/_ x B $.
$}
${
ifeq1da.1 $e |- ( ( ph /\ ps ) -> A = B ) $.
$}
${
ifeq2da.1 $e |- ( ( ph /\ -. ps ) -> A = B ) $.
$}
${
ifeq12da.1 $e |- ( ( ph /\ ps ) -> A = C ) $.
ifeq12da.2 $e |- ( ( ph /\ -. ps ) -> B = D ) $.
$}
${
ifbieq12d2.1 $e |- ( ph -> ( ps <-> ch ) ) $.
ifbieq12d2.2 $e |- ( ( ph /\ ps ) -> A = C ) $.
ifbieq12d2.3 $e |- ( ( ph /\ -. ps ) -> B = D ) $.
$}
${
ifclda.1 $e |- ( ( ph /\ ps ) -> A e. C ) $.
ifclda.2 $e |- ( ( ph /\ -. ps ) -> B e. C ) $.
$}
${
ifeqda.1 $e |- ( ( ph /\ ps ) -> A = C ) $.
ifeqda.2 $e |- ( ( ph /\ -. ps ) -> B = C ) $.
$}
${
elimif.1 $e |- ( if ( ph , A , B ) = A -> ( ps <-> ch ) ) $.
elimif.2 $e |- ( if ( ph , A , B ) = B -> ( ps <-> th ) ) $.
$}
${
ifboth.1 $e |- ( A = if ( ph , A , B ) -> ( ps <-> th ) ) $.
ifboth.2 $e |- ( B = if ( ph , A , B ) -> ( ch <-> th ) ) $.
${
ifbothda.3 $e |- ( ( et /\ ph ) -> ps ) $.
ifbothda.4 $e |- ( ( et /\ -. ph ) -> ch ) $.
$}
$}
${
ifcld.a $e |- ( ph -> A e. C ) $.
ifcld.b $e |- ( ph -> B e. C ) $.
$}
${
ifcli.1 $e |- A e. C $.
ifcli.2 $e |- B e. C $.
$}
${
ifexd.1 $e |- ( ph -> A e. V ) $.
ifexd.2 $e |- ( ph -> B e. W ) $.
$}
${
ifex.1 $e |- A e. _V $.
ifex.2 $e |- B e. _V $.
$}
${
2if2.1 $e |- ( ( ph /\ ps ) -> D = A ) $.
2if2.2 $e |- ( ( ph /\ -. ps /\ th ) -> D = B ) $.
2if2.3 $e |- ( ( ph /\ -. ps /\ -. th ) -> D = C ) $.
$}
${
$d y A $.
$d y B $.
$d y C $.
$d y ph $.
$d x y $.
$}
${
dedth.1 $e |- ( A = if ( ph , A , B ) -> ( ps <-> ch ) ) $.
dedth.2 $e |- ch $.
$}
${
dedth2h.1 $e |- ( A = if ( ph , A , C ) -> ( ch <-> th ) ) $.
dedth2h.2 $e |- ( B = if ( ps , B , D ) -> ( th <-> ta ) ) $.
dedth2h.3 $e |- ta $.
$}
${
dedth3h.1 $e |- ( A = if ( ph , A , D ) -> ( th <-> ta ) ) $.
dedth3h.2 $e |- ( B = if ( ps , B , R ) -> ( ta <-> et ) ) $.
dedth3h.3 $e |- ( C = if ( ch , C , S ) -> ( et <-> ze ) ) $.
dedth3h.4 $e |- ze $.
$}
${
dedth4h.1 $e |- ( A = if ( ph , A , R ) -> ( ta <-> et ) ) $.
dedth4h.2 $e |- ( B = if ( ps , B , S ) -> ( et <-> ze ) ) $.
dedth4h.3 $e |- ( C = if ( ch , C , F ) -> ( ze <-> si ) ) $.
dedth4h.4 $e |- ( D = if ( th , D , G ) -> ( si <-> rh ) ) $.
dedth4h.5 $e |- rh $.
$}
${
dedth2v.1 $e |- ( A = if ( ph , A , C ) -> ( ps <-> ch ) ) $.
dedth2v.2 $e |- ( B = if ( ph , B , D ) -> ( ch <-> th ) ) $.
dedth2v.3 $e |- th $.
$}
${
dedth3v.1 $e |- ( A = if ( ph , A , D ) -> ( ps <-> ch ) ) $.
dedth3v.2 $e |- ( B = if ( ph , B , R ) -> ( ch <-> th ) ) $.
dedth3v.3 $e |- ( C = if ( ph , C , S ) -> ( th <-> ta ) ) $.
dedth3v.4 $e |- ta $.
$}
${
dedth4v.1 $e |- ( A = if ( ph , A , R ) -> ( ps <-> ch ) ) $.
dedth4v.2 $e |- ( B = if ( ph , B , S ) -> ( ch <-> th ) ) $.
dedth4v.3 $e |- ( C = if ( ph , C , T ) -> ( th <-> ta ) ) $.
dedth4v.4 $e |- ( D = if ( ph , D , U ) -> ( ta <-> et ) ) $.
dedth4v.5 $e |- et $.
$}
${
elimhyp.1 $e |- ( A = if ( ph , A , B ) -> ( ph <-> ps ) ) $.
elimhyp.2 $e |- ( B = if ( ph , A , B ) -> ( ch <-> ps ) ) $.
elimhyp.3 $e |- ch $.
$}
${
elimhyp2v.1 $e |- ( A = if ( ph , A , C ) -> ( ph <-> ch ) ) $.
elimhyp2v.2 $e |- ( B = if ( ph , B , D ) -> ( ch <-> th ) ) $.
elimhyp2v.3 $e |- ( C = if ( ph , A , C ) -> ( ta <-> et ) ) $.
elimhyp2v.4 $e |- ( D = if ( ph , B , D ) -> ( et <-> th ) ) $.
elimhyp2v.5 $e |- ta $.
$}
${
elimhyp3v.1 $e |- ( A = if ( ph , A , D ) -> ( ph <-> ch ) ) $.
elimhyp3v.2 $e |- ( B = if ( ph , B , R ) -> ( ch <-> th ) ) $.
elimhyp3v.3 $e |- ( C = if ( ph , C , S ) -> ( th <-> ta ) ) $.
elimhyp3v.4 $e |- ( D = if ( ph , A , D ) -> ( et <-> ze ) ) $.
elimhyp3v.5 $e |- ( R = if ( ph , B , R ) -> ( ze <-> si ) ) $.
elimhyp3v.6 $e |- ( S = if ( ph , C , S ) -> ( si <-> ta ) ) $.
elimhyp3v.7 $e |- et $.
$}
${
elimhyp4v.1 $e |- ( A = if ( ph , A , D ) -> ( ph <-> ch ) ) $.
elimhyp4v.2 $e |- ( B = if ( ph , B , R ) -> ( ch <-> th ) ) $.
elimhyp4v.3 $e |- ( C = if ( ph , C , S ) -> ( th <-> ta ) ) $.
elimhyp4v.4 $e |- ( F = if ( ph , F , G ) -> ( ta <-> ps ) ) $.
elimhyp4v.5 $e |- ( D = if ( ph , A , D ) -> ( et <-> ze ) ) $.
elimhyp4v.6 $e |- ( R = if ( ph , B , R ) -> ( ze <-> si ) ) $.
elimhyp4v.7 $e |- ( S = if ( ph , C , S ) -> ( si <-> rh ) ) $.
elimhyp4v.8 $e |- ( G = if ( ph , F , G ) -> ( rh <-> ps ) ) $.
elimhyp4v.9 $e |- et $.
$}
${
elimel.1 $e |- B e. C $.
$}
${
elimdhyp.1 $e |- ( ph -> ps ) $.
elimdhyp.2 $e |- ( A = if ( ph , A , B ) -> ( ps <-> ch ) ) $.
elimdhyp.3 $e |- ( B = if ( ph , A , B ) -> ( th <-> ch ) ) $.
elimdhyp.4 $e |- th $.
$}
${
keephyp.1 $e |- ( A = if ( ph , A , B ) -> ( ps <-> th ) ) $.
keephyp.2 $e |- ( B = if ( ph , A , B ) -> ( ch <-> th ) ) $.
keephyp.3 $e |- ps $.
keephyp.4 $e |- ch $.
$}
${
keephyp2v.1 $e |- ( A = if ( ph , A , C ) -> ( ps <-> ch ) ) $.
keephyp2v.2 $e |- ( B = if ( ph , B , D ) -> ( ch <-> th ) ) $.
keephyp2v.3 $e |- ( C = if ( ph , A , C ) -> ( ta <-> et ) ) $.
keephyp2v.4 $e |- ( D = if ( ph , B , D ) -> ( et <-> th ) ) $.
keephyp2v.5 $e |- ps $.
keephyp2v.6 $e |- ta $.
$}
${
keephyp3v.1 $e |- ( A = if ( ph , A , D ) -> ( rh <-> ch ) ) $.
keephyp3v.2 $e |- ( B = if ( ph , B , R ) -> ( ch <-> th ) ) $.
keephyp3v.3 $e |- ( C = if ( ph , C , S ) -> ( th <-> ta ) ) $.
keephyp3v.4 $e |- ( D = if ( ph , A , D ) -> ( et <-> ze ) ) $.
keephyp3v.5 $e |- ( R = if ( ph , B , R ) -> ( ze <-> si ) ) $.
keephyp3v.6 $e |- ( S = if ( ph , C , S ) -> ( si <-> ta ) ) $.
keephyp3v.7 $e |- rh $.
keephyp3v.8 $e |- et $.
$}
$c ~P $.
cpw $a class ~P A $.
${
$d x A $.
$d y A $.
$d z x $.
$d z y $.
$d z A $.
$}
${
$d x A $.
$}
${
$d A x $.
$d B x $.
$}
${
elpw.1 $e |- A e. _V $.
$}
${
elpwd.1 $e |- ( ph -> A e. V ) $.
elpwd.2 $e |- ( ph -> A C_ B ) $.
$}
${
elpwid.1 $e |- ( ph -> A e. ~P B ) $.
$}
${
$d A x $.
$d B x $.
$}
${
sspwi.1 $e |- A C_ B $.
$}
${
sspwd.1 $e |- ( ph -> A C_ B ) $.
$}
${
$d x A $.
$d x B $.
$}
${
pweqi.1 $e |- A = B $.
$}
${
pweqd.1 $e |- ( ph -> A = B ) $.
$}
${
$d y A $.
$d x y $.
nfpw.1 $e |- F/_ x A $.
$}
${
pwid.1 $e |- A e. _V $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d y A $.
$d z x $.
$d z y $.
$d z A $.
$}
csn $a class { A } $.
${
$d x A $.
$}
cpr $a class { A , B } $.
ctp $a class { A , B , C } $.
${
$d x A $.
$d x B $.
$}
${
sneqi.1 $e |- A = B $.
$}
${
sneqd.1 $e |- ( ph -> A = B ) $.
$}
${
$d A x $.
$d B x $.
$}
${
elsn.1 $e |- A e. _V $.
$}
${
elsnd.1 $e |- ( ph -> A e. { B } ) $.
$}
${
$d N x $.
$d V x $.
$}
${
$d Y x $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
elpr.1 $e |- A e. _V $.
$}
${
$}
${
elpr2.1 $e |- B e. _V $.
elpr2.2 $e |- C e. _V $.
$}
${
nelpr2.a $e |- ( ph -> A e. V ) $.
nelpr2.n $e |- ( ph -> -. A e. { B , C } ) $.
$}
${
nelpr1.a $e |- ( ph -> A e. V ) $.
nelpr1.n $e |- ( ph -> -. A e. { B , C } ) $.
$}
${
nelpri.1 $e |- A =/= B $.
nelpri.2 $e |- A =/= C $.
$}
${
prneli.1 $e |- A =/= B $.
prneli.2 $e |- A =/= C $.
$}
${
nelprd.1 $e |- ( ph -> A =/= B ) $.
nelprd.2 $e |- ( ph -> A =/= C ) $.
$}
${
snid.1 $e |- A e. _V $.
$}
${
elsn2.1 $e |- B e. _V $.
$}
${
$d X x $.
$}
${
$d B x $.
$d ph x $.
rabeqsnd.0 $e |- ( x = B -> ( ps <-> ch ) ) $.
rabeqsnd.1 $e |- ( ph -> B e. A ) $.
rabeqsnd.2 $e |- ( ph -> ch ) $.
rabeqsnd.3 $e |- ( ( ( ph /\ x e. A ) /\ ps ) -> x = B ) $.
$}
${
$d A x $.
$}
${
$d A x $.
rexsngf.1 $e |- F/ x ps $.
rexsngf.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$d c w x A $.
$d c w ph $.
$}
${
$d A x $.
$d ps x $.
ralsng.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$d A y $.
$d B x y $.
$d ch y $.
2ralsng.1 $e |- ( y = B -> ( ps <-> ch ) ) $.
$}
${
$d A x y $.
$d ph y $.
$}
${
$d A x $.
$d ps x $.
ralsn.1 $e |- A e. _V $.
ralsn.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
eltp.1 $e |- A e. _V $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d y A $.
$d y B $.
$d x y $.
nfpr.1 $e |- F/_ x A $.
nfpr.2 $e |- F/_ x B $.
$}
${
$d x A $.
$d x B $.
ralprgf.1 $e |- F/ x ps $.
ralprgf.2 $e |- F/ x ch $.
ralprgf.a $e |- ( x = A -> ( ph <-> ps ) ) $.
ralprgf.b $e |- ( x = B -> ( ph <-> ch ) ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$d x ps $.
$d x ch $.
$d x th $.
ralprg.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
ralprg.2 $e |- ( x = B -> ( ph <-> ch ) ) $.
raltpg.3 $e |- ( x = C -> ( ph <-> th ) ) $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
$d x ch $.
ralpr.1 $e |- A e. _V $.
ralpr.2 $e |- B e. _V $.
ralpr.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
ralpr.4 $e |- ( x = B -> ( ph <-> ch ) ) $.
$}
${
$d c w x A $.
$d c w x B $.
$d x ps $.
$d c w ph $.
$d x ch $.
reuprg.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
reuprg.2 $e |- ( x = B -> ( ph <-> ch ) ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$d x ps $.
$d x ch $.
$d x th $.
raltp.1 $e |- A e. _V $.
raltp.2 $e |- B e. _V $.
raltp.3 $e |- C e. _V $.
raltp.4 $e |- ( x = A -> ( ph <-> ps ) ) $.
raltp.5 $e |- ( x = B -> ( ph <-> ch ) ) $.
raltp.6 $e |- ( x = C -> ( ph <-> th ) ) $.
$}
${
nfsn.1 $e |- F/_ x A $.
$}
${
$d A y $.
$d B y $.
$d V y $.
$d x y $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$}
${
$d A x $.
$}
${
$d x y A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x y A $.
$d y ph $.
$}
${
$d x A $.
$d x ps $.
rabsnif.f $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$}
${
$d x y $.
$d y ph $.
$d y A $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
rabsnt.1 $e |- B e. _V $.
rabsnt.2 $e |- ( x = B -> ( ph <-> ps ) ) $.
$}
${
preq1i.1 $e |- A = B $.
${
preq12i.2 $e |- C = D $.
$}
$}
${
preq1d.1 $e |- ( ph -> A = B ) $.
preq12d.2 $e |- ( ph -> C = D ) $.
$}
${
tpeq1d.1 $e |- ( ph -> A = B ) $.
tpeq123d.2 $e |- ( ph -> C = D ) $.
tpeq123d.3 $e |- ( ph -> E = F ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
prid1.1 $e |- A e. _V $.
$}
${
prid2.1 $e |- B e. _V $.
$}
${
tpid1.1 $e |- A e. _V $.
$}
${
tpid2.1 $e |- B e. _V $.
$}
${
tpid3.1 $e |- C e. _V $.
$}
${
snn0d.1 $e |- ( ph -> A e. V ) $.
$}
${
snnz.1 $e |- A e. _V $.
$}
${
prnz.1 $e |- A e. _V $.
$}
${
tpnz.1 $e |- A e. _V $.
$}
${
tpnzd.1 $e |- ( ph -> A e. V ) $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$d x ph $.
$d x ch $.
$d x th $.
$d x ta $.
ralprd.1 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
ralprd.2 $e |- ( ( ph /\ x = B ) -> ( ps <-> th ) ) $.
raltpd.3 $e |- ( ( ph /\ x = C ) -> ( ps <-> ta ) ) $.
ralprd.a $e |- ( ph -> A e. V ) $.
ralprd.b $e |- ( ph -> B e. W ) $.
raltpd.c $e |- ( ph -> C e. X ) $.
$}
${
$d x A $.
$d x B $.
$}
${
snss.1 $e |- A e. _V $.
$}
${
snssd.1 $e |- ( ph -> A e. B ) $.
$}
${
eldifsnbd.1 $e |- ( ph -> A e. ( B \ { C } ) ) $.
$}
${
eldifsnd.1 $e |- ( ph -> A e. B ) $.
eldifsnd.2 $e |- ( ph -> A =/= C ) $.
$}
${
$d A x $.
$d S x $.
$d V x $.
$d W x $.
$}
${
$d A x $.
$d B x $.
$}
${
prss.1 $e |- A e. _V $.
prss.2 $e |- B e. _V $.
$}
${
prssd.1 $e |- ( ph -> A e. C ) $.
prssd.2 $e |- ( ph -> B e. C ) $.
$}
${
$d x A $.
$d x B $.
$d ph x $.
eqsnd.1 $e |- ( ( ph /\ x e. A ) -> x = B ) $.
eqsnd.2 $e |- ( ph -> B e. A ) $.
$}
${
$d A x y $.
$d A x z $.
$}
${
$d A w y x $.
$d A w y $.
$d A w z $.
$}
${
tpss.1 $e |- A e. _V $.
tpss.2 $e |- B e. _V $.
tpss.3 $e |- C e. _V $.
$}
${
sneqr.1 $e |- A e. _V $.
$}
${
$d x y A $.
$}
${
$d x A $.
$}
${
prsspw.1 $e |- A e. _V $.
prsspw.2 $e |- B e. _V $.
$}
${
preq1b.a $e |- ( ph -> A e. V ) $.
preq1b.b $e |- ( ph -> B e. W ) $.
$}
${
preqr1.a $e |- A e. _V $.
preqr1.b $e |- B e. _V $.
preq12b.c $e |- C e. _V $.
preq12b.d $e |- D e. _V $.
$}
${
$d A x y z w $.
$d B x y z w $.
$d C x y z w $.
$d D x y z w $.
$d V x y z w $.
$d W x y z w $.
$d X x y z w $.
$d Y x y z w $.
$}
${
preqsnd.1 $e |- ( ph -> A e. V ) $.
preqsnd.2 $e |- ( ph -> B e. W ) $.
$}
${
preqsn.1 $e |- A e. _V $.
preqsn.2 $e |- B e. _V $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$d V x $.
$}
${
$d A b $.
$d V b $.
$d X b $.
$d Y b $.
$}
${
$d B x $.
$d ps x $.
ralunsn.1 $e |- ( x = B -> ( ph <-> ps ) ) $.
$}
${
$d A x $.
$d B x y $.
$d C x $.
$d ch x $.
$d ps y $.
$d th x $.
2ralunsn.1 $e |- ( x = B -> ( ph <-> ch ) ) $.
2ralunsn.2 $e |- ( y = B -> ( ph <-> ps ) ) $.
2ralunsn.3 $e |- ( x = B -> ( ps <-> th ) ) $.
$}
${
$d A x $.
$}
${
$d A x $.
$d B x $.
$}
${
$d A x $.
$d B x $.
$d C x $.
$}
${
$d x y $.
$}
${
$d A v $.
$d B v $.
$d C v $.
$d V v $.
$}
$c <. $.
$c >. $.
cop $a class <. A , B >. $.
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$d B x $.
$}
${
dfop.1 $e |- A e. _V $.
dfop.2 $e |- B e. _V $.
$}
${
opeq1i.1 $e |- A = B $.
${
opeq12i.2 $e |- C = D $.
$}
$}
${
opeq1d.1 $e |- ( ph -> A = B ) $.
opeq12d.2 $e |- ( ph -> C = D ) $.
$}
${
nfop.1 $e |- F/_ x A $.
nfop.2 $e |- F/_ x B $.
$}
${
$d z B $.
$d z A $.
$d x z $.
nfopd.1 $e |- ( ph -> F/_ x A ) $.
nfopd.2 $e |- ( ph -> F/_ x B ) $.
$}
${
opid.1 $e |- A e. _V $.
$}
cotp $a class <. A , B , C >. $.
${
oteq1d.1 $e |- ( ph -> A = B ) $.
oteq123d.2 $e |- ( ph -> C = D ) $.
oteq123d.3 $e |- ( ph -> E = F ) $.
$}
$c U. $.
cuni $a class U. A $.
${
$d x y A $.
$}
${
$d x y A $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d y z A $.
$d x y z $.
$d y z ph $.
nfunid.3 $e |- ( ph -> F/_ x A ) $.
$}
${
nfuni.1 $e |- F/_ x A $.
$}
${
$d x y A $.
$d x y B $.
$}
${
unissi.1 $e |- A C_ B $.
$}
${
unissd.1 $e |- ( ph -> A C_ B ) $.
$}
${
unieqi.1 $e |- A = B $.
$}
${
unieqd.1 $e |- ( ph -> A = B ) $.
$}
${
$d x A y $.
$d ph y $.
$}
${
$d x y A $.
$d x y B $.
$d V x $.
$d W x $.
$}
${
unipr.1 $e |- A e. _V $.
unipr.2 $e |- B e. _V $.
$}
${
unisn.1 $e |- A e. _V $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x y $.
$d y A $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d x y A $.
$}
${
$d A y z $.
$d B y z $.
$d x y z $.
$}
${
$d A x y z $.
$d B x y z $.
$}
${
$d x A $.
$d x y B $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d A x $.
$}
$c |^| $.
cint $a class |^| A $.
${
$d x y A $.
$}
${
$d x y A $.
$}
${
$d x y A $.
$d x y B $.
$}
${
inteqi.1 $e |- A = B $.
$}
${
inteqd.1 $e |- ( ph -> A = B ) $.
$}
${
$d A x y $.
$d B x y $.
elint.1 $e |- A e. _V $.
$}
${
$d x A $.
$d x B $.
elint2.1 $e |- A e. _V $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$}
${
$d y z A $.
$d x y z $.
nfint.1 $e |- F/_ x A $.
$}
${
$d y ph $.
$d x y A $.
$}
${
$d A x y $.
$d ph y $.
elintab.ex $e |- A e. _V $.
$}
${
$d x y A $.
$d y B $.
$d y ph $.
$}
${
$d x y $.
$}
${
$d x y A $.
$d x y B $.
$d y ph $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
intminss.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
intmin2.1 $e |- A e. _V $.
$}
${
$d x A $.
$d x ps $.
intmin3.2 $e |- ( x = A -> ( ph <-> ps ) ) $.
intmin3.3 $e |- ps $.
$}
${
$d x y A $.
$d y ph $.
$}
${
$d x z A $.
$d x z ph $.
$d x y z $.
intab.1 $e |- A e. _V $.
intab.2 $e |- { x | E. y ( ph /\ x = A ) } e. _V $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d A x y $.
$d B x y $.
$d V x $.
$d W x $.
$}
${
intpr.1 $e |- A e. _V $.
intpr.2 $e |- B e. _V $.
$}
${
intsn.1 $e |- A e. _V $.
$}
${
$d x y A $.
$d y ph $.
$}
${
intunsn.1 $e |- B e. _V $.
$}
${
$d B y $.
$d X y $.
$}
$c U_ $.
$c |^|_ $.
ciun $a class U_ x e. A B $.
ciin $a class |^|_ x e. A B $.
${
$d x y $.
$d y A $.
$d y B $.
$}
${
$d A x y $.
$d B y $.
$d C y $.
$}
${
$d x A $.
$d x C $.
$d x D $.
$d x E $.
eliuni.1 $e |- ( x = A -> B = C ) $.
$}
${
$d A x $.
eliund.1 $e |- ( ph -> E. x e. B A e. C ) $.
$}
${
$d y z A $.
$d x z B $.
$d z C $.
$d x y $.
$}
${
$d y z A $.
$d y z B $.
$d x y z $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d A x y $.
$d B y $.
$d C x y $.
$d X x y $.
iuneqconst.p $e |- ( x = X -> B = C ) $.
$}
${
$d x y $.
$d y z A $.
$d x z B $.
$d z C $.
$}
${
$d A x y $.
$d B y $.
$}
${
$d x y A $.
$d x y B $.
$d y C $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y C $.
$}
${
iuneq2i.1 $e |- ( x e. A -> B = C ) $.
$}
${
iineq2d.1 $e |- F/ x ph $.
iineq2d.2 $e |- ( ( ph /\ x e. A ) -> B = C ) $.
$}
${
$d x ph $.
iuneq2dv.1 $e |- ( ( ph /\ x e. A ) -> B = C ) $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y C $.
$d y D $.
$d y ph $.
iuneq12df.1 $e |- F/ x ph $.
iuneq12df.2 $e |- F/_ x A $.
iuneq12df.3 $e |- F/_ x B $.
iuneq12df.4 $e |- ( ph -> A = B ) $.
iuneq12df.5 $e |- ( ph -> C = D ) $.
$}
${
$d x A $.
$d x B $.
iuneq1d.1 $e |- ( ph -> A = B ) $.
$}
${
$d x t ph $.
$d A t $.
$d B t $.
$d C t $.
iuneq12d.1 $e |- ( ph -> A = B ) $.
iuneq12d.2 $e |- ( ph -> C = D ) $.
$}
${
$d x ph $.
iuneq2d.2 $e |- ( ph -> B = C ) $.
$}
${
$d x y z $.
$d z A $.
$d z B $.
nfiun.1 $e |- F/_ y A $.
nfiun.2 $e |- F/_ y B $.
$}
${
$d z A $.
$d z B $.
$d x z $.
$d y z $.
nfiung.1 $e |- F/_ y A $.
nfiung.2 $e |- F/_ y B $.
$}
${
$d y A $.
$d y B $.
$d x y $.
$}
${
$d A w y z $.
$d B w y z $.
$d C w $.
$d w x y z $.
$}
${
$d y z w A $.
$d y z w B $.
$d w C z $.
$d w x y z $.
$}
${
$d x y $.
$d y A $.
$d y B $.
dfiun2.1 $e |- B e. _V $.
$}
${
$d x z $.
$d y z w $.
$d z A $.
$d z w B $.
$d z w C $.
$}
${
$d x y z A $.
$d z B $.
$d z C $.
cbviun.1 $e |- F/_ y B $.
cbviun.2 $e |- F/_ x C $.
cbviun.3 $e |- ( x = y -> B = C ) $.
$}
${
$d z y A $.
$d z x A $.
$d z B $.
$d z C $.
cbviung.1 $e |- F/_ y B $.
cbviung.2 $e |- F/_ x C $.
cbviung.3 $e |- ( x = y -> B = C ) $.
$}
${
$d x y z A $.
$d y z B $.
$d x z C $.
cbviunv.1 $e |- ( x = y -> B = C ) $.
$}
${
$d x A $.
$d y A $.
$d y B $.
$d x C $.
cbviunvg.1 $e |- ( x = y -> B = C ) $.
$}
${
$d A y $.
$d B y $.
$d C y $.
$d x y $.
iunssf.1 $e |- F/_ x C $.
$}
${
$d x y C $.
$d y A $.
$d y B $.
$}
${
$d x y C $.
$d y A $.
$d y B $.
$}
${
$d y A $.
$d y B $.
$d x y $.
$}
${
$d x A $.
$d x C $.
$d x D $.
ssiun2s.1 $e |- ( x = C -> B = D ) $.
$}
${
$d x y $.
$d x B $.
$d y C $.
$d x D $.
$}
${
$d C x $.
$d ph x $.
iunssd.1 $e |- ( ( ph /\ x e. A ) -> B C_ C ) $.
$}
${
$d y A $.
$d x y $.
$d x B $.
$}
${
$d x y A $.
$d x y B $.
$d y C $.
$d x D $.
iunxdif2.1 $e |- ( x = y -> C = D ) $.
$}
${
$d y A $.
$d y B $.
$d y C $.
$d x y $.
ssiinf.1 $e |- F/_ x C $.
$}
${
$d x C $.
$}
${
$d x y C $.
$d y A $.
$d y B $.
$}
${
$d A y $.
$d B y $.
$d x y $.
$}
${
$d x y A $.
$}
${
$d x y $.
$d y A $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$}
${
$d x y A $.
$d y B $.
$}
${
$d y A $.
$d x y $.
$d x A $.
$d x B $.
$d y B $.
$}
${
$d y A $.
$d x y B $.
$d y C $.
$}
${
$d A x $.
$d B x $.
$}
${
$d A x y $.
$d B y $.
$d C x y $.
$}
${
$d x B $.
$d y C $.
$d x D $.
$d x y $.
$}
${
$d x y A $.
$d x y B $.
$d y C $.
$}
${
$d x A $.
$}
${
$d A x y $.
$d X x y $.
$d B x $.
$}
${
$d x y A $.
$d y B $.
$d x y C $.
$d y V $.
iinxsng.1 $e |- ( x = A -> B = C ) $.
$}
${
$d x y A $.
$d x y B $.
$d y C $.
$d x y D $.
$d x y E $.
$d y V $.
$d y W $.
iinxprg.1 $e |- ( x = A -> C = D ) $.
iinxprg.2 $e |- ( x = B -> C = E ) $.
$}
${
$d x y A $.
$d y B $.
$d x y C $.
$d y V $.
iunxsng.1 $e |- ( x = A -> B = C ) $.
$}
${
$d x A $.
$d x C $.
iunxsn.1 $e |- A e. _V $.
iunxsn.2 $e |- ( x = A -> B = C ) $.
$}
${
$d A x y $.
$d B y $.
$d C y $.
$d V y $.
iunxsngf.1 $e |- F/_ x C $.
iunxsngf.2 $e |- ( x = A -> B = C ) $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y C $.
$}
${
$d A x y $.
$d B y $.
$d E y $.
iunxdif3.1 $e |- F/_ x E $.
$}
${
$d x A $.
$d x B $.
$d x D $.
$d x E $.
iunxprg.1 $e |- ( x = A -> C = D ) $.
iunxprg.2 $e |- ( x = B -> C = E ) $.
$}
${
$d x y z $.
$d x z A $.
$d z B $.
$d y z C $.
$}
${
$d x y A $.
$d x y B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d A x $.
$}
${
$d A x $.
$}
${
$d x y A $.
$}
$c Disj_ $.
wdisj $a wff Disj_ x e. A B $.
${
$d x y $.
$d y A $.
$d y B $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d y C $.
$}
${
$d x ph $.
disjeq2dv.1 $e |- ( ( ph /\ x e. A ) -> B = C ) $.
$}
${
$d x y A $.
$d x y B $.
$d y C $.
disjeq1d.1 $e |- ( ph -> A = B ) $.
$d x ph $.
disjeq12d.1 $e |- ( ph -> C = D ) $.
$}
${
$d x y z A $.
$d z B $.
$d z C $.
cbvdisj.1 $e |- F/_ y B $.
cbvdisj.2 $e |- F/_ x C $.
cbvdisj.3 $e |- ( x = y -> B = C ) $.
$}
${
$d x y z A $.
$d y z B $.
$d x z C $.
cbvdisjv.1 $e |- ( x = y -> B = C ) $.
$}
${
$d z A $.
$d z B $.
$d x y z $.
nfdisjw.1 $e |- F/_ y A $.
nfdisjw.2 $e |- F/_ y B $.
$}
${
$d z A $.
$d z B $.
$d x z $.
$d y z $.
nfdisj.1 $e |- F/_ y A $.
nfdisj.2 $e |- F/_ y B $.
$}
${
$d y A $.
$d y B $.
$d x y $.
$}
${
$d i j x A $.
$d j x B $.
$d i x C $.
disjor.1 $e |- ( i = j -> B = C ) $.
$}
${
$d i j x A $.
$d i j B $.
$}
${
$d x y z A $.
$d y z B $.
$d x y z C $.
$d x z D $.
$d x y z X $.
$d x z Y $.
disji.1 $e |- ( x = X -> B = C ) $.
disji.2 $e |- ( x = Y -> B = D ) $.
$}
${
$d x y $.
$d y A $.
$d y B $.
$d x C $.
$}
${
$d A z $.
$d B x z $.
$d C y z $.
$d x y z $.
$}
${
$d x y z A $.
$d y z B $.
$d x y z C $.
$d x y z D $.
$}
${
$d A b x $.
$d B a x $.
$d V a b x $.
$d ph a b x $.
disjord.1 $e |- ( a = b -> A = B ) $.
disjord.2 $e |- ( ( ph /\ x e. A /\ x e. B ) -> a = b ) $.
$}
${
$d A i j $.
$d B j x $.
$d C j $.
$d E i $.
$d D i x $.
$d i j x $.
disjiunb.1 $e |- ( i = j -> B = D ) $.
disjiunb.2 $e |- ( i = j -> C = E ) $.
$}
${
$d A c d x $.
$d C a d x $.
$d D b $.
$d V a c $.
$d W b c d x $.
$d X a b d x $.
$d ph a b c d x $.
disjiund.1 $e |- ( a = c -> A = C ) $.
disjiund.2 $e |- ( b = d -> C = D ) $.
disjiund.3 $e |- ( a = c -> W = X ) $.
disjiund.4 $e |- ( ( ph /\ x e. A /\ x e. D ) -> a = c ) $.
$}
${
$d x y $.
$d y A $.
$}
${
$d x y A $.
$d y B $.
$}
${
$d x y z A $.
$d x y z B $.
$d y z C $.
$d x y z D $.
$d x y z E $.
disjprg.1 $e |- ( x = A -> C = D ) $.
disjprg.2 $e |- ( x = B -> C = E ) $.
$}
${
$d r s u v x y z A $.
$d r s u v x z B $.
$d r s u v y z C $.
$}
${
$d w x y z A $.
$d w x y z B $.
$d w y z C $.
$d w x z D $.
disjxun.1 $e |- ( x = y -> C = D ) $.
$}
${
$d x y A $.
$d x y B $.
$d y C $.
$}
wbr $a wff A R B $.
${
breqi.1 $e |- R = S $.
$}
${
breq1i.1 $e |- A = B $.
${
breq12i.2 $e |- C = D $.
$}
$}
${
breq1d.1 $e |- ( ph -> A = B ) $.
${
breq12d.2 $e |- ( ph -> C = D ) $.
$}
${
breq123d.2 $e |- ( ph -> R = S ) $.
breq123d.3 $e |- ( ph -> C = D ) $.
$}
${
breqdi.1 $e |- ( ph -> C A D ) $.
$}
${
breqan12i.2 $e |- ( ps -> C = D ) $.
$}
$}
${
breq1dd.1 $e |- ( ph -> A = B ) $.
breq1dd.2 $e |- ( ph -> A R C ) $.
$}
${
breq2dd.1 $e |- ( ph -> A = B ) $.
breq2dd.2 $e |- ( ph -> C R A ) $.
$}
${
eqnbrtrd.1 $e |- ( ph -> A = B ) $.
eqnbrtrd.2 $e |- ( ph -> -. B R C ) $.
$}
${
brneqtrd.1 $e |- ( ph -> -. A R B ) $.
brneqtrd.2 $e |- ( ph -> B = C ) $.
$}
${
eqbrtr.1 $e |- A = B $.
eqbrtr.2 $e |- B R C $.
$}
${
eqbrtrd.1 $e |- ( ph -> A = B ) $.
eqbrtrd.2 $e |- ( ph -> B R C ) $.
$}
${
eqbrtrr.1 $e |- A = B $.
eqbrtrr.2 $e |- A R C $.
$}
${
eqbrtrrd.1 $e |- ( ph -> A = B ) $.
eqbrtrrd.2 $e |- ( ph -> A R C ) $.
$}
${
breqtr.1 $e |- A R B $.
breqtr.2 $e |- B = C $.
$}
${
breqtrd.1 $e |- ( ph -> A R B ) $.
breqtrd.2 $e |- ( ph -> B = C ) $.
$}
${
breqtrr.1 $e |- A R B $.
breqtrr.2 $e |- C = B $.
$}
${
breqtrrd.1 $e |- ( ph -> A R B ) $.
breqtrrd.2 $e |- ( ph -> C = B ) $.
$}
${
3brtr3.1 $e |- A R B $.
3brtr3.2 $e |- A = C $.
3brtr3.3 $e |- B = D $.
$}
${
3brtr4.1 $e |- A R B $.
3brtr4.2 $e |- C = A $.
3brtr4.3 $e |- D = B $.
$}
${
3brtr3d.1 $e |- ( ph -> A R B ) $.
3brtr3d.2 $e |- ( ph -> A = C ) $.
3brtr3d.3 $e |- ( ph -> B = D ) $.
$}
${
3brtr4d.1 $e |- ( ph -> A R B ) $.
3brtr4d.2 $e |- ( ph -> C = A ) $.
3brtr4d.3 $e |- ( ph -> D = B ) $.
$}
${
3brtr3g.1 $e |- ( ph -> A R B ) $.
3brtr3g.2 $e |- A = C $.
3brtr3g.3 $e |- B = D $.
$}
${
3brtr4g.1 $e |- ( ph -> A R B ) $.
3brtr4g.2 $e |- C = A $.
3brtr4g.3 $e |- D = B $.
$}
${
eqbrtrid.1 $e |- A = B $.
eqbrtrid.2 $e |- ( ph -> B R C ) $.
$}
${
eqbrtrrid.1 $e |- B = A $.
eqbrtrrid.2 $e |- ( ph -> B R C ) $.
$}
${
breqtrid.1 $e |- A R B $.
breqtrid.2 $e |- ( ph -> B = C ) $.
$}
${
breqtrrid.1 $e |- A R B $.
breqtrrid.2 $e |- ( ph -> C = B ) $.
$}
${
eqbrtrdi.1 $e |- ( ph -> A = B ) $.
eqbrtrdi.2 $e |- B R C $.
$}
${
eqbrtrrdi.1 $e |- ( ph -> B = A ) $.
eqbrtrrdi.2 $e |- B R C $.
$}
${
breqtrdi.1 $e |- ( ph -> A R B ) $.
breqtrdi.2 $e |- B = C $.
$}
${
breqtrrdi.1 $e |- ( ph -> A R B ) $.
breqtrrdi.2 $e |- C = B $.
$}
${
ssbrd.1 $e |- ( ph -> A C_ B ) $.
$}
${
ssbri.1 $e |- A C_ B $.
$}
${
nfbrd.2 $e |- ( ph -> F/_ x A ) $.
nfbrd.3 $e |- ( ph -> F/_ x R ) $.
nfbrd.4 $e |- ( ph -> F/_ x B ) $.
$}
${
nfbr.1 $e |- F/_ x A $.
nfbr.2 $e |- F/_ x R $.
nfbr.3 $e |- F/_ x B $.
$}
${
$d x y $.
$d y z A $.
$d y z R $.
$}
${
$d y A $.
$d y B $.
$d y C $.
$d y R $.
$d x y $.
$}
${
$d x B $.
$d x C $.
$}
${
$d x R $.
$}
${
$d x C $.
$d x R $.
$}
${
$d x B $.
$d x R $.
$}
${
$d A x $.
$d B x y $.
$d R x $.
$d X x $.
$d Y x $.
$d ph x $.
$d ps x $.
$}
copab $a class { <. x , y >. | ph } $.
${
$d x z $.
$d y z $.
$d z ph $.
$}
${
$d x z R $.
$d y z R $.
$}
${
$d x z $.
$d y z $.
$d z ph $.
$d z ps $.
$d z ch $.
opabbid.1 $e |- F/ x ph $.
opabbid.2 $e |- F/ y ph $.
opabbid.3 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d ph x z $.
$d ph y z $.
$d ps z $.
$d ch z $.
opabbidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
$}
${
$d x z $.
$d y z $.
$d z ph $.
$d z ps $.
opabbii.1 $e |- ( ph <-> ps ) $.
$}
${
$d x z w $.
$d y z w $.
$d ph w $.
$d ps w $.
nfopabd.1 $e |- F/ x ph $.
nfopabd.2 $e |- F/ y ph $.
nfopabd.4 $e |- ( ph -> F/ z ps ) $.
$}
${
$d x z $.
$d y z $.
nfopab.1 $e |- F/ z ph $.
$}
${
$d x z $.
$d y z $.
$d z ph $.
$}
${
$d x y z w v $.
$d v ph $.
$d v ps $.
cbvopab.1 $e |- F/ z ph $.
cbvopab.2 $e |- F/ w ph $.
cbvopab.3 $e |- F/ x ps $.
cbvopab.4 $e |- F/ y ps $.
cbvopab.5 $e |- ( ( x = z /\ y = w ) -> ( ph <-> ps ) ) $.
$}
${
$d x y z w $.
$d z w v ph $.
$d x y v ps $.
cbvopabv.1 $e |- ( ( x = z /\ y = w ) -> ( ph <-> ps ) ) $.
$}
${
$d v w x y z $.
$d v w ph $.
$d v w ps $.
cbvopab1.1 $e |- F/ z ph $.
cbvopab1.2 $e |- F/ x ps $.
cbvopab1.3 $e |- ( x = z -> ( ph <-> ps ) ) $.
$}
${
$d v w x y $.
$d v w y z $.
$d v w ph $.
$d v w ps $.
cbvopab1g.1 $e |- F/ z ph $.
cbvopab1g.2 $e |- F/ x ps $.
cbvopab1g.3 $e |- ( x = z -> ( ph <-> ps ) ) $.
$}
${
$d w x y z $.
$d w ph $.
$d w ps $.
cbvopab2.1 $e |- F/ z ph $.
cbvopab2.2 $e |- F/ y ps $.
cbvopab2.3 $e |- ( y = z -> ( ph <-> ps ) ) $.
$}
${
$d x y z w $.
$d z w ph $.
$}
${
$d x y z w $.
$d z w ph $.
$d x w ps $.
cbvopab1v.1 $e |- ( x = z -> ( ph <-> ps ) ) $.
$}
${
$d x y z w $.
$d z w ph $.
$d y w ps $.
cbvopab2v.1 $e |- ( y = z -> ( ph <-> ps ) ) $.
$}
${
$d x z w $.
$d y z w $.
$d ph z w $.
$d ps z w $.
$}
$c |-> $.
cmpt $a class ( x e. A |-> B ) $.
${
$d x y $.
$d y A $.
$d y B $.
$}
${
$d A y $.
$d B y $.
$d C y $.
$d D y $.
$d ph y $.
$d x y $.
mpteq12da.1 $e |- F/ x ph $.
mpteq12da.2 $e |- ( ph -> A = C ) $.
mpteq12da.3 $e |- ( ( ph /\ x e. A ) -> B = D ) $.
$}
${
mpteq12df.1 $e |- F/ x ph $.
mpteq12df.2 $e |- ( ph -> A = C ) $.
mpteq12df.3 $e |- ( ph -> B = D ) $.
$}
${
$d x y ph $.
$d y A $.
$d y B $.
$d y C $.
$d y D $.
mpteq12dv.1 $e |- ( ph -> A = C ) $.
${
mpteq12dva.2 $e |- ( ( ph /\ x e. A ) -> B = D ) $.
$}
mpteq12dv.2 $e |- ( ph -> B = D ) $.
$}
${
$d x A $.
$d x C $.
$}
${
$d x A $.
$d x B $.
mpteq1d.1 $e |- ( ph -> A = B ) $.
$}
${
mpteq1i.1 $e |- A = B $.
$}
${
mpteq2da.1 $e |- F/ x ph $.
mpteq2da.2 $e |- ( ( ph /\ x e. A ) -> B = C ) $.
$}
${
$d x ph $.
mpteq2dva.1 $e |- ( ( ph /\ x e. A ) -> B = C ) $.
$}
${
$d x ph $.
mpteq2dv.1 $e |- ( ph -> B = C ) $.
$}
${
mpteq2ia.1 $e |- ( x e. A -> B = C ) $.
$}
${
mpteq2i.1 $e |- B = C $.
$}
${
mpteq12i.1 $e |- A = C $.
mpteq12i.2 $e |- B = D $.
$}
${
$d z A $.
$d z B $.
$d x y z $.
nfmpt.1 $e |- F/_ x A $.
nfmpt.2 $e |- F/_ x B $.
$}
${
$d A z $.
$d B z $.
$d x z $.
$}
${
$d x y z w $.
$d w z A $.
$d w z B $.
$d w z C $.
cbvmptf.1 $e |- F/_ x A $.
cbvmptf.2 $e |- F/_ y A $.
cbvmptf.3 $e |- F/_ y B $.
cbvmptf.4 $e |- F/_ x C $.
cbvmptf.5 $e |- ( x = y -> B = C ) $.
$}
${
$d w z x $.
$d w z y $.
$d w z A $.
$d w z B $.
$d w z C $.
cbvmptfg.1 $e |- F/_ x A $.
cbvmptfg.2 $e |- F/_ y A $.
cbvmptfg.3 $e |- F/_ y B $.
cbvmptfg.4 $e |- F/_ x C $.
cbvmptfg.5 $e |- ( x = y -> B = C ) $.
$}
${
$d x y A $.
cbvmpt.1 $e |- F/_ y B $.
cbvmpt.2 $e |- F/_ x C $.
cbvmpt.3 $e |- ( x = y -> B = C ) $.
$}
${
$d x A $.
$d y A $.
cbvmptg.1 $e |- F/_ y B $.
cbvmptg.2 $e |- F/_ x C $.
cbvmptg.3 $e |- ( x = y -> B = C ) $.
$}
${
$d A x y z $.
$d B y z $.
$d C x z $.
cbvmptv.1 $e |- ( x = y -> B = C ) $.
$}
${
$d A x $.
$d A y $.
$d B y $.
$d C x $.
cbvmptvg.1 $e |- ( x = y -> B = C ) $.
$}
${
$d x y $.
$d y B $.
$}
$c Tr $.
wtr $a wff Tr A $.
${
$d x y A $.
$}
${
$d A x y z $.
$}
${
$d A x y $.
$}
${
$d x y A $.
$d x y B $.
$d x y C $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d x A $.
$d x B $.
$}
${
$d y x $.
$d y A $.
$d y B $.
$}
${
$d A x $.
$}
${
$d y x $.
$d y A $.
$d y B $.
$}
${
$d A x $.
$}
${
$d x A $.
$}
${
$d x y z w $.
$}
${
$d w y ph $.
$d w x y z $.
$}
${
$d u x $.
$d u y $.
$d v x $.
$d v y $.
$d w x $.
$d w y $.
$}
${
$d w ph $.
$d w x y z $.
$}
${
$d w x y z $.
$}
${
$d w x y z $.
$d z ph $.
$}
${
$d w x y z $.
axrep4.1 $e |- F/ z ph $.
$}
${
$d x y z w $.
axrep5.1 $e |- F/ z ph $.
$}
${
$d w x y z $.
$d y ph $.
$}
${
$d ph w $.
$d w x y $.
$d w y z $.
$}
${
$d ph w $.
$d x y z w $.
$}
${
$d ps w z $.
$d w x y z $.
$d A x y z $.
$}
${
$d y z A v $.
$d z ph v $.
$d x y z v $.
zfrepclf.1 $e |- F/_ x A $.
zfrepclf.2 $e |- A e. _V $.
zfrepclf.3 $e |- ( x e. A -> E. z A. y ( ph -> y = z ) ) $.
$}
${
$d x y z A $.
$d z ph $.
zfrep3cl.1 $e |- A e. _V $.
zfrep3cl.2 $e |- ( x e. A -> E. z A. y ( ph -> y = z ) ) $.
$}
${
$d ph y z $.
$d ps z $.
$d x y z $.
zfrep4.1 $e |- { x | ph } e. _V $.
zfrep4.2 $e |- ( ph -> E. z A. y ( ps -> y = z ) ) $.
$}
${
$d x y z w $.
$d y ph w $.
$}
${
$d x y z $.
$d y z ph $.
$}
${
$d x y z w $.
$d y ph w $.
$}
${
$d A x y z $.
$d ph y z $.
$}
${
$d A x y $.
$d ph y $.
sepgi.1 $e |- A e. _V $.
$d x y A z $.
$d y ph z $.
$}
${
$d x y z $.
$d y z ph $.
$}
${
$d x y w $.
$d x z w $.
$d y w ph $.
$d z w ph $.
$}
${
$d x y $.
$d x z $.
$d y ph $.
$d z ph $.
sepexi.1 $e |- E. y A. x ( ph -> x e. y ) $.
$}
${
$d x y z $.
$}
${
$d x y z w $.
ax-nul $a |- E. x A. y -. y e. x $.
$}
${
$d X y $.
$}
${
sseliALT.1 $e |- A C_ B $.
$}
${
$d y A $.
$d y B $.
$d x y $.
$}
${
csbex.1 $e |- B e. _V $.
$}
${
$d x y z $.
$}
${
$d x y $.
$}
${
$d x y z $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
$d A x y $.
$d B x y $.
inex1.1 $e |- A e. _V $.
$}
${
inex2.1 $e |- A e. _V $.
$}
${
$d x A $.
$d x B $.
$}
${
ssex.1 $e |- B e. _V $.
$}
${
ssexi.1 $e |- B e. _V $.
ssexi.2 $e |- A C_ B $.
$}
${
$d x A $.
$d x B $.
$}
${
ssexd.1 $e |- ( ph -> B e. C ) $.
ssexd.2 $e |- ( ph -> A C_ B ) $.
$}
${
$d A x $.
$d ph x $.
abexd.1 $e |- ( ( ph /\ ps ) -> x e. A ) $.
abexd.2 $e |- ( ph -> A e. V ) $.
$}
${
$d A x $.
abex.1 $e |- ( ph -> x e. A ) $.
abex.2 $e |- A e. _V $.
$}
${
sselpwd.1 $e |- ( ph -> B e. V ) $.
sselpwd.2 $e |- ( ph -> A C_ B ) $.
$}
${
difexi.1 $e |- A e. _V $.
$}
${
difexd.1 $e |- ( ph -> A e. V ) $.
$}
${
$d x A $.
$}
${
elpw2.1 $e |- B e. _V $.
$}
${
elpwi2.1 $e |- B e. V $.
elpwi2.2 $e |- A C_ B $.
$}
${
$d A x $.
$}
${
$d x A $.
$}
${
$d x A $.
rabex.1 $e |- A e. _V $.
$}
${
$d x A $.
rabexd.1 $e |- B = { x e. A | ps } $.
rabexd.2 $e |- ( ph -> A e. V ) $.
$}
${
$d x A $.
rabex2.1 $e |- B = { x e. A | ps } $.
rabex2.2 $e |- A e. _V $.
$}
${
$d x B $.
$d y A $.
rab2ex.1 $e |- B = { y e. A | ps } $.
rab2ex.2 $e |- A e. _V $.
$}
${
$d x A $.
$d x B $.
$d x ps $.
elssabg.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$}
${
$d A x y $.
$d B y $.
$}
${
$d x y $.
$d x A $.
$d y ph $.
$d x ps $.
$d x ch $.
intabs.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
intabs.2 $e |- ( x = |^| { y | ps } -> ( ph <-> ch ) ) $.
intabs.3 $e |- ( |^| { y | ps } C_ A /\ ch ) $.
$}
${
$d A x y z $.
$d B x y z $.
$}
${
$d A x y $.
$d A y z $.
$}
${
$d A x $.
$}
${
$d x A $.
$}
${
$d x A $.
$}
${
$d x A $.
notsep.1 $e |- A = { (/) } $.
notsep.2 $e |- ( ph <-> -. x e. y ) $.
$}
${
$d x y z w $.
$}
${
$d x y z $.
$}
${
$d w x y z $.
$}
${
$d x y $.
dtrucor.1 $e |- x = y $.
$}
${
dtrucor2.1 $e |- ( x = y -> x =/= y ) $.
$}
${
$d x y $.
$}
${
$d x z $.
$}
${
$d w x y z $.
$}
${
$d x y z w $.
$}
${
$d x A $.
$}
${
pwexd.1 $e |- ( ph -> A e. V ) $.
$}
${
pwex.1 $e |- A e. _V $.
$}
${
$d x A $.
$}
${
$d x y $.
$}
${
$d x y $.
$}
${
$d x y $.
$d y ph $.
$}
${
$d x y z $.
$d A y z $.
$}
${
$d x y z w $.
$d A y z w $.
$}
${
$d x y $.
$d A y $.
$}
${
$d x y $.
$d A y $.
eusv2.1 $e |- A e. _V $.
$}
${
$d x A $.
$d x B $.
$d x C $.
$d x ph $.
$d x y $.
$}
${
$d x y z A $.
$d x z B $.
$d x z C $.
$d x z ph $.
$}
${
$d x y A $.
$d x y B $.
$d x C $.
$}
${
$d x y z A $.
$d x z B $.
$d x z C $.
$d x z ph $.
$}
${
$d x y z B $.
$d x z C $.
$d x y D $.
$d x z ph $.
$d x y ps $.
reusv3.1 $e |- ( y = z -> ( ph <-> ps ) ) $.
reusv3.2 $e |- ( y = z -> C = D ) $.
$d x y z A $.
$}
${
$d x y A $.
$d x B $.
eusv4.1 $e |- B e. _V $.
$}
${
$d x A $.
$d y ph $.
$d x ps $.
$d x y $.
alxfr.1 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x y B $.
$d x C $.
$d x ch $.
$d x y ph $.
$d y ps $.
ralxfrd.1 $e |- ( ( ph /\ y e. C ) -> A e. B ) $.
ralxfrd.2 $e |- ( ( ph /\ x e. B ) -> E. y e. C x = A ) $.
ralxfrd.3 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
$}
${
$d x A $.
$d x y B $.
$d x C $.
$d x ch $.
$d x y ph $.
$d y ps $.
ralxfr2d.1 $e |- ( ( ph /\ y e. C ) -> A e. V ) $.
ralxfr2d.2 $e |- ( ph -> ( x e. B <-> E. y e. C x = A ) ) $.
ralxfr2d.3 $e |- ( ( ph /\ x = A ) -> ( ps <-> ch ) ) $.
$}
${
$d x A $.
$d x y B $.
$d x C $.
$d x ch $.
$d x y ph $.
$d y ps $.
ralxfrd2.1 $e |- ( ( ph /\ y e. C ) -> A e. B ) $.
ralxfrd2.2 $e |- ( ( ph /\ x e. B ) -> E. y e. C x = A ) $.
ralxfrd2.3 $e |- ( ( ph /\ y e. C /\ x = A ) -> ( ps <-> ch ) ) $.
$}
${
$d x ps $.
$d y ph $.
$d x A $.
$d x y B $.
$d x C $.
ralxfr.1 $e |- ( y e. C -> A e. B ) $.
ralxfr.2 $e |- ( x e. B -> E. y e. C x = A ) $.
ralxfr.3 $e |- ( x = A -> ( ph <-> ps ) ) $.
$}
${
$d x A $.
$d x y D $.
$d y ph $.
$d y ps $.
$d x ch $.
rabxfrd.1 $e |- F/_ y B $.
rabxfrd.2 $e |- F/_ y C $.
rabxfrd.3 $e |- ( ( ph /\ y e. D ) -> A e. D ) $.
rabxfrd.4 $e |- ( x = A -> ( ps <-> ch ) ) $.
rabxfrd.5 $e |- ( y = B -> A = C ) $.
$}
${
$d x A $.
$d x y D $.
$d y ph $.
$d x ps $.
rabxfr.1 $e |- F/_ y B $.
rabxfr.2 $e |- F/_ y C $.
rabxfr.3 $e |- ( y e. D -> A e. D ) $.
rabxfr.4 $e |- ( x = A -> ( ph <-> ps ) ) $.
rabxfr.5 $e |- ( y = B -> A = C ) $.
$}
${
$d y ph $.
$d y B $.
$d y C $.
$d x y $.
reuhypd.1 $e |- ( ( ph /\ x e. C ) -> B e. C ) $.
reuhypd.2 $e |- ( ( ph /\ x e. C /\ y e. C ) -> ( x = A <-> y = B ) ) $.
$}
${
$d y B $.
$d y C $.
$d x y $.
reuhyp.1 $e |- ( x e. C -> B e. C ) $.
reuhyp.2 $e |- ( ( x e. C /\ y e. C ) -> ( x = A <-> y = B ) ) $.
$}
${
$d x z w v $.
$d y z w v $.
$}
${
$d x y z w $.
$}
${
$d x y z w v $.
$}
${
$d x z w $.
$d y z w $.
$d z w n $.
$d z w s p $.
$}
${
$d w s $.
$d v s $.
axprlem4.1 $e |- E. s A. n ph $.
axprlem4.2 $e |- ( ph -> ( n e. s -> A. t -. t e. n ) ) $.
axprlem4.3 $e |- ( A. n ph -> ( if- ( E. n n e. s , w = x , w = y ) <-> w = v ) ) $.
$}
${
$d x z w s p $.
$d y z w s p $.
$d z w t n s p $.
$}
${
$d x y z w $.
$}
${
$d x z w $.
$d y z w $.
ax-pr $a |- E. z A. w ( ( w = x \/ w = y ) -> w e. z ) $.
$}
${
$d A x y z w $.
$d B x y z w $.
$}
${
$d z w A $.
$d z w B $.
$}
${
$d x A $.
$}
${
$d x A $.
$}
${
$d x A $.
$d x y B $.
$}
${
$d x y z $.
exel $p |- E. y E. x x e. y $= ( vz weq wo wel wi wal wex ax-pr ax6ev pm2.07 eximii exim mpi ) ACDZPEZAB FZGAHZRAIZBCCBAJSQAITPQAACKPLMQRANOM $.
$}
${
$d x y z $.
exexneq $p |- E. x E. y -. x = y $= ( vz wel wex wn wal wa weq ax-nul exdistrv mpbir2an ax9v1 eximdv imbitrdi exel df-ex com12 con2d imp 2eximi ax-mp ) CADZCEZCBDZFCGZHZBEAEZABIZFZBEA EUHUDAEUFBECAPBCJUDUFABKLUGUJABUDUFUJUDUIUFUIUDUFFZUIUDUECEUKUIUCUECABCMN UECQORSTUAUB $.
$}
${
$d w x y z $.
exneq $p |- E. x -. x = y $= ( vz vw weq wn wex exexneq equeuclr con3d ax7v1 spimevw syl6 a1d exlimivv wi pm2.61i ax-mp ) CDEZFZDGCGABEZFZAGZCDHTUCCDDBEZTUCPUDTCBEZFZUCUDUESDCB IJUFUBACACEUAUEACBKJLMUDFZUCTUGUBADADEUAUDADBKJLNQOR $.
$}
${
$d x y $.
dtru $p |- -. A. x x = y $= ( weq wn wex wal exneq exnal mpbi ) ABCZDAEJAFDABGJAHI $.
$}
${
$d x y $.
$d ph x $.
$d ph y $.
$d ps x $.
$d ps y $.
zz-foo-just $p |- ( ( A. x x = y -> ph ) <-> ( A. x x = y -> ps ) ) $= vx vy weq vx wal wph wi vx vy weq vx wal wps wi vx vy weq vx wal wph vx vy dtru pm2.21i vx vy weq vx wal wps vx vy dtru pm2.21i 2th $.
$}
$c ZZfoo $.
zz-wfoo $a wff ZZfoo x y $.
${
$d ph x $.
$d ph y $.
zz-df-foo $a |- ( ZZfoo x y <-> ( A. x x = y -> ph ) ) $.
$}
zz-foo-true $p |- ZZfoo x x $= vx vx zz-wfoo vx vx weq vx wal wtru wi wtru vx vx weq vx wal tru a1i wtru vx vx zz-df-foo mpbir $.
zz-foo-contradiction $p |- F. $= vx vx weq vx wal wfal vx stdpc6 vx vx zz-wfoo vx vx weq vx wal wfal wi vx zz-foo-true wfal vx vx zz-df-foo mpbi ax-mp $.
