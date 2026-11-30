$c wff class setvar |- ( ) -> <-> A. $.
$v ph ps ch x y p q r al be u v $.
wph $f wff ph $. wps $f wff ps $. wch $f wff ch $.
vx $f setvar x $. vy $f setvar y $. vp $f setvar p $. vq $f setvar q $. vr $f setvar r $.
walph $f wff al $. wbeta $f wff be $. vu $f setvar u $. vv $f setvar v $.
wi $a wff ( ph -> ps ) $. wb $a wff ( ph <-> ps ) $. wal $a wff A. x ph $.
${
ax-i $a |- ( ph -> ph ) $.
$}
${
$d x ph $.
ax-v.h0 $e |- ph $.
ax-v $a |- A. x ph $.
$}
${
ax-u.h0 $e |- A. x ph $.
ax-u $a |- ph $.
$}
${
ax-m.h0 $e |- ph $.
ax-m.h1 $e |- ( ph -> ps ) $.
ax-m $a |- ps $.
$}
${
ax-eplus.h0 $e |- ph $.
ax-eplus.h1 $e |- ( ph <-> ps ) $.
ax-eplus $a |- ps $.
$}
${
ax-eminus.h0 $e |- ps $.
ax-eminus.h1 $e |- ( ph <-> ps ) $.
ax-eminus $a |- ph $.
$}
${
ax-b.h0 $e |- ph $.
ax-b.h1 $e |- ps $.
ax-b $a |- ( ph <-> ps ) $.
$}
${
ax-refl $a |- ( ph <-> ph ) $.
$}
${
old-refl $p |- ( ph <-> ph ) $= wph ax-refl $.
$}
${
ax-sym.h0 $e |- ( ph <-> ps ) $.
ax-sym $a |- ( ps <-> ph ) $.
$}
${
old-sym.h0 $e |- ( ph <-> ps ) $.
old-sym $p |- ( ps <-> ph ) $= wph wps old-sym.h0 ax-sym $.
$}
${
ax-trans.h0 $e |- ( ph <-> ps ) $.
ax-trans.h1 $e |- ( ps <-> ch ) $.
ax-trans $a |- ( ph <-> ch ) $.
$}
${
old-trans.h0 $e |- ( ph <-> ps ) $.
old-trans.h1 $e |- ( ps <-> ch ) $.
old-trans $p |- ( ph <-> ch ) $= wph wps wch old-trans.h0 old-trans.h1 ax-trans $.
$}
${
$d x ph $.
$d x ps $.
$d y ph $.
$d y ps $.
$d x y $.
old-just $p |- ( A. x ( ph -> ph ) <-> A. y ( ps -> ps ) ) $= wph wph wi vx wal wps wps wi vy wal wph wph wi vx wph ax-i ax-v wps wps wi vy wps ax-i ax-v ax-b $.
$}
${
$d ph ps $.
legacy-transport.h0 $e |- ph $.
legacy-transport.h1 $e |- ( ph <-> ps ) $.
legacy-transport $p |- ps $= wph wps legacy-transport.h0 legacy-transport.h1 ax-eplus $.
$}
$c Yes $.
wyes $a wff Yes $.
${
$d x ph $.
example-df-yes $a |- ( Yes <-> A. x ( ph -> ph ) ) $.
$}
${
$d p ph $.
example-new.h $e |- A. p ( ph -> ph ) $.
example-new $p |- A. p ( ph -> ph ) $= wyes wph wph wi vp wal wyes wyes wyes vr wyes vr wyes wph wph wi vp wal example-new.h wph vp example-df-yes ax-eminus ax-v ax-u wyes wyes wi vq wyes wyes wyes wi vq wal wyes wph wph wi vp wal example-new.h wph vp example-df-yes ax-eminus wyes vq example-df-yes ax-eplus ax-u ax-m wph vp example-df-yes legacy-transport $.
$}
${
$d al q $.
$d al r $.
$d al u $.
$d al v $.
$d be p $.
$d be q $.
$d be u $.
$d be v $.
$d p ph $.
$d p v $.
$d ph v $.
$d q u $.
$d q v $.
$d r u $.
$d u v $.
example-old.h $e |- A. p ( ph -> ph ) $.
example-old $p |- A. p ( ph -> ph ) $= walph walph wi vu wal wph wph wi vp wal walph walph wi vu wal walph walph wi vu wal walph walph wi vu wal vr walph walph wi vu wal vr walph walph wi vu wal wph wph wi vp wal example-old.h walph walph wi vu wal wbeta wbeta wi vv wal wph wph wi vp wal walph wbeta vu vv old-just wph wph wi vp wal wbeta wbeta wi vv wal wph wbeta vp vv old-just old-sym old-trans ax-eminus ax-v ax-u walph walph wi vu wal walph walph wi vu wal wi vq walph walph wi vu wal walph walph wi vu wal walph walph wi vu wal wi vq wal walph walph wi vu wal wph wph wi vp wal example-old.h walph walph wi vu wal wbeta wbeta wi vv wal wph wph wi vp wal walph wbeta vu vv old-just wph wph wi vp wal wbeta wbeta wi vv wal wph wbeta vp vv old-just old-sym old-trans ax-eminus walph walph wi vu wal wbeta wbeta wi vv wal walph walph wi vu wal walph walph wi vu wal wi vq wal walph wbeta vu vv old-just walph walph wi vu wal walph walph wi vu wal wi vq wal wbeta wbeta wi vv wal walph walph wi vu wal wbeta vq vv old-just old-sym old-trans ax-eplus ax-u ax-m walph walph wi vu wal wbeta wbeta wi vv wal wph wph wi vp wal walph wbeta vu vv old-just wph wph wi vp wal wbeta wbeta wi vv wal wph wbeta vp vv old-just old-sym old-trans ax-eplus $.
$}
