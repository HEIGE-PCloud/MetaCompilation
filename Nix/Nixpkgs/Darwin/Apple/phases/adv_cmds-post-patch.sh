# Meson generators require using @BASENAME@ in the output.
substituteInPlace mklocale/lex.l \
  --replace-fail y.tab.h yacc.tab.h
substituteInPlace genwrap/lex.l \
  --replace-fail y.tab.h genwrap.tab.h
substituteInPlace colldef/scan.l \
  --replace-fail y.tab.h parse.tab.h

find localedef -name '*.c' -exec sed -e 's/parser.h/parser.tab.h/' -i {} \;

# Fix paths to point to the store
for file in genwrap.c genwrap.8; do
  substituteInPlace genwrap/$file \
    --replace-fail '/usr/local' "$out"
done
