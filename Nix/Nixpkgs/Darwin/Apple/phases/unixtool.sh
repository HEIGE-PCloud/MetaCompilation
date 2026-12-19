if ! [ -x @bin@ ]; then
  echo Cannot find command @cmd@
  exit 1
fi

mkdir -p $out/bin
ln -s @bin@ $out/bin/@cmd@

if [ -d @manDir@ ]; then
  manpages=($(cd @manDir@ ; find . -name '@cmd@*'))
  for manpage in "${manpages[@]}"; do
    mkdir -p $out/share/man/$(dirname $manpage)
    ln -s @manDir@/$manpage $out/share/man/$manpage
  done
fi
