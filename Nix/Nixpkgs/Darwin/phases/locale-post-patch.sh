# bmake expects `Makefile` not `BSDmakefile`.
find . -name Makefile -exec rm {} \; -exec ln -s BSDmakefile {} \;

# Update `Makefile`s to: get commands from `PATH`, and install to the correct location.
# Note: not every `Makefile` has `rsync` or the project name in it.
for subproject in colldef mklocale monetdef msgdef numericdef timedef; do
  substituteInPlace "$subproject/BSDmakefile" \
    --replace-warn "../../$subproject.tproj/" "" \
    --replace-fail /usr/share/locale /share/locale \
    --replace-fail '-o ${BINOWN} -g ${BINGRP}' "" \
    --replace-warn "rsync -a" "cp -r"
done

# Update `bsdmake` references to `bmake`
substituteInPlace Makefile \
  --replace-fail bsdmake bmake
