for path in @paths@; do
  if [ -d "$path/bin" ]; then
    cd "$path/bin"
    for prg in *; do
      if [ -f "$prg" ] && [ -x "$prg" ]; then
        rm -f "$out/bin/$prg"
        if [ "$prg" = "@python.executable@" ]; then
          makeWrapper "@python.interpreter@" "$out/bin/$prg" \
            --inherit-argv0 \
            --resolve-argv0 \
            --set PYTHONNOUSERSITE "true" \
            @args@
        elif [ "$(readlink "$prg")" = "@python.executable@" ]; then
          ln -s "@python.executable@" "$out/bin/$prg"
        else
          makeWrapper "$path/bin/$prg" "$out/bin/$prg" \
            --set NIX_PYTHONPREFIX "$out" \
            --set NIX_PYTHONEXECUTABLE @pythonExecutable@ \
            --set NIX_PYTHONPATH @pythonPath@ \
            --set PYTHONNOUSERSITE "true" \
            @args@
        fi
      fi
    done
  fi
done
