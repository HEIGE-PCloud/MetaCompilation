# Remove dependency between "out" and "man" outputs.
rm "$out"/lib/perl5/*/*/.packlist

# Remove dependencies on glibc and gcc
sed "/ *libpth =>/c    libpth => ' '," \
  -i "$out"/lib/perl5/*/*/Config.pm
# TODO: removing those paths would be cleaner than overwriting with nonsense.
substituteInPlace "$out"/lib/perl5/*/*/Config_heavy.pl \
  --replace "@libSystem@" /no-such-path \
  --replace "@cc@" /no-such-path \
  --replace "@clang@" /no-such-path \
  --replace "@sdk@" /no-such-path \
  --replace "$man" /no-such-path
