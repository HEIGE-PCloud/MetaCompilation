rm $out/share/zoneinfo-posix
rm $out/share/zoneinfo/tzdefault-to-remove
mkdir $out/share/zoneinfo/posix
( cd $out/share/zoneinfo/posix; ln -s ../* .; rm posix )
mv $out/share/zoneinfo-leaps $out/share/zoneinfo/right

cp leap-seconds.list $out/share/zoneinfo

mkdir -p "$dev/include"
cp tzfile.h "$dev/include/tzfile.h"
