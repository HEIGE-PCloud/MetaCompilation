module

public import Nixpkgs.Darwin.Stage3.Tools

open Nix
namespace Nixpkgs.Darwin.Apple
public section

/-- Source releases for the pinned SDK, from os-specific/darwin/sourceRelease/versions.json. -/
structure Release where
  name : String
  version : String
  hash : Hash

def Release.fetch (r : Release) (e : BuildEnv) : Plan Output :=
  e.github "apple-oss-distributions" r.name (r.name ++ "-" ++ r.version) r.hash

namespace Release

def AvailabilityVersions : Release := ⟨"AvailabilityVersions", "157.2",
  ⟨.sha256, "v+ikUET6ByNEBRbPbl7ivqTJKJkZQDGG7Q20tIMt8pU=", by decide⟩⟩

def Libc : Release := ⟨"Libc", "1752.100.10",
  ⟨.sha256, "+40LeOU1ViMKBXCSvJXQi1N8NSAhL/rlucR32KZ+Chw=", by decide⟩⟩

def Libinfo : Release := ⟨"Libinfo", "600",
  ⟨.sha256, "4InBEPi0n2EMo/8mIBib1Im4iTKRcRJ4IlAcLCigVGk=", by decide⟩⟩

def Libnotify : Release := ⟨"Libnotify", "348.100.7",
  ⟨.sha256, "5ZpFParMjqf3nwsjx3Y1SCTXmTUtHX9eDkVJTW59Ppg=", by decide⟩⟩

def OpenDirectory : Release := ⟨"OpenDirectory", "146",
  ⟨.sha256, "6fSl8PasCZSBfe0ftaePcBuSEO3syb6kK+mfDI6iR7A=", by decide⟩⟩

def adv_cmds : Release := ⟨"adv_cmds", "237",
  ⟨.sha256, "QSqEchXCBSUo6kpGb1FyCcrZx1RFfUP/9hoNbQK2lF8=", by decide⟩⟩

def configd : Release := ⟨"configd", "1405.100.8",
  ⟨.sha256, "3GiQlhfYhemK37ue0KY8Q3CDQK2TMFRDFnoxFeJzO+k=", by decide⟩⟩

def copyfile : Release := ⟨"copyfile", "240",
  ⟨.sha256, "IPwDBOtzdUiS1M4ZlhJ44z8Rv7Ot21QnKGxwUW8UZ8c=", by decide⟩⟩

def dyld : Release := ⟨"dyld", "1376.6",
  ⟨.sha256, "uXFAHIgSrAR2duFhSvOXdaa0x8GTj4Qjq9TNGOZRGhU=", by decide⟩⟩

def libiconv : Release := ⟨"libiconv", "115.100.1",
  ⟨.sha256, "iPPdwts6kALf2lGnYnXfMTuBa2lYrDt7rySiUmraJqs=", by decide⟩⟩

def libmalloc : Release := ⟨"libmalloc", "812.100.31",
  ⟨.sha256, "kwJ6vfk1PzDdE0n3Ba+3hXLSf63YmMgPluxrEuvOpF0=", by decide⟩⟩

def libplatform : Release := ⟨"libplatform", "375.100.10",
  ⟨.sha256, "bghS+sClE2nygZMahh1udoMZmGvRSCKn+W4ywTi51Zw=", by decide⟩⟩

def libresolv : Release := ⟨"libresolv", "96",
  ⟨.sha256, "MAfzoyww1UK0o5TJ7XI4A9vi1T09Nz6Yb9iMrS/wX78=", by decide⟩⟩

def libutil : Release := ⟨"libutil", "73",
  ⟨.sha256, "64+1CIRpYBon7skJRKdaXcxucPh9GrhAbUERhL2PLXA=", by decide⟩⟩

def system_cmds : Release := ⟨"system_cmds", "1042.100.6.0.1",
  ⟨.sha256, "zG5N06b1/X6bCPWFME10w8XoLqwGKvrAmNihLy0cxl4=", by decide⟩⟩

def xnu : Release := ⟨"xnu", "12377.101.15",
  ⟨.sha256, "TpT7j7jgcibaHd7cqGbyfDRO0XkjKJNf/tPrdnVVpUw=", by decide⟩⟩

end Release

end
end Nixpkgs.Darwin.Apple
