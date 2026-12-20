# The runner supplies scalar parameters. No graph, recipe or output path
# crosses between implementations.
{ kind, n, w, seed, edit, files, batch, ordered }:
let
  inherit (builtins) concatStringsSep genList foldl' listToAttrs getAttr elem div;
  range = size: genList (i: i) size;
  mod = a: b: a - div a b * b;
  key = i: "p" + toString i;
  pair = name: value: { inherit name value; };
  singleton = k: v: listToAttrs [ (pair k v) ];
  copies = size: s:
    if size == 0 then "" else
    let half = copies (div size 2) s;
    in half + half + (if mod size 2 == 1 then s else "");
  bits = k: width:
    if width == 0 then "" else toString (mod k 2) + bits (div k 2) (width - 1);
  evaluate = round:
    let
      salt = seed + round;
      count =
        if elem kind [ "chain" "catalog" "dense" "parallel" "override" ] then n
        else if elem kind [ "wide" "incremental" ] then n + 1
        else if kind == "interpolate" then w + 1
        else if kind == "diamond" then n * (w + 1) + 1
        else if elem kind [ "shared" "variants" ] then n + w
        else if kind == "repeat" then 2 else 1;
      roots =
        if kind == "catalog" then range w
        else if kind == "parallel" then genList (i: n - w + i) w
        else if elem kind [ "shared" "variants" ] then genList (i: w + i) n
        else if kind == "incremental" then genList (i: w + 1 + i) (n - w - 1)
        else [ (count - 1) ];
      deps = i:
        if i == 0 then []
        else if elem kind [ "chain" "override" ] then [ (i - 1) ]
        else if kind == "wide" then (if i == n then range i else [])
        else if kind == "interpolate" then (if i == w then genList (j: mod j w) n else [])
        else if kind == "dense" then range i
        else if kind == "diamond" then
          let start = div (i - 1) (w + 1) * (w + 1);
          in if i == start + w + 1 then genList (j: start + 1 + j) w else [ start ]
        else if kind == "parallel" then (if i < w then [] else [ (i - w) ])
        else if elem kind [ "shared" "variants" ] then [ (if i < w then i - 1 else w - 1) ]
        else if kind == "repeat" then genList (_: 0) n
        else if kind == "incremental" then [ (if i <= w then 0 else 1 + mod (i - w - 1) w) ]
        else [];
      changed = if kind == "override" then w
        else if edit == "unreachable" then n else if edit == "leaf" then n - 1
        else if elem edit [ "library" "noop" ] then 1 else if edit == "compiler" then 0
        else null;
      number = j: mod (j * 37 + salt) 1009;
      rows = f: concatStringsSep "," (genList f n);
      payload = i:
        if kind == "script" then copies n "x"
        else if kind == "escapes" then copies (div n w) ("\"\\\n\t" + copies (w - 4) "x")
        else if kind == "variants" && i >= w then
          let k = i - w;
          in "cc" + toString (mod (div k 4) 5) + "-O" + toString (mod k 4)
            + "-arch" + toString (mod (div k 20) 3) + "-feature" + toString (div k 60)
        else if kind == "config" then rows (k: "key" + toString k + "=" + toString (number k))
        else if kind == "features" then rows (k: bits k w)
        else if kind == "transform" then concatStringsSep "," (map (x: toString (2 * x + 1))
          (builtins.filter (x: mod x 3 == 0) (genList number n)))
        else if kind == "matrix" then rows (k: "host" + toString (div k w) + "-target" + toString (mod k w))
        else if kind == "versions" then toString (foldl' (best: v:
          if v >= w && v < 900 && v > best then v else best) 0 (genList number n))
        else if kind == "sources" then concatStringsSep ":" (genList (j:
          builtins.path { path = files + ("/" + key j); name = key j; }) n)
        else "";
      attrs = listToAttrs (genList (j: pair (key j) (toString (number j))) n);
      merge = acc: j:
        let k = key (mod j w);
            old = if builtins.hasAttr k acc then getAttr k acc else {};
        in acc // singleton k (old // singleton (key (div j w)) (toString (number j)));
      extra =
        if kind == "attrs" then attrs // { __structuredAttrs = true; }
        else if kind == "env" then attrs
        else if kind == "outputs" then { outputs = [ "out" ] ++ genList key (n - 1); }
        else if kind == "escapes" then { __structuredAttrs = true; }
        else if kind == "nested" then { __structuredAttrs = true;
          nested = foldl' (acc: _: { x = acc; }) "end" (range n); }
        else if kind == "merge" then { __structuredAttrs = true; merged = foldl' merge {} (range n); }
        else {};
      package = replace: i: derivation ({
        name = "synth-" + toString salt + "-" + toString i;
        system = "aarch64-darwin";
        builder = "/bin/sh";
        deps = concatStringsSep ":" (map (j: (get j).outPath) (deps i));
        payload = if replace && edit != "noop" then "changed" else payload i;
      } // extra);
      definitions = listToAttrs (genList (i: pair (key i) (package false i)) count);
      packages = if changed == null then definitions else
        definitions // singleton (key changed) (package true changed);
      get = i: getAttr (key i) packages;
      # The untimed reference can force deep chains in topological order.
      force = foldl' (done: i: builtins.seq (get i).drvPath done) true (range count);
    in builtins.seq (if ordered then force else true)
      (concatStringsSep "," (map (i: (get i).drvPath) roots));
in concatStringsSep "\n" (genList evaluate batch)
