"""Compile and run the standalone examples, including boundary inputs."""

from pathlib import Path
import subprocess


def build(name):
    source = Path(__file__).resolve().parent / (name + ".lean")
    path = subprocess.check_output([source.parent / "run", "--build-only", source], text=True)
    return Path(path.strip())


def check(binary, args, expected, stdin=None):
    result = subprocess.run([binary, *map(str, args)], input=stdin, stdout=subprocess.PIPE, check=True)
    if result.stdout != f"{expected}\n".encode():
        raise AssertionError((binary.name, args, expected, result.stdout))


def main():
    pages = build("Pages")
    for n in (0, 1, 4095, 4096, 4097, 2**32 - 1):
        for size in (0, 1, 2, 4096, 2**32 - 1):
            check(pages, [n, size], (n + size - 1) // size if size else 0)
    for args in ([], ["-1", 4], ["3.5", 4], [2**32, 1]):
        if subprocess.run([pages, *map(str, args)], capture_output=True).returncode != 2:
            raise AssertionError(("Pages should reject", args))
    print("Pages passed")

    words = build("WordCount")
    check(words, ["one   two\tthree"], 3)
    check(words, [""], 0)
    check(words, [], 0, b"")
    check(words, [], 4, "café\t世界\none\0two".encode())
    check(words, [], 5000, b"  x\n" * 5000)
    print("WordCount passed")

    scan = build("PrefixSum")
    for xs in ([], [7], [3, 1, 4, 1, 5], [2**32 - 1, 1, 42], list(range(300))):
        total = 0
        expected = []
        for x in xs:
            total = (total + x) % 2**32
            expected.append(str(total))
        check(scan, xs, " ".join(expected))
    print("PrefixSum passed")


if __name__ == "__main__":
    main()
