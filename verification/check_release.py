"""Check research pre-release v0.1 offline, including the recorded Lean inputs."""
import argparse
import posixpath
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
PAPER = "Article/main.pdf"
REPO = "https://github.com/anupamdas/sit-linear-arithmetic"
TAG = "v0.1"
BLOB = REPO + "/blob/" + TAG + "/"
TREE = REPO + "/tree/" + TAG
LABEL = "Research manuscript, pre-release " + TAG
DEVICE = re.compile(r"(?:CON|PRN|AUX|NUL|COM[0-9]|LPT[0-9]|CONIN\$|CONOUT\$)", re.I)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def text(name):
    return (ROOT / name).read_text(encoding="utf-8")


def check_files():
    names = {"SHA256SUMS"}
    for row in text("SHA256SUMS").splitlines():
        digest, sep, name = row.partition("  ")
        require(sep and re.fullmatch("[a-f0-9]{64}", digest), "Malformed checksum row")
        require(name not in names, f"Repeated path: {name}")
        names.add(name)
        parts = name.split("/")
        for part in parts:
            require(part.isascii() and 0 < len(part) <= 255 and part[-1] not in " ."
                    and not re.search(r'[<>:"\\|?*\x00-\x1f\x7f]', part)
                    and not DEVICE.fullmatch(part.split(".")[0].rstrip()),
                    f"Non-portable filename: {name}")
        file = ROOT / name
        require(file.is_file() and not file.is_symlink() and ROOT in file.resolve().parents,
                f"Expected a local regular file: {name}")
        data = file.read_bytes()
        require(sha256(data).hexdigest() == digest, f"Checksum mismatch: {name}")
        if name != PAPER:
            data.decode("utf-8")
            require(b"\r" not in data, f"Expected LF text: {name}")
    seen = {}
    for name in sorted(names):
        parts = name.split("/")
        for i in range(1, len(parts) + 1):
            prefix = "/".join(parts[:i])
            before = seen.setdefault(prefix.casefold(), prefix)
            require(before == prefix, f"Case collision: {before}, {prefix}")
            require(i == len(parts) or prefix not in names, f"File/directory collision: {prefix}")
    print(f"SHA-256 OK for {len(names)-1} files. Portable names. Longest relative path: {max(map(len,names))}.")
    return names


def check_provenance(names):
    # Fixed digests of the verified sources and outputs. No Lean process is started.
    def check_group(files, expected):
        require(set(files) <= names, "Missing a recorded file")
        group = sha256()
        for name in sorted(files):
            digest = sha256((ROOT / name).read_bytes()).hexdigest()
            group.update(f"{digest}  {name}\n".encode("utf-8"))
        require(group.hexdigest() == expected, f"Verification record mismatch in group starting at {min(files)}")

    check_group([f for f in names if f.endswith(".lean")],
                "00f8ecad7893e127f604a78569ca1d4bd9e50fdf8754d8596fd52bb18357e66a")
    check_group(["lean-toolchain", "lake-manifest.json", "verify.py", "verification/All.lean.txt",
                 "verification/Index.lean.txt", "verification/Locations.lean.txt"],
                "341e543bde848fd6b8f9737d923efa82ca474ee605a86b74bb15435845200aec")
    check_group(["verification/" + f for f in ("run.log", "build.txt", "warnings.txt", "audit.txt",
                                             "all.txt", "types.txt", "locations.tsv")],
                "e7282875cf8a92d5a8f7b216e2446b9a97a150489eb28383ca92c44cfa785b66")
    require('version = "0.1.0"' in text("lakefile.toml").splitlines(), "Wrong package version")
    require(r"\date{" + LABEL + "}" in text("Article/main.tex"), "Wrong article label")
    require("The bounded arithmetic hierarchy" in text("README.md"), "Missing hierarchy section")
    print(f"Research pre-release {TAG}. Recorded Lean sources, supporting files and transcripts match.")


def check_index(names):
    by_line = {}
    for row in text("verification/locations.tsv").splitlines():
        decl, f, num = row.split("\t")
        require(f in names and f.endswith(".lean"), f"Unlisted source: {f}")
        lines = text(f).splitlines()
        start = int(num) - 1
        require(0 <= start < len(lines), f"Invalid location for {decl}")
        # A Lean declaration range can start at its documentation comment.
        require(any(decl.split(".")[-1] in line for line in lines[start:start + 12]),
                f"Missing declaration near {f}:{num}: {decl}")
        by_line[f + "#L" + num] = decl
    n = sum(name.endswith(".lean") for name in names)
    require(n == 1537 and len(by_line) == 253, "Wrong pre-release source or declaration count")
    print(f"{n} Lean sources. {len(by_line)} indexed declarations.")
    return by_line


def check_target(target, names, locations):
    f, sep, line = target.partition("#")
    require(f in names, f"Missing linked file: {target}")
    if sep:
        require(target in locations, f"Unindexed source link: {target}")


def check_docs(names, locations):
    count = 0
    mapped = set()
    for doc in sorted(n for n in names if n.endswith(".md")):
        for label, href in re.findall(r"\[([^\]\n]+)\]\(([^)\s]+)\)", text(doc)):
            if urlsplit(href).scheme:
                require(href.startswith("https://"), f"Unexpected link: {href}")
                continue
            target = posixpath.normpath(str(PurePosixPath(doc).parent / unquote(href)))
            check_target(target, names, locations)
            if doc == "THEOREMS.md" and target in locations:
                require(label.strip("`") == locations[target], f"Wrong declaration label: {label}")
                mapped.add(target)
            count += 1
    linked = {f + "#L" + line for f, line in re.findall(
        r"\\leandecl\{([^}]+)\}\{(\d+)\}", text("Article/verification.tex"))}
    require(linked and linked <= mapped, "A declaration in Appendix B is absent from THEOREMS.md")
    require(mapped == set(locations), "A declaration in the index is absent from THEOREMS.md")
    print(f"{count} local Markdown links. {len(mapped)} distinct source locations in the theorem guide.")
    return linked


def check_pdf(names, locations, linked):
    try:
        from pypdf import PdfReader
    except ImportError:
        raise SystemExit("Install pypdf to use the optional --pdf check.")
    pdf = PdfReader(ROOT / PAPER)
    require(len(pdf.pages) == 68 and pdf.metadata.author == "Prepared for Anupam Das by ChatGPT",
            "Wrong PDF length or byline")
    require(pdf.metadata.title == "IΔ₀ proves second incompleteness: Internal Incompleteness and the Complexity of Proof Checking",
            "Wrong PDF title")
    require(pdf.metadata.subject.startswith(LABEL + ".") and
            "pre-release " + TAG in pdf.metadata.get("/Keywords", ""), "Wrong PDF pre-release metadata")
    require(LABEL in " ".join(pdf.pages[0].extract_text().split()), "Missing first-page pre-release label")
    seen, intro, refs = set(), set(), set()
    tree_linked = False
    destinations = pdf.named_destinations
    internal = 0
    for i, page in enumerate(pdf.pages):
        for ref in page.get("/Annots", []):
            annot = ref.get_object()
            if annot.get("/Subtype") != "/Link":
                continue
            action = annot.get("/A", {})
            if "/URI" in action:
                uri = str(action["/URI"])
                if i == 0:
                    intro.add(uri)
                if uri.startswith(BLOB):
                    target = unquote(uri[len(BLOB):])
                    check_target(target, names, locations)
                    seen.add(target)
                elif uri == TREE:
                    tree_linked = True
                elif uri != REPO:
                    require(uri.startswith(("https://doi.org/", "https://arxiv.org/", "https://hdl.handle.net/")),
                            f"Unrecognised external link: {uri}")
                    refs.add(uri)
            else:
                dest = action.get("/D", annot.get("/Dest"))
                require(isinstance(dest, str) and dest in destinations,
                        f"Unknown internal link on page {i+1}")
                index = pdf.get_destination_page_number(destinations[dest])
                require(index is not None and 0 <= index < len(pdf.pages), "Unresolved internal destination")
                internal += 1
    wanted = {REPO} | {BLOB + f for f in ("THEOREMS.md", "REPRODUCING.md", "Delivery.lean", "verification/README.md")}
    cited = {unquote(url) for url in re.findall(r"\]\((https://[^)]+)\)", text("verification/references.md"))}
    require(wanted <= intro and linked <= seen and tree_linked, "Missing pinned source links")
    require(len(refs) == 8 and refs == cited, "Bibliography link mismatch")
    print(f"PDF: {len(pdf.pages)} pages. {internal} internal links. {len(seen)} distinct repository file or line targets.")
    print(f"Source links use {TAG} and resolve against this tree. No network requests were made.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="also check PDF annotations with pypdf")
    args = parser.parse_args()
    files = check_files()
    check_provenance(files)
    locations = check_index(files)
    linked = check_docs(files, locations)
    if args.pdf:
        check_pdf(files, locations, linked)


if __name__ == "__main__":
    main()
