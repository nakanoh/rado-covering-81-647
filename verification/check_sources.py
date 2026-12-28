"""Validate the submitted Git tree before downloading or running dependencies."""
import json
from pathlib import Path
import re
import subprocess
import sys


def require(condition, message):
    if not condition:
        sys.exit(message)


paths = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")[:-1]
required = {"Challenge.lean", "Solution.lean", "README.md", "LICENSE", "formalization.yaml",
            "lakefile.toml", "comparator.json", "SHA256SUMS"}
require(required <= set(paths), f"Missing files: {required - set(paths)}")
for name in paths:
    path = Path(name)
    require(path.is_file() and not path.is_symlink(), f"Expected a regular file: {name}")

# Print only a path, never a suspected credential or its value.
unwanted = re.compile(
    r"(^|/)(\.lake|\.ssh|__pycache__|\.env(?:\..*)?|\.DS_Store|\.netrc|\.npmrc|"
    r"\.git-credentials|id_rsa|id_ed25519|credentials(?:\..*)?|hosts\.yml|tmp|temp)(/|$)"
    r"|(?:~|\.(?:pem|key|p12|pfx|tmp|bak|swp|pyc|olean|ilean|zip|bundle))$",
    re.I,
)
secret = re.compile(
    rb"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----|gh[pousr]_[A-Za-z0-9_]{30,}|"
    rb"github_pat_[A-Za-z0-9_]{30,}|(?:AKIA|ASIA)[A-Z0-9]{16}|sk-[a-zA-Z0-9_-]{28,}|"
    rb"https?://[^/\s:@]+:[^/\s@]+@|"
    rb"(?i:\b(?:password|api[_-]?key|access[_-]?token|client[_-]?secret)\s*[:=]\s*[\"']?[\w+/=-]{12,})"
)
for name in paths:
    require(not unwanted.search(name), f"Unexpected tracked file: {name}")
    require(not secret.search(Path(name).read_bytes()), f"Possible credential in {name}")
print(f"Scanned {len(paths)} tracked files for credentials and temporary files.")

manifest = Path("SHA256SUMS").read_text().splitlines()
require([line[66:] for line in manifest] == sorted(set(paths) - {"SHA256SUMS"}),
        "SHA256SUMS must cover each other tracked file once in sorted order.")
require("allowNonModules" not in Path("lakefile.toml").read_text(), "Unexpected module opt-out")
require("Version 2.0, January 2004" in Path("LICENSE").read_text(), "Check Apache-2.0 license")
config = json.loads(Path("comparator.json").read_text())
require(set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"},
        "Unexpected comparator keys")
require((config["challenge_module"], config["solution_module"]) == ("Challenge", "Solution"),
        "Wrong comparison modules")
require(sorted(config["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"],
        "Expected exactly the three standard axioms")
names = config["theorem_names"]
require(len(names) == len(set(names)) == 4, "Expected four distinct comparator targets")
metadata = Path("formalization.yaml").read_text()
require(re.findall(r'^  - lean: "([^"]+)"$', metadata, re.M) == names,
        "Declaration list does not match comparator.json")

blocked = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx|extern)\b")
sources = [Path(p) for p in paths if p.endswith(".lean")]
for path in sources:
    source = path.read_text()
    lines = source.splitlines()
    require(lines and lines[0] == "module", f"Missing module header: {path}")
    require(len(lines) <= 10000, f"Too many lines: {path}")
    if path == Path("Challenge.lean"):
        require(len(lines) <= 1000 and path.stat().st_size <= 100 * 1024, "Challenge too large")
        require(blocked.findall(source) == ["sorry"] * len(names), "Check Challenge placeholders")
        print(f"{path}: {len(lines)} lines, {path.stat().st_size} bytes")
    else:
        require(not blocked.search(source), f"Prohibited token in {path}")
print(f"Verified {len(sources)} module headers, {len(sources)-1} proof files and {len(names)} targets.")
