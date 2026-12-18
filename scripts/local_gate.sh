#!/usr/bin/env bash
# Local gate: run this repository's check on a pushed commit on this machine and post the
# result as the `local-gate` commit status, which `main` requires. GitHub-hosted runs are
# manual only, so nothing here uses Actions minutes.
#
# Usage: scripts/local_gate.sh [ref]     (default: the current branch's head)
# Run main's copy, from a clone kept on main, and pass the commit to check: the gate builds that commit in its
# own worktree. Never run the copy in a pull request's checkout, which is that pull request's code.
# Needs: git, gh (signed in), elan. One gate runs at a time per clone.
set -euo pipefail

CHECK='./scripts/check.sh'
CONTEXT='local-gate'

root=$(git rev-parse --show-toplevel)
gitdir=$(git -C "$root" rev-parse --absolute-git-dir)
ref=${1:-HEAD}

git -C "$root" fetch -q origin
sha=$(git -C "$root" rev-parse --verify "$ref^{commit}")
# The pull requests, open or closed, whose head is this commit, read from the full ref listing.
prs=$(git -C "$root" ls-remote origin 'refs/pull/*/head' |
  awk -v s="$sha" '$1 == s { sub("^refs/pull/", "", $2); sub("/head$", "", $2); print $2 }')
# Published: on a branch of origin, or the head of a pull request (a fork's head is only there).
if [ -z "$(git -C "$root" branch -r --contains "$sha")" ] && [ -z "$prs" ]; then
  echo "Push $sha first: the status is posted on the pushed commit." >&2
  exit 2
fi
repo=$(gh repo view --json nameWithOwner --jq .nameWithOwner)

# Only code the owner put up for review runs on this machine: a head of someone else's pull request, open or
# closed, is refused unless LOCAL_GATE_TRUST=1 says the owner has read it. Each pull request is looked up by
# number, so neither a closed pull request nor a long result list hides its author.
owner=${repo%%/*}
# A failed lookup stops the gate: it cannot show whose code the commit is.
others=''
for n in $prs; do
  if ! author=$(gh api "repos/$repo/pulls/$n" --jq .user.login) || [ -z "$author" ]; then
    echo "Refusing to run: could not look up who opened pull request $n." >&2
    exit 3
  fi
  [ "$author" = "$owner" ] || others="$others $author"
done
others=${others# }
if [ -n "$others" ] && [ "${LOCAL_GATE_TRUST:-}" != 1 ]; then
  echo "Refusing to run: $sha heads a pull request opened by $others, not $owner. Read it, then rerun with LOCAL_GATE_TRUST=1." >&2
  exit 3
fi

lock="$gitdir/local-gate.lock"
if ! mkdir "$lock" 2>/dev/null; then
  echo "Refusing to run: another local gate is running ($(cat "$lock/info" 2>/dev/null))." >&2
  exit 4
fi
echo "pid $$, $sha, started $(date -u +%FT%TZ)" > "$lock/info"
trap 'rm -rf "$lock"' EXIT

post() {
  gh api -X POST "repos/$repo/statuses/$sha" -f state="$1" -f context="$CONTEXT" \
    -f description="$2" > /dev/null
}

# A kept worktree inside .git, so build caches (Mathlib's .lake) survive between runs. It is checked out
# byte for byte (no CRLF conversion), because check.sh verifies the sources against recorded hashes.
work="$gitdir/local-gate/worktree"
logs="$gitdir/local-gate/logs"
mkdir -p "$logs"
if [ ! -e "$work/.git" ]; then
  git -C "$root" worktree prune
  git -C "$root" -c core.autocrlf=false worktree add -q --detach "$work" "$sha"
fi
git -C "$work" -c core.autocrlf=false checkout -q --detach -f "$sha"
git -C "$work" clean -q -fdx -e .lake
log="$logs/$sha.log"

post pending "Running on $(hostname)"
start=$(date +%s)
if (cd "$work" && $CHECK) > "$log" 2>&1; then
  result=success; word=PASS
else
  result=failure; word=FAIL
fi
mins=$(( ($(date +%s) - start + 59) / 60 ))
post "$result" "Local gate $word on $(hostname) in ${mins} min"
tail -n 20 "$log"
echo "Local gate $word for $sha (${mins} min). Full log: $log"
[ "$result" = success ]
