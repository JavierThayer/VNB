#!/bin/bash
# pull-prover.sh -- laptop side.  Pull the prover tree from the capataz primary and launch VNB.
# Same job as the old script that rsynced from the old box (terminated 2026-10-03), but the primary has no
# inbound port, so the SSH hop rides a capataz tunnel that this script opens and closes.
set -e

KEY=~/.ssh/claude-api-key-pair.pem          # the EC2 key pair the primary trusts
CAPATAZ=${CAPATAZ:-$HOME/capataz/capataz}   # or wherever the capataz folder lives
PORT=2222

[ -r "$KEY" ] || { echo "key not found: $KEY" >&2; exit 1; }
[ -x "$CAPATAZ" ] || CAPATAZ=$(command -v capataz) || { echo "capataz not found; set CAPATAZ=" >&2; exit 1; }
aws sts get-caller-identity >/dev/null 2>&1 || { echo "AWS session expired -- run: aws login" >&2; exit 1; }

pkill -9 mit-scheme || true

# THE PASSPHRASE IS ASKED NOW, at the start, in this terminal -- not at the end of a long pull
# (2026-11-26).  The signing key goes into ssh-agent once per login session; `vnb-trust accept'
# then signs through the agent and asks nothing.  Skipped when vnb-trust is not set up.
if [ -r ~/.vnb-trust.conf ] && [ -r ~/.vnb-allowed-signers ]; then
  # Read the signing key's path in a subshell: the conf file sets KEY, and sourcing it here
  # would replace KEY (the EC2 key the ssh and rsync below log in with) by the signing key.
  SIGNKEY=$( . ~/.vnb-trust.conf; printf '%s' "$KEY" )
  BLOB=$(awk '!/^#/ && NF { for (i = 1; i <= NF; i++) if ($i ~ /^(ssh-|ecdsa-|sk-)/) { print $(i+1); exit } }' ~/.vnb-allowed-signers)
  have_key() { ssh-add -L 2>/dev/null | awk -v b="$BLOB" '$2 == b { f = 1 } END { exit !f }'; }
  # Always a private agent for this pull, never the desktop's: GNOME's agent lists the key even
  # while it is locked and then unlocks it with a dialog that grabs the keyboard.  DISPLAY and
  # SSH_ASKPASS are removed, so the one prompt is in this terminal.
  eval "$(ssh-agent -s)" >/dev/null
  PRIVATE_AGENT=$SSH_AGENT_PID
  export VNB_PRIVATE_AGENT=1
  {
    for try in 1 2 3; do
      echo "Passphrase for the tree-signing key $SIGNKEY (paste: Ctrl+Shift+V; nothing is echoed):"
      env -u DISPLAY -u WAYLAND_DISPLAY -u SSH_ASKPASS SSH_ASKPASS_REQUIRE=never \
        ssh-add "$SIGNKEY" < /dev/tty && have_key && break
      [ "$try" = 3 ] && { echo "Passphrase not accepted three times; nothing was pulled." >&2; kill "$PRIVATE_AGENT"; exit 1; }
    done
  }
fi
BODY=$(mktemp)

# Open the tunnel in the background; close it (and the plugin under it) on any exit.
"$CAPATAZ" tunnel primary 22 --local-port $PORT >/dev/null &
TUNNEL=$!
trap 'pkill -TERM -P $TUNNEL 2>/dev/null; kill $TUNNEL 2>/dev/null; rm -f "$BODY"; [ -n "${PRIVATE_AGENT:-}" ] && kill "$PRIVATE_AGENT" 2>/dev/null' EXIT

for i in $(seq 1 30); do
  (exec 3<>/dev/tcp/127.0.0.1/$PORT) 2>/dev/null && break
  sleep 1
  [ "$i" = 30 ] && { echo "tunnel did not open on port $PORT" >&2; exit 1; }
done

# localhost:2222 gets a different host key whenever the box changes, so do not pin it.
SSH="ssh -i $KEY -o IdentitiesOnly=yes -p $PORT -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null -o LogLevel=ERROR"

# A STALE BAND (2026-11-29).  When a library .scm on the primary is newer than its band -- an
# integration in progress, or edits not yet built -- the start after the pull is a full load
# from source, which on the laptop takes a very long time.  Ask before pulling such a tree.
# The test is the prover's own (`band_newer_scm_all' in ./prover, read from the primary's copy),
# so it agrees with what the start will decide.  VNB_PULL_STALE_OK=1 skips the question.
STALE=$($SSH ubuntu@127.0.0.1 'cd prover || exit 0
  [ -f vnb.band ] || { echo "(no vnb.band on the primary)"; exit 0; }
  PROVER_DIR=$PWD; BAND=$PWD/vnb.band
  eval "$(sed -n "/^band_newer_scm_all() {/,/^}/p; /^band_newer_scm_raw() {/,/^}/p" prover)"
  band_newer_scm_all | sed "s#^$PROVER_DIR/##"' 2>/dev/null) || STALE="(the band check could not run on the primary)"
if [ -n "$STALE" ] && [ "${VNB_PULL_STALE_OK:-}" != 1 ]; then
  echo
  case "$STALE" in
    "("*) echo "$STALE" ;;
    *) N=$(printf '%s\n' "$STALE" | wc -l)
       echo "The primary's band is OLDER than $N of its source file(s):"
       printf '%s\n' "$STALE" | head -10 | sed 's/^/    /'
       if [ "$N" -gt 10 ]; then echo "    ..."; fi
       echo "Work is probably in progress there.  Pulling now means a full load from source at the start." ;;
  esac
  read -r -p "Pull anyway? [y/N]: " ans < /dev/tty || ans=
  case "$ans" in
    y|Y) ;;
    *) echo "Nothing was pulled; ~/prover is unchanged."; exit 1 ;;
  esac
fi

# ONE rsync, and it carries the band.  -a preserves the remote mtime, which is when the
# band was BUILT -- the quantity `prover --band-if-fresh' compares against every .scm.
# Copying the band separately with scp stamped it with the local time of the copy, so it
# always read newer than the sources and the staleness check could never fire.
#
# SIGNED TREES (2026-11-17).  The pull lands in ~/prover.incoming, not in ~/prover.  It is
# seeded from ~/prover with hard links (instant, no copy; rsync replaces a changed file by a
# new one, so ~/prover itself is never written).  `vnb-trust verify' then checks it against
# the trees you have signed.  Verified: it becomes ~/prover (the old one is kept as
# ~/prover.prev) and VNB starts.  Not verified: ~/prover is left exactly as it was, the
# differing files are listed, and you choose to accept the new tree, start the old one, or stop.
# With no ~/.vnb-allowed-signers (vnb-trust not set up) the pull works as it always did.
TRUST=${VNB_TRUST:-$HOME/bin/vnb-trust}
[ -x "$TRUST" ] || TRUST=$(command -v vnb-trust || true)
INC=~/prover.incoming

if [ -z "$TRUST" ] || [ ! -r ~/.vnb-allowed-signers ]; then
  rsync -az --delete --info=progress2 \
      --exclude='.git' --exclude='*.bci' \
    --exclude='*.ext' --exclude='*.elc' \
    --exclude='scratchpad/' --exclude='scratch/' \
    -e "$SSH" "ubuntu@127.0.0.1:prover/" ~/prover/
  { ~/prover/VNB; exit; }
fi

rm -rf "$INC"
if [ -d ~/prover ]; then cp -al ~/prover "$INC"; else mkdir -p "$INC"; fi
rsync -az --delete --info=progress2 \
    --exclude='.git' --exclude='*.bci' \
  --exclude='*.ext' --exclude='*.elc' \
  --exclude='scratchpad/' --exclude='scratch/' \
  -e "$SSH" "ubuntu@127.0.0.1:prover/" "$INC/"

# The last exam's result, read from the primary (shown, and written into a manifest you sign).
EXAM=$($SSH ubuntu@127.0.0.1 'python3 -c "
import json; e = json.load(open(\"mailbox/metrics/last-exam.json\"))
d = e.get(\"detail\", \"\")
print(e.get(\"outcome\"), e.get(\"ts\"), \"tree\", e.get(\"tree\"), \"worker\", e.get(\"worker\"))
print(d[d.find(\"theorems\"):] if \"theorems\" in d else d)
"; cd prover && echo "primary now at commit $(git rev-parse --short HEAD), $(git status --porcelain -uno -- . ":!docs" ":!reference" | wc -l) changed tracked file(s) not yet committed (documents not counted)"' 2>/dev/null || echo "(exam result unavailable)")

promote() {
  rm -rf ~/prover.prev
  [ -d ~/prover ] && mv ~/prover ~/prover.prev
  mv "$INC" ~/prover
}

echo "Checking the pulled tree against the trees you signed (a minute or two) ..."
if VNB_TRUST_BODY_OUT="$BODY" "$TRUST" verify "$INC"; then
  promote
  { ~/prover/VNB; exit; }
fi

echo
echo "The last exam on the primary:"
printf '%s\n' "$EXAM" | sed 's/^/    /'
echo
echo "  a  accept and sign the new tree, then start it"
echo "  o  start your old tree (~/prover, unchanged)"
echo "  q  stop"
read -r -p "Choice [a/o/q]: " ch
case "$ch" in
  a) VNB_TRUST_BODY_IN="$BODY" VNB_EXAM_INFO="$EXAM" "$TRUST" accept "$INC" && { promote; { ~/prover/VNB; exit; }; }
     echo "Not accepted; ~/prover is unchanged." ; exit 1 ;;
  o) rm -rf "$INC"; { ~/prover/VNB; exit; } ;;
  *) rm -rf "$INC"; echo "Stopped; ~/prover is unchanged."; exit 1 ;;
esac
