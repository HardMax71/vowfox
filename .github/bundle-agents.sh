#!/bin/sh
set -eu
mkdir -p "$1/.agents/skills" "$1/integrations"
cp -R skills/vowfox "$1/.agents/skills/"
cp integrations/vow_mcp.py "$1/integrations/"
