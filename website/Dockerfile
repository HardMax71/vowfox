FROM ghcr.io/astral-sh/uv:0.13.15 AS uv
FROM python:3.13.18-slim-trixie

RUN apt-get update && apt-get install -y --no-install-recommends z3 util-linux \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /app
COPY website/pyproject.toml website/uv.lock website/
RUN --mount=from=uv,source=/uv,target=/bin/uv \
    --mount=type=cache,target=/root/.cache/uv \
    uv sync --project website --locked --no-dev --no-python-downloads --link-mode=copy
COPY website/playground.py website/server.py website/
COPY target/site/ target/site/
COPY target/runtime/ target/runtime/
ENV VOW_BIN=/app/target/runtime/playground
USER 65534:65534
RUN cd /tmp && "$VOW_BIN" check /app/target/site/examples/refund.vow
EXPOSE 8080
CMD ["website/.venv/bin/gunicorn", "--no-control-socket", "--bind", "0.0.0.0:8080", "--threads", "6", "website.server:application"]
