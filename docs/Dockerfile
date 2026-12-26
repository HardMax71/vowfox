FROM node:24-trixie-slim
RUN apt-get update && apt-get install -y --no-install-recommends z3 util-linux \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /app
COPY docs/package.json docs/package-lock.json docs/
RUN --mount=type=cache,target=/root/.npm \
    npm ci --prefix docs --omit=dev --ignore-scripts --no-audit --no-fund
COPY docs/server.ts docs/
COPY target/site/ target/site/
COPY target/runtime/ target/runtime/
ENV VOW_BIN=/app/target/runtime/playground
USER node
RUN cd /tmp && "$VOW_BIN" check /app/target/site/examples/refund.vow
EXPOSE 8080
CMD ["node", "docs/server.ts"]
