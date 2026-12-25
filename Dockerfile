# Reproducible build of the LocQHL Rocq mechanization.
#
# Pins the Rocq Prover 9.2 toolchain and compiles the vendored QuantumLib,
# Core/ and CaseStudies/ from a clean checkout:
#
#   docker build -t locqhl .
#   docker run --rm locqhl          # runs scripts/check-admits.sh
#
# Base image: the official Rocq image (rocq/rocq-prover:<version>), which ships
# Rocq 9.2 on OCaml 4.14. It runs as the non-root `rocq` user with
# an `opam exec --` entrypoint; inside RUN steps we prefix `opam exec --` so the
# `rocq` binary (needed by `rocq makefile`) is on PATH.
# NOTE: this image is published for linux/amd64; on arm64 hosts it runs under
# emulation (slower).
FROM rocq/rocq-prover:9.2

# Created by the image user, so that `make` can write into it with every Docker builder.
RUN mkdir -p /home/rocq/locqhl
WORKDIR /home/rocq/locqhl
COPY --chown=rocq:rocq . .

# Build the vendored QuantumLib, then Core/ and CaseStudies/. `make` invokes `rocq makefile`.
RUN opam exec -- make -j"$(nproc)"

# Default: report the admit gate.
CMD ["bash", "-lc", "bash scripts/check-admits.sh"]
