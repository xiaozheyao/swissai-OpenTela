#!/usr/bin/env bash
set -euo pipefail

SPEC_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOLS_DIR="${SPEC_DIR}/.tools"
TLA_VERSION="1.7.4"
TLA_SHA1="${TLA2TOOLS_SHA1:-bee4a54f3ee3d4afc347c3240ec2d9e93b075104}"
JAR="${TLA2TOOLS_JAR:-${TOOLS_DIR}/tla2tools-${TLA_VERSION}.jar}"

if [[ ! -f "${JAR}" ]]; then
    mkdir -p "${TOOLS_DIR}"
    curl --fail --location --silent --show-error \
        "https://github.com/tlaplus/tlaplus/releases/download/v${TLA_VERSION}/tla2tools.jar" \
        --output "${JAR}"
fi

echo "${TLA_SHA1}  ${JAR}" | sha1sum --check --status || {
    echo "tla2tools.jar checksum mismatch: ${JAR}" >&2
    exit 1
}

cd "${SPEC_DIR}"

modules=(
    OpenTelaCRDT.tla
    OpenTelaRegistry.tla
    OpenTelaDissemination.tla
)

for module in "${modules[@]}"; do
    echo "==> Parsing ${module}"
    java -cp "${JAR}" tla2sany.SANY "${module}"
done

run_tlc() {
    local module="$1"
    local config="$2"
    echo "==> Checking ${module} with ${config}"
    java -XX:+UseParallelGC -Xmx2g -cp "${JAR}" tlc2.TLC \
        -workers 1 \
        -cleanup \
        -config "models/${config}" \
        "${module}"
}

# Use one TLC worker for temporal-property checks. This also keeps CI resource
# use predictable and counterexample traces deterministic.
run_tlc OpenTelaCRDT.tla Core_2Replicas.cfg
run_tlc OpenTelaCRDT.tla Core_3Replicas.cfg
run_tlc OpenTelaRegistry.tla LeaveRejoin.cfg
run_tlc OpenTelaDissemination.tla PartitionAndHeal.cfg
run_tlc OpenTelaDissemination.tla AutoBan.cfg
