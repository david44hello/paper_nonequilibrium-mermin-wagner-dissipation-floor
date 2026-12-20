# Cryptographic Timestamp Proof — paper_nonequilibrium-mermin-wagner-dissipation-floor (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nonequilibrium-mermin-wagner-dissipation-floor (v1)`
- **Proof Package Generated:** `2026-12-20 23:12:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `85580fb932da65036a1701a3b46eb80e193b4eb392a510899ef5774f380a6821`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 23:12:10 UTC** (signed by DigiCert, serial `0x1B0641AF4EC7E6D36E72CCF68D6F7DCC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 23:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf` | 932,762 | `884870443b93080ee68725c3cf8e80d24511d0fc67a0f4f8c85656f59f821db9` |
| `nonequilibrium_mermin_wagner_dissipation_floor_v1.tex` | 114,518 | `1f44688048c1adea4cc60676caed35158bf78bb1c61faabbd83524d27a780db6` |
| `nonequilibrium_mermin_wagner_dissipation_floor_v1_source.zip` | 158,449 | `fd1d462ad9f552b10446948a3a6b81bc41026982db04d1571eeb202adb342167` |
| `nonequilibrium_mermin_wagner_dissipation_floor_v1_archive.tar.gz` | 77,654 | `efd3335296823f3b1ac33f2fe5ed1c9908f733c365431d4928de171371a4688b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `85580fb932da65036a1701a3b46eb80e193b4eb392a510899ef5774f380a6821`) at **`2026-12-20 23:12:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf.tsr` certifies `nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf` (SHA-256 `884870443b93080ee68725c3cf8e80d24511d0fc67a0f4f8c85656f59f821db9`) at **`2026-12-20 23:12:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `85580fb932da65036a1701a3b46eb80e193b4eb392a510899ef5774f380a6821`) — **Pending Bitcoin confirmation — submitted 2026-12-20 23:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf.ots` certifies `nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf` (SHA-256 `884870443b93080ee68725c3cf8e80d24511d0fc67a0f4f8c85656f59f821db9`) — **Pending Bitcoin confirmation — submitted 2026-12-20 23:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25465773
- **GitHub:** https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25465773`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_nonequilibrium-mermin-wagner-dissipation-floor (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf` and `nonequilibrium_mermin_wagner_dissipation_floor_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
