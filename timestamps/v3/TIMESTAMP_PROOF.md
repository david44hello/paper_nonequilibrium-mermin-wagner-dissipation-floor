# Cryptographic Timestamp Proof — paper_nonequilibrium-mermin-wagner-dissipation-floor (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nonequilibrium-mermin-wagner-dissipation-floor (v3)`
- **Proof Package Generated:** `2026-12-29 23:20:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `49456caa9f8b4bf909b7f91b90c84a37a80bf85d4542b52ea7a25f1b943465a2`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 23:20:23 UTC** (signed by DigiCert, serial `0x84CB62EF6794D96F3BE7967B5E652061`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 23:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `nonequilibrium_mermin_wagner_dissipation_floor_v3.pdf` | 1,076,229 | `f43325b939a162b72c93507d4be1ebd71861024416fb7d69088ae7cefc1424e2` |
| `nonequilibrium_mermin_wagner_dissipation_floor_v3.tex` | 129,260 | `001638fc2cb6d65ce85e63939e9b5e07e19631504f572aceb400d5f8591c7246` |
| `nonequilibrium_mermin_wagner_dissipation_floor_v3_source.zip` | 341,787 | `2489fa472cc79d02297e9638474ab9bcef059d7c77d0981971ea542d4dc1f87c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `49456caa9f8b4bf909b7f91b90c84a37a80bf85d4542b52ea7a25f1b943465a2`) at **`2026-12-29 23:20:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `nonequilibrium_mermin_wagner_dissipation_floor_v3.pdf.tsr` certifies `nonequilibrium_mermin_wagner_dissipation_floor_v3.pdf` (SHA-256 `f43325b939a162b72c93507d4be1ebd71861024416fb7d69088ae7cefc1424e2`) at **`2026-12-29 23:20:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `49456caa9f8b4bf909b7f91b90c84a37a80bf85d4542b52ea7a25f1b943465a2`) — **Pending Bitcoin confirmation — submitted 2026-12-29 23:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `nonequilibrium_mermin_wagner_dissipation_floor_v3.pdf.ots` certifies `nonequilibrium_mermin_wagner_dissipation_floor_v3.pdf` (SHA-256 `f43325b939a162b72c93507d4be1ebd71861024416fb7d69088ae7cefc1424e2`) — **Pending Bitcoin confirmation — submitted 2026-12-29 23:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25770566
- **GitHub:** https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25770566`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_nonequilibrium-mermin-wagner-dissipation-floor`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `nonequilibrium_mermin_wagner_dissipation_floor_v3.pdf` and `nonequilibrium_mermin_wagner_dissipation_floor_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
