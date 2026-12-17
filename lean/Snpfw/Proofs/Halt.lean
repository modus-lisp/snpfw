import Snpfw.Halts
import Snpfw.Gen.Boot
import Snpfw.Gen.Rom

/-!
# Otherwise it halts

`measured_boot_stops`: a run of `measured_boot` that does not return stops with one of:

| code | where | why |
|---|---|---|
| 4 | `find_hash` | no table, a malformed one, or no entry of 50 bytes for the blob |
| 5 | `verify_blob` | the blob's SHA-256 is not the table's |
| 6 | `measured_boot` | a size from fw_cfg does not fit its buffer, or the setup is under 1 KB |
| 7 | `fwcfg_fetch` | the chunks did not add up to the size |
| 8 | `measured_boot` | the kernel has no 64-bit entry point |

`rom_main` (`Proofs/Rom.lean`, `rom_main_stops`) adds, before `measured_boot`:

| code | where | why |
|---|---|---|
| 9 | `rom_main` | the RAM size is under 256 MB, over 2 GB or not page-aligned |
| 10 | `rom_main` | the host counts no CPUs, or more than 64 |
| 1 | `psc` | the host refused to make a page private (SEV-SNP) |
| 2 | `validate_pages` | PVALIDATE did not answer 0: a page already valid, or bad input (SEV-SNP) |

Each procedure's lemma names the codes of its own `fail`s and takes the ones of its callees as
hypotheses on the list, so a new `fail` anywhere on the path, with a new code, breaks the
proof.  SHA-256, the zero page, the fw_cfg reads and the DMA cannot stop at all.
-/

namespace Snpfw.Proofs.Halt
open Snpfw Snpfw.Gen.Fwcfg Snpfw.Gen.Sha256 Snpfw.Gen.Hashes Snpfw.Gen.Linux Snpfw.Gen.Boot

theorem fwcfg_u32_stops {item : UInt64} {L : List UInt64} : Stops (fwcfg_u32 item) L := by
  unfold fwcfg_u32; repeat' stops_step

theorem fwcfg_dma_stops {d b n : UInt64} {L : List UInt64} : Stops (fwcfg_dma d b n) L := by
  unfold fwcfg_dma store_be32; repeat' stops_step

theorem fwcfg_fetch_stops {item size dst bounce bshift desc : UInt64} {L : List UInt64}
    (h : 7 ∈ L) : Stops (fwcfg_fetch item size dst bounce bshift desc) L := by
  unfold fwcfg_fetch fwcfg_fetch.fold1 fwcfg_fetch.loop2
  repeat' (first
    | stops_step
    | with_reducible exact fwcfg_dma_stops
    | exact Stops.fail _ h)

theorem sha256_stops {src len dst : UInt64} {L : List UInt64} : Stops (sha256 src len dst) L := by
  unfold sha256 sha256.fold1 sha256.fold2 sha256.loop3 padded_word padded_byte
  repeat' stops_step

theorem load16_stops {a : UInt64} {L : List UInt64} : Stops (load16 a) L := by
  unfold load16; repeat' stops_step

theorem guid_at_stops {p gi : UInt64} {L : List UInt64} : Stops (guid_at p gi) L := by
  unfold guid_at guid_at.fold1; repeat' stops_step

theorem bytes_eq_stops {a b n : UInt64} {L : List UInt64} : Stops (bytes_eq a b n) L := by
  unfold bytes_eq bytes_eq.fold1; repeat' stops_step

theorem find_hash_stops {tbl area gi : UInt64} {L : List UInt64} (h : 4 ∈ L) :
    Stops (find_hash tbl area gi) L := by
  unfold find_hash find_hash.fold1
  repeat' (first
    | stops_step
    | exact Stops.fail _ h
    | with_reducible exact guid_at_stops
    | with_reducible exact load16_stops)

theorem verify_blob_stops {tbl area gi src len dig : UInt64} {L : List UInt64} (h4 : 4 ∈ L)
    (h5 : 5 ∈ L) : Stops (verify_blob tbl area gi src len dig) L := by
  unfold verify_blob
  repeat' (first
    | stops_step
    | exact Stops.fail _ h5
    | with_reducible exact find_hash_stops h4
    | with_reducible exact sha256_stops
    | with_reducible exact bytes_eq_stops)

theorem linux_zero_page_stops {zp kbuf ibuf isize cbuf ram sd : UInt64} {L : List UInt64} :
    Stops (linux_zero_page zp kbuf ibuf isize cbuf ram sd) L := by
  unfold linux_zero_page linux_zero_page.loop1 linux_zero_page.loop2 e820_entry store_le
    store_le.loop1
  repeat' stops_step

/-- **Every run of `measured_boot` that does not return stops with 4, 5, 6, 7 or 8.** -/
theorem measured_boot_stops (tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd : UInt64) :
    Stops (measured_boot tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd)
      [4, 5, 6, 7, 8] := by
  unfold measured_boot
  repeat' (first
    | stops_step
    | with_reducible exact fwcfg_u32_stops
    | with_reducible exact fwcfg_fetch_stops (by decide)
    | with_reducible exact verify_blob_stops (by decide) (by decide)
    | with_reducible exact linux_zero_page_stops)

/-! ## No hand-over before a stop -/

theorem fwcfg_u32_quiet {item : UInt64} : Quiet (fwcfg_u32 item) := by
  unfold fwcfg_u32; repeat' quiet_step

theorem fwcfg_dma_quiet {d b n : UInt64} : Quiet (fwcfg_dma d b n) := by
  unfold fwcfg_dma store_be32; repeat' quiet_step

theorem fwcfg_fetch_quiet {item size dst bounce bshift desc : UInt64} :
    Quiet (fwcfg_fetch item size dst bounce bshift desc) := by
  unfold fwcfg_fetch fwcfg_fetch.fold1 fwcfg_fetch.loop2
  repeat' (first
    | quiet_step
    | with_reducible exact fwcfg_dma_quiet)

theorem sha256_quiet {src len dst : UInt64} : Quiet (sha256 src len dst) := by
  unfold sha256 sha256.fold1 sha256.fold2 sha256.loop3 padded_word padded_byte
  repeat' quiet_step

theorem verify_blob_quiet {tbl area gi src len dig : UInt64} :
    Quiet (verify_blob tbl area gi src len dig) := by
  unfold verify_blob find_hash find_hash.fold1 guid_at guid_at.fold1 load16 bytes_eq bytes_eq.fold1
  repeat' (first
    | quiet_step
    | with_reducible exact sha256_quiet)

theorem linux_zero_page_quiet {zp kbuf ibuf isize cbuf ram sd : UInt64} :
    Quiet (linux_zero_page zp kbuf ibuf isize cbuf ram sd) := by
  unfold linux_zero_page linux_zero_page.loop1 linux_zero_page.loop2 e820_entry store_le
    store_le.loop1
  repeat' quiet_step

/-- **A run of `measured_boot` that stops has not handed over**: the hand-over is its last act. -/
theorem measured_boot_stop_quiet (tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd : UInt64) :
    StopQuiet (measured_boot tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd) := by
  unfold measured_boot
  repeat' (first
    | with_reducible refine StopQuiet.handover_last _ _ _ fun _ => ?_
    | with_reducible refine StopQuiet.bind ?_ fun _ => ?_
    | with_reducible refine StopQuiet.ite _ ?_ ?_
    | with_reducible exact StopQuiet.of_quiet (Quiet.pure _)
    | with_reducible exact StopQuiet.of_quiet (Quiet.fail _)
    | quiet_step
    | with_reducible exact fwcfg_u32_quiet
    | with_reducible exact fwcfg_fetch_quiet
    | with_reducible exact verify_blob_quiet
    | with_reducible exact linux_zero_page_quiet
    | stops_step)

/-- **A run of `measured_boot` that returns has handed over once, last.** -/
theorem measured_boot_ok_last (tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd : UInt64) :
    OkLast (measured_boot tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd) := by
  unfold measured_boot
  repeat' (first
    | with_reducible exact OkLast.handover_pure _ _ _
    | with_reducible refine OkLast.bind ?_ fun _ => ?_
    | quiet_step
    | with_reducible exact fwcfg_u32_quiet
    | with_reducible exact fwcfg_fetch_quiet
    | with_reducible exact verify_blob_quiet
    | with_reducible exact linux_zero_page_quiet)

end Snpfw.Proofs.Halt
