import Snpfw.Rmp
import Snpfw.Gen.Rom

/-!
# Every procedure on the boot path keeps the RAM validated

`Grows` (`Rmp.lean`) for each procedure `rom-main` calls, in call order, each taken apart by
`grow_step` with the lemmas before it: no procedure clears an RMP Validated bit.
-/

namespace Snpfw.Proofs.Grows
open Snpfw Snpfw.Gen.Validate Snpfw.Gen.Fwcfg Snpfw.Gen.Sha256 Snpfw.Gen.Hashes
  Snpfw.Gen.Linux Snpfw.Gen.Boot Snpfw.Gen.Rom

theorem ghcb_msr_grows (r : UInt64) : Grows (ghcb_msr r) := by
  unfold ghcb_msr
  repeat' (first
    | grow_step)

theorem psc_grows (g op : UInt64) : Grows (psc g op) := by
  unfold psc
  repeat' (first
    | with_reducible exact ghcb_msr_grows _
    | grow_step)

theorem validate_pages_grows (b n : UInt64) : Grows (validate_pages b n) := by
  unfold validate_pages
  repeat' (first
    | with_reducible exact psc_grows _ _
    | grow_step
    | unfold validate_pages.loop1)

theorem fwcfg_u32_grows (i : UInt64) : Grows (fwcfg_u32 i) := by
  unfold fwcfg_u32
  repeat' (first
    | grow_step)

theorem store_be32_grows (a v : UInt64) : Grows (store_be32 a v) := by
  unfold store_be32
  repeat' (first
    | grow_step)

theorem fwcfg_dma_grows (d b n : UInt64) : Grows (fwcfg_dma d b n) := by
  unfold fwcfg_dma
  repeat' (first
    | with_reducible exact store_be32_grows _ _
    | grow_step)

theorem fwcfg_fetch_grows (i z d b sh de : UInt64) : Grows (fwcfg_fetch i z d b sh de) := by
  unfold fwcfg_fetch
  repeat' (first
    | with_reducible exact fwcfg_dma_grows _ _ _
    | grow_step
    | unfold fwcfg_fetch.loop2
    | unfold fwcfg_fetch.fold1)

theorem padded_byte_grows (s l p k : UInt64) : Grows (padded_byte s l p k) := by
  unfold padded_byte
  repeat' (first
    | grow_step)

theorem padded_word_grows (s l p k : UInt64) : Grows (padded_word s l p k) := by
  unfold padded_word
  repeat' (first
    | with_reducible exact padded_byte_grows _ _ _ _
    | grow_step)

theorem sha256_grows (s l d : UInt64) : Grows (sha256 s l d) := by
  unfold sha256
  repeat' (first
    | with_reducible exact padded_word_grows _ _ _ _
    | with_reducible exact padded_byte_grows _ _ _ _
    | grow_step
    | unfold sha256.fold1
    | unfold sha256.fold2
    | unfold sha256.loop3)

theorem load16_grows (a : UInt64) : Grows (load16 a) := by
  unfold load16
  repeat' (first
    | grow_step)

theorem guid_at_grows (p g : UInt64) : Grows (guid_at p g) := by
  unfold guid_at
  repeat' (first
    | grow_step
    | unfold guid_at.fold1)

theorem bytes_eq_grows (a b n : UInt64) : Grows (bytes_eq a b n) := by
  unfold bytes_eq
  repeat' (first
    | grow_step
    | unfold bytes_eq.fold1)

theorem find_hash_grows (t a g : UInt64) : Grows (find_hash t a g) := by
  unfold find_hash
  repeat' (first
    | with_reducible exact load16_grows _
    | with_reducible exact guid_at_grows _ _
    | grow_step
    | unfold find_hash.fold1)

theorem verify_blob_grows (t a g s l d : UInt64) : Grows (verify_blob t a g s l d) := by
  unfold verify_blob
  repeat' (first
    | with_reducible exact find_hash_grows _ _ _
    | with_reducible exact sha256_grows _ _ _
    | with_reducible exact bytes_eq_grows _ _ _
    | grow_step)

theorem store_le_grows (a v n : UInt64) : Grows (store_le a v n) := by
  unfold store_le
  repeat' (first
    | grow_step
    | unfold store_le.loop1)

theorem e820_entry_grows (z i a s t : UInt64) : Grows (e820_entry z i a s t) := by
  unfold e820_entry
  repeat' (first
    | with_reducible exact store_le_grows _ _ _
    | grow_step)

theorem linux_zero_page_grows (z k i s c r d : UInt64) : Grows (linux_zero_page z k i s c r d) := by
  unfold linux_zero_page
  repeat' (first
    | with_reducible exact store_le_grows _ _ _
    | with_reducible exact e820_entry_grows _ _ _ _ _
    | grow_step
    | unfold linux_zero_page.loop1
    | unfold linux_zero_page.loop2)

theorem cc_blob_grows (p c t : UInt64) : Grows (cc_blob p c t) := by
  unfold cc_blob
  repeat' (first
    | with_reducible exact store_le_grows _ _ _
    | grow_step)

theorem acpi_tables_grows (n : UInt64) : Grows (acpi_tables n) := by
  unfold acpi_tables
  repeat' (first
    | grow_step
    | unfold acpi_tables.loop1)

theorem measured_boot_grows (a b c d e f g h i j k l m n o : UInt64) : Grows (measured_boot a b c d e f g h i j k l m n o) := by
  unfold measured_boot
  repeat' (first
    | with_reducible exact fwcfg_u32_grows _
    | with_reducible exact fwcfg_fetch_grows _ _ _ _ _ _
    | with_reducible exact verify_blob_grows _ _ _ _ _ _
    | with_reducible exact linux_zero_page_grows _ _ _ _ _ _ _
    | grow_step)

theorem fresh_pages_grows (b n : UInt64) : Grows (fresh_pages b n) := by
  unfold fresh_pages
  repeat' (first
    | with_reducible exact validate_pages_grows _ _
    | grow_step
    | unfold fresh_pages.loop1)

theorem bios_pages_grows (info : UInt64) : Grows (bios_pages info) := by
  unfold bios_pages
  repeat' (first
    | with_reducible exact validate_pages_grows _ _
    | grow_step
    | unfold bios_pages.loop1)

end Snpfw.Proofs.Grows
