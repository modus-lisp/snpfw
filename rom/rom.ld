/* The 64 KB ROM QEMU maps just below 4 GB. */
OUTPUT_FORMAT(elf64-x86-64)

SECTIONS {
  . = 0xffff0000;
  .text : { *(.text) *(.rodata*) }
  . = 0xfffff000;
  .start : { *(.start) }                /* lean/mkhandlers.py's START */
  . = 0xfffff180;                       /* lean/Snpfw/Fwl/Reset32.lean's reset32At */
  .reset32 : { *(.reset32) }
  . = 0xfffff400;                       /* lean/mkhandlers.py's BASE */
  .handlers : { *(.handlers) }
  . = 0xfffffe00;                       /* lean/Snpfw/Fwl/Footer.lean: 480 bytes */
  .footer : { *(.footer) }
  . = 0xfffffff0;
  .reset : { *(.reset) }
  /DISCARD/ : { *(.note*) *(.comment) *(.eh_frame) }
}
/* where rom/handlers.S's bytes jump to (lean/mkhandlers.py's FW_ENTRY) */
ASSERT(fw_entry == 0xffff514e, "fw_entry moved: lean/mkhandlers.py, rom.ld")
