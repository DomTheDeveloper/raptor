/* GNU ld, static Linux x86-64. To link a PIE, add
   -pie --no-dynamic-linker --defsym=raptor_pie=1 before -T flat.ld.
   Only zero-initialized writable storage is permitted. */
ENTRY(_start)
PHDRS {
    text PT_LOAD FILEHDR PHDRS FLAGS(5);
    zero PT_LOAD FLAGS(6);
    stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
    . = (DEFINED(raptor_pie) ? 0 : 0x400000) + SIZEOF_HEADERS;
    .text : { *(.text.boot) *(.text .text.*) } :text
    .rodata : { *(.rodata .rodata.*) } :text
    .unsupported : {
        *(.data .data.* .tdata* .tbss* .got .got.* .plt .plt.*)
        *(.init .fini .init_array* .fini_array* .ctors* .dtors* .rela.* .rel.*)
    } :text
    ASSERT(SIZEOF(.unsupported) == 0, "unsupported writable data or relocations")
    . = ALIGN(4096);
    .bss (NOLOAD) : { *(.bss .bss.* COMMON) } :zero
    /DISCARD/ : {
        *(.dynamic .dynstr .dynsym .gnu.hash .hash .gnu.version* .comment)
        *(.eh_frame* .note.*)
    }
}
